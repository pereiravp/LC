"""
PDR (Property Directed Reachability) para SFOTS com variáveis booleanas.

Segue o algoritmo do Capítulo 4 (2ª parte): uma sequência de frames
F_1 ⊇ F_2 ⊇ ... de cubos bloqueados, com R_k = ¬F_k a sobre-aproximar os estados
acessíveis em k ou menos passos; `get_bad_cube`, `bloqueio` recursivo, expansão
(generalização) do cubo e teste de paragem F_{k-1} ↔ F_k.

Convenções:
  * um cubo é um tuplo de pares (índice da variável, valor);
  * os frames usam codificação "delta": um cubo está guardado no maior nível em
    que se sabe bloqueado, e vale em todos os níveis abaixo;
  * cada solver guarda T sob um literal de ativação, para que as perguntas sobre
    um só estado (como `get_bad_cube`) não sejam afetadas por estados sem sucessor.

A implementação é nossa (o `pdr_lia.py` do repositório da cadeira não estava
disponível). Só precisa de um objeto com `estado`, `init`, `trans` e `erro`
(como o `Anel`), por isso é fácil de ligar a outro SFOTS booleano.
"""
from __future__ import annotations

import heapq
import time
from dataclasses import dataclass, field

from z3 import And, Bool, BoolVal, Implies, Not, Or, Solver, sat, unknown, unsat

from anel_sfots import Invariante


class TempoEsgotado(Exception):
    pass


@dataclass
class ResultadoPDR:
    seguro: bool
    invariante: Invariante | None = None
    traco: list | None = None            # estados (como tuplos de bits) do inicial ao erro
    nivel: int = 0                       # nível k em que o algoritmo parou
    estatisticas: dict = field(default_factory=dict)

    @property
    def veredicto(self) -> str:
        return "safe" if self.seguro else "unsafe"


class PDR:
    def __init__(self, sf, timeout_s: float | None = None, generalizar: bool = True):
        self.sf = sf
        self.x = sf.estado("p")
        self.xp = sf.estado("p'")
        self.V = self.x.todas()
        self.Vp = self.xp.todas()
        self.n = len(self.V)
        self.I = sf.init(self.x)
        self.T = sf.trans(self.x, self.xp)
        self.E = sf.erro(self.x)
        self.act = Bool("ativa_T")
        self.generalizar = generalizar
        self.timeout_s = timeout_s
        self.inicio = time.perf_counter()
        self.stats = {"consultas_sat": 0, "bloqueios": 0, "obrigacoes": 0,
                      "literais_removidos": 0}

        self.F: list[list[tuple]] = [[]]          # F[0] não é usado (R_0 = I)
        self.solv: list[Solver] = []
        s0 = self._novo_solver()
        s0.add(self.I)
        self.solv.append(s0)
        self.s_init = Solver()
        self.s_init.add(self.I)
        self._novo_nivel()                          # nível 1

    # ----------------------------------------------------------------- bases
    def _novo_solver(self) -> Solver:
        s = Solver()
        s.add(Implies(self.act, self.T))
        return s

    def _novo_nivel(self):
        self.F.append([])
        self.solv.append(self._novo_solver())

    @property
    def k(self) -> int:
        return len(self.F) - 1

    def _check(self, solver: Solver, *assumptions):
        if self.timeout_s is not None and time.perf_counter() - self.inicio > self.timeout_s:
            raise TempoEsgotado()
        self.stats["consultas_sat"] += 1
        r = solver.check(*assumptions)
        if r == unknown:
            raise TempoEsgotado()
        return r

    # --------------------------------------------------------------- cubos
    def _lit(self, idx: int, val: bool, primed: bool = False):
        v = (self.Vp if primed else self.V)[idx]
        return v if val else Not(v)

    def _cubo_formula(self, cubo, primed: bool = False):
        return And([self._lit(i, b, primed) for i, b in cubo])

    def _clausula(self, cubo):
        """¬cubo: cada literal é negado (v passa a ¬v e ¬v passa a v)."""
        return Or([Not(self.V[i]) if b else self.V[i] for i, b in cubo])

    def _estado_do_modelo(self, modelo):
        return tuple((i, bool(modelo.eval(v, model_completion=True)))
                     for i, v in enumerate(self.V))

    def _bits(self, cubo) -> tuple:
        return tuple(b for _, b in cubo)

    def _intersecta_init(self, cubo) -> bool:
        return self._check(self.s_init, *[self._lit(i, b) for i, b in cubo]) == sat

    # -------------------------------------------------- consultas principais
    def _cubo_mau(self, k: int):
        """SAT(R_k ∧ E): devolve um estado inseguro de R_k, ou None."""
        s = self.solv[k]
        s.push()
        s.add(self.E)
        r = self._check(s)
        out = self._estado_do_modelo(s.model()) if r == sat else None
        s.pop()
        return out

    def _relativamente_indutivo(self, cubo, i: int):
        """R_{i-1} ∧ ¬c ∧ T ∧ c' é unsat?

        Se for, devolve (True, núcleo): o subcubo cujos literais linhados foram
        usados na prova. Se não, devolve (False, estado predecessor completo).
        """
        s = self.solv[i - 1]
        assumps = {}
        for idx, b in cubo:
            a = self._lit(idx, b, primed=True)
            assumps[a.get_id()] = (idx, b, a)
        s.push()
        s.add(self._clausula(cubo))
        r = self._check(s, self.act, *[a for _, _, a in assumps.values()])
        if r == unsat:
            core = s.unsat_core()
            sub = tuple(sorted(assumps[c.get_id()][:2] for c in core
                               if c.get_id() in assumps))
            s.pop()
            return True, sub
        pred = self._estado_do_modelo(s.model())
        s.pop()
        return False, pred

    # --------------------------------------------------------- generalização
    def _generalizar(self, cubo, i: int):
        """Expande o cubo (tira literais) mantendo-o bloqueado em R_{i-1}."""
        ok, sub = self._relativamente_indutivo(cubo, i)
        assert ok
        c = list(sub) if sub else list(cubo)
        original = list(cubo)
        # o cubo não pode conter o estado inicial
        if self._intersecta_init(c):
            for lit in original:
                if lit not in c:
                    c.append(lit)
                    c.sort()
                    if not self._intersecta_init(c):
                        break
        if not self.generalizar:
            return tuple(sorted(c))
        # tentativa de tirar literais um a um
        for lit in list(c):
            if len(c) <= 1:
                break
            cand = tuple(sorted(l for l in c if l != lit))
            if self._intersecta_init(cand):
                continue
            ok, sub2 = self._relativamente_indutivo(cand, i)
            if ok:
                c = list(sub2) if sub2 and not self._intersecta_init(sub2) else list(cand)
                self.stats["literais_removidos"] += 1
        return tuple(sorted(c))

    # -------------------------------------------------------------- frames
    def _adicionar(self, cubo, nivel: int):
        for j in range(1, nivel + 1):
            self.F[j] = [c for c in self.F[j] if not set(cubo) <= set(c)]
        self.F[nivel].append(cubo)
        cl = self._clausula(cubo)
        for j in range(1, nivel + 1):
            self.solv[j].add(cl)
        self.stats["bloqueios"] += 1

    def _bloqueado_em(self, cubo, nivel: int) -> bool:
        """Algum cubo guardado num nível >= `nivel` contém este estado."""
        s = set(cubo)
        for j in range(nivel, len(self.F)):
            for c in self.F[j]:
                if set(c) <= s:
                    return True
        return False

    # ------------------------------------------------------------- bloqueio
    def _bloquear(self, mau, k: int):
        """Bloqueia o estado `mau` no nível k. Devolve None se conseguiu, ou o
        traço (lista de estados do inicial ao erro) se o estado é acessível."""
        nos = [(mau, k, None)]                  # (cubo, nível, sucessor)
        heap = [(k, 0, 0)]                      # (nível, desempate, índice)
        cont = 1
        while heap:
            nivel, _, idx = heapq.heappop(heap)
            cubo, _, _ = nos[idx]
            self.stats["obrigacoes"] += 1
            if nivel == 0:
                traco, atual = [], idx
                while atual is not None:
                    traco.append(self._bits(nos[atual][0]))
                    atual = nos[atual][2]
                return traco
            if self._bloqueado_em(cubo, nivel):
                continue
            ok, res = self._relativamente_indutivo(cubo, nivel)
            if ok:
                c = self._generalizar(cubo, nivel)
                j = nivel
                while j < self.k:
                    ok2, _ = self._relativamente_indutivo(c, j + 1)
                    if not ok2:
                        break
                    j += 1
                self._adicionar(c, j)
                if nivel < k:
                    nos.append((cubo, nivel + 1, nos[idx][2]))
                    heapq.heappush(heap, (nivel + 1, cont, len(nos) - 1))
                    cont += 1
            else:
                nos.append((res, nivel - 1, idx))
                heapq.heappush(heap, (nivel - 1, cont, len(nos) - 1))
                cont += 1
                heapq.heappush(heap, (nivel, cont, idx))
                cont += 1
        return None

    # ------------------------------------------------------------ propagação
    def _propagar(self):
        """Empurra cubos para o nível seguinte quando se mantêm bloqueados.
        Devolve o nível i com F_i = F_{i+1} (ponto fixo), ou None."""
        for i in range(1, self.k):
            for c in list(self.F[i]):
                s = self.solv[i]
                r = self._check(s, self.act, *[self._lit(idx, b, True) for idx, b in c])
                if r == unsat:
                    self.F[i].remove(c)
                    self.F[i + 1].append(c)
                    self.solv[i + 1].add(self._clausula(c))
            if not self.F[i]:
                return i
        return None

    def _invariante_do_nivel(self, i: int) -> Invariante:
        cubos = [c for j in range(i, len(self.F)) for c in self.F[j]]
        f = And([self._clausula(c) for c in cubos]) if cubos else BoolVal(True)
        return Invariante(f, list(self.V), "PDR")

    # ---------------------------------------------------------------- driver
    def verificar(self) -> ResultadoPDR:
        t0 = time.perf_counter()
        self.inicio = t0
        # I ∧ E sat? Então o erro é acessível em 0 passos
        s = Solver()
        s.add(self.I, self.E)
        if s.check() == sat:
            est = self._estado_do_modelo(s.model())
            return self._fim(False, t0, traco=[self._bits(est)])
        while True:
            while True:
                mau = self._cubo_mau(self.k)
                if mau is None:
                    break
                traco = self._bloquear(mau, self.k)
                if traco is not None:
                    return self._fim(False, t0, traco=traco)
            self._novo_nivel()
            ponto_fixo = self._propagar()
            if ponto_fixo is not None:
                return self._fim(True, t0, inv=self._invariante_do_nivel(ponto_fixo),
                                 nivel=ponto_fixo)

    def _fim(self, seguro, t0, inv=None, traco=None, nivel=None):
        st = dict(self.stats)
        st["segundos"] = time.perf_counter() - t0
        st["niveis"] = self.k - 1 if seguro else self.k
        if inv is not None:
            st["clausulas"] = inv.clausulas
            st["literais"] = sum(len(c) for j in range(len(self.F)) for c in self.F[j]
                                 if j >= (nivel or 1))
            st["nos"] = inv.nos
        return ResultadoPDR(seguro, inv, traco, nivel if nivel is not None else self.k, st)


def pdr(sf, timeout_s: float | None = None, generalizar: bool = True) -> ResultadoPDR:
    return PDR(sf, timeout_s, generalizar).verificar()
