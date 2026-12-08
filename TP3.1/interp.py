"""
Verificação de segurança por interpolantes e invariantes (Capítulo 4, 1ª parte),
com os interpolantes calculados por CHCs (módulo `chc`).

O algoritmo mantém dois desdobramentos:

    R_n  = I(X0) ∧ T(X0,X1) ∧ ... ∧ T(X_{n-1},X_n)        (de I para a frente)
    U_m  = E(Y0) ∧ B(Y0,Y1) ∧ ... ∧ B(Y_{m-1},Y_m)        (de E para trás, B = T⁻¹)

e a query Q_{n,m} = R_n ∧ (X_n = Y_m) ∧ U_m. Em cada passo:

  1. Q_{n,m} satisfazível: o sistema é inseguro (e o modelo dá o traço).
  2. Senão, C = interpolante de A = R_n ∧ (X_n = Y_m) e B = U_m, uma fórmula em Y_m.
     Se C é invariante de T, o sistema é seguro.
  3. Senão procura-se um majorante S ⊇ C invariante e disjunto de U_m
     (a rotina do texto: S ← S ∨ (C* ∧ ¬S) até C* ⊆ S).
  4. Se não houver, cresce n ou m e repete-se.

Como diz o texto, R_n e U_m representam os estados a "n (ou m) ou menos transições".
Desdobra-se com T ∨ (ficar parado): não muda os estados acessíveis, e faz com que o
invariante final contenha I e não toque em E, ou seja, seja um invariante indutivo
no sentido habitual (I ⊆ Inv, Inv ∧ T ⊆ Inv', Inv ∩ E = ∅).
"""
from __future__ import annotations

import time
from dataclasses import dataclass, field

from z3 import And, Not, Or, Solver, sat, unsat

from anel_sfots import Anel, Invariante, iguais, ler_estado, rotular_estados
from chc import interpolante
from pdr import TempoEsgotado


@dataclass
class ResultadoItp:
    seguro: bool
    invariante: Invariante | None = None
    traco: list | None = None           # estados (tuplos) do inicial ao erro
    n: int = 0
    m: int = 0
    estatisticas: dict = field(default_factory=dict)

    @property
    def veredicto(self) -> str:
        return "safe" if self.seguro else "unsafe"


class Interpolantes:
    def __init__(self, sf: Anel, timeout_s: float | None = None,
                 estrategia: str = "alternar", limite_S: int = 60):
        self.sf = sf
        self.timeout_s = timeout_s
        self.estrategia = estrategia
        self.limite_S = limite_S
        self.X = [sf.estado("X0")]
        self.Y = [sf.estado("Y0")]
        self.R = [sf.init(self.X[0])]           # R[n] é uma fórmula
        self.U = [sf.erro(self.Y[0])]
        self.stats = {"iteracoes": 0, "interpolantes": 0, "rotina_S": 0,
                      "passos_S": 0, "consultas_sat": 0, "segundos_chc": 0.0}
        self.inicio = time.perf_counter()

    # --------------------------------------------------------------- bases
    def _tempo_restante_ms(self):
        if self.timeout_s is None:
            return None
        resto = self.timeout_s - (time.perf_counter() - self.inicio)
        if resto <= 0:
            raise TempoEsgotado()
        return max(int(resto * 1000), 1)

    def _sat(self, *fs):
        ms = self._tempo_restante_ms()
        s = Solver()
        if ms:
            s.set("timeout", ms)
        s.add(*fs)
        self.stats["consultas_sat"] += 1
        r = s.check()
        if r not in (sat, unsat):
            raise TempoEsgotado()
        return s if r == sat else None

    def _estende_R(self, n):
        while len(self.R) <= n:
            j = len(self.R)
            self.X.append(self.sf.estado(f"X{j}"))
            self.R.append(And(self.R[-1], self.sf.trans_ou_pausa(self.X[j - 1], self.X[j])))

    def _estende_U(self, m):
        while len(self.U) <= m:
            j = len(self.U)
            self.Y.append(self.sf.estado(f"Y{j}"))
            # passo para trás: Y_j é antecessor de Y_{j-1}
            self.U.append(And(self.U[-1], self.sf.trans_ou_pausa(self.Y[j], self.Y[j - 1])))

    def _itp(self, A, B, comuns):
        ms = self._tempo_restante_ms()
        r = interpolante(A, B, comuns, ms)
        self.stats["interpolantes"] += 1
        self.stats["segundos_chc"] += r.segundos
        return r.formula

    # ---------------------------------------------------- testes com C e S
    def _em(self, f, vars_origem, destino):
        from z3 import substitute
        return substitute(f, list(zip(vars_origem, destino.todas())))

    def _e_invariante(self, F, vars_f):
        """F (fórmula nas variáveis vars_f) é invariante de T?"""
        z0, z1 = self.sf.estado("Z0"), self.sf.estado("Z1")
        return self._sat(self._em(F, vars_f, z0), self.sf.trans(z0, z1),
                         Not(self._em(F, vars_f, z1))) is None

    def _rotina_S(self, C, m, vars_Y):
        """Procura S ⊇ C, invariante de T e disjunto de U_m. Devolve S ou None."""
        self.stats["rotina_S"] += 1
        S = C
        z0 = self.sf.estado("S0")
        for _ in range(self.limite_S):
            self.stats["passos_S"] += 1
            A = And(self._em(S, vars_Y, z0), self.sf.trans(z0, self.Y[m]))
            if self._sat(A, self.U[m]) is not None:
                return None
            Cs = self._itp(A, self.U[m], vars_Y)
            novo = And(Cs, Not(S))
            if self._sat(novo) is None:
                return S
            S = Or(S, novo)
        return None

    # ------------------------------------------------------------- traço
    def _traco(self, modelo, n, m):
        est = [ler_estado(modelo, self.X[j]) for j in range(n + 1)]
        est += [ler_estado(modelo, self.Y[j]) for j in range(m - 1, -1, -1)]
        sem_pausas = [est[0]]
        for e in est[1:]:
            if e != sem_pausas[-1]:
                sem_pausas.append(e)
        return rotular_estados(self.sf.N, sem_pausas, self.sf.regenera)

    # ------------------------------------------------------------- driver
    def verificar(self) -> ResultadoItp:
        t0 = time.perf_counter()
        self.inicio = t0
        n = m = 0
        proximo = "n"
        while True:
            self.stats["iteracoes"] += 1
            self._estende_R(n)
            self._estende_U(m)
            A = And(self.R[n], iguais(self.X[n], self.Y[m]))
            s = self._sat(A, self.U[m])
            if s is not None:
                return self._fim(False, t0, n, m, traco=self._traco(s.model(), n, m))
            vars_Y = self.Y[m].todas()
            C = self._itp(A, self.U[m], vars_Y)
            if self._e_invariante(C, vars_Y):
                return self._fim(True, t0, n, m, inv=Invariante(C, vars_Y, "interpolantes (C)"))
            S = self._rotina_S(C, m, vars_Y)
            if S is not None:
                return self._fim(True, t0, n, m, inv=Invariante(S, vars_Y, "interpolantes (S)"))
            if self.estrategia == "alternar":
                if proximo == "n":
                    n += 1
                else:
                    m += 1
                proximo = "m" if proximo == "n" else "n"
            elif self.estrategia == "n":
                n += 1
            else:
                m += 1

    def _fim(self, seguro, t0, n, m, inv=None, traco=None):
        st = dict(self.stats)
        st["segundos"] = time.perf_counter() - t0
        if inv is not None:
            st["clausulas"] = inv.clausulas
            st["nos"] = inv.nos
        return ResultadoItp(seguro, inv, traco, n, m, st)


def interpolantes_invariantes(sf: Anel, timeout_s: float | None = None,
                              estrategia: str = "alternar") -> ResultadoItp:
    return Interpolantes(sf, timeout_s, estrategia).verificar()


itp_mc = interpolantes_invariantes          # nome sugerido pelo enunciado (R3)
