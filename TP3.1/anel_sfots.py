"""
Exercício 1 (TP3): exclusão mútua num anel com testemunho.

N processos em anel; o processo i tem três variáveis booleanas: w (à espera),
c (na secção crítica) e t (tem o testemunho). Em cada transição move-se um só
processo, por uma de quatro regras (pedir, entrar, sair, passar). A variante
do enunciado acrescenta uma quinta regra (regenerar o testemunho).

Este módulo tem:
  * `Anel`          o SFOTS proposicional em Z3, parametrizado por N;
  * `Invariante`    um invariante guardado como fórmula, com medidas de tamanho;
  * `k_inducao`     a k-indução do TP2 (condições (a) e (b) do Cap. 3/4);
  * `bmc`           BMC com extração de traços;
  * verificadores independentes de invariantes (com Z3 e por enumeração);
  * uma semântica em Python puro (`sucessores_ref`, `alcancaveis_ref`) que serve
    de oráculo aos testes e à verificação independente.
"""
from __future__ import annotations

import itertools
import time
from collections import deque
from dataclasses import dataclass, field

from z3 import (
    And, Bool, BoolVal, Implies, Not, Or, Solver, Z3_OP_ADD, Z3_OP_GE, Z3_OP_GT, Z3_OP_LE, Z3_OP_LT,
    Z3_OP_MUL, Z3_OP_SUB, Z3_OP_XOR, is_and, is_app,
    is_const, is_distinct, is_eq, is_false, is_implies, is_int_value, is_not, is_or, is_true,
    sat, substitute, unknown, unsat,
)

# ---------------------------------------------------------------------------
# 1. Estados
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Estado:
    """Um estado simbólico: três listas de N booleanos (w, c, t)."""
    w: tuple
    c: tuple
    t: tuple

    @property
    def N(self) -> int:
        return len(self.w)

    def todas(self) -> list:
        """Variáveis por ordem fixa: w0 c0 t0 w1 c1 t1 ..."""
        return [v for i in range(self.N) for v in (self.w[i], self.c[i], self.t[i])]


def novo_estado(N: int, tag: str) -> Estado:
    return Estado(
        w=tuple(Bool(f"w{i}@{tag}") for i in range(N)),
        c=tuple(Bool(f"c{i}@{tag}") for i in range(N)),
        t=tuple(Bool(f"t{i}@{tag}") for i in range(N)),
    )


def iguais(s: Estado, t: Estado):
    return And([a == b for a, b in zip(s.todas(), t.todas())])


# ---------------------------------------------------------------------------
# 2. O SFOTS
# ---------------------------------------------------------------------------


class Anel:
    """SFOTS ⟨X, I, T, E⟩ do anel com N processos (N >= 2).

    Com `regenera=True` acrescenta-se a regra da alínea 4: um processo à
    espera e sem testemunho pode criar um testemunho novo.
    """

    def __init__(self, N: int, regenera: bool = False):
        if N < 2:
            raise ValueError("o anel precisa de pelo menos 2 processos")
        self.N = N
        self.regenera = regenera

    # variáveis
    def estado(self, tag: str) -> Estado:
        return novo_estado(self.N, tag)

    @property
    def n_variaveis(self) -> int:
        return 3 * self.N

    def nomes(self) -> list[str]:
        return [f"{k}{i}" for i in range(self.N) for k in "wct"]

    # estado inicial: todos inativos, só o processo 0 com o testemunho
    def init(self, s: Estado):
        return And(
            [Not(s.w[i]) for i in range(self.N)]
            + [Not(s.c[i]) for i in range(self.N)]
            + [s.t[0]] + [Not(s.t[i]) for i in range(1, self.N)]
        )

    # estado de erro: dois processos na secção crítica
    def erro(self, s: Estado):
        return Or([And(s.c[i], s.c[j])
                   for i in range(self.N) for j in range(i + 1, self.N)])

    def seguro(self, s: Estado):
        return Not(self.erro(s))

    def _resto(self, s: Estado, t: Estado, mudam: set):
        """Tudo o que a regra não toca fica igual."""
        out = []
        for campo in ("w", "c", "t"):
            for i in range(self.N):
                if (campo, i) not in mudam:
                    out.append(getattr(t, campo)[i] == getattr(s, campo)[i])
        return out

    def ramos(self, s: Estado, t: Estado) -> dict:
        """Uma fórmula por regra e por processo, com o nome da regra."""
        N = self.N
        r = {}
        for i in range(N):
            j = (i + 1) % N
            r[f"pedir({i})"] = And(
                [Not(s.w[i]), Not(s.c[i]), t.w[i]]
                + self._resto(s, t, {("w", i)}))
            r[f"entrar({i})"] = And(
                [s.w[i], s.t[i], Not(t.w[i]), t.c[i]]
                + self._resto(s, t, {("w", i), ("c", i)}))
            r[f"sair({i})"] = And(
                [s.c[i], Not(t.w[i]), Not(t.c[i]), Not(t.t[i]), t.t[j]]
                + self._resto(s, t, {("w", i), ("c", i), ("t", i), ("t", j)}))
            r[f"passar({i})"] = And(
                [Not(s.w[i]), Not(s.c[i]), s.t[i], Not(t.t[i]), t.t[j]]
                + self._resto(s, t, {("t", i), ("t", j)}))
            if self.regenera:
                r[f"regenerar({i})"] = And(
                    [s.w[i], Not(s.t[i]), t.t[i]]
                    + self._resto(s, t, {("t", i)}))
        return r

    def trans(self, s: Estado, t: Estado):
        return Or(list(self.ramos(s, t).values()))

    def trans_ou_pausa(self, s: Estado, t: Estado):
        """T ou "ficar parado". Serve para desdobrar "em n ou menos passos"."""
        return Or(self.trans(s, t), iguais(s, t))

    # invariante que se conhece à mão (usado nos testes e na análise da k-indução):
    #   quem está na secção crítica tem o testemunho  e  há no máximo um testemunho
    def invariante_manual(self, s: Estado):
        crit = [Implies(s.c[i], s.t[i]) for i in range(self.N)]
        um_so = [Not(And(s.t[i], s.t[j]))
                 for i in range(self.N) for j in range(i + 1, self.N)]
        return And(crit + um_so)

    def clausulas_manual(self, s: Estado) -> dict:
        """As cláusulas do invariante manual, com nome, para explicar traços."""
        d = {}
        for i in range(self.N):
            d[f"c{i} -> t{i}"] = Implies(s.c[i], s.t[i])
        for i in range(self.N):
            for j in range(i + 1, self.N):
                d[f"não (t{i} e t{j})"] = Not(And(s.t[i], s.t[j]))
        return d


# ---------------------------------------------------------------------------
# 3. Semântica em Python puro (oráculo)
# ---------------------------------------------------------------------------
# Um estado é a tupla (w, c, t), cada uma com N booleanos. Escrito de forma
# independente do modelo em Z3, para os testes poderem comparar os dois.

def estado_inicial_ref(N: int):
    return ((False,) * N, (False,) * N, (True,) + (False,) * (N - 1))


def erro_ref(est) -> bool:
    return sum(1 for x in est[1] if x) >= 2


def sucessores_ref(est, N: int, regenera: bool = False):
    w, c, t = est
    out = []
    for i in range(N):
        j = (i + 1) % N
        inativo = (not w[i]) and (not c[i])
        if inativo:
            w2 = w[:i] + (True,) + w[i + 1:]
            out.append((f"pedir({i})", (w2, c, t)))
        if w[i] and t[i]:
            w2 = w[:i] + (False,) + w[i + 1:]
            c2 = c[:i] + (True,) + c[i + 1:]
            out.append((f"entrar({i})", (w2, c2, t)))
        if c[i]:
            w2 = w[:i] + (False,) + w[i + 1:]
            c2 = c[:i] + (False,) + c[i + 1:]
            t2 = list(t)
            t2[i] = False
            t2[j] = True
            out.append((f"sair({i})", (w2, c2, tuple(t2))))
        if inativo and t[i]:
            t2 = list(t)
            t2[i] = False
            t2[j] = True
            out.append((f"passar({i})", (w, c, tuple(t2))))
        if regenera and w[i] and not t[i]:
            t2 = t[:i] + (True,) + t[i + 1:]
            out.append((f"regenerar({i})", (w, c, t2)))
    return out


def alcancaveis_ref(N: int, regenera: bool = False, parar_no_erro: bool = False):
    """BFS exaustiva. Devolve {estado: (pai, regra)} (o inicial tem pai None)."""
    ini = estado_inicial_ref(N)
    vistos = {ini: (None, None)}
    fila = deque([ini])
    while fila:
        s = fila.popleft()
        if parar_no_erro and erro_ref(s):
            break
        for nome, s2 in sucessores_ref(s, N, regenera):
            if s2 not in vistos:
                vistos[s2] = (s, nome)
                fila.append(s2)
    return vistos


def traco_ate(vistos: dict, alvo):
    """Reconstrói o traço (lista de (regra, estado)) até `alvo` a partir da BFS."""
    out = []
    atual = alvo
    while atual is not None:
        pai, regra = vistos[atual]
        out.append((regra, atual))
        atual = pai
    return list(reversed(out))


def tuplo_para_bits(est) -> tuple:
    """(w, c, t) -> bits na ordem w0 c0 t0 w1 c1 t1 ..."""
    w, c, t = est
    return tuple(b for i in range(len(w)) for b in (w[i], c[i], t[i]))


def bits_para_tuplo(bits, N: int):
    w = tuple(bits[3 * i] for i in range(N))
    c = tuple(bits[3 * i + 1] for i in range(N))
    t = tuple(bits[3 * i + 2] for i in range(N))
    return (w, c, t)


def validar_traco(N: int, traco, regenera: bool = False) -> bool:
    """Um traço [(regra, estado), ...] é válido se começa no estado inicial,
    cada passo é uma transição possível e o último estado é de erro."""
    estados = [e for _, e in traco]
    if not estados or estados[0] != estado_inicial_ref(N):
        return False
    for a, b in zip(estados, estados[1:]):
        if b not in [s2 for _, s2 in sucessores_ref(a, N, regenera)]:
            return False
    return erro_ref(estados[-1])


def rotular_estados(N: int, estados: list, regenera: bool = False):
    """Dado uma lista de estados consecutivos, junta o nome da regra de cada passo."""
    out = [(None, estados[0])]
    for a, b in zip(estados, estados[1:]):
        nomes = [n for n, s2 in sucessores_ref(a, N, regenera) if s2 == b]
        out.append((nomes[0] if nomes else "?", b))
    return out


def mostrar_estado(est) -> str:
    """Uma linha por estado: para cada processo, - (inativo), W, C e T se tem o testemunho."""
    w, c, t = est
    partes = []
    for i in range(len(w)):
        base = "C" if c[i] else ("W" if w[i] else "-")
        partes.append(base + ("*" if t[i] else " "))
    return " ".join(partes)


def mostrar_traco(traco, rotulo0: str = "inicial") -> str:
    linhas = []
    for k, (regra, est) in enumerate(traco):
        linhas.append(f"{k:2d}  {mostrar_estado(est)}   {regra or rotulo0}")
    return "\n".join(linhas)


# ---------------------------------------------------------------------------
# 4. Ler modelos do Z3
# ---------------------------------------------------------------------------

def ler_estado(modelo, s: Estado):
    w = tuple(bool(modelo.eval(v, model_completion=True)) for v in s.w)
    c = tuple(bool(modelo.eval(v, model_completion=True)) for v in s.c)
    t = tuple(bool(modelo.eval(v, model_completion=True)) for v in s.t)
    return (w, c, t)


def rotulo_do_passo(modelo, sf: Anel, s: Estado, t: Estado):
    for nome, f in sf.ramos(s, t).items():
        if bool(modelo.eval(f, model_completion=True)):
            return nome
    return "pausa"


def extrai_traco(modelo, sf: Anel, estados: list):
    traco = [(None, ler_estado(modelo, estados[0]))]
    for a, b in zip(estados, estados[1:]):
        traco.append((rotulo_do_passo(modelo, sf, a, b), ler_estado(modelo, b)))
    return traco


# ---------------------------------------------------------------------------
# 5. Invariantes como objetos
# ---------------------------------------------------------------------------

def tamanho_dag(f) -> int:
    """Número de nós distintos da fórmula (DAG)."""
    vistos = set()
    pilha = [f]
    while pilha:
        e = pilha.pop()
        if e.get_id() in vistos:
            continue
        vistos.add(e.get_id())
        if is_app(e):
            pilha.extend(e.children())
    return len(vistos)


def conjuntos_de_topo(f) -> list:
    """Parcelas da conjunção de topo (as "cláusulas" quando a fórmula é um CNF)."""
    if is_and(f):
        out = []
        for c in f.children():
            out.extend(conjuntos_de_topo(c))
        return out
    if is_true(f):
        return []
    return [f]


@dataclass
class Invariante:
    """Uma fórmula sobre as variáveis `vars` (por ordem w0 c0 t0 w1 ...)."""
    formula: object
    vars: list
    origem: str = ""

    def em(self, s: Estado):
        return substitute(self.formula, list(zip(self.vars, s.todas())))

    @property
    def clausulas(self) -> int:
        return len(conjuntos_de_topo(self.formula))

    @property
    def nos(self) -> int:
        return tamanho_dag(self.formula)

    def texto(self, nomes=None, limite: int = 40) -> str:
        """Uma cláusula por linha, em notação lógica (¬, ∨, ∧)."""
        nomes = nomes or [str(v) for v in self.vars]
        mapa = {v.get_id(): n for v, n in zip(self.vars, nomes)}
        partes = conjuntos_de_topo(self.formula)
        linhas = [formula_para_texto(c, mapa) for c in partes[:limite]]
        if len(partes) > limite:
            linhas.append(f"... (mais {len(partes) - limite})")
        return "\n".join(linhas)


def formula_para_texto(f, nomes: dict, pai: str = "") -> str:
    """Escreve uma fórmula booleana com ¬ ∧ ∨ → e parênteses só onde fazem falta."""
    if is_true(f):
        return "⊤"
    if is_false(f):
        return "⊥"
    if is_const(f):
        return nomes.get(f.get_id(), str(f))
    if is_not(f):
        return "¬" + formula_para_texto(f.arg(0), nomes, "not")
    if is_and(f) or is_or(f):
        op = " ∧ " if is_and(f) else " ∨ "
        t = op.join(formula_para_texto(a, nomes, "and" if is_and(f) else "or")
                    for a in f.children())
        proprio = "and" if is_and(f) else "or"
        return f"({t})" if pai and pai != proprio else (f"({t})" if pai == "not" else t)
    if is_implies(f):
        return f"({formula_para_texto(f.arg(0), nomes, 'imp')} → {formula_para_texto(f.arg(1), nomes, 'imp')})"
    if is_eq(f):
        return f"({formula_para_texto(f.arg(0), nomes, 'eq')} ↔ {formula_para_texto(f.arg(1), nomes, 'eq')})"
    return _atomo_aritmetico(f, nomes)


def _atomo_aritmetico(e, nomes: dict) -> str:
    """Átomos aritméticos (invariantes do PDR do professor): If(b,1,0) escreve-se como o nome de b."""
    if is_int_value(e):
        return str(e.as_long())
    if is_app(e) and e.decl().name() == "if" and e.num_args() == 3 and is_int_value(e.arg(1)) \
            and is_int_value(e.arg(2)) and (e.arg(1).as_long(), e.arg(2).as_long()) == (1, 0):
        return formula_para_texto(e.arg(0), nomes, "arit")
    ops = {Z3_OP_ADD: " + ", Z3_OP_SUB: " - ", Z3_OP_MUL: "·", Z3_OP_LE: " ≤ ", Z3_OP_LT: " < ",
           Z3_OP_GE: " ≥ ", Z3_OP_GT: " > "}
    if is_app(e) and e.decl().kind() in ops:
        t = ops[e.decl().kind()].join(_atomo_aritmetico(a, nomes) for a in e.children())
        return f"({t})" if e.decl().kind() in (Z3_OP_ADD, Z3_OP_SUB) else t
    if is_eq(e):
        return f"{_atomo_aritmetico(e.arg(0), nomes)} = {_atomo_aritmetico(e.arg(1), nomes)}"
    return str(e)


# ---------------------------------------------------------------------------
# 6. Verificação independente de invariantes
# ---------------------------------------------------------------------------

def verificar_invariante(sf: Anel, inv: Invariante, timeout_ms: int | None = None) -> dict:
    """Três pedidos ao Z3, cada um num solver novo:
        I ∧ ¬Inv                 (a inicial está dentro)
        Inv ∧ T ∧ ¬Inv'          (é indutivo)
        Inv ∧ E                  (não toca no erro)
    Todos têm de dar `unsat`."""
    x, y = sf.estado("v0"), sf.estado("v1")
    pedidos = {
        "inicial": [sf.init(x), Not(inv.em(x))],
        "indutivo": [inv.em(x), sf.trans(x, y), Not(inv.em(y))],
        "seguro": [inv.em(x), sf.erro(x)],
    }
    res = {}
    for nome, fs in pedidos.items():
        s = Solver()
        if timeout_ms:
            s.set("timeout", timeout_ms)
        s.add(*fs)
        r = s.check()
        res[nome] = "unsat" if r == unsat else ("sat" if r == sat else "unknown")
    res["ok"] = all(v == "unsat" for v in list(res.values()))
    return res


_ARIT = {
    Z3_OP_ADD: lambda *a: sum(a),
    Z3_OP_SUB: lambda a, b: a - b,
    Z3_OP_MUL: lambda *a: __import__("math").prod(a),
    Z3_OP_LE: lambda a, b: a <= b,
    Z3_OP_LT: lambda a, b: a < b,
    Z3_OP_GE: lambda a, b: a >= b,
    Z3_OP_GT: lambda a, b: a > b,
}


def compilar_formula(f, vars: list):
    """Transforma a fórmula numa função Python sobre uma tupla de bits.
    Só percorre a fórmula uma vez, para se poder avaliar em milhares de estados."""
    indice = {v.get_id(): k for k, v in enumerate(vars)}
    cache = {}

    def comp(e):
        i = e.get_id()
        if i in cache:
            return cache[i]
        if is_true(e):
            g = lambda b: True
        elif is_false(e):
            g = lambda b: False
        elif is_const(e) and e.get_id() in indice:
            k = indice[e.get_id()]
            g = lambda b, k=k: b[k]
        elif is_not(e):
            h = comp(e.arg(0))
            g = lambda b, h=h: not h(b)
        elif is_and(e):
            hs = [comp(a) for a in e.children()]
            g = lambda b, hs=hs: all(h(b) for h in hs)
        elif is_or(e):
            hs = [comp(a) for a in e.children()]
            g = lambda b, hs=hs: any(h(b) for h in hs)
        elif is_implies(e):
            a, c = comp(e.arg(0)), comp(e.arg(1))
            g = lambda b, a=a, c=c: (not a(b)) or c(b)
        elif is_eq(e):
            a, c = comp(e.arg(0)), comp(e.arg(1))
            g = lambda b, a=a, c=c: a(b) == c(b)
        elif is_app(e) and e.decl().kind() == Z3_OP_XOR:
            a, c = comp(e.arg(0)), comp(e.arg(1))
            g = lambda b, a=a, c=c: a(b) != c(b)
        elif is_distinct(e) and e.num_args() == 2:
            a, c = comp(e.arg(0)), comp(e.arg(1))
            g = lambda b, a=a, c=c: a(b) != c(b)
        elif e.decl().name() == "if" and e.num_args() == 3:
            a, c, d = comp(e.arg(0)), comp(e.arg(1)), comp(e.arg(2))
            g = lambda b, a=a, c=c, d=d: c(b) if a(b) else d(b)
        elif is_int_value(e):
            v = e.as_long()
            g = lambda b, v=v: v
        elif is_app(e) and e.decl().kind() in _ARIT:
            hs = [comp(a) for a in e.children()]
            op = _ARIT[e.decl().kind()]
            g = lambda b, hs=hs, op=op: op(*[h(b) for h in hs])
        else:
            raise ValueError(f"operador não suportado: {e.decl().name()}")
        cache[i] = g
        return g

    return comp(f)


def verificar_por_enumeracao(N: int, inv: Invariante, regenera: bool = False,
                             exaustivo: bool = True) -> dict:
    """Verifica o invariante sem usar o Z3 para a transição.

    Usa a semântica em Python. Testa:
      - todos os estados acessíveis (BFS) satisfazem `inv`;
      - nenhum estado satisfazendo `inv` é de erro;
      - se `exaustivo`, em *todos* os 2^(3N) estados: se `inv` vale e há transição
        para outro estado, `inv` vale lá (indução, sem apelar à acessibilidade).
    """
    f = compilar_formula(inv.formula, inv.vars)
    acess = alcancaveis_ref(N, regenera)
    ini = estado_inicial_ref(N)
    res = {
        "inicial": f(tuplo_para_bits(ini)),
        "acessiveis_ok": all(f(tuplo_para_bits(s)) for s in acess),
        "n_acessiveis": len(acess),
    }
    res["sem_erro"] = True
    res["indutivo"] = None
    if exaustivo:
        ind = True
        sem_erro = True
        for bits in itertools.product((False, True), repeat=3 * N):
            if not f(bits):
                continue
            est = bits_para_tuplo(bits, N)
            if erro_ref(est):
                sem_erro = False
            for _, s2 in sucessores_ref(est, N, regenera):
                if not f(tuplo_para_bits(s2)):
                    ind = False
        res["sem_erro"] = sem_erro
        res["indutivo"] = ind
    res["ok"] = res["inicial"] and res["acessiveis_ok"] and res["sem_erro"] and \
        (res["indutivo"] is not False)
    return res


# ---------------------------------------------------------------------------
# 7. k-indução (TP2) e BMC
# ---------------------------------------------------------------------------

@dataclass
class ResultadoK:
    k: int
    base_ok: bool | None = None
    passo_ok: bool | None = None
    falha: str = ""
    contra_exemplo: list = field(default_factory=list)   # traço do passo indutivo
    segundos: float = 0.0

    @property
    def provado(self) -> bool:
        return bool(self.base_ok) and bool(self.passo_ok)

    @property
    def veredicto(self) -> str:
        if self.provado:
            return "provado"
        if self.base_ok is False:
            return "base falha (erro acessível)"
        if self.passo_ok is False:
            return "passo falha"
        return "desconhecido"


def k_inducao(sf: Anel, k: int, timeout_ms: int | None = None, P=None) -> ResultadoK:
    """Verifica G P por k-indução, como no TP2 (por omissão P = ¬E):

      (a)  I(X0) ∧ T^j ∧ ¬P(Xj) é unsat, para j = 0..k-1
      (b)  ⋀_{i<k} (P(Xi) ∧ T(Xi,Xi+1)) ∧ ¬P(Xk) é unsat

    `P` é uma função de um Estado para uma fórmula (serve para testar propriedades
    reforçadas com um invariante).
    """
    P = P or sf.seguro
    t0 = time.perf_counter()
    est = [sf.estado(f"k{i}") for i in range(k + 1)]
    res = ResultadoK(k=k)

    def novo():
        s = Solver()
        if timeout_ms:
            s.set("timeout", timeout_ms)
        return s

    s = novo()
    s.add(sf.init(est[0]))
    res.base_ok = True
    for j in range(k):
        s.push()
        s.add(Not(P(est[j])))
        r = s.check()
        if r == sat:
            res.base_ok, res.falha = False, f"base j={j}"
            res.contra_exemplo = extrai_traco(s.model(), sf, est[: j + 1])
            s.pop()
            break
        if r == unknown:
            res.base_ok = None
            s.pop()
            break
        s.pop()
        s.add(sf.trans(est[j], est[j + 1]))

    if res.base_ok:
        s2 = novo()
        for i in range(k):
            s2.add(P(est[i]), sf.trans(est[i], est[i + 1]))
        s2.add(Not(P(est[k])))
        r = s2.check()
        if r == unsat:
            res.passo_ok = True
        elif r == sat:
            res.passo_ok, res.falha = False, "passo"
            res.contra_exemplo = extrai_traco(s2.model(), sf, est)
        else:
            res.passo_ok = None
    res.segundos = time.perf_counter() - t0
    return res


def k_minimo(sf: Anel, kmax: int = 40, timeout_ms: int | None = 60_000):
    """Menor k para o qual ¬E é k-indutivo, e a lista dos resultados de k = 1..k."""
    historico = []
    for k in range(1, kmax + 1):
        r = k_inducao(sf, k, timeout_ms)
        historico.append(r)
        if r.provado:
            return k, historico
        if r.base_ok is False or r.passo_ok is None:
            return None, historico
    return None, historico


def explicar_contra_exemplo(sf: Anel, traco: list) -> list[str]:
    """Para cada estado do contra-exemplo, que cláusulas do invariante manual violam.

    Mostra porque o estado não é acessível: um estado acessível satisfaz todas.
    """
    linhas = []
    for k, (regra, est) in enumerate(traco):
        s = sf.estado(f"expl{k}")
        bits = tuplo_para_bits(est)
        viol = []
        for nome, f in sf.clausulas_manual(s).items():
            g = compilar_formula(f, s.todas())
            if not g(bits):
                viol.append(nome)
        linhas.append(f"estado {k}: " + (", ".join(viol) if viol else "satisfaz o invariante"))
    return linhas


def bmc(sf: Anel, K: int, timeout_ms: int | None = None):
    """Procura o traço mais curto (até K transições) que vai do estado inicial a E.

    Devolve (k, traço) ou (None, None) se não houver traço com K ou menos passos
    (ou se o Z3 desistir; nesse caso `k` é -1).
    """
    est = [sf.estado(f"b{i}") for i in range(K + 1)]
    s = Solver()
    if timeout_ms:
        s.set("timeout", timeout_ms)
    s.add(sf.init(est[0]))
    for k in range(K + 1):
        s.push()
        s.add(sf.erro(est[k]))
        r = s.check()
        if r == sat:
            return k, extrai_traco(s.model(), sf, est[: k + 1])
        if r == unknown:
            return -1, None
        s.pop()
        if k < K:
            s.add(sf.trans(est[k], est[k + 1]))
    return None, None


# Nomes sugeridos pelo enunciado (R1, R2, R4 e a verificação independente da alínea 3)
anel = Anel
e_invariante = verificar_invariante
