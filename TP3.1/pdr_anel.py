"""
Ligação do anel ao PDR do professor (`pdr_lia.py`).

O `pdr_lia.py` trabalha com um CFA de variáveis `Int`. O SFOTS do anel é booleano,
por isso cada booleano b passa a um inteiro x com b ⇔ (x = 1) e restringe-se o
domínio a {0, 1}. O CFA tem um só local de trabalho:

    system → do     τ = I(X') ∧ domínio(X')                (inicialização)
    do     → do     τ = T(X, X') ∧ domínio(X')              (uma transição do anel)
    do     → error  τ = E(X') ∧ X' = X ∧ domínio(X')        (guarda de erro)

O domínio de X' está em todos os ramos que escrevem X', como a nota técnica pede:
sem ele o MBP do PDR devolve cubos com valores fora de {0, 1} e o PDR perde-se.
"""
from __future__ import annotations

import time

import z3
from z3 import And, If, Int, Not, Or, is_and, is_app, is_const, is_eq, is_not, is_or, substitute
from z3 import Z3_OP_UNINTERPRETED, BoolVal

import pdr_prof as P
from anel_sfots import Anel, Invariante, bits_para_tuplo, mostrar_traco, rotular_estados


def _e_var(e) -> bool:
    return is_const(e) and e.decl().kind() == Z3_OP_UNINTERPRETED and e.sort().kind() == z3.Z3_BOOL_SORT


def _traduz(f, mapa: dict):
    """Fórmula booleana sobre variáveis booleanas -> fórmula sobre inteiros 0/1."""
    if _e_var(f):
        return mapa[f.get_id()] == 1
    if z3.is_true(f) or z3.is_false(f):
        return f
    if is_not(f):
        return Not(_traduz(f.arg(0), mapa))
    if is_and(f):
        return And([_traduz(c, mapa) for c in f.children()])
    if is_or(f):
        return Or([_traduz(c, mapa) for c in f.children()])
    if is_eq(f) and f.arg(0).sort().kind() == z3.Z3_BOOL_SORT:
        a, b = f.arg(0), f.arg(1)
        if _e_var(a) and _e_var(b):
            return mapa[a.get_id()] == mapa[b.get_id()]
        return _traduz(a, mapa) == _traduz(b, mapa)
    raise ValueError(f"operador não suportado na tradução: {f}")


_REL = {z3.Z3_OP_LE: lambda a, b: a <= b, z3.Z3_OP_LT: lambda a, b: a < b,
        z3.Z3_OP_GE: lambda a, b: a >= b, z3.Z3_OP_GT: lambda a, b: a > b}


def _bit(e):
    """b se e = If(b, 1, 0), senão None."""
    if is_app(e) and e.decl().name() == "if" and z3.is_int_value(e.arg(1)) and z3.is_int_value(e.arg(2)) \
            and (e.arg(1).as_long(), e.arg(2).as_long()) == (1, 0):
        return e.arg(0)
    return None


def _booleaniza(f):
    """Reescreve os átomos 'booleano ~ constante' como literais, de baixo para cima."""
    if not is_app(f):
        return f
    filhos = [_booleaniza(c) for c in f.children()]
    if f.decl().kind() in _REL or is_eq(f):
        a, b = filhos
        for x, c, trocar in ((a, b, False), (b, a, True)):
            bit = _bit(x)
            if bit is not None and z3.is_int_value(c):
                k = c.as_long()
                if is_eq(f):
                    op = lambda u, v: u == v
                else:
                    op = _REL[f.decl().kind()]
                ev = lambda v: (op(k, v) if trocar else op(v, k))
                v0, v1 = bool(ev(0)), bool(ev(1))
                return BoolVal(v0) if v0 == v1 else (bit if v1 else Not(bit))
    return f.decl()(*filhos) if filhos else f


class TraducaoAnel:
    """O CFA do `pdr_lia.py` para um anel, e a tradução do invariante de volta."""

    def __init__(self, sf: Anel):
        self.sf = sf
        self.nomes = sf.nomes()
        x, xp = sf.estado("tr0"), sf.estado("tr1")
        self.bx, self.bxp = x.todas(), xp.todas()
        self.ix = [Int(n) for n in self.nomes]
        self.ixp = [Int(n + "'") for n in self.nomes]
        mapa = {b.get_id(): i for b, i in zip(self.bx + self.bxp, self.ix + self.ixp)}
        dom = lambda vs: And([And(v >= 0, v <= 1) for v in vs])
        ramos = {
            ("system", "do"): And(_traduz(sf.init(xp), mapa), dom(self.ixp)),
            ("do", "do"): And(_traduz(sf.trans(x, xp), mapa), dom(self.ixp)),
            ("do", "error"): And(_traduz(sf.erro(xp), mapa), dom(self.ixp),
                                 And([a == b for a, b in zip(self.ixp, self.ix)])),
        }
        self.cfa = P.CFA(self.nomes, ramos, f"anel com N={sf.N} processos (regenera={sf.regenera})")

    def invariante(self, formula_int) -> Invariante:
        """Substitui cada inteiro x por If(b, 1, 0) e simplifica. Os átomos que comparam um só
        booleano com uma constante (por exemplo 1 <= If(b,1,0)) voltam a ser literais; os
        outros (somas de vários booleanos, como "no máximo um testemunho") ficam aritméticos."""
        sub = [(i, If(b, 1, 0)) for i, b in zip(self.ix, self.bx)]
        f = z3.simplify(substitute(formula_int, *sub))
        return Invariante(_booleaniza(f), self.bx, "PDR (pdr_lia.py)")

    def traco(self, caminho: list):
        """Do caminho de locais do PDR (system, do, ..., do, error) ao traço de estados do anel."""
        conc = P.concretiza(self.cfa, caminho)
        if conc is None:
            return None
        estados = []
        for passo in conc:
            if passo["local"] != "do":
                continue
            bits = tuple(bool(passo[n]) for n in self.nomes)
            estados.append(bits_para_tuplo(bits, self.sf.N))
        return rotular_estados(self.sf.N, estados, self.sf.regenera)


def pdr_professor(sf: Anel, max_N: int | None = None, max_passos: int = 3000,
                  generalizar: bool = True) -> dict:
    """Corre o PDR de `pdr_lia.py` sobre o anel. Devolve um dicionário com o veredicto
    ("safe", "unsafe" ou "unknown"), tempo, iterações (frames N), obrigações tratadas,
    e o invariante (safe) ou o traço (unsafe)."""
    tr = TraducaoAnel(sf)
    pdr = P.PDR(tr.cfa, generalizar=generalizar, usar_mbp=True,
                max_N=max_N or (2 * sf.N + 10), max_passos=max_passos)
    t0 = time.perf_counter()
    res, test = pdr.resolve()
    dt = time.perf_counter() - t0
    out = {"veredicto": {"sat": "safe", "unsat": "unsafe", "unknown": "unknown"}[res],
           "segundos": dt, "iteracoes": pdr.N, "obrigacoes": pdr.passos, "pdr": pdr, "traducao": tr}
    if res == "sat":
        out["invariante_int"] = test
        out["invariante"] = tr.invariante(test["do"])
        out["e_modelo"] = P.e_modelo(tr.cfa, test)
    elif res == "unsat":
        out["caminho"] = test
        out["traco"] = tr.traco(test)
    return out
