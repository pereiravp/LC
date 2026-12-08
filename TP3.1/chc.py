"""
Cláusulas de Horn (CHCs) com o Spacer: interpolantes e verificação direta do SFOTS.

Duas ferramentas:

  * `interpolante(A, B, comuns)`: calcula um interpolante de Craig para o par (A, B)
    resolvendo um sistema de CHCs, como pede o enunciado:

        A(x, w)          ->  Itp(w)
        Itp(w) ∧ B(w, y) ->  False

    Se A ∧ B é insatisfazível, o Spacer resolve o sistema e a interpretação que
    dá a Itp é um interpolante: só usa as variáveis w, é implicada por A e é
    inconsistente com B.

  * `spacer_sfots(sf)`: o SFOTS como CHCs (a codificação habitual de um invariante)

        I(x)                  ->  Inv(x)
        Inv(x) ∧ T(x, x')     ->  Inv(x')
        Inv(x) ∧ E(x)         ->  False
"""
from __future__ import annotations

import time
from dataclasses import dataclass, field

from z3 import (
    BoolSort, Fixedpoint, Function, is_app, is_const, is_eq, is_quantifier,
    is_var, substitute_vars, sat, unsat, Z3_OP_UNINTERPRETED, Z3Exception,
)

from anel_sfots import Invariante


def variaveis_livres(*formulas) -> list:
    """Constantes booleanas (não interpretadas) que ocorrem nas fórmulas."""
    vistos, out = set(), []
    pilha = list(formulas)
    while pilha:
        e = pilha.pop()
        if e.get_id() in vistos:
            continue
        vistos.add(e.get_id())
        if is_const(e) and e.decl().kind() == Z3_OP_UNINTERPRETED:
            out.append(e)
        elif is_app(e):
            pilha.extend(e.children())
    return out


def _novo_fp(timeout_ms: int | None) -> Fixedpoint:
    fp = Fixedpoint()
    fp.set(engine="spacer")
    # sem estes dois, o Z3 pode "inlinar" o predicado e não deixa a definição dele
    fp.set("xform.inline_linear", False)
    fp.set("xform.inline_eager", False)
    if timeout_ms:
        fp.set("timeout", timeout_ms)
    return fp


def extrair_definicao(resposta, nome: str):
    """Procura ForAll(vars, nome(vars) == corpo) na resposta do Spacer.
    Devolve (nº de variáveis, corpo) com o corpo ainda em variáveis ligadas."""
    achados = []

    def visita(e):
        if is_quantifier(e) and e.is_forall():
            b = e.body()
            if is_eq(b) and is_app(b.arg(0)) and b.arg(0).decl().name() == nome:
                achados.append((e.num_vars(), b.arg(1)))
        elif is_app(e):
            for c in e.children():
                visita(c)

    visita(resposta)
    return achados[0] if achados else None


def instanciar(corpo, n: int, args: list):
    """A i-ésima variável ligada (de Bruijn) é a (n-1-i)-ésima da lista."""
    return substitute_vars(corpo, *reversed(args))


@dataclass
class ResultadoItp:
    formula: object | None          # None se A ∧ B for satisfazível
    segundos: float = 0.0


def interpolante(A, B, comuns: list, timeout_ms: int | None = None) -> ResultadoItp:
    """Interpolante C(comuns) de (A, B), calculado por CHCs. None se A ∧ B for sat."""
    t0 = time.perf_counter()
    itp = Function("Itp", *([BoolSort()] * len(comuns)), BoolSort())
    err = Function("Err", BoolSort())
    fp = _novo_fp(timeout_ms)
    fp.register_relation(itp, err)
    fp.declare_var(*variaveis_livres(A, B, *comuns))
    fp.rule(itp(*comuns), A)
    fp.rule(err(), [itp(*comuns), B])
    try:
        r = fp.query(err())
    except Z3Exception as e:                    # o Spacer cancela por tempo
        raise TimeoutError("o Spacer não decidiu o interpolante a tempo") from e
    if r == sat:
        return ResultadoItp(None, time.perf_counter() - t0)
    if r != unsat:
        raise TimeoutError("o Spacer não decidiu o interpolante")
    d = extrair_definicao(fp.get_answer(), "Itp")
    if d is None:
        raise RuntimeError("o Spacer não devolveu a definição de Itp")
    n, corpo = d
    return ResultadoItp(instanciar(corpo, n, list(comuns)), time.perf_counter() - t0)


@dataclass
class ResultadoSpacer:
    seguro: bool | None
    invariante: Invariante | None = None
    estatisticas: dict = field(default_factory=dict)


def spacer_sfots(sf, timeout_ms: int | None = None) -> ResultadoSpacer:
    """Resolve o SFOTS como CHCs com o Spacer.

    `seguro=True` e o invariante `Inv` quando a consulta é unsat; `seguro=False`
    quando é sat (o traço obtém-se depois com o BMC); `None` se esgotou o tempo.
    """
    x, y = sf.estado("c0"), sf.estado("c1")
    V, Vp = x.todas(), y.todas()
    inv = Function("Inv", *([BoolSort()] * len(V)), BoolSort())
    err = Function("Err", BoolSort())
    fp = _novo_fp(timeout_ms)
    fp.register_relation(inv, err)
    fp.declare_var(*(V + Vp))
    fp.rule(inv(*V), sf.init(x))
    fp.rule(inv(*Vp), [inv(*V), sf.trans(x, y)])
    fp.rule(err(), [inv(*V), sf.erro(x)])
    t0 = time.perf_counter()
    try:
        r = fp.query(err())
    except Z3Exception:
        r = None
    dt = time.perf_counter() - t0
    st = fp.statistics()
    chaves = {k: st.get_key_value(k) for k in st.keys()}
    est = {
        "segundos": dt,
        "niveis": chaves.get("SPACER max depth", 0),
        "nivel_indutivo": chaves.get("SPACER inductive level", 0),
        "lemas": chaves.get("SPACER num lemmas", 0),
        "consultas": chaves.get("SPACER num queries", 0),
    }
    if r == unsat:
        d = extrair_definicao(fp.get_answer(), "Inv")
        if d is None:
            raise RuntimeError("o Spacer não devolveu a definição de Inv")
        n, corpo = d
        f = instanciar(corpo, n, list(V))
        iv = Invariante(f, list(V), "Spacer")
        est["clausulas"] = iv.clausulas
        est["nos"] = iv.nos
        return ResultadoSpacer(True, iv, est)
    if r == sat:
        return ResultadoSpacer(False, None, est)
    return ResultadoSpacer(None, None, est)


interpolate = interpolante                  # nome usado no enunciado (3ª parte do Capítulo 4)
