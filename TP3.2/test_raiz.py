import math

import pytest
import z3
from z3 import And, Not, Solver, sat, unsat

import raiz_analise as AN
from raiz_cfa import (
    CFA, B_max, RaizSFOTS, b_maximo, bmc, chcs_pos, chcs_pre, chcs_terminacao, executar, menor_n_com_erro,
    spacer, traco_cfa, traco_por_execucao, valida_traco_cfa, verifica_modelo,
)


# ---------------------------------------------------------------- oráculo
@pytest.mark.parametrize("w", [2, 4, 6, 8, 10, 12])
def test_oraculo_calcula_isqrt_quando_nao_ha_overflow(w):
    for n in range(1 << w):
        e = executar(n, w)
        if e.resultado == "stop":
            assert e.r == math.isqrt(n)


@pytest.mark.parametrize("w", [2, 4, 6, 8, 10, 12])
def test_menor_n_com_erro_e_B_max(w):
    assert menor_n_com_erro(w) == B_max(w) == (2 ** (w // 2) - 1) ** 2
    for n in range(B_max(w)):
        assert executar(n, w).resultado == "stop"


def test_b_maximo_valores():
    assert [b_maximo(w) for w in (2, 4, 6, 8)] == [1, 9, 49, 225]


def test_w_invalido():
    with pytest.raises(ValueError):
        CFA(3)
    with pytest.raises(ValueError):
        CFA(1)


# ---------------------------------------------------------------- CFA
def test_cfa_estrutura():
    c = CFA(4)
    assert set(c.ramos) == {("system", "while"), ("while", "inc"), ("while", "stop"),
                            ("inc", "error"), ("inc", "add"), ("add", "while")}
    assert c.sucessores("while") == ["inc", "stop"]
    assert c.antecessores("while") == ["system", "add"]
    assert c.sucessores("stop") == c.sucessores("error") == []
    assert "flowchart" in c.diagrama()


def _equivalentes(f, g):
    s = Solver()
    s.add(f != g)
    return s.check() == unsat


@pytest.mark.parametrize("l", ["while", "inc", "add", "stop", "error"])
def test_wp_por_substituicao_igual_a_definicao(l):
    c = CFA(6, modo="int")
    n, r, s, t = c.X
    Q = lambda n, r, s, t: And(s == (r + 1) * (r + 1), t == 2 * r + 1)
    assert _equivalentes(c.wp(l, Q)(n, r, s, t), c.wp_quant(l, Q)(n, r, s, t))


def test_wp_do_system_quantifica_o_input():
    """O INPUT lê um n novo: wp_system(Q) é ∀n'. assume(n') → Q(n', 0, 1, 1), igual à definição,
    mesmo quando Q depende de n."""
    c = CFA(6, modo="int")
    n, r, s, t = c.X
    for Q in (lambda n, r, s, t: s == 1,
              lambda n, r, s, t: s == 0,
              lambda n, r, s, t: n >= 0,
              lambda n, r, s, t: n < 3):
        assert _equivalentes(c.wp("system", Q)(n, r, s, t), c.wp_quant("system", Q)(n, r, s, t))


def test_terminacao_nao_depende_da_seguranca():
    for B in (9, 10, 16):
        for modo in ("bv", "int"):
            assert AN.terminacao_ranking(4, B, modo)["veredicto"] == "safe"


def test_sp_de_add():
    c = CFA(6, modo="int")
    n, r, s, t = c.X
    n0, r0, s0, t0 = c.R.vars("0")
    P = lambda n, r, s, t: And(n == n0, r == r0, s == s0, t == t0)
    sol = Solver()
    sol.add(c.sp("add", P)(n, r, s, t), s != s0 + t0)
    assert sol.check() == unsat


# ---------------------------------------------------------------- CHCs: veredictos
CASOS = [(2, "int"), (2, "bv"), (4, "int"), (4, "bv")]


@pytest.mark.parametrize("sistema", [chcs_pos, chcs_pre])
@pytest.mark.parametrize("w,modo", CASOS)
def test_seguro_com_B_max_e_modelo_valido(w, modo, sistema):
    ch = sistema(CFA(w, None, modo), pos_condicao=False)
    r = spacer(ch, 60_000)
    assert r["resultado"] == "sat"
    v = verifica_modelo(ch, r["modelo"])
    assert v and all(v.values()), v


@pytest.mark.parametrize("sistema", [chcs_pos, chcs_pre])
@pytest.mark.parametrize("w,modo", CASOS)
def test_inseguro_com_B_max_mais_1(w, modo, sistema):
    for pc in ((False, True) if (modo == "bv" or w == 2) else (False,)):     # Int com φ não-linear: ver o limite
        assert spacer(sistema(CFA(w, b_maximo(w) + 1, modo), pc), 60_000)["resultado"] == "unsat"


@pytest.mark.parametrize("sistema", [chcs_pos, chcs_pre])
@pytest.mark.parametrize("modo", ["bv", "int"])
def test_correcao_w2(modo, sistema):
    ch = sistema(CFA(2, None, modo), pos_condicao=True)
    r = spacer(ch, 60_000)
    assert r["resultado"] == "sat"
    assert all(verifica_modelo(ch, r["modelo"]).values())


@pytest.mark.parametrize("sistema", [chcs_pos, chcs_pre])
def test_correcao_bv_w4(sistema):
    ch = sistema(CFA(4, None, "bv"), pos_condicao=True)
    r = spacer(ch, 90_000)
    assert r["resultado"] == "sat"
    assert all(verifica_modelo(ch, r["modelo"]).values())


def test_a_poscondicao_e_mesmo_verificada():
    """Controlo: com uma pós-condição falsa em stop, o sistema deixa de ter modelo."""
    import raiz_cfa
    c = CFA(4, None, "bv")
    original = c.R.post
    c.R.post = lambda n, r, s, t: r == c.R.val(0)          # falso para n >= 1
    assert spacer(chcs_pos(c, True), 60_000)["resultado"] == "unsat"
    c.R.post = original


def test_verifica_modelo_recusa_um_modelo_errado():
    ch = chcs_pos(CFA(4, None, "int"), False)
    r = spacer(ch, 60_000)
    m = dict(r["modelo"])
    m["while"] = z3.BoolVal(False)
    v = verifica_modelo(ch, m)
    assert not all(v.values())


# ---------------------------------------------------------------- traços
@pytest.mark.parametrize("w", [2, 4, 6])
def test_traco_bmc_com_B_mais_1(w):
    c = CFA(w, b_maximo(w) + 1)
    t = traco_cfa(c)
    assert t is not None and valida_traco_cfa(c, t) and t[-1][0] == "error"
    assert t[1][1][0] == b_maximo(w)                       # o único n que dá erro
    assert len(t) == 3 * (2 ** (w // 2) - 2) + 4            # system, while, (inc add while)*, inc, error


@pytest.mark.parametrize("w", [2, 4, 6, 8, 12])
def test_traco_por_execucao_e_valido(w):
    c = CFA(w, b_maximo(w) + 1)
    t = traco_por_execucao(c, b_maximo(w))
    assert valida_traco_cfa(c, t)


def test_com_B_max_nao_ha_traco():
    assert traco_cfa(CFA(4, b_maximo(4)), kmax=60) is None


def test_valida_traco_recusa_traco_adulterado():
    c = CFA(4, b_maximo(4) + 1)
    t = traco_por_execucao(c, 9)
    t[3] = (t[3][0], [t[3][1][0], t[3][1][1], t[3][1][2] + 1, t[3][1][3]])     # estado inconsistente
    assert not valida_traco_cfa(c, t)


# ---------------------------------------------------------------- B_max
@pytest.mark.parametrize("w", [2, 4, 6])
def test_B_max_por_spacer(w):
    assert AN.maior_B_spacer(w)["B"] == b_maximo(w)


@pytest.mark.parametrize("w", [2, 4, 8, 16])
def test_prova_inductiva(w):
    r = AN.prova_inductiva(w)
    assert set(r.values()) == {"unsat"}
    assert AN.prova_inductiva(w, b_maximo(w) + 1)["indutivo"] == "sat"


def test_prova_simbolica():
    r = AN.prova_simbolica()
    assert r["inicial"] == r["preservado"] == r["sem_overflow"] == "unsat"
    assert r["tem_ciclo_B+1"] == "sat"


@pytest.mark.parametrize("w", [2, 4, 8, 16])
def test_outras_operacoes_nao_dao_a_volta(w):
    assert set(AN.sem_volta(w).values()) == {"unsat"}


@pytest.mark.parametrize("w", [2, 4, 6, 8])
def test_testemunho_e_traco(w):
    t = AN.testemunho(w)
    assert t["B"] == b_maximo(w) + 1 and t["n"] == b_maximo(w) and t["execucao"] == "error"
    assert t["traco"][-1]["pc"] == "ERROR"
    assert t["passos"] == 2 ** (w // 2) - 1


# ---------------------------------------------------------------- terminação
@pytest.mark.parametrize("w", [2, 4, 6])
@pytest.mark.parametrize("modo", ["bv", "int"])
def test_ranking(w, modo):
    assert AN.terminacao_ranking(w, modo=modo)["veredicto"] == "safe"


def test_ranking_errado_falha():
    c = CFA(4, None, "int")
    assert spacer(chcs_terminacao(c, lambda n, s: s - n), 60_000)["resultado"] == "unsat"


@pytest.mark.parametrize("w", [2, 4, 6, 8])
def test_lookahead(w):
    assert set(AN.terminacao_lookahead(w).values()) == {"unsat"}


def test_lookahead_sem_invariante_falha():
    from z3 import Not
    sf = RaizSFOTS(4)
    X, Y, Z = sf.estado("X"), sf.estado("Y"), sf.estado("Z")
    Ps = AN.p_estrela(sf)
    s = Solver()
    s.add(Ps(X, Y), sf.trans(X, Y), sf.trans(Y, Z), Not(Ps(Y, Z)))
    assert s.check() == sat


# ---------------------------------------------------------------- SFOTS vs oráculo
@pytest.mark.parametrize("w", [2, 4])
def test_bmc_sem_erro_com_B_max(w):
    k, tr = bmc(RaizSFOTS(w), 2 ** w)
    assert k is None


# ---------------------------------------------------------------- lentos
@pytest.mark.slow
def test_chc_bv_pos_w6():
    r = spacer(chcs_pos(CFA(6, None, "bv"), False), 180_000)
    assert r["resultado"] == "sat"


@pytest.mark.slow
def test_prova_inductiva_w24():
    assert set(AN.prova_inductiva(24).values()) == {"unsat"}


@pytest.mark.slow
def test_chc_int_w8():
    ch = chcs_pre(CFA(8, None, "int"), False)
    r = spacer(ch, 180_000)
    assert r["resultado"] == "sat" and all(verifica_modelo(ch, r["modelo"]).values())


@pytest.mark.slow
def test_correcao_int_pos_w4_nao_fecha():
    """Limite documentado: com Int e a pós-condição (quadrados), o Spacer não encontra o invariante."""
    assert spacer(chcs_pos(CFA(4, None, "int"), True), 20_000)["resultado"] == "unknown"


def test_escala_w32_w64_prova_em_int():
    for w in (32, 64):
        p = AN.prova_simbolica(w)
        assert p["inicial"] == p["preservado"] == p["sem_overflow"] == "unsat"
        assert p["tem_ciclo_B+1"] == "sat"


def test_fronteira_w32_por_execucao():
    e = AN.escala(32)
    assert e["n=B-1"][0] == 2 ** 16 - 2
    assert e["n=B"] == ("overflow", 2 ** 16 - 1)


@pytest.mark.parametrize("w", range(2, 13))
def test_B_max_com_sinal_igual_a_execucao(w):
    assert AN.menor_n_com_overflow(w, True) == AN.B_max_com_sinal(w)
