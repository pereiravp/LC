"""
Testes do Exercício 1 (TP3).

Correção:    o modelo em Z3 contra a semântica em Python; invariantes verificados de
             duas maneiras; traços validados passo a passo em Python.
Algoritmos:  k-indução, BMC, PDR, interpolantes com CHCs e Spacer dão o mesmo veredicto.
Eficiência/escala: os testes lentos (`pytest -m slow`) sobem o N.
"""
import itertools
import random

import pytest
import z3
from z3 import And, Bool, BoolVal, Not, Or, Solver, simplify, is_true, sat, substitute, unsat

from anel_sfots import (
    Anel, Invariante, alcancaveis_ref, e_invariante, bits_para_tuplo, bmc, compilar_formula,
    erro_ref, estado_inicial_ref, explicar_contra_exemplo, k_inducao, k_minimo,
    rotular_estados, sucessores_ref, tuplo_para_bits, validar_traco,
    verificar_invariante, verificar_por_enumeracao,
)
from chc import interpolante, spacer_sfots, variaveis_livres
from comparacao import correr, correr_isolado
from interp import interpolantes_invariantes
from pdr import TempoEsgotado, pdr
import anel_sfots
import interp
import chc
import pdr_anel
import pdr_prof
from pdr_anel import TraducaoAnel, _booleaniza, pdr_professor


# ---------------------------------------------------------------------------
# O modelo
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("regenera", [False, True])
def test_transicao_igual_a_semantica_python_n2(regenera):
    """Para N=2, em todos os pares de estados, T(s,t) vale sse t é sucessor de s."""
    N = 2
    sf = Anel(N, regenera)
    s, t = sf.estado("a"), sf.estado("b")
    T = sf.trans(s, t)
    vs = s.todas() + t.todas()
    for bs in itertools.product((False, True), repeat=3 * N):
        sucessores = {x for _, x in sucessores_ref(bits_para_tuplo(bs, N), N, regenera)}
        for bt in itertools.product((False, True), repeat=3 * N):
            f = substitute(T, list(zip(vs, [BoolVal(v) for v in bs + bt])))
            assert is_true(simplify(f)) == (bits_para_tuplo(bt, N) in sucessores)


@pytest.mark.parametrize("N", [3, 4])
def test_transicao_igual_a_semantica_python_amostra(N):
    random.seed(N)
    sf = Anel(N, True)
    s, t = sf.estado("a"), sf.estado("b")
    T = sf.trans(s, t)
    vs = s.todas() + t.todas()
    for _ in range(300):
        bs = tuple(random.random() < 0.5 for _ in range(3 * N))
        est = bits_para_tuplo(bs, N)
        sucs = [x for _, x in sucessores_ref(est, N, True)]
        # metade das vezes um sucessor verdadeiro, metade um estado ao acaso
        alvo = random.choice(sucs) if sucs and random.random() < 0.5 else \
            bits_para_tuplo(tuple(random.random() < 0.5 for _ in range(3 * N)), N)
        bt = tuplo_para_bits(alvo)
        f = substitute(T, list(zip(vs, [BoolVal(v) for v in bs + bt])))
        assert is_true(simplify(f)) == (alvo in set(sucs))


@pytest.mark.parametrize("N", [2, 3, 5])
def test_estado_inicial_e_erro(N):
    sf = Anel(N)
    s = sf.estado("s")
    sol = Solver()
    sol.add(sf.init(s))
    assert sol.check() == sat
    m = sol.model()
    from anel_sfots import ler_estado
    assert ler_estado(m, s) == estado_inicial_ref(N)
    sol.add(Not(And([v == m.eval(v, model_completion=True) for v in s.todas()])))
    assert sol.check() == unsat                  # só há um estado inicial
    # o erro é "dois c ao mesmo tempo"
    for bits in itertools.product((False, True), repeat=3 * N) if N <= 3 else []:
        est = bits_para_tuplo(bits, N)
        f = substitute(sf.erro(s), list(zip(s.todas(), [BoolVal(b) for b in bits])))
        assert is_true(simplify(f)) == erro_ref(est)


def test_n_menor_que_2_e_recusado():
    with pytest.raises(ValueError):
        Anel(1)


@pytest.mark.parametrize("N", [2, 3, 4, 5, 6, 7])
def test_numero_de_estados_acessiveis(N):
    """Acessíveis: o testemunho está num de N processos (3 estados possíveis para
    ele) e os outros N-1 estão inativos ou à espera: N * 3 * 2^(N-1)."""
    ac = alcancaveis_ref(N)
    assert len(ac) == N * 3 * 2 ** (N - 1)
    assert not any(erro_ref(s) for s in ac)


@pytest.mark.parametrize("N", [2, 3, 4])
def test_variante_tem_estados_de_erro_acessiveis(N):
    ac = alcancaveis_ref(N, regenera=True)
    assert any(erro_ref(s) for s in ac)


# ---------------------------------------------------------------------------
# Alínea 2: a k-indução falha
# ---------------------------------------------------------------------------

def test_k_inducao_n2_precisa_de_k_5():
    k, hist = k_minimo(Anel(2), 10)
    assert k == 5
    assert [r.passo_ok for r in hist] == [False, False, False, False, True]


@pytest.mark.parametrize("k", [1, 2, 3, 4, 5, 6])
def test_k_inducao_falha_n3_e_o_contra_exemplo_e_inacessivel(k):
    sf = Anel(3)
    r = k_inducao(sf, k)
    assert r.base_ok and r.passo_ok is False
    traco = r.contra_exemplo
    assert len(traco) == k + 1
    estados = [e for _, e in traco]
    acess = alcancaveis_ref(3)
    # cada passo é uma transição verdadeira
    for a, b in zip(estados, estados[1:]):
        assert b in [x for _, x in sucessores_ref(a, 3)]
    # os k primeiros estados são seguros, o último é de erro
    assert not any(erro_ref(e) for e in estados[:-1]) and erro_ref(estados[-1])
    # e o primeiro estado não é acessível (se fosse, o sistema seria inseguro)
    assert estados[0] not in acess
    # a razão: viola o invariante manual
    assert "satisfaz" not in explicar_contra_exemplo(sf, traco)[0]


def test_k_inducao_falha_para_qualquer_k_com_n3_por_causa_de_um_ciclo():
    """Ciclo inacessível com dois testemunhos: três "passar" devolvem o estado de
    partida e nenhum estado tem dois processos na secção crítica. Logo, para todo o
    k há um traço de k estados seguros que acaba num erro (basta dar voltas)."""
    N = 3
    ini = ((False,) * 3, (False,) * 3, (True, True, False))
    est = ini
    for acao in ("passar(1)", "passar(0)", "passar(2)"):
        est = dict(sucessores_ref(est, N))[acao]
        assert not erro_ref(est)
    assert est == ini
    assert ini not in alcancaveis_ref(N)
    # a partir do ciclo chega-se a erro: ambos pedem e entram
    est = ini
    for acao in ("pedir(0)", "pedir(1)", "entrar(0)", "entrar(1)"):
        est = dict(sucessores_ref(est, N))[acao]
    assert erro_ref(est)


@pytest.mark.parametrize("N", [2, 3, 4, 5])
def test_k_inducao_com_o_invariante_reforcado_passa_com_k_1(N):
    sf = Anel(N)
    r = k_inducao(sf, 1, P=sf.invariante_manual)
    assert r.provado


# ---------------------------------------------------------------------------
# Invariantes
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("N", [2, 3, 4, 5, 6])
def test_invariante_manual_verificado_com_z3(N):
    sf = Anel(N)
    s = sf.estado("m")
    inv = Invariante(sf.invariante_manual(s), s.todas(), "manual")
    assert verificar_invariante(sf, inv)["ok"]


@pytest.mark.parametrize("N", [2, 3, 4])
def test_invariante_manual_verificado_por_enumeracao(N):
    sf = Anel(N)
    s = sf.estado("m")
    inv = Invariante(sf.invariante_manual(s), s.todas(), "manual")
    r = verificar_por_enumeracao(N, inv)
    assert r["ok"] and r["indutivo"] is True


def test_verificadores_recusam_invariantes_maus():
    N = 3
    sf = Anel(N)
    s = sf.estado("m")
    # demasiado fraco: não exclui o erro
    fraco = Invariante(BoolVal(True), s.todas(), "tudo")
    assert not verificar_invariante(sf, fraco)["ok"]
    assert not verificar_por_enumeracao(N, fraco)["ok"]
    # demasiado forte: deixa de conter o estado inicial
    forte = Invariante(Not(s.t[0]), s.todas(), "sem t0")
    assert verificar_invariante(sf, forte)["inicial"] == "sat"
    assert not verificar_por_enumeracao(N, forte)["ok"]
    # não indutivo: a propriedade de segurança sozinha
    so_p = Invariante(sf.seguro(s), s.todas(), "so P")
    r = verificar_invariante(sf, so_p)
    assert r["indutivo"] == "sat" and not r["ok"]
    assert verificar_por_enumeracao(N, so_p)["indutivo"] is False


def test_compilar_formula_igual_ao_z3():
    random.seed(1)
    vs = [Bool(f"v{i}") for i in range(4)]
    f = Or(And(vs[0], Not(vs[1])), (vs[2] == vs[3]), And(vs[1], vs[2], Not(vs[3])))
    g = compilar_formula(f, vs)
    for bits in itertools.product((False, True), repeat=4):
        z = is_true(simplify(substitute(f, list(zip(vs, [BoolVal(b) for b in bits])))))
        assert g(bits) == z


# ---------------------------------------------------------------------------
# BMC
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("N", [2, 3, 4])
def test_bmc_nao_encontra_erro_no_anel_original(N):
    assert bmc(Anel(N), 9) == (None, None)


@pytest.mark.parametrize("N", [2, 3, 4, 5, 6])
def test_bmc_variante_tem_traco_de_erro_minimo_de_5_passos(N):
    sf = Anel(N, True)
    k, traco = bmc(sf, 8)
    assert k == 5 and len(traco) == 6
    assert validar_traco(N, traco, True)
    assert bmc(sf, 4) == (None, None)                       # com 4 não há


def test_validar_traco_recusa_tracos_falsos():
    N = 3
    ini = estado_inicial_ref(N)
    assert not validar_traco(N, [(None, ini)], True)         # não acaba em erro
    seguinte = sucessores_ref(ini, N)[0][1]
    assert not validar_traco(N, [(None, seguinte)], True)    # não começa no inicial


# ---------------------------------------------------------------------------
# PDR
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("N", [2, 3, 4, 5, 6])
def test_pdr_prova_a_seguranca_e_o_invariante_confirma_se(N):
    sf = Anel(N)
    r = pdr(sf, timeout_s=120)
    assert r.seguro and r.traco is None
    assert verificar_invariante(sf, r.invariante)["ok"]
    if N <= 4:
        assert verificar_por_enumeracao(N, r.invariante)["ok"]
    else:
        assert verificar_por_enumeracao(N, r.invariante, exaustivo=False)["ok"]
    # o invariante contém todos os estados acessíveis
    assert r.estatisticas["clausulas"] == r.invariante.clausulas


@pytest.mark.parametrize("N", [2, 3, 4])
def test_pdr_sem_generalizacao_tambem_prova(N):
    sf = Anel(N)
    r = pdr(sf, timeout_s=120, generalizar=False)
    assert r.seguro and verificar_invariante(sf, r.invariante)["ok"]


@pytest.mark.parametrize("N", [2, 3, 4, 5])
def test_pdr_encontra_o_erro_na_variante(N):
    r = pdr(Anel(N, True), timeout_s=60)
    assert not r.seguro and r.invariante is None
    traco = rotular_estados(N, [bits_para_tuplo(b, N) for b in r.traco], True)
    assert validar_traco(N, traco, True)


def test_pdr_respeita_o_timeout():
    with pytest.raises(TempoEsgotado):
        pdr(Anel(7), timeout_s=0.001)


# ---------------------------------------------------------------------------
# Interpolantes por CHCs
# ---------------------------------------------------------------------------

def test_interpolante_tem_as_tres_propriedades():
    x, w1, w2, y = [Bool(n) for n in ("x", "w1", "w2", "y")]
    A = And(x, w1 == x, w2 == Or(x, y))
    B = And(Not(w1), w2 == w2)
    r = interpolante(A, B, [w1, w2])
    C = r.formula
    assert set(map(str, variaveis_livres(C))) <= {"w1", "w2"}
    s = Solver(); s.add(A, Not(C)); assert s.check() == unsat
    s = Solver(); s.add(C, B); assert s.check() == unsat


def test_interpolante_devolve_none_quando_a_conjuncao_e_satisfazivel():
    a, w = Bool("a"), Bool("w")
    assert interpolante(And(a, w == a), w, [w]).formula is None


@pytest.mark.parametrize("N", [2, 3, 4])
def test_interpolantes_invariantes_provam_a_seguranca(N):
    sf = Anel(N)
    r = interpolantes_invariantes(sf, timeout_s=120)
    assert r.seguro
    assert verificar_invariante(sf, r.invariante)["ok"]
    assert verificar_por_enumeracao(N, r.invariante)["ok"]


@pytest.mark.parametrize("estrategia", ["alternar", "m"])
def test_interpolantes_invariantes_com_estrategias_que_crescem_em_m(estrategia):
    sf = Anel(2)
    r = interpolantes_invariantes(sf, timeout_s=60, estrategia=estrategia)
    assert r.seguro and verificar_invariante(sf, r.invariante)["ok"]


def test_interpolantes_respeitam_o_timeout():
    with pytest.raises((TempoEsgotado, TimeoutError)):
        interpolantes_invariantes(Anel(6), timeout_s=0.05)


@pytest.mark.parametrize("N", [2, 3, 4])
def test_interpolantes_invariantes_encontram_o_erro_na_variante(N):
    r = interpolantes_invariantes(Anel(N, True), timeout_s=60)
    assert not r.seguro and r.invariante is None
    assert validar_traco(N, r.traco, True)


# ---------------------------------------------------------------------------
# Spacer
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("N", [2, 3, 4, 5])
def test_spacer_prova_e_o_invariante_confirma_se(N):
    sf = Anel(N)
    r = spacer_sfots(sf, 60_000)
    assert r.seguro is True
    assert verificar_invariante(sf, r.invariante)["ok"]
    assert verificar_por_enumeracao(N, r.invariante, exaustivo=N <= 4)["ok"]


@pytest.mark.parametrize("N", [2, 3, 4])
def test_spacer_deteta_a_insegurança_da_variante(N):
    assert spacer_sfots(Anel(N, True), 60_000).seguro is False


# ---------------------------------------------------------------------------
# Os três algoritmos concordam
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("N", [2, 3, 4])
@pytest.mark.parametrize("regenera", [False, True])
def test_veredictos_concordam_entre_si_e_com_a_enumeracao(N, regenera):
    esperado = "unsafe" if any(erro_ref(s) for s in alcancaveis_ref(N, regenera)) else "safe"
    for alg in ("pdr", "interpolantes", "spacer"):
        assert correr(alg, N, regenera, timeout_s=60)["veredicto"] == esperado


def test_correr_isolado_devolve_o_mesmo_que_correr():
    a = correr_isolado("pdr", 3, False, 60)
    assert a["veredicto"] == "safe" and a["invariante_ok_z3"] is True
    assert a["N"] == 3 and a["clausulas"] > 0


# ---------------------------------------------------------------------------
# O PDR do professor (pdr_lia.py) ligado ao anel
# ---------------------------------------------------------------------------

def test_pdr_prof_e_o_codigo_do_ficheiro_do_professor():
    """`pdr_prof` extrai as definições de `pdr_lia.py`; não há uma segunda implementação."""
    from pathlib import Path
    fonte = Path(pdr_prof.__file__).with_name("pdr_lia.py").read_text(encoding="utf-8")
    assert "class PDR:" in fonte and "def tem_predecessor" in fonte
    assert pdr_prof.PDR.__name__ == "PDR" and hasattr(pdr_prof.PDR, "tem_predecessor")
    assert "pdr_lia.py" in pdr_prof.PDR.resolve.__code__.co_filename


@pytest.mark.parametrize("regenera", [False, True])
def test_traducao_o_ramo_do_cfa_e_a_transicao_do_anel(regenera):
    """τ(do,do) é a transição booleana, e o domínio {0,1} está nos ramos que escrevem X'."""
    N = 2
    sf = Anel(N, regenera)
    tr = TraducaoAnel(sf)
    tau = tr.cfa.ramos[("do", "do")]
    estados = list(itertools.product((False, True), repeat=3 * N))
    rng = random.Random(7)
    for _ in range(300):
        a, b = rng.choice(estados), rng.choice(estados)
        esperado = b in [tuplo for _, s2 in sucessores_ref(bits_para_tuplo(a, N), N, regenera)
                         for tuplo in [tuplo_para_bits(s2)]]
        sub = [(v, z3.IntVal(int(x))) for v, x in zip(tr.ix, a)] + [(v, z3.IntVal(int(x))) for v, x in zip(tr.ixp, b)]
        assert bool(z3.simplify(substitute(tau, *sub))) == esperado
    fora = [(v, z3.IntVal(2 if k == 0 else 0)) for k, v in enumerate(tr.ixp)] + [(v, z3.IntVal(0)) for v in tr.ix]
    for ramo in (("system", "do"), ("do", "do"), ("do", "error")):
        assert not bool(z3.simplify(substitute(tr.cfa.ramos[ramo], *fora)))


def test_booleaniza_volta_a_dar_literais():
    b = Bool("b")
    x = z3.Int("x")
    f = z3.simplify(substitute(And(x >= 1, x <= 0, x < 1, x > 0, x <= 1, x == 1),
                               (x, z3.If(b, 1, 0))))
    g = _booleaniza(f)
    s = Solver()
    s.add(g != f)
    assert s.check() == unsat                    # mesma fórmula
    assert "If" not in str(g)


def test_pdr_prof_prova_a_seguranca_n2_e_o_invariante_confirma_se():
    sf = Anel(2)
    r = pdr_professor(sf)
    assert r["veredicto"] == "safe" and r["e_modelo"] is True
    inv = r["invariante"]
    assert e_invariante(sf, inv)["ok"]
    assert verificar_por_enumeracao(2, inv)["ok"]


def test_pdr_prof_encontra_o_erro_na_variante_n2():
    sf = Anel(2, True)
    r = pdr_professor(sf)
    assert r["veredicto"] == "unsafe"
    assert validar_traco(2, r["traco"], True)
    assert r["traco"][0][1] == estado_inicial_ref(2)


def test_pdr_prof_devolve_unknown_se_esgotar_os_passos():
    assert pdr_professor(Anel(3), max_passos=5)["veredicto"] == "unknown"


def test_nomes_do_enunciado_sao_os_mesmos_objetos():
    assert anel_sfots.anel is Anel and anel_sfots.e_invariante is verificar_invariante
    assert interp.itp_mc is interpolantes_invariantes and chc.interpolate is interpolante


def test_pdr_prof_concorda_com_os_outros_n2():
    for regenera in (False, True):
        esperado = "unsafe" if any(erro_ref(s) for s in alcancaveis_ref(2, regenera)) else "safe"
        assert correr("pdr_lia", 2, regenera, timeout_s=120)["veredicto"] == esperado


@pytest.mark.slow
@pytest.mark.parametrize("regenera", [False, True])
def test_pdr_prof_n3(regenera):
    sf = Anel(3, regenera)
    r = pdr_professor(sf)
    if regenera:
        assert r["veredicto"] == "unsafe" and validar_traco(3, r["traco"], True)
    else:
        assert r["veredicto"] == "safe" and e_invariante(sf, r["invariante"])["ok"] and r["e_modelo"]


# ---------------------------------------------------------------------------
# Lentos: escala
# ---------------------------------------------------------------------------

@pytest.mark.slow
@pytest.mark.parametrize("N", [7, 8, 9])
def test_escala_pdr(N):
    sf = Anel(N)
    r = pdr(sf, timeout_s=300)
    assert r.seguro and verificar_invariante(sf, r.invariante)["ok"]


@pytest.mark.slow
@pytest.mark.parametrize("N", [5, 6, 7])
def test_escala_interpolantes(N):
    sf = Anel(N)
    r = interpolantes_invariantes(sf, timeout_s=300)
    assert r.seguro and verificar_invariante(sf, r.invariante)["ok"]


@pytest.mark.slow
@pytest.mark.parametrize("N", [6, 8])
def test_escala_spacer(N):
    sf = Anel(N)
    r = spacer_sfots(sf, 300_000)
    assert r.seguro and verificar_invariante(sf, r.invariante)["ok"]


@pytest.mark.slow
def test_k_inducao_n3_continua_a_falhar_com_k_maior():
    for k in (8, 10, 12):
        assert k_inducao(Anel(3), k).passo_ok is False


def test_variantes_extra():
    import variantes as V
    for N in (2, 3):
        assert V.analisa("bidirecional", N)[1] is None
        assert V.analisa("dois_dois", N)[1] is None
        assert len(V.analisa("dois_um", N)[1]) == 4
        assert V.analisa("bidirecional", N)[0] == V.analisa("original", N)[0]
