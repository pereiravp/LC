"""
Exercício 2 (TP3): análise do programa da raiz quadrada.

  * `inv_manual` e `prova_inductiva`: invariante à mão e a sua verificação (BitVec, w qualquer);
  * `prova_simbolica`: a prova para todo o w de uma vez (K = 2^(w/2) simbólico, em Int);
  * `maior_B`: procura de B_max por Spacer/BMC e comparação com a fórmula (2^(w/2) - 1)^2;
  * `testemunho`: o traço até ao erro para B = B_max + 1;
  * `terminacao_ranking`: terminação por ranking em CHCs;
  * `terminacao_lookahead`: as quatro condições do método dos look-aheads.
"""
from __future__ import annotations

import time

import z3
from z3 import IntVal
from z3 import (
    And, BitVecVal, ForAll, Implies, Int, Ints, Not, Or, Solver, ULE, ULT, ZeroExt,
    sat, unsat, unknown,
)

from raiz_cfa import (
    CFA, DO, ERROR, STOP, Raiz, RaizSFOTS, b_maximo, bmc, chcs_pos, chcs_pre, chcs_terminacao, executar,
    iguais, spacer, traco_cfa, traco_por_execucao, valida_traco_cfa, verifica_modelo,
)


# ---------------------------------------------------------------------------
# Invariante à mão
# ---------------------------------------------------------------------------

def inv_manual(sf: RaizSFOTS, x):
    """Invariante do SFOTS.

      DO:    s = (r+1)^2, t = 2r+1, r+1 < K, r^2 <= n, n < B   (contas em 2w bits, sem overflow)
      STOP:  r^2 <= n < (r+1)^2 (a pós-condição)  e  n < B
      ERROR: ⊤ (só tem de ser inacessível; ver a prova de segurança)
    A segurança é: o ramo ERROR não se alcança, porque na entrada do ciclo
    s = (r+1)^2 <= n < B <= (K-1)^2 dá r+2 < K, e (r+2)^2 = s + t + 2 < K^2 = 2^w.
    """
    R = sf.R
    W = 2 * sf.w
    e = lambda v: ZeroExt(W - sf.w, v)
    K = BitVecVal(R.K, W)
    do = And(e(x.s) == (e(x.r) + 1) * (e(x.r) + 1), e(x.t) == 2 * e(x.r) + 1,
             ULT(e(x.r) + 1, K), ULE(e(x.r) * e(x.r), e(x.n)))
    pos = R.post(x.n, x.r, x.s, x.t)
    limite = ULT(x.n, BitVecVal(R.B, sf.w)) if R.B < R.M else True
    return And(limite,
               Or(And(x.pc == DO, do),
                  And(x.pc == STOP, pos),
                  x.pc == ERROR))


def inv_seguranca(sf: RaizSFOTS, x):
    """Invariante de segurança: o invariante manual com ERROR excluído."""
    return And(inv_manual(sf, x), x.pc != ERROR)


def prova_inductiva(w: int, B: int | None = None) -> dict:
    """Três verificações do invariante de segurança (todas têm de dar unsat)."""
    sf = RaizSFOTS(w, B)
    X, Y = sf.estado("X"), sf.estado("Y")
    inv = inv_seguranca

    def chk(*fs):
        s = Solver()
        s.add(*fs)
        r = s.check()
        return "unsat" if r == unsat else ("sat" if r == sat else "unknown")

    return {
        "inicial": chk(sf.init(X), Not(inv(sf, X))),
        "indutivo": chk(inv(sf, X), sf.trans(X, Y), Not(inv(sf, Y))),
        "seguro": chk(inv(sf, X), sf.erro(X)),
    }


# ---------------------------------------------------------------------------
# Prova para todo o w
# ---------------------------------------------------------------------------

def prova_simbolica(w: int | None = None) -> dict:
    """Prova em Int, com K = 2^(w/2) um inteiro qualquer >= 2 (portanto vale para
    todo o w par). B = (K-1)^2. O programa no ciclo é:

      invariante  s = (r+1)^2, t = 2r+1, r >= 0, r^2 <= n, r + 1 < K, n < B.
      ciclo       s <= n, t' = t + 2, overflow se s + t' >= K^2.
    """
    K, n, r, s, t, r2, s2, t2 = Ints("K n r s t r2 s2 t2")
    if w is not None:                      # instância concreta: K = 2^(w/2)
        K = IntVal(2 ** (w // 2))
    B = (K - 1) * (K - 1)
    inv = lambda n, r, s, t: And(r >= 0, r * r <= n, s == (r + 1) * (r + 1), t == 2 * r + 1, r + 1 < K, n < B)
    ciclo = And(s <= n, r2 == r + 1, t2 == t + 2)
    ov = s + t2 >= K * K

    def chk(*fs):
        sol = Solver()
        sol.set("timeout", 60000)
        sol.add(K >= 2, *fs)
        x = sol.check()
        return "unsat" if x == unsat else ("sat" if x == sat else "unknown")

    return {
        "inicial": chk(n >= 0, n < B, r == 0, s == 1, t == 1, Not(inv(n, r, s, t))),
        "preservado": chk(inv(n, r, s, t), ciclo, Not(ov), s2 == s + t2,
                          Not(inv(n, r2, s2, t2))),
        "sem_overflow": chk(inv(n, r, s, t), ciclo, ov),
        "tem_ciclo_B+1": chk(n == B, r == 0, s == 1, t == 1),   # sat: n = B entra mesmo no ciclo
    }


def maior_B_formula(w: int) -> int:
    return b_maximo(w)


def maior_B_forca_bruta(w: int) -> int:
    """B_max = menor n com overflow (todo n < B é seguro e n = B já não)."""
    for n in range(1 << w):
        if executar(n, w).resultado == "error":
            return n
    return 1 << w


# ---------------------------------------------------------------------------
# Testemunho para B = B_max + 1
# ---------------------------------------------------------------------------

def testemunho(w: int) -> dict:
    """Com B = B_max + 1 o erro é alcançável: dá-se o traço do BMC e confirma-se por execução."""
    B = b_maximo(w) + 1
    sf = RaizSFOTS(w, B)
    k, traco = bmc(sf, 1 << (w // 2) + 2)
    n = traco[0]["n"] if traco else None
    ex = executar(n, w, True) if n is not None else None
    return {"B": B, "passos": k, "traco": traco, "n": n,
            "execucao": ex.resultado if ex else None}


# ---------------------------------------------------------------------------
# Terminação
# ---------------------------------------------------------------------------

def terminacao_ranking(w: int, B: int | None = None, modo: str = "bv", timeout_s: float = 60) -> dict:
    """Ranking ρ = n - s em CHCs (`chcs_terminacao`). `safe` = o sistema tem modelo = o ranking é
    sempre >= 0 à entrada do ciclo e desce em cada iteração que volta a `while`."""
    cfa = CFA(w, B, modo)
    r = spacer(chcs_terminacao(cfa), int(timeout_s * 1000))
    r["veredicto"] = {"sat": "safe", "unsat": "unsafe", "unknown": "timeout"}[r["resultado"]]
    return r


def inv_lookahead(sf: RaizSFOTS, x):
    """O invariante que o look-ahead precisa: o manual sem o limite B e sem o ERROR."""
    R = sf.R
    W = 2 * sf.w
    e = lambda v: ZeroExt(W - sf.w, v)
    K = BitVecVal(R.K, W)
    do = And(e(x.s) == (e(x.r) + 1) * (e(x.r) + 1), e(x.t) == 2 * e(x.r) + 1,
             ULT(e(x.r) + 1, K))
    return Or(And(x.pc == DO, do), x.pc == STOP, x.pc == ERROR)


def p_estrela(sf: RaizSFOTS):
    """P*(s, s') ≡ (¬parado(s) → medida(s') < medida(s)) ∧ (parado(s) → s' = s)."""
    def P(s, t):
        return And(Not(sf.parado(s)) == (sf.medida(t) < sf.medida(s)) if False else
                   Implies(Not(sf.parado(s)), sf.medida(t) < sf.medida(s)),
                   Implies(sf.parado(s), iguais(s, t)))
    return P


def terminacao_lookahead(w: int, B: int | None = None, timeout_ms: int | None = None) -> dict:
    """As quatro condições dos look-aheads (Σ ⊨ F parado). Tudo unsat ⇒ o programa pára sempre.

    A condição 3 precisa de um invariante Inv (a medida só desce se t não deu a volta);
    por isso se verifica também que Inv é inicial e indutivo, e a 3 usa Inv(X)."""
    sf = RaizSFOTS(w, B)
    X, Y, Z = sf.estado("X"), sf.estado("Y"), sf.estado("Z")
    Ps = p_estrela(sf)
    inv = inv_lookahead

    def chk(*fs):
        s = Solver()
        if timeout_ms:
            s.set("timeout", timeout_ms)
        s.add(*fs)
        r = s.check()
        return "unsat" if r == unsat else ("sat" if r == sat else "unknown")

    return {
        "parado_indutivo": chk(sf.parado(X), sf.trans(X, Y), Not(sf.parado(Y))),
        "T_total": chk(Not(Or(list(sf.guardas(X).values())))),
        "inv_inicial": chk(sf.init(X), Not(inv(sf, X))),
        "inv_indutivo": chk(inv(sf, X), sf.trans(X, Y), Not(inv(sf, Y))),
        "Pestrela_indutivo": chk(inv(sf, X), Ps(X, Y), sf.trans(X, Y), sf.trans(Y, Z), Not(Ps(Y, Z))),
        "Pestrela_inicial": chk(sf.init(X), sf.trans(X, Y), Not(Ps(X, Y))),
    }


# ---------------------------------------------------------------------------
# Segurança com o Spacer, e B_max por pesquisa binária
# ---------------------------------------------------------------------------

def seguro_spacer(w: int, B: int | None = None, modo: str = "int", orientacao: str = "pre",
                  pos_condicao: bool = False, timeout_s: float = 60) -> dict:
    """Resolve o sistema de CHCs pedido. veredicto: safe (o sistema tem modelo), unsafe (não tem) ou timeout."""
    cfa = CFA(w, B, modo)
    ch = (chcs_pos if orientacao == "pos" else chcs_pre)(cfa, pos_condicao)
    r = spacer(ch, int(timeout_s * 1000))
    r["veredicto"] = {"sat": "safe", "unsat": "unsafe", "unknown": "timeout"}[r["resultado"]]
    r.update(w=w, B=cfa.B, modo=modo, orientacao=orientacao, pos_condicao=pos_condicao)
    r["chcs"] = ch
    return r


def maior_B_spacer(w: int, modo: str = "int", orientacao: str = "pre", pos_condicao: bool = False,
                   timeout_s: float = 60) -> dict:
    """Maior B seguro, por pesquisa binária (a segurança é monótona em B: se B é seguro,
    qualquer B' < B também é). Cada passo é uma chamada ao Spacer."""
    lo, hi = 0, 1 << w          # B = 0 é seguro (nenhum n); procuramos o maior seguro <= 2^w
    chamadas = 0
    t0 = time.perf_counter()
    while lo < hi:
        mid = (lo + hi + 1) // 2
        r = seguro_spacer(w, mid, modo, orientacao, pos_condicao, timeout_s)
        chamadas += 1
        if r["veredicto"] == "safe":
            lo = mid
        elif r["veredicto"] == "unsafe":
            hi = mid - 1
        else:
            return {"B": None, "chamadas": chamadas, "segundos": time.perf_counter() - t0}
    return {"B": lo, "chamadas": chamadas, "segundos": time.perf_counter() - t0}


# ---------------------------------------------------------------------------
# Outras operações não dão a volta
# ---------------------------------------------------------------------------

def sem_volta(w: int) -> dict:
    """Sob o invariante do ciclo, r + 1 e t + 2 não dão a volta em w bits (só a soma s + t pode), e o
    quadrado (r+1)^2 cabe em 2w bits. Duas verificações (unsat), feitas em 2w bits."""
    W = 2 * w
    K = 1 << (w // 2)
    r, t = z3.BitVecs("r t", w)
    e = lambda v: ZeroExt(W - w, v)
    inv = And(e(t) == 2 * e(r) + 1, ULT(e(r) + 1, BitVecVal(K, W)))
    def chk(f):
        s = Solver()
        s.add(inv, f)
        return "unsat" if s.check() == unsat else "sat"
    return {"r+1": chk(e(r) + 1 >= (1 << w)), "t+2": chk(e(t) + 2 >= (1 << w))}


# ---------------------------------------------------------------------------
# Extensões: escala (w = 32, 64) e inteiros com sinal
# ---------------------------------------------------------------------------

def execucao_com_limite(w: int, n: int, com_sinal: bool = False):
    """Executa o programa e devolve (r, iteracoes) ou ('overflow', iteracoes).
    Verifica o transbordo de todas as operações (r+1, t+2, s+t) contra o
    intervalo [0, 2^w-1] ou, com sinal, [-2^(w-1), 2^(w-1)-1]."""
    teto = 2 ** (w - 1) - 1 if com_sinal else 2 ** w - 1
    r, s, t, it = 0, 1, 1, 0
    while s <= n:
        r, t = r + 1, t + 2
        if r > teto or t > teto:
            return "overflow", it + 1
        s = s + t
        if s > teto:
            return "overflow", it + 1
        it += 1
    return r, it


def B_max_com_sinal(w: int) -> int:
    """Maior B sem erro com inteiros de w bits em complemento para dois:
    (isqrt(2^(w-1) - 1))^2. O raciocínio é o do caso sem sinal com o teto
    2^(w-1) - 1 no lugar de 2^w - 1."""
    from math import isqrt
    return isqrt(2 ** (w - 1) - 1) ** 2


def menor_n_com_overflow(w: int, com_sinal: bool = False):
    """Menor n (no domínio do tipo) que provoca transbordo, por execução."""
    limite = 2 ** (w - 1) if com_sinal else 2 ** w
    for n in range(limite):
        if execucao_com_limite(w, n, com_sinal)[0] == "overflow":
            return n
    return None


def escala(w: int) -> dict:
    """w = 32 ou 64 (sem sinal): prova em Int com K = 2^(w/2) concreto e as duas
    execuções de fronteira (por simulação até w = 32, em fórmula fechada depois)."""
    K = 2 ** (w // 2)
    B = (K - 1) ** 2
    out = {"w": w, "K": K, "B_max": B, "prova": prova_simbolica(w)}
    if w <= 32:
        out["n=B-1"] = execucao_com_limite(w, B - 1)
        out["n=B"] = execucao_com_limite(w, B)
    return out
