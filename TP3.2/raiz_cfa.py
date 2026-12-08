"""
Exercício 2 (TP3): raiz quadrada inteira.

    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2

As variáveis são inteiros sem sinal de w bits (w par). O estado de erro é o transbordo
("overflow") na soma s + t.

Este módulo tem:
  * `Raiz`       o tipo das variáveis (BitVec de w bits ou Int), as constantes, o overflow e a pós-condição;
  * `CFA`        locais, ramos com guardas, relação T_l de cada local, wp_l e sp_l;
  * `chcs_pos`   o sistema orientado às pós-condições (incógnitas P_l, à entrada de cada local);
  * `chcs_pre`   o sistema orientado às pré-condições (incógnitas Q_l, à saída de cada local);
  * `chcs_terminacao`  as mesmas CHCs com a função de ranking;
  * `spacer`     resolve um sistema de CHCs com o Spacer;
  * `verifica_modelo`  confirma que um modelo satisfaz cada CHC;
  * `traco_cfa`, `valida_traco_cfa`  traço até `error` e a sua validação no CFA;
  * `RaizSFOTS`  o programa como SFOTS (BMC e look-ahead);
  * `executar`   a execução em Python puro, que serve de oráculo.
"""
from __future__ import annotations

import time
from dataclasses import dataclass, field

import z3
from z3 import (
    And, BitVecSort, BitVecVal, BoolSort, BoolVal, BVAddNoOverflow, Const, EnumSort, Exists,
    ForAll, Function, If, Implies, IntSort, IntVal, Not, Or, Solver, ULE, ULT, ZeroExt,
    sat, unknown, unsat,
)

# ---------------------------------------------------------------------------
# 1. Aritmética: BitVec de w bits ou Int
# ---------------------------------------------------------------------------


def b_maximo(w: int) -> int:
    """O maior B para o qual o erro é inacessível: (2^(w/2) - 1)^2."""
    return ((1 << (w // 2)) - 1) ** 2


B_max = b_maximo


class Raiz:
    """Parâmetros do programa. `modo` é "bv" (BitVec de w bits) ou "int" (inteiros, com
    o transbordo escrito como s + t >= 2^w e as variáveis >= 0).

    Em BitVec o transbordo da soma é o predicado `BVAddNoOverflow` do Z3 (sem sinal): é
    exato e mantém as variáveis em w bits. As outras operações do programa não dão a volta
    antes do teste (ver `RaizSFOTS`/`raiz_analise.sem_volta`), e os quadrados da pós-condição
    fazem-se em 2w + 2 bits.
    """

    def __init__(self, w: int, B: int | None = None, modo: str = "bv"):
        if w < 2 or w % 2:
            raise ValueError("w tem de ser par e >= 2")
        if modo not in ("bv", "int"):
            raise ValueError(modo)
        self.w = w
        self.modo = modo
        self.K = 1 << (w // 2)
        self.M = 1 << w
        self.B = B if B is not None else b_maximo(w)
        if not (0 <= self.B <= self.M):
            raise ValueError("B tem de caber em w bits")

    @property
    def sort(self):
        return BitVecSort(self.w) if self.modo == "bv" else IntSort()

    def val(self, c: int):
        return BitVecVal(c, self.w) if self.modo == "bv" else IntVal(c)

    def var(self, nome: str):
        return Const(nome, self.sort)

    def le(self, a, b):
        return ULE(a, b) if self.modo == "bv" else a <= b

    def lt(self, a, b):
        return ULT(a, b) if self.modo == "bv" else a < b

    def overflow(self, s, t):
        """Overflow na soma s + t."""
        if self.modo == "bv":
            return Not(BVAddNoOverflow(s, t, False))
        return s + t >= self.M

    def dominio(self, *vs):
        """Em modo int, as variáveis são naturais (sem sinal)."""
        if self.modo == "bv":
            return BoolVal(True)
        return And([v >= 0 for v in vs])

    def vars(self, tag: str = ""):
        return [self.var(f"{x}{tag}") for x in ("n", "r", "s", "t")]

    def assume(self, n):
        """0 <= n < B."""
        if self.B >= self.M:
            return self.dominio(n)
        return And(self.lt(n, self.val(self.B)), self.dominio(n))

    def init(self, n, r, s, t):
        return And(self.assume(n), r == self.val(0), s == self.val(1), t == self.val(1))

    def post(self, n, r, s, t):
        """r^2 <= n < (r+1)^2, com os quadrados calculados sem overflow."""
        if self.modo == "bv":
            ext = 2 * self.w + 2 - self.w
            R = ZeroExt(ext, r)
            N = ZeroExt(ext, n)
            return And(ULE(R * R, N), ULT(N, (R + 1) * (R + 1)))
        return And(r * r <= n, n < (r + 1) * (r + 1))

    def rank(self, n, s):
        """Função de ranking ρ = n - s (em BitVec, com w + 2 bits para não haver overflow)."""
        if self.modo == "int":
            return n - s
        e = lambda v: ZeroExt(2, v)
        return e(n) - e(s)

    def rank_ok(self, n0, s0, n, s, rank=None):
        """ρ(X0) >= 0 e ρ(X) < ρ(X0), com ρ = n - s (em BitVec com sinal, w + 2 bits)."""
        rank = rank or self.rank
        a, b = rank(n0, s0), rank(n, s)
        if self.modo == "int":
            return And(a >= 0, b < a)
        return And(a >= BitVecVal(0, self.w + 2), b < a)


# ---------------------------------------------------------------------------
# 2. Execução em Python puro
# ---------------------------------------------------------------------------


@dataclass
class Execucao:
    resultado: str                  # "stop" ou "error"
    r: int = 0
    iteracoes: int = 0
    estados: list = field(default_factory=list)       # (r, s, t) à entrada de cada iteração


def executar(n: int, w: int, guardar: bool = False) -> Execucao:
    """Corre o programa com inteiros sem sinal de w bits. O overflow de s + t leva a erro."""
    M = 1 << w
    r, s, t = 0, 1, 1
    it = 0
    est = []
    while s <= n:
        if guardar:
            est.append((r, s, t))
        r, t = r + 1, t + 2
        it += 1
        if s + t >= M:
            return Execucao("error", r, it, est)
        s = s + t
    return Execucao("stop", r, it, est)


def menor_n_com_erro(w: int) -> int | None:
    """Menor n < 2^w para o qual o programa dá overflow (None se não houver)."""
    for n in range(1 << w):
        if executar(n, w).resultado == "error":
            return n
    return None


# ---------------------------------------------------------------------------
# 3. O CFA
# ---------------------------------------------------------------------------

LOCAIS = ["system", "while", "inc", "add", "stop", "error"]


class CFA:
    """Control Flow Automaton do programa, parametrizado por w, B e pelo tipo das variáveis.

    Locais: system (inicial: INPUT, assume e r,s,t = 0,1,1), while (teste do ciclo),
    inc (r, t := r+1, t+2), add (s := s+t), stop e error.

    Um estado é uma lista X = [n, r, s, t]. Cada local l tem a relação de transição
    T_l(X, X') (o fluxo do local) e cada ramo (l, l') tem a guarda sw(l, l') que se escreve
    sobre o estado depois do fluxo de l.
    """

    def __init__(self, w: int, B: int | None = None, modo: str = "bv"):
        self.R = Raiz(w, B, modo)
        self.w, self.B, self.modo = self.R.w, self.R.B, modo
        self.locais = list(LOCAIS)
        self.X = self.R.vars()
        self.Xp = self.R.vars("'")

    # --- ramos e guardas ---------------------------------------------------
    def _guardas(self) -> dict:
        R = self.R
        return {
            ("system", "while"): lambda n, r, s, t: BoolVal(True),
            ("while", "inc"): lambda n, r, s, t: R.le(s, n),
            ("while", "stop"): lambda n, r, s, t: Not(R.le(s, n)),
            ("inc", "error"): lambda n, r, s, t: R.overflow(s, t),
            ("inc", "add"): lambda n, r, s, t: Not(R.overflow(s, t)),
            ("add", "while"): lambda n, r, s, t: BoolVal(True),
        }

    @property
    def ramos(self) -> list:
        return list(self._guardas().keys())

    def guarda(self, a: str, b: str, X=None):
        """sw(a, b) avaliada em X (por omissão no X do CFA)."""
        return self._guardas()[(a, b)](*(X or self.X))

    def sucessores(self, a: str) -> list:
        return [d for (o, d) in self.ramos if o == a]

    def antecessores(self, a: str) -> list:
        return [o for (o, d) in self.ramos if d == a]

    # --- relação de transição de cada local ---------------------------------
    def T(self, l: str, X=None, Xp=None):
        """T_l(X, X'): o fluxo do local l. system: INPUT n, assume e inicialização."""
        R = self.R
        n, r, s, t = X or self.X
        n2, r2, s2, t2 = Xp or self.Xp
        um, dois = R.val(1), R.val(2)
        if l == "system":
            return And(R.assume(n2), r2 == R.val(0), s2 == R.val(1), t2 == R.val(1))
        if l == "inc":
            return And(n2 == n, r2 == r + um, s2 == s, t2 == t + dois)
        if l == "add":
            return And(n2 == n, r2 == r, s2 == s + t, t2 == t)
        return And(n2 == n, r2 == r, s2 == s, t2 == t)          # while, stop, error

    def efeito(self, l: str):
        """O fluxo como função (n, r, s, t) -> (n, r, s, t); None em system."""
        um, dois = self.R.val(1), self.R.val(2)
        return {
            "inc": lambda n, r, s, t: (n, r + um, s, t + dois),
            "add": lambda n, r, s, t: (n, r, s + t, t),
            "system": None,
        }.get(l, lambda n, r, s, t: (n, r, s, t))

    # --- transformadores de predicados ---------------------------------------
    def wp(self, l: str, Q):
        """wp_l(Q): Q é um predicado (função de n, r, s, t em fórmula). Devolve outro predicado.

        Por substituição: nas atribuições wp(Q) = Q[e/x]. Em `system` o INPUT lê um n novo, qualquer
        valor que cumpra o assume, por isso a wp quantifica-o: ∀n'. assume(n') → Q(n', 0, 1, 1)."""
        R = self.R
        if l == "system":
            def p(n, r, s, t):
                n2 = R.vars("_wp_sys")[0]
                return ForAll([n2], Implies(R.assume(n2), Q(n2, R.val(0), R.val(1), R.val(1))))
            return p
        f = self.efeito(l)
        return lambda n, r, s, t: Q(*f(n, r, s, t))

    def wp_quant(self, l: str, Q):
        """A mesma wp_l(Q) pela definição ∀X'. T_l(X, X') → Q(X'). Serve de verificação."""
        def p(n, r, s, t):
            Xp = self.R.vars(f"_wp_{l}")
            return ForAll(Xp, Implies(self.T(l, [n, r, s, t], Xp), Q(*Xp)))
        return p

    def sp(self, l: str, P):
        """sp_l(P)(X') = ∃X. P(X) ∧ T_l(X, X')."""
        def p(n, r, s, t):
            Z = self.R.vars(f"_sp_{l}")
            return Exists(Z, And(P(*Z), self.T(l, Z, [n, r, s, t])))
        return p

    def descricao(self) -> dict:
        return {
            "locais": self.locais,
            "arestas": [("system", "while", "true"), ("while", "inc", "s ≤ n"), ("while", "stop", "s > n"),
                        ("inc", "error", "ov(s, t)"), ("inc", "add", "¬ov(s, t)"), ("add", "while", "true")],
        }

    def diagrama(self) -> str:
        """O CFA em Mermaid (o notebook mostra-o como diagrama)."""
        d = self.descricao()
        linhas = ["flowchart LR"]
        fl = {"system": "system((system))", "while": "while{while}", "inc": "inc[inc]", "add": "add[add]",
              "stop": "stop([stop])", "error": "error([error])"}
        for a, b, g in d["arestas"]:
            linhas.append(f'    {fl[a]} -->|"{g}"| {fl[b]}')
        return "\n".join(linhas)


# ---------------------------------------------------------------------------
# 4. Os dois sistemas de CHCs
# ---------------------------------------------------------------------------


@dataclass
class Regra:
    """Uma CHC:  ∀vars. corpo ∧ [corpo_pred(args)] → cabeça_pred(args)  (cabeça None = ⊥)."""
    nome: str
    vars: list
    corpo: object
    corpo_pred: str | None = None
    corpo_args: list = field(default_factory=list)
    cabeca_pred: str | None = None
    cabeca_args: list = field(default_factory=list)


@dataclass
class CHCs:
    tipo: str                       # "P" (pós-condições) ou "Q" (pré-condições)
    cfa: CFA
    preds: dict
    regras: list
    pos_condicao: bool

    def formulas(self) -> list:
        out = []
        for r in self.regras:
            corpo = [r.corpo]
            if r.corpo_pred:
                corpo.append(self.preds[r.corpo_pred](*r.corpo_args))
            cab = self.preds[r.cabeca_pred](*r.cabeca_args) if r.cabeca_pred else BoolVal(False)
            out.append(ForAll(r.vars, Implies(And(corpo), cab)))
        return out

    def __str__(self):
        return "\n".join(f"{r.nome}: {r.corpo_pred or '⊤'} → {r.cabeca_pred or '⊥'}" for r in self.regras)


def _preds(cfa: CFA, letra: str, extra=()):
    S = cfa.R.sort
    return {l: Function(f"{letra}_{l}", S, S, S, S, BoolSort()) for l in cfa.locais}


def chcs_pos(cfa: CFA, pos_condicao: bool = True) -> CHCs:
    """Orientado às pós-condições (P_b ≡ ⋁ sw(a,b) ∧ sp_a(P_a)). P_l é o estado à ENTRADA de l:

        ⊤                                              → P_system(X)
        T_a(X,X') ∧ sw(a,b)(X') ∧ P_a(X)               → P_b(X')           (um por ramo)
        P_stop(X) ∧ ¬φ(X)                              → ⊥                 (se pos_condicao)
        P_error(X)                                     → ⊥
    """
    R = cfa.R
    X, Xp = cfa.X, cfa.Xp
    regras = [Regra("facto", X, R.dominio(*X), None, [], "system", X)]
    for a, b in cfa.ramos:
        regras.append(Regra(f"{a}→{b}", X + Xp,
                            And(cfa.T(a), cfa.guarda(a, b, Xp), R.dominio(*X), R.dominio(*Xp)),
                            a, X, b, Xp))
    if pos_condicao:
        regras.append(Regra("pós-condição", X, And(Not(R.post(*X)), R.dominio(*X)), "stop", X, None))
    regras.append(Regra("error inacessível", X, R.dominio(*X), "error", X, None))
    return CHCs("P", cfa, _preds(cfa, "P"), regras, pos_condicao)


def chcs_pre(cfa: CFA, pos_condicao: bool = True) -> CHCs:
    """Orientado às pré-condições (Q_a ≡ ⋀ sw(a,b) → wp_b(Q_b)). Q_l é o estado à SAÍDA de l;
    a guarda avalia-se em X e a transição é a do destino:

        T_system(X,X')                                 → Q_system(X')
        T_b(X,X') ∧ sw(a,b)(X) ∧ Q_a(X)                → Q_b(X')           (um por ramo)
        Q_stop(X) ∧ ¬φ(X)                              → ⊥                 (se pos_condicao)
        Q_error(X)                                     → ⊥
    """
    R = cfa.R
    X, Xp = cfa.X, cfa.Xp
    regras = [Regra("facto", X + Xp, And(cfa.T("system"), R.dominio(*Xp)), None, [], "system", Xp)]
    for a, b in cfa.ramos:
        regras.append(Regra(f"{a}→{b}", X + Xp,
                            And(cfa.T(b), cfa.guarda(a, b, X), R.dominio(*X), R.dominio(*Xp)),
                            a, X, b, Xp))
    if pos_condicao:
        regras.append(Regra("pós-condição", X, And(Not(R.post(*X)), R.dominio(*X)), "stop", X, None))
    regras.append(Regra("error inacessível", X, R.dominio(*X), "error", X, None))
    return CHCs("Q", cfa, _preds(cfa, "Q"), regras, pos_condicao)


def chcs_terminacao(cfa: CFA, rank=None) -> CHCs:
    """As CHCs P (sem pós-condição) com o ranking ρ = n - s.

    Para cada iteração acompanha-se o estado X0 à entrada do ciclo (com s ≤ n) até voltar a `while`:

        P_while(X0) ∧ s0 ≤ n                           → K_inc(X0, X0)
        K_inc(X0,X) ∧ T_inc(X,X') ∧ ¬ov(X')            → K_add(X0, X')
        K_add(X0,X) ∧ T_add(X,X')                      → K_while(X0, X')
        K_while(X0,X) ∧ ¬(ρ(X0) ≥ 0 ∧ ρ(X) < ρ(X0))    → ⊥

    `rank` (opcional) troca ρ por outra função (n, s) -> termo; serve de controlo (um ranking errado tem de falhar).

    A iteração que dá overflow vai para `error` e o programa pára aí; por isso só se exige a descida
    nas iterações que voltam a `while`. Não se exige que `error` seja inacessível: a terminação não
    depende da segurança.
    """
    R = cfa.R
    base = chcs_pos(cfa, pos_condicao=False)
    S = R.sort
    K = {f"K_{l}": Function(f"K_{l}", S, S, S, S, S, S, S, S, BoolSort()) for l in ("inc", "add", "while")}
    base.preds.update(K)
    X, Xp = cfa.X, cfa.Xp
    X0 = R.vars("0")
    dom = And(R.dominio(*X0), R.dominio(*X), R.dominio(*Xp))
    n0, r0, s0, t0 = X0
    # `error` também é parar: a regra "error inacessível" não pertence aqui, para a terminação
    # valer com qualquer B (também com B > B_max, onde o programa pára em `error`).
    regras = [x for x in base.regras if x.nome != "error inacessível"]
    regras += [
        Regra("K entra no ciclo", X0, And(R.le(s0, n0), R.dominio(*X0)), "while", X0, "K_inc", X0 + X0),
        Regra("K inc", X0 + X + Xp, And(cfa.T("inc"), Not(cfa.guarda("inc", "error", Xp)), dom), "K_inc", X0 + X,
              "K_add", X0 + Xp),
        Regra("K add", X0 + X + Xp, And(cfa.T("add"), dom), "K_add", X0 + X, "K_while", X0 + Xp),
        Regra("ranking", X0 + X, And(Not(R.rank_ok(n0, s0, X[0], X[2], rank)), R.dominio(*X0), R.dominio(*X)), "K_while", X0 + X, None),
    ]
    return CHCs("P", cfa, base.preds, regras, False)


# ---------------------------------------------------------------------------
# 5. Resolver com o Spacer
# ---------------------------------------------------------------------------


def _sem_quantificadores(f, timeout_ms: int = 10_000):
    def tem(e):
        return z3.is_quantifier(e) or (z3.is_app(e) and any(tem(c) for c in e.children()))
    if not tem(f):
        return z3.simplify(f)
    g = z3.Goal()
    g.add(f)
    t = z3.TryFor(z3.OrElse(z3.Then("qe2", "ctx-solver-simplify"), z3.Then("qe", "ctx-solver-simplify")), timeout_ms)
    try:
        return z3.simplify(Or([And(*sg) for sg in t(g)]))
    except z3.Z3Exception:
        return f                       # fica com os quantificadores (continua a ser um modelo válido)


def spacer(chcs: CHCs, timeout_ms: int = 60_000) -> dict:
    """Resolve o sistema com o Spacer (`SolverFor("HORN")`). Devolve

      resultado "sat"     o sistema tem modelo (o programa é seguro): `modelo[l]` é uma fórmula em X por local;
      resultado "unsat"   não tem modelo (o erro é alcançável; o traço obtém-se com `traco_cfa`);
      resultado "unknown" o Spacer desistiu (tempo ou incapacidade).
    """
    s = z3.SolverFor("HORN")
    s.set("timeout", timeout_ms)
    s.add(chcs.formulas())
    t0 = time.perf_counter()
    try:
        r = s.check()
    except z3.Z3Exception:
        r = unknown
    out = {"resultado": str(r), "segundos": time.perf_counter() - t0}
    try:
        st = s.statistics()
        out["niveis"] = st.get_key_value("SPACER max depth")
        out["lemas"] = st.get_key_value("SPACER num lemmas")
    except Exception:
        pass
    if r == sat:
        m = s.model()
        X = chcs.cfa.X
        out["modelo"] = {l: _sem_quantificadores(m.eval(chcs.preds[l](*X)))
                         for l in chcs.cfa.locais}
    return out


def verifica_modelo(chcs: CHCs, modelo: dict, timeout_ms: int = 60_000) -> dict:
    """Substitui cada predicado pelo modelo e verifica que cada CHC é válida
    (a sua negação é insatisfazível). Devolve {nome da regra: True/False}."""
    X = chcs.cfa.X

    def inst(loc, args):
        return z3.substitute(modelo[loc], *zip(X, args))

    res = {}
    for r in chcs.regras:
        if r.corpo_pred not in (None, *modelo) or (r.cabeca_pred not in (None, *modelo)):
            continue                     # predicados auxiliares (ranking) sem modelo
        antecedente = [r.corpo]
        if r.corpo_pred:
            antecedente.append(inst(r.corpo_pred, r.corpo_args))
        cab = inst(r.cabeca_pred, r.cabeca_args) if r.cabeca_pred else BoolVal(False)
        sv = Solver()
        sv.set("timeout", timeout_ms)
        sv.add(And(antecedente), Not(cab))
        res[r.nome] = (sv.check() == unsat)
    return res


# ---------------------------------------------------------------------------
# 6. Traços no CFA
# ---------------------------------------------------------------------------


def valida_traco_cfa(cfa: CFA, traco: list) -> bool:
    """Um traço [(local, [n, r, s, t]), ...] é válido se começa em `system`, cada passo
    (l, X) → (l', X') é um ramo do CFA com T_l(X, X') e sw(l, l')(X'), e acaba em `error`.
    (O estado em `system` é livre: o INPUT é escolhido pelo T_system.)"""
    if not traco or traco[0][0] != "system" or traco[-1][0] != "error":
        return False
    for (a, xa), (b, xb) in zip(traco, traco[1:]):
        if (a, b) not in cfa.ramos:
            return False
        sv = Solver()
        sv.add(And(cfa.T(a, [cfa.R.val(v) for v in xa], [cfa.R.val(v) for v in xb]),
                   cfa.guarda(a, b, [cfa.R.val(v) for v in xb])))
        if sv.check() != sat:
            return False
    return True


def traco_por_execucao(cfa: CFA, n: int) -> list:
    """O traço do CFA para a entrada n (o CFA é determinista), obtido pela execução.
    Cada elemento é (local, estado à entrada desse local)."""
    M = cfa.R.M
    r, s, t = 0, 1, 1
    traco = [("system", [0, 0, 0, 0]), ("while", [n, r, s, t])]
    while True:
        if s > n:
            traco.append(("stop", [n, r, s, t]))
            return traco
        traco.append(("inc", [n, r, s, t]))
        r, t = r + 1, t + 2
        if s + t >= M:
            traco.append(("error", [n, r, s, t]))
            return traco
        traco.append(("add", [n, r, s, t]))
        s = s + t
        traco.append(("while", [n, r, s, t]))


def traco_cfa(cfa: CFA, kmax: int | None = None, timeout_ms: int | None = None):
    """BMC no CFA: o traço mais curto (até kmax passos) de `system` a `error`, ou None.

    Um estado por passo e um local por passo (números 0..5); a transição é a disjunção dos ramos."""
    R = cfa.R
    if kmax is None:                       # K-1 iterações de 3 passos, mais a entrada e a saída
        kmax = 3 * (2 ** (cfa.w // 2)) + 8
    idx = {l: i for i, l in enumerate(cfa.locais)}
    est, loc = [], []
    sv = Solver()
    if timeout_ms:
        sv.set("timeout", timeout_ms)
    for k in range(kmax + 1):
        est.append(R.vars(f"_{k}"))
        loc.append(z3.Int(f"loc_{k}"))
        if k == 0:
            sv.add(loc[0] == idx["system"])
        else:
            ramos = [And(loc[k - 1] == idx[a], loc[k] == idx[b], cfa.T(a, est[k - 1], est[k]),
                         cfa.guarda(a, b, est[k]), R.dominio(*est[k]))
                     for a, b in cfa.ramos]
            sv.add(Or(ramos))
        sv.push()
        sv.add(loc[k] == idx["error"])
        r = sv.check()
        if r == sat:
            m = sv.model()
            nomes = {v: l for l, v in idx.items()}
            val = (lambda e: m.eval(e, model_completion=True).as_long())
            return [(nomes[val(loc[j])], [val(v) for v in est[j]]) for j in range(k + 1)]
        sv.pop()
        if r == unknown:
            return None
    return None


# ---------------------------------------------------------------------------
# 7. O programa como SFOTS (BMC e look-ahead)
# ---------------------------------------------------------------------------

PC, (DO, STOP, ERROR) = EnumSort("PCraiz", ["DO", "STOP", "ERROR"])


@dataclass(frozen=True)
class Estado:
    pc: object
    n: object
    r: object
    s: object
    t: object

    def todas(self):
        return [self.pc, self.n, self.r, self.s, self.t]


class RaizSFOTS:
    """SFOTS do ciclo (uma transição por iteração) sobre BitVec de w bits.

    pc ∈ {DO, STOP, ERROR}. De DO: se s > n pára; senão r, t := r+1, t+2 e, se s + t
    transborda, vai para ERROR; senão s := s + t e continua em DO. STOP e ERROR são sumidouros.
    """

    def __init__(self, w: int, B: int | None = None):
        self.R = Raiz(w, B, "bv")
        self.w = w

    def estado(self, tag: str) -> Estado:
        R = self.R
        return Estado(Const(f"pc@{tag}", PC), R.var(f"n@{tag}"), R.var(f"r@{tag}"),
                      R.var(f"s@{tag}"), R.var(f"t@{tag}"))

    def init(self, x: Estado):
        R = self.R
        return And(x.pc == DO, R.init(x.n, x.r, x.s, x.t))

    def erro(self, x: Estado):
        return x.pc == ERROR

    def parado(self, x: Estado):
        return Or(x.pc == STOP, x.pc == ERROR)

    def ramos(self, x: Estado, y: Estado) -> dict:
        R = self.R
        um, dois = R.val(1), R.val(2)
        t2 = x.t + dois
        return {
            "parar": And(x.pc == DO, Not(R.le(x.s, x.n)), y.pc == STOP,
                         y.n == x.n, y.r == x.r, y.s == x.s, y.t == x.t),
            "iterar": And(x.pc == DO, R.le(x.s, x.n), y.n == x.n, y.r == x.r + um, y.t == t2,
                          y.s == If(R.overflow(x.s, t2), x.s, x.s + t2),
                          y.pc == If(R.overflow(x.s, t2), ERROR, DO)),
            "sumidouro_stop": And(x.pc == STOP, y.pc == STOP, y.n == x.n, y.r == x.r,
                                  y.s == x.s, y.t == x.t),
            "sumidouro_error": And(x.pc == ERROR, y.pc == ERROR, y.n == x.n, y.r == x.r,
                                   y.s == x.s, y.t == x.t),
        }

    def trans(self, x: Estado, y: Estado):
        return Or(list(self.ramos(x, y).values()))

    def guardas(self, x: Estado) -> dict:
        R = self.R
        return {
            "parar": And(x.pc == DO, Not(R.le(x.s, x.n))),
            "iterar": And(x.pc == DO, R.le(x.s, x.n)),
            "sumidouro_stop": x.pc == STOP,
            "sumidouro_error": x.pc == ERROR,
        }

    # medida da terminação: 0 se parado; 1 se vai parar já; n - s + 2 se vai iterar.
    # Fica em w + 2 bits para não haver overflow.
    def medida(self, x: Estado):
        R = self.R
        ext = lambda v: ZeroExt(2, v)
        return If(x.pc != DO, BitVecVal(0, self.w + 2),
                  If(R.le(x.s, x.n), ext(x.n) - ext(x.s) + BitVecVal(2, self.w + 2),
                     BitVecVal(1, self.w + 2)))


def iguais(x: Estado, y: Estado):
    return And([a == b for a, b in zip(x.todas(), y.todas())])


def ler_estado(modelo, x: Estado) -> dict:
    return {"pc": str(modelo.eval(x.pc, model_completion=True)),
            "n": modelo.eval(x.n, model_completion=True).as_long(),
            "r": modelo.eval(x.r, model_completion=True).as_long(),
            "s": modelo.eval(x.s, model_completion=True).as_long(),
            "t": modelo.eval(x.t, model_completion=True).as_long()}


def bmc(sf: RaizSFOTS, K: int, timeout_ms: int | None = None):
    """Traço mais curto (até K transições) do estado inicial ao erro, ou (None, None)."""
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
            m = s.model()
            return k, [ler_estado(m, e) for e in est[: k + 1]]
        if r == unknown:
            return -1, None
        s.pop()
        if k < K:
            s.add(sf.trans(est[k], est[k + 1]))
    return None, None
