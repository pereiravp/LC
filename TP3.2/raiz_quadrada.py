# /// script
# requires-python = ">=3.13"
# dependencies = ["marimo", "z3-solver", "pytest"]
# ///

import marimo

__generated_with = "0.26.0"
app = marimo.App(width="medium")


@app.cell(hide_code=True)
def _():
    import importlib.util
    import inspect
    import math
    import subprocess
    import sys
    import textwrap
    import time
    from pathlib import Path

    import marimo as mo
    import z3
    from z3 import And, Not, Solver, simplify, unsat

    import medir as M
    import raiz_analise as AN
    import raiz_cfa as C

    def tabela(cabecalho, linhas):
        t = "| " + " | ".join(str(c) for c in cabecalho) + " |\n"
        t += "|" + "|".join("---" for _ in cabecalho) + "|\n"
        for l in linhas:
            t += "| " + " | ".join(str(c) for c in l) + " |\n"
        return t

    def codigo(*objs, titulo="Ver o código"):
        fontes = [textwrap.dedent(inspect.getsource(o)) for o in objs]
        return mo.accordion({titulo: mo.md("```python\n" + "\n\n".join(fontes) + "\n```")})

    def bloco(texto):
        return mo.md("```text\n" + texto + "\n```")

    def seg(x):
        return "-" if x is None else f"{x:.2f}"

    return AN, And, C, M, Not, Path, Solver, bloco, codigo, importlib, math, mo, seg, simplify, subprocess, sys, tabela, time, unsat, z3


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    # TP3 · Exercício 2: raiz quadrada inteira

    CFA, cláusulas de Horn, limite $B$ e terminação

    Lógica Computacional 2026/27 · Licenciatura em Ciências da Computação · Universidade do Minho

    Grupo 21: Gonçalo Pereira (111783) e David Mimoso (111115)

    ---

    ## Resumo

    O programa calcula $r=\lfloor\sqrt n\rfloor$ somando os números ímpares $1,3,5,\dots$: depois de $r$ iterações $s=(r+1)^2$ e
    $t=2r+1$, por isso o ciclo pára quando $(r+1)^2>n$. As variáveis são inteiros sem sinal de $w$ bits e o erro é o transbordo de $s+t$.

    Descrevemos o programa como um CFA (§1) e escrevemos os dois sistemas de CHCs, o orientado às pós-condições (incógnitas $P_\ell$) e o
    orientado às pré-condições (incógnitas $Q_\ell$), que o Spacer resolve em BitVec e em Int (§2). Chegamos ao limite
    $$B_{\max}(w)=\left(2^{w/2}-1\right)^2$$
    e provamos que com $B_{\max}$ o erro é inacessível e com $B_{\max}+1$ é acessível (§3). A terminação (§4) prova-se com um ranking
    em CHCs e com o método dos look-aheads.

    ## Correspondência com o enunciado

    | Enunciado | Onde |
    |---|---|
    | 1. CFA: locais, guardas, $T_\ell$, $wp_\ell$, `error` e `stop`, em tabela e diagrama (R1) | §1: classe `CFA`, `wp(l, Q)` |
    | 2. Sistemas de CHCs pré e pós, Spacer em BitVec e Int, limites (R2) | §2: `chcs_pre(cfa)`, `chcs_pos(cfa)`, `spacer(chcs, timeout)` |
    | 3. Maior $B$, segurança para $B_{\max}$ e insegurança para $B_{\max}+1$ (R3) | §3: `B_max(w)` |
    | 4. Terminação com ranking em CHCs e look-aheads (R4) | §4 |
    | Testes automáticos, conclusões, uso de LLM | §5, §6, §7 |

    O código está em `raiz_cfa.py` (CFA, CHCs, Spacer, traços, SFOTS), `raiz_analise.py` (invariantes, $B_{\max}$, terminação) e `medir.py`
    (medições), e os testes em `test_raiz.py`.

    Sobre as letras das incógnitas. O enunciado chama $P_\ell$ ao sistema das pré-condições e $Q_\ell$ ao das pós-condições. Seguimos as convenções
    dos apontamentos e do notebook `cap4_3_chc_transformadores.py`, em que as equações com $sp$ (orientadas às pós-condições) têm incógnitas $P_\ell$,
    o estado à entrada de $\ell$, e as equações com $wp$ (orientadas às pré-condições) têm incógnitas $Q_\ell$, o estado à saída de $\ell$.
    """
    )
    return


@app.cell(hide_code=True)
def _(mo, tabela):
    mo.md(
        "## Extras do enunciado (bónus)\n\n"
        "Os extras estão assinalados com [EXTRA] no título da secção onde se fazem.\n\n"
        + tabela(
            ["bónus do enunciado", "feito?", "onde está"],
            [
                ["Escala: estender a prova de segurança a $w=32$ ou $w=64$ e discutir o que limita cada abordagem", "sim, em Int; em BitVec fica fora do alcance (explicado)", "§3.7 [EXTRA]"],
                ["Variante com sinal: repetir a análise em complemento para dois e ver o que muda em $B_{\\max}(w)$", "em parte: fórmula e confirmação por execução exaustiva até $w=12$; as provas do Spacer não foram repetidas com sinal", "§3.8 [EXTRA]"],
            ],
        )
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 1. O CFA (alínea 1, R1)

    O programa tem um ciclo e três instruções. Separámos o corpo do ciclo em dois locais, um por cada atribuição, porque o transbordo só
    se dá na soma $s+t$, que usa o $t$ já atualizado:

    ```text
    INPUT n;  assume 0 <= n < B                  # local system: assume e r, s, t = 0, 1, 1
    r, s, t = 0, 1, 1
    while s <= n:                                # local while
        r, t = r + 1, t + 2                      # local inc
        s = s + t                                # local add       (overflow: error)
    OUTPUT r                                     # local stop
    assert r^2 <= n < (r+1)^2
    ```

    A classe `CFA(w, B, modo)` é parametrizada por $w$, por $B$ e pelo tipo das variáveis (`modo="bv"` para BitVec de $w$ bits,
    `modo="int"` para inteiros). É a mesma descrição que serve as alíneas 2, 3 e 4.

    ### 1.1 Locais, ramos e guardas

    Um estado é $X=(n,r,s,t)$. Os locais são `system` (inicial), `while`, `inc`, `add`, `stop` e `error` (os dois últimos são terminais). Cada ramo
    $\ell\to\ell'$ tem uma guarda $\mathit{sw}_{\ell,\ell'}$, escrita sobre o estado depois do fluxo de $\ell$. O predicado $\mathit{ov}(s,t)$ diz que
    $s+t$ não cabe em $w$ bits.
    """
    )
    return


@app.cell(hide_code=True)
def _(C, mo, tabela):
    _cfa = C.CFA(4)
    _g = {"≤": r"\leq", "¬": r"\neg ", "true": r"\top"}
    def _tex(t):
        for k, v in _g.items():
            t = t.replace(k, v)
        return t
    mo.vstack(
        [
            mo.md(tabela(["ramo", "guarda $\\mathit{sw}$"], [[f"`{a}` → `{b}`", f"${_tex(g)}$"] for a, b, g in _cfa.descricao()["arestas"]])),
            mo.mermaid(_cfa.diagrama()),
            mo.md("`error` e `stop` não têm ramos de saída. A `inc` só chega a `add` se a soma seguinte não transbordar, e vai para `error` caso contrário."),
        ]
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 1.2 A relação de transição de cada local e os transformadores de predicados

    Cada local tem uma relação $T_\ell(X,X')$. Todas são deterministas:

    | local | $T_\ell(X,X')$ | $wp_\ell(Q)$ | $sp_\ell(P)$ |
    |---|---|---|---|
    | `system` | $0\le n'<B\wedge r'=0\wedge s'=1\wedge t'=1$ | $(0\le n<B)\to Q[r,s,t:=0,1,1]$ | $\exists X.\ P(X)\wedge T_{\mathit{system}}(X,X')$ |
    | `while`, `stop`, `error` | $X'=X$ | $Q$ | $P$ |
    | `inc` | $n'=n\wedge r'=r+1\wedge s'=s\wedge t'=t+2$ | $Q[r{+}1/r,\ t{+}2/t]$ | $\exists r_0,t_0.\ P[r_0/r,t_0/t]\wedge r=r_0+1\wedge t=t_0+2$ |
    | `add` | $n'=n\wedge r'=r\wedge s'=s+t\wedge t'=t$ | $Q[s{+}t/s]$ | $\exists s_0.\ P[s_0/s]\wedge s=s_0+t$ |

    O $wp$ de uma atribuição obtém-se por substituição, sem variáveis novas. A exceção é o `system`: o `INPUT` lê um $n$ novo, que pode ser qualquer valor que cumpra o `assume`,
    por isso $wp_{\mathit{system}}(Q)=\forall n'.\ \mathit{assume}(n')\to Q(n',0,1,1)$, com o $n$ quantificado e não o $n$ do estado atual. O $sp$ precisa de uma variável nova por cada variável atribuída. No código,
    `wp(l, Q)` faz a substituição e `wp_quant(l, Q)` escreve a definição $\forall X'.\,T_\ell(X,X')\to Q(X')$. A caixa seguinte mostra, para
    $Q\equiv(s=(r+1)^2\wedge t=2r+1)$, que as duas são equivalentes (Z3) e o que $wp$ dá em cada local. Os testes (§5) repetem a comparação em `system` com $Q$ a depender de $n$. Repare-se que a `inc` conserva $t=2r+1$ mas desfaz
    $s=(r+1)^2$, que só se refaz depois da `add`.
    """
    )
    return


@app.cell(hide_code=True)
def _(And, C, Solver, bloco, codigo, mo, simplify, unsat):
    _c = C.CFA(8, modo="int")
    _n, _r, _s, _t = _c.X
    _Q = lambda n, r, s, t: And(s == (r + 1) * (r + 1), t == 2 * r + 1)
    _linhas = []
    for _l in ("system", "while", "inc", "add", "stop", "error"):
        _a, _b = _c.wp(_l, _Q)(_n, _r, _s, _t), _c.wp_quant(_l, _Q)(_n, _r, _s, _t)
        _sol = Solver()
        _sol.add(_a != _b)
        _linhas.append(f"wp_{_l}(Q) = {simplify(_a)}      [iguais pela definição: {_sol.check() == unsat}]")
    mo.vstack([bloco("\n".join(_linhas)), codigo(C.CFA.T, C.CFA.wp, C.CFA.wp_quant, C.CFA.sp, titulo="Ver o código de T, wp e sp")])
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 1.3 `stop` e `error`, e o transbordo

    * Para a segurança, `error` nunca é alcançado: $Q_{\mathit{error}}\equiv\bot$ (ou $P_{\mathit{error}}\to\bot$). Para a correção parcial, em `stop`
      tem de valer $\varphi\equiv r^2\le n<(r+1)^2$.
    * Transbordo em BitVec. Usamos `BVAddNoOverflow(s, t, False)` (soma sem sinal): é exato, mantém as variáveis em $w$ bits e não obriga a
      acrescentar bits. A alternativa de usar mais bits mudava o tipo das variáveis.
    * Transbordo em Int. É a condição explícita $s+t\ge2^w$ e as variáveis são naturais (cláusulas $\ge0$).
    * As outras operações não dão a volta antes do teste. Só a soma $s+t$ pode transbordar. Sob o invariante $t=2r+1$, $r+1<2^{w/2}$ (§3.4), $r+1$ e
      $t+2$ cabem em $w$ bits. A tabela abaixo prova-o, para vários $w$, com contas em $2w$ bits. A pós-condição $\varphi$ calcula-se com os quadrados
      em $2w+2$ bits, para ela própria não transbordar.
    """
    )
    return


@app.cell(hide_code=True)
def _(AN, mo, tabela):
    mo.md(tabela(["$w$", "$r+1\\ge2^w$ possível?", "$t+2\\ge2^w$ possível?"],
                 [[_w, AN.sem_volta(_w)["r+1"].replace("unsat", "não (unsat)"), AN.sem_volta(_w)["t+2"].replace("unsat", "não (unsat)")] for _w in (2, 4, 8, 16, 32)]))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 1.4 Execução de referência

    Uma simulação em Python puro serve de oráculo: tem o mesmo transbordo do enunciado. A caixa compara o resultado com `math.isqrt` para
    todos os $n<2^w$, $w\le12$, e confirma que o menor $n$ com erro é $(2^{w/2}-1)^2$:
    """
    )
    return


@app.cell(hide_code=True)
def _(C, bloco, codigo, math, mo, tabela):
    _l = []
    for _w in (2, 4, 6, 8, 10, 12):
        _ok = all(C.executar(_n, _w).r == math.isqrt(_n) for _n in range(1 << _w) if C.executar(_n, _w).resultado == "stop")
        _l.append([_w, _ok, C.menor_n_com_erro(_w), C.b_maximo(_w)])
    _e = C.executar(5, 4, guardar=True)
    mo.vstack(
        [
            mo.md(tabela(["$w$", "`r == isqrt(n)` sem overflow", "menor $n$ com erro", "$(2^{w/2}-1)^2$"], _l)),
            mo.md(f"Um exemplo, $w=4$ e $n=5$: resultado `{_e.resultado}`, $r={_e.r}$, estados $(r,s,t)$ à entrada de cada iteração: `{_e.estados}`."),
            codigo(C.executar),
        ]
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 2. Os dois sistemas de CHCs (alínea 2, R2)

    ### 2.1 Orientado às pós-condições: incógnitas $P_\ell$

    $P_\ell(X)$ é o conjunto de estados acessíveis à entrada de $\ell$, e $P_{\ell'}\equiv\bigvee_{(\ell,\ell')}\mathit{sw}_{\ell,\ell'}\wedge sp_\ell(P_\ell)$.
    Como CHCs, uma por ramo, com a guarda avaliada em $X'$ (depois do fluxo de $\ell$):

    $$\begin{aligned}
    \top &\to P_{\mathit{system}}(X)\\
    T_\ell(X,X')\wedge\mathit{sw}_{\ell,\ell'}(X')\wedge P_\ell(X) &\to P_{\ell'}(X')\qquad\text{(um por ramo)}\\
    P_{\mathit{stop}}(X)\wedge\neg\varphi(X) &\to\bot\\
    P_{\mathit{error}}(X) &\to\bot
    \end{aligned}$$

    ### 2.2 Orientado às pré-condições: incógnitas $Q_\ell$

    $Q_\ell(X)$ é o conjunto de estados acessíveis à saída de $\ell$, e $Q_\ell\equiv\bigwedge_{(\ell,\ell')}\mathit{sw}_{\ell,\ell'}\to wp_{\ell'}(Q_{\ell'})$.
    A guarda avalia-se em $X$ e a transição é a do destino:

    $$\begin{aligned}
    T_{\mathit{system}}(X,X') &\to Q_{\mathit{system}}(X')\\
    T_{\ell'}(X,X')\wedge\mathit{sw}_{\ell,\ell'}(X)\wedge Q_\ell(X) &\to Q_{\ell'}(X')\qquad\text{(um por ramo)}\\
    Q_{\mathit{stop}}(X)\wedge\neg\varphi(X) &\to\bot\\
    Q_{\mathit{error}}(X) &\to\bot
    \end{aligned}$$

    Os dois sistemas incluem a pós-condição em `stop` e a inacessibilidade de `error` (`pos_condicao=True`). Com `pos_condicao=False` fica só a
    segurança, o que é útil em Int, onde $\varphi$ não é linear.

    ### 2.3 Código

    `chcs_pos(cfa)` e `chcs_pre(cfa)` devolvem um objeto `CHCs` com as cláusulas como dados (uma `Regra` por CHC). `spacer(chcs, timeout)` resolve o sistema
    com o Spacer (`SolverFor("HORN")`) e devolve `sat` com um modelo (uma asserção por local), `unsat` ou `unknown`. `verifica_modelo` confirma, cláusula a cláusula,
    que o modelo as satisfaz.
    """
    )
    return


@app.cell(hide_code=True)
def _(C, codigo):
    codigo(C.chcs_pos, C.chcs_pre, C.spacer, C.verifica_modelo, titulo="Ver o código dos dois sistemas, do Spacer e da verificação do modelo")
    return


@app.cell(hide_code=True)
def _(C, bloco, mo, simplify):
    _c = C.CFA(2, modo="int")
    mo.vstack(
        [
            mo.md("As cláusulas de $P$ para $w=2$ em Int (a que o Spacer recebe):"),
            bloco(str(C.chcs_pos(_c, pos_condicao=False)) + "\n\n" + "\n".join(str(simplify(f)) for f in C.chcs_pos(_c, False).formulas()[:2])),
        ]
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 2.4 Resultados com o Spacer

    Para cada $w$ resolvemos os quatro sistemas (BitVec/Int $\times$ pós/pré) com $B=B_{\max}(w)$ (deve dar `safe`: o sistema tem modelo) e com
    $B=B_{\max}(w)+1$ (deve dar `unsafe`: não tem). Cada medição corre num processo à parte, com limite de 60 s, só com a segurança
    (`pos_condicao=False`). A tabela foi medida neste computador e guardada no notebook; a caixa abaixo volta a medir $w=2,4,6$.
    """
    )
    return


@app.cell(hide_code=True)
def _(C, mo, seg, tabela):
    # w, modo, orientação, pos_condicao, B = B_max + delta, veredicto, tempo (s), níveis do Spacer
    MEDIDAS = [
        (2, 'bv', 'pos', False, 0, 'safe', 0.0, None),
        (2, 'bv', 'pos', False, 1, 'unsafe', 0.0, None),
        (2, 'bv', 'pre', False, 0, 'safe', 0.0, None),
        (2, 'bv', 'pre', False, 1, 'unsafe', 0.0, None),
        (2, 'int', 'pos', False, 0, 'safe', 0.01, 1),
        (2, 'int', 'pos', False, 1, 'unsafe', 0.01, 1),
        (2, 'int', 'pre', False, 0, 'safe', 0.01, 1),
        (2, 'int', 'pre', False, 1, 'unsafe', 0.01, 1),
        (4, 'bv', 'pos', False, 0, 'safe', 0.47, None),
        (4, 'bv', 'pos', False, 1, 'unsafe', 0.54, None),
        (4, 'bv', 'pre', False, 0, 'safe', 0.43, None),
        (4, 'bv', 'pre', False, 1, 'unsafe', 0.58, None),
        (4, 'int', 'pos', False, 0, 'safe', 0.02, 3),
        (4, 'int', 'pos', False, 1, 'unsafe', 0.02, 3),
        (4, 'int', 'pre', False, 0, 'safe', 0.03, 3),
        (4, 'int', 'pre', False, 1, 'unsafe', 0.02, 3),
        (6, 'bv', 'pos', False, 0, 'timeout', 60.18, None),
        (6, 'bv', 'pos', False, 1, 'timeout', 60.16, None),
        (6, 'bv', 'pre', False, 0, 'timeout', 60.17, None),
        (6, 'bv', 'pre', False, 1, 'timeout', 60.17, None),
        (6, 'int', 'pos', False, 0, 'safe', 0.09, 8),
        (6, 'int', 'pos', False, 1, 'unsafe', 0.04, 7),
        (6, 'int', 'pre', False, 0, 'safe', 0.13, 8),
        (6, 'int', 'pre', False, 1, 'unsafe', 0.04, 7),
        (8, 'bv', 'pos', False, 0, 'timeout', 60.0, 19),
        (8, 'bv', 'pos', False, 1, 'unsafe', 15.18, 15),
        (8, 'bv', 'pre', False, 0, 'timeout', 60.0, 17),
        (8, 'bv', 'pre', False, 1, 'unsafe', 15.68, 15),
        (8, 'int', 'pos', False, 0, 'safe', 0.73, 15),
        (8, 'int', 'pos', False, 1, 'unsafe', 0.4, 15),
        (8, 'int', 'pre', False, 0, 'safe', 0.88, 16),
        (8, 'int', 'pre', False, 1, 'unsafe', 0.46, 15),
        (10, 'bv', 'pos', False, 0, 'timeout', 60.0, 15),
        (10, 'bv', 'pos', False, 1, 'timeout', 60.02, 15),
        (10, 'bv', 'pre', False, 0, 'timeout', 60.0, 15),
        (10, 'bv', 'pre', False, 1, 'timeout', 60.34, 15),
        (10, 'int', 'pos', False, 0, 'safe', 10.67, 32),
        (10, 'int', 'pos', False, 1, 'unsafe', 2.8, 27),
        (10, 'int', 'pre', False, 0, 'safe', 4.51, 31),
        (10, 'int', 'pre', False, 1, 'unsafe', 5.71, 31),
        (12, 'bv', 'pos', False, 0, 'timeout', 62.22, 9),
        (12, 'bv', 'pos', False, 1, 'timeout', 60.34, 9),
        (12, 'bv', 'pre', False, 0, 'timeout', 60.0, 10),
        (12, 'bv', 'pre', False, 1, 'timeout', 60.0, 9),
        (12, 'int', 'pos', False, 0, 'timeout', 60.0, 48),
        (12, 'int', 'pos', False, 1, 'unsafe', 56.85, 57),
        (12, 'int', 'pre', False, 0, 'timeout', 60.0, 57),
        (12, 'int', 'pre', False, 1, 'unsafe', 26.68, 51),
        (2, 'bv', 'pos', True, 0, 'safe', 0.0, None),
        (2, 'bv', 'pre', True, 0, 'safe', 0.0, None),
        (2, 'int', 'pos', True, 0, 'safe', 0.01, 1),
        (2, 'int', 'pre', True, 0, 'safe', 0.02, 2),
        (4, 'bv', 'pos', True, 0, 'safe', 0.5, None),
        (4, 'bv', 'pre', True, 0, 'safe', 0.46, None),
        (4, 'int', 'pos', True, 0, 'timeout', 60.0, 2),
        (4, 'int', 'pre', True, 0, 'timeout', 60.0, 2),
        (6, 'bv', 'pos', True, 0, 'safe', 38.79, 13),
        (6, 'bv', 'pre', True, 0, 'safe', 46.92, 14),
        (6, 'int', 'pos', True, 0, 'timeout', 60.01, 2),
        (6, 'int', 'pre', True, 0, 'timeout', 60.0, 2),
    ]
    _linhas = []
    for _w, _modo, _o, _pc, _d, _v, _t, _niv in MEDIDAS:
        _linhas.append([_w, {"bv": "BitVec", "int": "Int"}[_modo], {"pos": "pós ($P$)", "pre": "pré ($Q$)"}[_o], "sim" if _pc else "não",
                        f"{C.b_maximo(_w) + _d}" + (" (B_max)" if _d == 0 else " (B_max+1)"), _v, seg(_t), _niv if _niv is not None else "-"])
    mo.md(tabela(["$w$", "tipo", "orientação", "com $\\varphi$", "$B$", "veredicto", "tempo (s)", "níveis"], _linhas))
    return (MEDIDAS,)


@app.cell(hide_code=True)
def _(mo):
    refazer = mo.ui.switch(label="Repetir a medição neste computador, $w=2,4,6$ (cerca de 1 minuto)")
    refazer
    return (refazer,)


@app.cell(hide_code=True)
def _(M, mo, refazer, seg, tabela):
    if not refazer.value:
        _saida = mo.callout(mo.md("Interruptor desligado: a tabela acima é a medição guardada."), kind="neutral")
    else:
        _linhas = []
        for _w in (2, 4, 6):
            for _modo in ("bv", "int"):
                for _o in ("pos", "pre"):
                    for _d in (0, 1):
                        _r = M.medir_isolado(_w, _modo, _o, _d, 60)
                        _linhas.append([_w, _modo, _o, "B_max" + ("+1" if _d else ""), _r["veredicto"], seg(_r["segundos"]), _r.get("niveis", "-")])
        _saida = mo.md(tabela(["$w$", "tipo", "orientação", "$B$", "veredicto", "tempo (s)", "níveis"], _linhas))
    _saida
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 2.5 O que se vê, e os limites

    * Quando o Spacer responde, acerta sempre: `safe` (o sistema tem modelo) com $B_{\max}$ e `unsafe` com $B_{\max}+1$. As respostas `unsafe` são, em geral, mais rápidas
      (encontra-se um traço, em vez de um invariante).
    * Int (só segurança). Responde nas quatro combinações até $w=10$ (com $B_{\max}$: 10,7 s no sistema $P$ e 4,5 s no $Q$ em $w=10$). Em $w=12$ a resposta `safe` já não chega em 60 s,
      e a `unsafe` demora 27 s ($Q$) e 57 s ($P$). Os níveis do Spacer duplicam de dois em dois bits (3, 8, 15, 32 para $w=4,6,8,10$): acompanham o número de iterações do ciclo, $2^{w/2}$,
      porque o Spacer só descobre o invariante $s=(r+1)^2$ desenrolando o ciclo.
    * BitVec (só segurança). É muito pior: responde até $w=4$ (cerca de 0,5 s) e já em $w=6$ nenhuma das quatro combinações responde em 60 s. Em $w=8$ só a `unsafe` responde (15 s).
      Os vetores de bits obrigam o Spacer a raciocinar bit a bit sobre somas modulares.
    * Com a pós-condição $\varphi$ (que tem os quadrados $r^2$ e $(r+1)^2$): em BitVec responde até $w=6$ (39 s e 47 s em $w=6$), em Int só em $w=2$. Com $w=4$ ou $6$ em Int
      o Spacer esgota os 60 s nos dois sistemas: o invariante $s=(r+1)^2$ não é linear e o Spacer não o encontra. É o limite que o enunciado antecipa.
    * Entre $P$ (pós-condições) e $Q$ (pré-condições) não há um vencedor claro: no Int $Q$ é mais rápido a provar $w=10$ e $P$ a achar o erro.

    ### 2.6 Os modelos do Spacer são mesmo modelos

    Para $w=4$ pedimos o modelo de cada sistema e confirmamos, cláusula a cláusula, que satisfaz todas as CHCs (a cláusula, com os predicados trocados pelo
    modelo, tem a negação insatisfazível). Em seguida verificamos o que o modelo diz por enumeração: contém todos os estados que a execução visita em `while`.
    """
    )
    return


@app.cell(hide_code=True)
def _(C, Solver, bloco, mo, tabela, unsat):
    _l = []
    _mod = {}
    for _modo in ("int", "bv"):
        for _nome, _f in (("pós ($P$)", C.chcs_pos), ("pré ($Q$)", C.chcs_pre)):
            _c = C.CFA(4, modo=_modo)
            _ch = _f(_c, pos_condicao=(_modo == "bv"))
            _r = C.spacer(_ch, 60_000)
            if _r["resultado"] == "sat":
                _v = C.verifica_modelo(_ch, _r["modelo"])
                _l.append([{"int": "Int", "bv": "BitVec"}[_modo], _nome, "sim" if _modo == "bv" else "não", "sat", f"{sum(_v.values())}/{len(_v)}"])
                _mod[(_modo, _nome)] = (_c, _r["modelo"])
            else:
                _l.append([{"int": "Int", "bv": "BitVec"}[_modo], _nome, "sim" if _modo == "bv" else "não", _r["resultado"], "-"])
    # enumeração: o modelo P_while (Int, pós) contém os estados visitados em while
    _c, _m = _mod[("int", "pós ($P$)")]
    _n, _r_, _s, _t = _c.X
    _ok = True
    for _nn in range(C.b_maximo(4)):
        for (_rr, _ss, _tt) in C.executar(_nn, 4, guardar=True).estados:
            _sol = Solver()
            _sol.add(_n == _nn, _r_ == _rr, _s == _ss, _t == _tt, _m["while"])
            if _sol.check() == unsat:
                _ok = False
    mo.vstack(
        [
            mo.md(tabela(["tipo", "orientação", "com $\\varphi$", "resultado", "CHCs satisfeitas"], _l)),
            mo.md("Modelo de $P_{\\mathit{while}}$ ($w=4$, Int, só segurança):"),
            bloco(str(_m["while"])),
            mo.md(f"Contém todos os estados visitados em `while` por todos os $n<{C.b_maximo(4)}$: {_ok}."),
        ]
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 3. O maior $B$ sem erro (alínea 3, R3)

    ### 3.1 Resposta

    $$\mathtt{B\_max}(w)=\left(2^{w/2}-1\right)^2$$

    Com $K=2^{w/2}$ (portanto $K^2=2^w$): o erro é $s+t\ge K^2$ na iteração em que se faz $r\to r+1$. Nessa altura $s=(r+1)^2$,
    $t=2r+1$ e a soma é $s+t+2=(r+2)^2$. Há transbordo quando $(r+2)^2\ge K^2$, isto é, $r+2\ge K$. Para chegar a essa iteração é preciso
    $s\le n$, isto é, $(r+1)^2\le n$. O primeiro $n$ que o permite com $r+2=K$ é $n=(K-1)^2$. Logo:

    * se $n<(K-1)^2$ nenhuma iteração transborda (seguro com $B=(K-1)^2$);
    * se $n=(K-1)^2$ a iteração $r=K-2$ entra no ciclo ($s=(K-1)^2\le n$) e dá $s+t'=K^2$: erro (inseguro com $B=(K-1)^2+1$).

    ### 3.2 Confirmação por força bruta

    O menor $n$ que dá erro, procurado por execução, coincide com a fórmula (e todos os $n$ abaixo dele dão `stop`):
    """
    )
    return


@app.cell(hide_code=True)
def _(AN, C, mo, tabela):
    _l = []
    for _w in (2, 4, 6, 8, 10, 12):
        _l.append([_w, 2 ** (_w // 2), C.B_max(_w), AN.maior_B_forca_bruta(_w), AN.maior_B_forca_bruta(_w) == C.B_max(_w)])
    mo.md(tabela(["$w$", "$K=2^{w/2}$", "`B_max(w)`", "menor $n$ com erro", "igual"], _l))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 3.3 Procura de $B_{\max}$ com o Spacer

    A segurança é monótona em $B$ (se $B$ é seguro, qualquer $B'<B$ também), por isso o maior $B$ seguro acha-se por pesquisa binária,
    uma chamada ao Spacer por passo. Usamos o sistema $Q$ (pré-condições), em Int, só com a segurança, que é a combinação mais rápida na §2.4.
    """
    )
    return


@app.cell(hide_code=True)
def _(AN, C, codigo, mo, seg, tabela):
    _l = []
    for _w in (2, 4, 6, 8):
        _r = AN.maior_B_spacer(_w)
        _l.append([_w, _r["B"], C.B_max(_w), _r["B"] == C.B_max(_w), _r["chamadas"], seg(_r["segundos"])])
    mo.vstack(
        [
            mo.md(tabela(["$w$", "$B$ do Spacer", "`B_max(w)`", "igual", "chamadas", "tempo (s)"], _l)),
            codigo(AN.maior_B_spacer, AN.seguro_spacer),
        ]
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 3.4 Segurança para $B_{\max}$ com um invariante indutivo

    O Spacer fecha com $w$ pequeno, mas para $w$ grande preferimos uma prova que não procure o invariante. Sobre o SFOTS do ciclo
    (`pc` $\in\{\mathtt{DO},\mathtt{STOP},\mathtt{ERROR}\}$, uma transição por iteração, em BitVec), o invariante à mão é

    $$\mathit{Inv}\equiv n<B\ \wedge\ \Big(\ \mathit{pc}=\mathtt{DO}\wedge s=(r{+}1)^2\wedge t=2r{+}1\wedge r{+}1<K\wedge r^2\le n\ \ \vee\ \ \mathit{pc}=\mathtt{STOP}\wedge r^2\le n<(r{+}1)^2\ \Big)$$

    (com `ERROR` excluído). As condições a provar, todas `unsat` com $B=B_{\max}$, são $\mathit{I}\wedge\neg\mathit{Inv}$, $\mathit{Inv}\wedge T\wedge\neg\mathit{Inv}'$ e
    $\mathit{Inv}\wedge E$. O erro fica excluído no passo: se $s\le n<(K-1)^2$ então $r+2<K$, e $s+t+2=(r+2)^2<K^2$.
    Os quadrados fazem-se em $2w$ bits. Com $B_{\max}+1$ o passo falha (o invariante já não é indutivo):
    """
    )
    return


@app.cell(hide_code=True)
def _(AN, C, codigo, mo, seg, tabela, time):
    _l = []
    for _w in (2, 4, 6, 8, 12, 16):
        _t0 = time.perf_counter()
        _a = AN.prova_inductiva(_w)
        _t1 = time.perf_counter() - _t0
        _b = AN.prova_inductiva(_w, C.B_max(_w) + 1)
        _l.append([_w, C.B_max(_w), _a["inicial"], _a["indutivo"], _a["seguro"], seg(_t1), _b["indutivo"]])
    mo.vstack(
        [
            mo.md(tabela(["$w$", "$B_{\\max}$", "$I\\wedge\\neg Inv$", "passo", "$Inv\\wedge E$", "tempo (s)", "passo com $B_{\\max}+1$"], _l)
                  + "\nOs tempos crescem depressa com $w$ por causa dos produtos em $2w$ bits ($w=24$ demora cerca de 25 s). É esse custo que limita esta prova a $w$ concretos; a prova da §3.5 não tem o limite."),
            codigo(AN.inv_manual, AN.prova_inductiva, titulo="Ver o código do invariante e da prova"),
        ]
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 3.5 A prova para todo o $w$

    Para não depender de um $w$ concreto, repete-se a prova em inteiros com $K$ uma variável inteira $\ge2$ (o $K=2^{w/2}$ de cima) e $B=(K-1)^2$.
    O Z3 prova as condições de uma vez, sem enumerar $w$:
    """
    )
    return


@app.cell(hide_code=True)
def _(AN, codigo, mo, tabela):
    _r = AN.prova_simbolica()
    mo.vstack(
        [
            mo.md(tabela(["condição", "resultado", "o que significa"],
                         [["inicial", _r["inicial"], "$I\\to\\mathit{Inv}$"],
                          ["preservado", _r["preservado"], "$\\mathit{Inv}\\wedge$ iteração sem transbordo $\\to\\mathit{Inv}'$"],
                          ["sem transbordo", _r["sem_overflow"], "$\\mathit{Inv}\\wedge s\\le n\\to\\neg\\mathit{ov}$ (o erro é inacessível)"],
                          ["$n=B$ entra no ciclo", _r["tem_ciclo_B+1"], "com $B+1$ o valor $n=(K-1)^2$ é permitido (`sat`)"]])),
            codigo(AN.prova_simbolica),
            mo.md("Isto vale para todo o $K\\ge2$, isto é, para todo o $w$ par. A prova é sobre inteiros, onde os quadrados não transbordam; a ligação com o BitVec faz-se na §3.4, onde os quadrados estão em $2w$ bits."),
        ]
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 3.6 Insegurança para $B_{\max}+1$

    Com $B=B_{\max}+1$ o programa aceita $n=B_{\max}=(K-1)^2$ e transborda. Obtemos o traço de duas maneiras e validamos ambos no CFA com `valida_traco_cfa`
    (começa em `system`, cada passo é um ramo do CFA com $T_\ell(X,X')$ e a guarda $\mathit{sw}(X')$ verdadeiras, e acaba em `error`):

    * `traco_cfa`: BMC sobre o CFA (o traço mais curto, procurado pelo Z3);
    * `traco_por_execucao`: o CFA é determinista, por isso a execução com $n=B_{\max}$ dá o traço (serve para $w$ grande).
    """
    )
    return


@app.cell(hide_code=True)
def _(AN, C, codigo, mo, tabela):
    _l = []
    for _w in (2, 4, 6, 8):
        _c = C.CFA(_w, C.B_max(_w) + 1)
        _t = C.traco_cfa(_c)
        _t2 = C.traco_por_execucao(_c, C.B_max(_w))
        _s = AN.testemunho(_w)
        _l.append([_w, _c.B, _t[1][1][0], len(_t) - 1, C.valida_traco_cfa(_c, _t), C.valida_traco_cfa(_c, _t2), _s["passos"], 2 ** (_w // 2) - 1])
    _c4 = C.CFA(4, C.B_max(4) + 1)
    _t4 = C.traco_cfa(_c4)
    mo.vstack(
        [
            mo.md(tabela(["$w$", "$B=B_{\\max}+1$", "$n$ do BMC", "passos no CFA", "traço BMC válido", "traço por execução válido", "iterações no SFOTS", "$K-1$"], _l)),
            mo.md("O traço completo no CFA para $w=4$ ($B=10$, $n=9$); cada linha é o local e o estado $(n,r,s,t)$ à entrada:\n\n"
                  + tabela(["passo", "local", "n", "r", "s", "t"], [[i, l, *x] for i, (l, x) in enumerate(_t4)])),
            codigo(C.traco_cfa, C.valida_traco_cfa, titulo="Ver o código do traço e da validação"),
        ]
    )
    return


@app.cell(hide_code=True)
def _(AN, mo, tabela):
    _linhas = []
    for _w in (8, 16, 32, 64):
        _e = AN.escala(_w)
        _p = _e["prova"]
        _ok = all(_p[k] == "unsat" for k in ("inicial", "preservado", "sem_overflow")) and _p["tem_ciclo_B+1"] == "sat"
        _fronteira = (f"$n=B-1$: $r={_e['n=B-1'][0]}$; $n=B$: {_e['n=B'][0]} ao fim de {_e['n=B'][1]} iterações"
                      if "n=B" in _e else "fórmula fechada (abaixo)")
        _linhas.append([_w, f"$(2^{{{_w // 2}}}-1)^2={_e['B_max']}$", "sim" if _ok else "não", _fronteira])
    mo.md(
        "### 3.7 [EXTRA] Escala, $w=32$ e $w=64$ (bónus \"escala\")\n\n"
        "A prova simbólica da §3.5 vale para todo o $w$, mas aqui instanciamo-la com $K=2^{w/2}$ concreto para ver que o Z3 a fecha também "
        "com números de 32 e 64 bits: a condição inicial, a preservação do invariante e a ausência de transbordo dão `unsat`, e com $n=B$ o ciclo "
        "é de facto entrado (`sat`).\n\n"
        + tabela(["$w$", "$B_{\\max}$", "provas fecham", "fronteira"], _linhas)
        + "\nPara $w=32$ a execução direta confirma a fronteira: com $B_{\\max}-1$ o programa acaba sem erro e com $B_{\\max}$ transborda na "
        "iteração $K-1=65535$. Para $w=64$ não se executa (seriam $2^{32}$ iterações), mas o que se passa é o mesmo por fórmula: com $n=B$ "
        "o estado depois de $j$ iterações é $(r,s,t)=(j,(j+1)^2,2j+1)$, o ciclo continua enquanto $(j+1)^2\\le(K-1)^2$, isto é, $j\\le K-2$, e "
        "na iteração $j=K-2$ a soma dá $s+t=(K-1)^2+2K-1=K^2$, que já não cabe.\n\n"
        "O que limita cada abordagem: o Spacer em BitVec não passa de $w=4$ e em Int de $w=10$ (§2.5), porque tem de descobrir um invariante "
        "com produtos. A prova indutiva em BitVec precisa de produtos em $2w$ bits e já custa 27 s para $w=24$ (o $w=32$ não acabou em 5 minutos). "
        "A prova em Int com o invariante escrito à mão não sofre disto, porque os produtos são entre inteiros sem tamanho fixo, e é a que escala."
    )
    return


@app.cell(hide_code=True)
def _(AN, mo, tabela):
    _linhas = []
    for _w in range(2, 13, 2):
        _linhas.append([_w, f"$[-2^{{{_w - 1}}},2^{{{_w - 1}}}-1]$", AN.B_max_com_sinal(_w), AN.menor_n_com_overflow(_w, True),
                        AN.maior_B_formula(_w), AN.menor_n_com_overflow(_w)])
    mo.md(
        "### 3.8 [EXTRA] Inteiros com sinal em complemento para dois (bónus \"variante com sinal\")\n\n"
        "Com sinal, as variáveis de $w$ bits vão de $-2^{w-1}$ a $2^{w-1}-1$ e o transbordo é $s+t>2^{w-1}-1$. O raciocínio da §3.1 não muda, só "
        "o teto: o ciclo faz $m=\\lfloor\\sqrt n\\rfloor$ iterações e a última produz $s=(m+1)^2$, que tem de caber, ou seja $(m+1)^2\\le2^{w-1}-1$. "
        "Daí $m\\le\\lfloor\\sqrt{2^{w-1}-1}\\rfloor-1$ e\n\n"
        "$$B_{\\max}^{\\text{sinal}}(w)=\\left\\lfloor\\sqrt{2^{w-1}-1}\\right\\rfloor^2 .$$\n\n"
        "A tabela compara a fórmula com o menor $n$ que transborda numa execução que verifica todas as operações ($r+1$, $t+2$ e $s+t$), "
        "e põe ao lado o caso sem sinal da §3.2.\n\n"
        + tabela(["$w$", "intervalo com sinal", "$B_{\\max}^{\\text{sinal}}$ (fórmula)", "menor $n$ que transborda (com sinal)",
                  "$B_{\\max}$ sem sinal", "menor $n$ que transborda (sem sinal)"], _linhas)
        + "\nO que muda: perde-se um bit de capacidade, e com ele metade do expoente. Sem sinal $B_{\\max}\\approx2^w$, com sinal $B_{\\max}\\approx2^{w-1}$. "
        "Além disso $w$ deixa de ter de ser par: com $w$ ímpar a raiz de $2^{w-1}-1$ ainda se faz sem problema. O que não fizemos foi repetir "
        "as provas do Spacer e do invariante indutivo com sinal. A fórmula está confirmada por execução para todo o $n$ até $w=12$, o que "
        "para um domínio finito é uma verificação exaustiva, mas não é uma prova para todo o $w$."
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 4. Terminação (alínea 4, R4)

    O programa termina sempre, com qualquer $B$: ou chega a `stop` ou chega a `error`. O que se tem de excluir é um ciclo infinito, que só poderia acontecer se $s\le n$ para sempre.
    A terminação não depende da segurança, por isso o sistema da terminação não leva a regra "`error` é inacessível" do sistema $P$ e é provado também com $B>B_{\max}$.

    ### 4.1 Ranking em CHCs

    A função de ranking é $\rho(X)=n-s$. Tem de verificar, em todo o estado acessível de `while` onde a guarda $s\le n$ é verdadeira:

    * $\rho(X)\ge0$ (limitada por baixo, e imediato, porque $s\le n$);
    * $\rho(X')<\rho(X)$ depois de uma iteração, isto é, quando se volta a `while`.

    Isto garante a terminação porque $\rho$ toma valores em $\mathbb N$ enquanto o ciclo continua, e uma sequência estritamente decrescente de naturais é finita:
    não pode haver uma execução com infinitas iterações. A iteração que dá transbordo vai para `error` e o programa pára aí, por isso só se exige a descida nas iterações que voltam a `while`.

    A verificação reaproveita o sistema $P$ (o invariante de `while`) e acrescenta predicados $K_\ell(X_0,X)$ que acompanham o estado $X_0$ à entrada da iteração
    até voltar a `while`:

    $$\begin{aligned}
    P_{\mathit{while}}(X_0)\wedge s_0\le n_0 &\to K_{\mathit{inc}}(X_0,X_0)\\
    K_{\mathit{inc}}(X_0,X)\wedge T_{\mathit{inc}}(X,X')\wedge\neg\mathit{ov}(s',t') &\to K_{\mathit{add}}(X_0,X')\\
    K_{\mathit{add}}(X_0,X)\wedge T_{\mathit{add}}(X,X') &\to K_{\mathit{while}}(X_0,X')\\
    K_{\mathit{while}}(X_0,X)\wedge\neg\big(\rho(X_0)\ge0\wedge\rho(X)<\rho(X_0)\big) &\to\bot
    \end{aligned}$$

    O Spacer devolve `sat` (o sistema tem modelo) se e só se o ranking cumpre as duas condições. Em BitVec, $\rho$ calcula-se em $w+2$ bits com sinal para não haver transbordo na subtração.
    Como controlo, com um ranking errado ($\rho=s-n$, que cresce) o sistema não tem modelo.
    """
    )
    return


@app.cell(hide_code=True)
def _(AN, C, codigo, mo, seg, tabela):
    _l = []
    for _w in (2, 4, 6, 8):
        for _modo in ("bv", "int"):
            _r = AN.terminacao_ranking(_w, modo=_modo, timeout_s=30)
            _ctrl = "-"
            if _modo == "int":
                _ctrl = C.spacer(C.chcs_terminacao(C.CFA(_w, None, "int"), lambda n, s: s - n), 30_000)["resultado"]
            _l.append([_w, {"bv": "BitVec", "int": "Int"}[_modo], _r["resultado"], seg(_r["segundos"]), _ctrl])
    _l2 = []
    for _B in (C.B_max(4), C.B_max(4) + 1, 2 ** 4):
        _linha = [_B]
        for _modo in ("bv", "int"):
            _linha.append(AN.terminacao_ranking(4, _B, _modo, timeout_s=30)["resultado"])
        _l2.append(_linha)
    mo.vstack(
        [
            mo.md("$B=B_{\\max}$. `sat` quer dizer que o ranking $n-s$ desce sempre e é limitado por baixo; o controlo (ranking errado) tem de dar `unsat`:\n\n"
                  + tabela(["$w$", "tipo", "ranking $n-s$", "tempo (s)", "controlo ($s-n$)"], _l)
                  + "\nO Spacer prova o ranking em todos os $w$ da tabela, em Int e em BitVec (em BitVec o pior caso, $w=8$, leva poucos segundos neste computador). É bem mais fácil do que o sistema da segurança da §2.4, onde o BitVec não passa de $w=4$: aqui não se pede ao Spacer que prove que `error` é inacessível, e é aí que entram os quadrados."),
            mo.md("A terminação não depende da segurança. Para $w=4$ ($B_{\\max}=9$) o mesmo sistema dá `sat` com $B_{\\max}$, com $B_{\\max}+1$ e com $B=2^w$ "
                  "(onde há execuções que acabam em `error`):\n\n"
                  + tabela(["$B$", "BitVec", "Int"], _l2)),
            codigo(C.chcs_terminacao, C.Raiz.rank_ok),
        ]
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 4.2 Look-aheads

    O método do Capítulo 3 prova $\Sigma\models F\,\mathit{parado}$ com uma medida $R$ e o predicado de dois estados

    $$P^*(s,s')\equiv(\neg\mathit{parado}(s)\to R(s')<R(s))\ \wedge\ (\mathit{parado}(s)\to s'=s)$$

    A medida do programa é $R=0$ se parou ($\mathit{pc}\ne\mathtt{DO}$), $R=1$ se vai parar já ($s>n$) e $R=n-s+2$ se vai iterar. As condições, todas `unsat`:

    1. `parado` é indutivo (depois de parar continua parado: `STOP` e `ERROR` são sumidouros);
    2. $T$ é total (todo o estado tem sucessor, para os traços serem infinitos);
    3. $P^*$ é indutivo (com três clones $X,Y,Z$);
    4. $P^*$ vale no estado inicial e no seguinte.

    A condição 3 precisa de um reforço: sem o invariante $t=2r+1$, $r+1<K$ o valor de $t$ poderia ser qualquer e $t+2$ poderia dar a volta e deixar a medida
    sem descer. O reforço usa-se como hipótese em $X$ e confirma-se que é inicial e indutivo (duas colunas a mais na tabela). Sem ele a condição 3 é `sat`.
    """
    )
    return


@app.cell(hide_code=True)
def _(AN, And, C, Not, Solver, codigo, mo, tabela):
    _l = []
    for _w in (2, 4, 6, 8):
        _r = AN.terminacao_lookahead(_w)
        _l.append([_w] + [_r[k] for k in ("parado_indutivo", "T_total", "inv_inicial", "inv_indutivo", "Pestrela_indutivo", "Pestrela_inicial")])
    _sf = C.RaizSFOTS(4)
    _X, _Y, _Z = _sf.estado("X"), _sf.estado("Y"), _sf.estado("Z")
    _Ps = AN.p_estrela(_sf)
    _s = Solver()
    _s.add(_Ps(_X, _Y), _sf.trans(_X, _Y), _sf.trans(_Y, _Z), Not(_Ps(_Y, _Z)))
    _sem = str(_s.check())
    mo.vstack(
        [
            mo.md(tabela(["$w$", "1 parado", "2 $T$ total", "inv inicial", "inv indutivo", "3 $P^*$ indutivo (com Inv)", "4 $P^*$ inicial"], _l)
                  + f"\nControlo: sem o invariante, a condição 3 dá `{_sem}` para $w=4$, por isso o reforço é mesmo necessário."),
            codigo(AN.p_estrela, AN.terminacao_lookahead, C.RaizSFOTS.medida),
        ]
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    As duas provas dizem o mesmo por caminhos diferentes. O ranking é uma cláusula a mais sobre o sistema $P$ e a prova é feita pelo Spacer, mas só olha para cada iteração. O look-ahead trabalha sobre o SFOTS completo,
    com `STOP` e `ERROR` como sumidouros, e inclui a totalidade de $T$. O erro de transbordo conta como terminar (o programa fica em `ERROR`), tal como no enunciado.

    ---
    ## 5. Testes

    Os testes estão em `test_raiz.py` e correm com `pytest` dentro desta pasta (a `pytest.ini` deixa de fora os mais lentos, marcados `slow`).

    | tipo | o que se verifica |
    |---|---|
    | oráculo | o programa em Python dá `math.isqrt(n)` quando não há erro, para todo $n<2^w$ ($w\le12$); o menor $n$ com erro é $(2^{w/2}-1)^2$ |
    | CFA | arestas, sucessores e antecessores; $wp$ por substituição igual à definição $\forall X'$ em todos os locais; $wp_{\mathit{system}}$ com o `assume` e o `INPUT` quantificado, igual à definição para $Q$ que depende de $n$; $sp$ de `add` |
    | CHCs | os dois sistemas ($P$ e $Q$) em BitVec e Int: `sat` com $B_{\max}$ e `unsat` com $B_{\max}+1$; o modelo satisfaz cada CHC; a pós-condição é mesmo verificada (uma falsa dá `unsat`); `verifica_modelo` recusa um modelo errado |
    | traços | o traço com $B_{\max}+1$ (BMC e por execução) é válido no CFA e acaba em `error`; um traço adulterado é recusado; com $B_{\max}$ não há traço |
    | $B_{\max}$ | pesquisa binária com o Spacer; força bruta; prova indutiva ($w$ até 16); prova simbólica; as outras operações não dão a volta |
    | terminação | ranking em BitVec e Int, também com $B>B_{\max}$; um ranking errado falha; as quatro condições do look-ahead; o look-ahead falha sem invariante |
    | lentos | BitVec pós com $w=6$; prova indutiva com $w=24$; Int pré com $w=8$; o limite de Int com $\varphi$ |
    """
    )
    return


@app.cell(hide_code=True)
def _(mo):
    correr_testes = mo.ui.switch(label="Correr os testes rápidos agora (cerca de 40 s)")
    correr_testes
    return (correr_testes,)


@app.cell(hide_code=True)
def _(Path, correr_testes, importlib, mo, subprocess, sys):
    if not correr_testes.value:
        _saida = mo.callout(mo.md("Interruptor desligado. Para correr: `pytest` nesta pasta."), kind="neutral")
    elif importlib.util.find_spec("pytest") is None:
        _saida = mo.callout(mo.md("O `pytest` não está instalado neste ambiente. Instala-o (`pip install pytest`) e corre `pytest` nesta pasta."), kind="warn")
    else:
        _p = subprocess.run([sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider"],
                            cwd=Path(__file__).parent, capture_output=True, text=True, timeout=900)
        _ok = _p.returncode == 0
        _saida = mo.vstack(
            [
                mo.md("```text\n" + (_p.stdout + _p.stderr).strip()[-2500:] + "\n```"),
                mo.callout(mo.md("Todos os testes passam." if _ok else "Há testes a falhar (ver acima)."), kind="success" if _ok else "danger"),
            ]
        )
    _saida
    return


@app.cell(hide_code=True)
def _(mo, tabela):
    mo.md(
        "---\n## 6. Conclusões\n\n"
        + tabela(
            ["Alínea", "Resultado", "Técnica"],
            [
                ["1", "CFA com locais `system`, `while`, `inc`, `add`, `stop`, `error`; $T_\\ell$ por local, $wp$ por substituição e $sp$ com variáveis novas", "CFA, transformadores de predicados"],
                ["2", "Dois sistemas de CHCs ($P$ e $Q$); o Spacer decide-os em BitVec e Int para $w$ pequeno e os modelos satisfazem cada CHC. Com a pós-condição em Int o Spacer não termina (quadrados)", "CHCs, Spacer"],
                ["3", "$B_{\\max}(w)=(2^{w/2}-1)^2$; seguro com $B_{\\max}$ (Spacer, invariante indutivo para $w$ concretos, prova simbólica para todo o $w$); inseguro com $B_{\\max}+1$, com traço de $K-1$ iterações validado no CFA", "CHCs, invariante indutivo, BMC no CFA"],
                ["4", "O programa termina: ranking $n-s$ em CHCs e as condições do look-ahead", "ranking, look-aheads"],
            ],
        )
        + "\nLimitações:\n\n"
        "* Os resultados do Spacer são para $w$ pequeno: em Int a segurança responde até $w=10$ e em BitVec só até $w=4$ (com a pós-condição, BitVec até $w=6$ e Int só $w=2$). Para $w$ maior usámos o invariante à mão (§3.4) e a prova simbólica (§3.5).\n"
        "* A prova simbólica é em inteiros; a ponte para BitVec é a prova indutiva da §3.4, que correu para $w$ concretos (até 24 nos testes lentos) e não para todos.\n"
        "* O $w=32$ e $w=64$ (extensão opcional) foram feitos na prova em Int (§3.7). Em BitVec ficam fora do alcance: a prova indutiva com produtos em $2w$ bits custa 27 s para $w=24$ e não acabou em 5 minutos para $w=32$, e o Spacer não responde antes de $w=12$.\n"
        "* A variante com sinal (§3.8) tem fórmula confirmada por execução exaustiva até $w=12$, mas não repetimos as provas do Spacer com sinal."
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 7. Uso de ferramentas LLM

    Usámos o Claude (Anthropic) para nos ajudar na realização do projeto, e para esclarecer os conceitos do Capítulo 4
    (CFA, predicados $wp$ e $sp$, CHCs, look-aheads). O código foi corrido e testado (§5), e os resultados que o notebook mostra são calculados pelo
    Z3 quando se executa, com a exceção da tabela de medições da §2.4, que está assinalada como guardada.

    A conversa com o Claude onde esclarecemos dúvidas deste exercício está em
    [https://claude.ai/share/06340176-838f-4ab5-a635-148d791f88e0](https://claude.ai/share/06340176-838f-4ab5-a635-148d791f88e0).
    """
    )
    return


if __name__ == "__main__":
    app.run()
