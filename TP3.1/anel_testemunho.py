# /// script
# requires-python = ">=3.13"
# dependencies = ["marimo", "z3-solver", "pytest"]
# ///

import marimo

__generated_with = "0.20.0"
app = marimo.App(width="medium")


@app.cell(hide_code=True)
def _():
    import importlib.util
    import inspect
    import subprocess
    import sys
    import textwrap
    import time
    from pathlib import Path

    import marimo as mo

    import anel_sfots as A
    import chc as H
    import comparacao as K
    import interp as I
    import pdr as P
    import pdr_anel as PA
    import pdr_prof as PP
    import variantes as V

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

    return A, H, I, K, P, PA, PP, Path, V, bloco, codigo, importlib, mo, seg, subprocess, sys, tabela, time


@app.cell(hide_code=True)
def _(mo, tabela):
    mo.md(
        r"""
    # TP3 · Exercício 1: exclusão mútua num anel com testemunho

    PDR, interpolantes e invariantes com CHCs, e Spacer

    Lógica Computacional 2026/27 · Licenciatura em Ciências da Computação · Universidade do Minho

    Grupo 21: Gonçalo Pereira (111783) e David Mimoso (111115)

    ---

    ## Resumo

    Modelámos o anel como um SFOTS proposicional em Z3, parametrizado pelo número de processos $N$, e queremos provar que
    dois processos nunca estão ao mesmo tempo na secção crítica. A $k$-indução do TP2 não chega: para $N\ge 3$ falha para
    todos os $k$ que experimentámos, e vemos porquê (há um ciclo de estados inacessíveis em que dois testemunhos andam
    à roda). A segurança prova-se com dois algoritmos, o PDR e o dos interpolantes e invariantes (com os interpolantes
    calculados por CHCs). Em ambos tiramos o invariante indutivo e confirmamo-lo por dois caminhos independentes. Na variante
    em que um processo pode regenerar o testemunho os dois algoritmos detetam o erro e o BMC dá o traço mais curto. No fim
    comparamos tempos, iterações e tamanho do invariante com o Spacer, de $N=2$ a $N=16$.

    ## Correspondência com o enunciado
    """
    )
    return


@app.cell(hide_code=True)
def _(mo, tabela):
    mo.md(
        tabela(
            ["Enunciado", "O que se pede", "Onde está"],
            [
                ["1", "SFOTS proposicional em Z3, parametrizado por $N$", "§1"],
                ["2", "A $k$-indução do TP2 falha para $k$ pequeno: contra-exemplo ao passo indutivo e porque não é acessível", "§2"],
                ["3", "Segurança com o PDR e com interpolantes e invariantes (interpolantes por CHCs); extrair o invariante e verificá-lo de forma independente", "§3"],
                ["4", "Variante com regeneração do testemunho: ambos os algoritmos detetam a insegurança; traço de erro com BMC", "§4"],
                ["5", "Comparar PDR, interpolantes e invariantes e Spacer para $N$ crescente: tempo, iterações, dimensão do invariante", "§5"],
                ["Regras gerais", "Testes de correção, eficiência e escala", "§6"],
                ["Nomes", "`anel`, `k_inducao`, `itp_mc`, `e_invariante`, `bmc`: ver a tabela a seguir", "-"],
                ["Regras gerais", "Diálogo com ferramentas LLM", "§8"],
            ],
        )
        + "\nNomes do enunciado e onde estão no código:\n\n"
        + tabela(
            ["enunciado", "código", "ficheiro"],
            [
                ["`anel(N, regenera)` (R1)", "`anel` (a classe `Anel`: `estado`, `init`, `erro`, `trans`, `ramos`)", "`anel_sfots.py`"],
                ["`k_inducao(S, k)` (R2)", "`k_inducao(sf, k)`: caso base, passo e contra-exemplo", "`anel_sfots.py`"],
                ["PDR (R3)", "`PDR` do `pdr_lia.py`, sem alterações, ligado por `pdr_professor` e `TraducaoAnel`", "`pdr_prof.py`, `pdr_anel.py`"],
                ["`itp_mc(S, ...)` (R3)", "`itp_mc` (`Interpolantes`: rotina do majorante incluída)", "`interp.py`"],
                ["`interpolate` (R3)", "`interpolate` (`interpolante`: CHCs resolvidas pelo Spacer)", "`chc.py`"],
                ["`e_invariante(S, inv)` (R3)", "`e_invariante` (`verificar_invariante`): 3 pedidos `unsat`", "`anel_sfots.py`"],
                ["`bmc(S, K)` (R4)", "`bmc(sf, K)`: traço mais curto com a regra e o processo de cada passo", "`anel_sfots.py`"],
                ["comparação (R5)", "`correr`, `tabela` (cada algoritmo num processo à parte)", "`comparacao.py`"],
            ],
        )
        + "\nO PDR do professor (`pdr_lia.py`, repositório LC) é um notebook marimo, por isso `pdr_prof.py` lê o ficheiro e executa as definições "
        "dele sem as alterar (não é uma reimplementação). `pdr.py` é um PDR booleano nosso, que fica como extra na §3.1. Os testes estão em `test_anel.py`. "
        "O notebook mostra os excertos relevantes e corre as experiências; os algoritmos que usam o Spacer correm num processo "
        "à parte para não levarem o notebook consigo se o Z3 falhar."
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
                ["Invariante à mão: escrever um invariante indutivo, mostrar que é indutivo e compará-lo com os dos algoritmos", "sim", "§2.3 [EXTRA] (o invariante e a prova de que é indutivo); §3.1b e §3.3 (comparação com os que os algoritmos encontram)"],
                ["$k$-indução reforçada com esse invariante", "sim", "§2.5 [EXTRA]"],
                ["Outras variantes (anel bidirecional, dois testemunhos com um ou dois recursos)", "sim", "§4.3 [EXTRA], código em `variantes.py`"],
                ["PDR proposicional: comparar com a versão `pysmt`", "em parte: a versão `pysmt` não está no repositório, por isso comparámos com um PDR proposicional nosso", "§3.1b [EXTRA], código em `pdr.py`"],
            ],
        )
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 1. O sistema e o SFOTS (alínea 1, R1)

    ### 1.1 As regras

    $N$ processos estão dispostos num anel e o processo $i$ tem três booleanos: $w_i$ (à espera), $c_i$ (na secção crítica)
    e $t_i$ (tem o testemunho). Um processo é *inativo* quando $\neg w_i\wedge\neg c_i$. Em cada transição mexe-se um
    só processo $i$, e $i^+$ é $(i+1)\bmod N$:

    | regra | guarda | efeito |
    |---|---|---|
    | pedir($i$) | $\neg w_i\wedge\neg c_i$ | $w_i := \top$ |
    | entrar($i$) | $w_i\wedge t_i$ | $w_i := \bot$, $c_i := \top$ |
    | sair($i$) | $c_i$ | $c_i := \bot$, $w_i := \bot$, $t_i := \bot$, $t_{i^+} := \top$ |
    | passar($i$) | $\neg w_i\wedge\neg c_i\wedge t_i$ | $t_i := \bot$, $t_{i^+} := \top$ |

    O resto fica igual. No estado inicial todos estão inativos e só o processo 0 tem o testemunho. O estado de erro é
    $E\equiv\bigvee_{i<j} c_i\wedge c_j$. Supomos $N\ge 2$ (com um só processo o anel não tem a que passar o testemunho).

    ### 1.2 O SFOTS

    O SFOTS é $\langle X,I,T,E\rangle$ com $X=\{w_i,c_i,t_i\}_{i<N}$ ($3N$ variáveis booleanas),

    $$I\equiv\bigwedge_i(\neg w_i\wedge\neg c_i)\ \wedge\ t_0\ \wedge\bigwedge_{i\ge1}\neg t_i,\qquad
    T\equiv\bigvee_{i<N}\big(\text{pedir}_i\vee\text{entrar}_i\vee\text{sair}_i\vee\text{passar}_i\big),$$

    em que cada regra é a conjunção da guarda, do efeito e de "tudo o resto fica igual" (as variáveis linhadas $X'$ são
    um clone de $X$, como no Capítulo 4). No código, a classe `Anel` faz exatamente isto, e `ramos` devolve uma fórmula por regra e
    por processo, com o nome da regra (serve depois para ler os traços).
    """
    )
    return


@app.cell(hide_code=True)
def _(A, codigo):
    codigo(A.Anel.init, A.Anel.erro, A.Anel._resto, A.Anel.ramos, A.Anel.trans, titulo="Ver o código do SFOTS (init, erro, ramos, trans)")
    return


@app.cell(hide_code=True)
def _(A, bloco, mo):
    _N = 3
    _ac = A.alcancaveis_ref(_N)
    _alvo = next(e for e in _ac if e[1][1])           # primeiro estado alcançável com o processo 1 na secção crítica
    _traco = A.traco_ate(_ac, _alvo)
    mo.vstack(
        [
            mo.md(
                "### 1.3 Um traço\n\n"
                "Para $N=3$, o traço mais curto até o processo 1 entrar na secção crítica. "
                "Cada linha é um estado, e para cada processo escreve-se `-` (inativo), `W` (à espera) ou `C` (na secção crítica), "
                "seguido de `*` se tem o testemunho."
            ),
            bloco(A.mostrar_traco(_traco)),
        ]
    )
    return


@app.cell(hide_code=True)
def _(A, mo, tabela):
    _linhas = []
    for _N in range(2, 8):
        _ac = A.alcancaveis_ref(_N)
        _linhas.append([_N, 3 * _N, len(_ac), 3 * _N * 2 ** (_N - 1), "não" if not any(A.erro_ref(s) for s in _ac) else "sim"])
    mo.md(
        "### 1.4 Quantos estados são acessíveis\n\n"
        "Uma enumeração exaustiva (em Python puro, independente do Z3) dá, para cada $N$, o número de estados acessíveis. "
        "Fixado o processo que tem o testemunho ($N$ escolhas), esse processo está inativo, à espera ou na secção crítica "
        "(3 escolhas) e cada um dos outros $N-1$ está inativo ou à espera ($2^{N-1}$ escolhas). Dá $3N\\cdot2^{N-1}$, que é o que se mede:\n\n"
        + tabela(["$N$", "variáveis", "estados acessíveis", "$3N\\cdot2^{N-1}$", "algum estado de erro?"], _linhas)
        + "\nSem erros acessíveis, o que é a propriedade que queremos provar para todo o $N$. A enumeração só serve até $N$ pequeno; "
        "daqui para a frente o trabalho é provar o mesmo sem enumerar."
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 2. A $k$-indução falha (alínea 2, R2)

    Recordamos a $k$-indução do TP2, para a propriedade $P\equiv\neg E$:

    * (a) $I(X_0)\wedge T^{j}\wedge\neg P(X_j)$ é `unsat`, para $j=0,\dots,k-1$;
    * (b) $\bigwedge_{i<k}\big(P(X_i)\wedge T(X_i,X_{i+1})\big)\wedge\neg P(X_k)$ é `unsat`.

    A condição (a) é sempre verdadeira aqui (sem erros acessíveis). O problema está em (b): o passo começa num estado qualquer,
    não necessariamente acessível.
    """
    )
    return


@app.cell(hide_code=True)
def _(A, mo, tabela, time):
    _linhas = []
    _t0 = time.perf_counter()
    for _N in (2, 3, 4, 5):
        _lin = [_N]
        for _k in range(1, 7):
            _r = A.k_inducao(A.Anel(_N), _k, timeout_ms=60_000)
            _lin.append("provado" if _r.provado else "falha")
        _linhas.append(_lin)
    mo.md(
        "### 2.1 O que o Z3 responde\n\n"
        + tabela(["$N$"] + [f"$k={k}$" for k in range(1, 7)], _linhas)
        + f"\n(calculado agora, {time.perf_counter() - _t0:.1f} s). Com $N=2$ o passo só funciona a partir de $k=5$. "
        "Com $N\\ge3$ falha em todos os $k$ testados, e na secção 2.4 vê-se porque falha para qualquer $k$."
    )
    return


@app.cell(hide_code=True)
def _(A, bloco, mo):
    _sf = A.Anel(3)
    _r1 = A.k_inducao(_sf, 1)
    _r4 = A.k_inducao(_sf, 4)
    mo.vstack(
        [
            mo.md(
                "### 2.2 O contra-exemplo ao passo indutivo\n\n"
                "Para $N=3$ e $k=1$, o Z3 devolve este par de estados. O primeiro é seguro (só o processo 2 está na secção crítica), "
                "há uma transição para o segundo, e o segundo é um erro."
            ),
            bloco(A.mostrar_traco(_r1.contra_exemplo, rotulo0="(estado qualquer)")),
            mo.md("Com $k=4$ o contra-exemplo tem quatro estados seguros seguidos de um erro:"),
            bloco(A.mostrar_traco(_r4.contra_exemplo, rotulo0="(estado qualquer)")),
        ]
    )
    return


@app.cell(hide_code=True)
def _(A, bloco, mo):
    _sf = A.Anel(3)
    _r = A.k_inducao(_sf, 1)
    _ac = A.alcancaveis_ref(3)
    _est = [e for _, e in _r.contra_exemplo]
    _expl = A.explicar_contra_exemplo(_sf, _r.contra_exemplo)
    mo.vstack(
        [
            mo.md(
                "### 2.3 Porque não é acessível, e o invariante à mão [EXTRA] (bónus \"invariante à mão\")\n\n"
                "Num estado acessível, quem está na secção crítica tem o testemunho e há no máximo um testemunho em todo o anel. "
                "São as duas propriedades que fazem a exclusão mútua:\n\n"
                "$$\\mathit{Inv}_0\\;\\equiv\\;\\bigwedge_i (c_i\\to t_i)\\ \\wedge\\ \\bigwedge_{i<j}\\neg(t_i\\wedge t_j)$$\n\n"
                "$\\mathit{Inv}_0$ vale no estado inicial e todas as regras a mantêm (por exemplo, \"sair\" passa o único testemunho "
                "de $i$ para $i^+$, e \"passar\" só mexe no testemunho de um processo inativo). Por isso é invariante, e com $c_i\\to t_i$ e um "
                "só testemunho não há dois processos na secção crítica.\n\n"
                "O estado de partida do contra-exemplo tem um processo na secção crítica sem testemunho. Verificando as cláusulas de "
                "$\\mathit{Inv}_0$ em cada estado do contra-exemplo:"
            ),
            bloco("\n".join(_expl)),
            mo.md(
                f"O primeiro estado viola $\\mathit{{Inv}}_0$, logo não é acessível. A enumeração confirma-o: "
                f"o estado está entre os {len(_ac)} acessíveis? {_est[0] in _ac}. "
                "O Z3 não sabe disto porque o passo indutivo parte de um estado arbitrário, e não de um estado acessível."
            ),
        ]
    )
    return


@app.cell(hide_code=True)
def _(A, bloco, mo):
    _N = 3
    _ini = ((False,) * 3, (False,) * 3, (True, True, False))        # dois testemunhos, nada na secção crítica
    _est, _linhas = _ini, [("(partida)", _ini)]
    for _acao in ("passar(1)", "passar(0)", "passar(2)"):
        _est = dict(A.sucessores_ref(_est, _N))[_acao]
        _linhas.append((_acao, _est))
    _fim = _est
    _est2, _extra = _ini, []
    for _acao in ("pedir(0)", "pedir(1)", "entrar(0)", "entrar(1)"):
        _est2 = dict(A.sucessores_ref(_est2, _N))[_acao]
        _extra.append((_acao, _est2))
    mo.vstack(
        [
            mo.md(
                "### 2.4 Porque falha para qualquer $k$ (se $N\\ge3$)\n\n"
                "Há estados inacessíveis com dois testemunhos e ninguém na secção crítica. Com $N=3$, partindo de "
                "$t_0\\wedge t_1$, três \"passar\" fazem os dois testemunhos andar uma casa cada e voltam ao estado de partida:"
            ),
            bloco("\n".join(f"{A.mostrar_estado(e)}   {a}" for a, e in _linhas)),
            mo.md(
                f"O estado final é o de partida? {_fim == _ini}. Todos os estados do ciclo são seguros e nenhum é acessível. "
                "A partir de qualquer ponto do ciclo chega-se a um erro: os dois processos que têm o testemunho pedem e entram.\n"
            ),
            bloco("\n".join(f"{A.mostrar_estado(e)}   {a}" for a, e in _extra)),
            mo.md(
                "Dando voltas ao ciclo quantas vezes se quiser, para todo o $k$ há um traço de $k$ estados seguros seguido de um "
                "erro, e o passo indutivo (b) nunca é `unsat`. Isto explica a tabela da §2.1: o problema não é $k$ ser pequeno, é a "
                "propriedade $P$ sozinha não ser $k$-indutiva para $N\\ge3$ (os testemunhos podem andar à roda enquanto o ciclo existir). "
                "Com $N=2$ não há espaço para o ciclo (os dois testemunhos ocupam o anel todo), e o comprimento das cadeias seguras "
                "inacessíveis é limitado, por isso a partir de $k=5$ o passo fecha."
            ),
        ]
    )
    return


@app.cell(hide_code=True)
def _(A, mo, tabela):
    _linhas = []
    for _N in range(2, 7):
        _sf = A.Anel(_N)
        _r = A.k_inducao(_sf, 1, P=_sf.invariante_manual)
        _linhas.append([_N, "sim" if _r.provado else "não", f"{_r.segundos:.2f} s"])
    mo.md(
        "### 2.5 [EXTRA] A $k$-indução reforçada (bónus \"$k$-indução reforçada\")\n\n"
        "A $k$-indução funciona se se reforçar a propriedade com um invariante: $P'\\equiv\\neg E\\wedge\\mathit{Inv}_0$ é 1-indutiva "
        "(calculado agora com o Z3):\n\n"
        + tabela(["$N$", "$P'$ é 1-indutiva?", "tempo"], _linhas)
        + "\nO senão é que $\\mathit{Inv}_0$ foi escolhido por nós. Os dois algoritmos da secção seguinte encontram o invariante sozinhos."
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 3. Segurança com o PDR e com interpolantes e invariantes (alínea 3, R3)

    ### 3.1 PDR, com o `pdr_lia.py` do professor

    O `PDR` de `pdr_lia.py` resolve sistemas de CHCs lineares sobre um CFA de variáveis `Int`. Mantém, para cada local $\ell$, *frames*
    $F_i(\ell)$ que são conjunções de lemas, e trata obrigações de prova: para bloquear um cubo $s$ em $\ell'$ pergunta ao SMT se
    $F_{i-1}(\ell)\wedge\tau_{\ell,\ell'}\wedge s'$ é satisfazível; se for, calcula um predecessor por MBP (*model-based projection*)
    e passa a ter uma obrigação no nível $i-1$; se não for, aprende o lema $\neg g$, com $g\supseteq s$ generalizado (retirando literais).
    Um lema sobe de nível se se mantiver. O algoritmo para com `sat` quando $F_i=F_{i+1}$ (o frame é um modelo, isto é, um invariante indutivo),
    com `unsat` se uma obrigação chega a `system` (há contra-exemplo), e com `unknown` ao esgotar `max_N` ou `max_passos`.

    A tradução do SFOTS para um CFA. Cada booleano $b$ passa a um inteiro $x$ com $b\Leftrightarrow x=1$ e $x\in\{0,1\}$. O CFA tem
    um local de trabalho:

    | ramo | $\tau$ |
    |---|---|
    | `system → do` | $I(X')\wedge\mathrm{dom}(X')$ |
    | `do → do` | $T(X,X')\wedge\mathrm{dom}(X')$ |
    | `do → error` | $E(X')\wedge X'=X\wedge\mathrm{dom}(X')$ |

    em que $\mathrm{dom}(X')\equiv\bigwedge_i 0\le x_i'\le1$. O domínio está na relação de todos os ramos que escrevem $X'$ (como a nota técnica do enunciado
    exige): sem ele um predecessor calculado pelo MBP podia ter valores fora de $\{0,1\}$, que não correspondem a estados do anel.
    A tradução é uma bijeção entre estados do anel e valorações inteiras que cumprem o domínio, e cada relação booleana (guarda, efeito, "o resto fica igual")
    passa a igualdades e desigualdades do tipo $x_i=1$, $x_i'=x_i$, que têm o mesmo significado.
    O invariante do PDR (fórmula inteira em `do`) volta a booleano trocando cada $x_i$ por $\mathrm{If}(b_i,1,0)$, e os átomos com um só booleano
    (por exemplo $1\le \mathrm{If}(b,1,0)$) voltam a ser literais.
    """
    )
    return


@app.cell(hide_code=True)
def _(PA, PP, codigo):
    codigo(PA._traduz, PA.TraducaoAnel.__init__, PA.TraducaoAnel.invariante, PA.TraducaoAnel.traco, PA.pdr_professor,
           PP.carregar, titulo="Ver o código da tradução e da ligação ao pdr_lia.py")
    return


@app.cell(hide_code=True)
def _(K, bloco, mo, seg, tabela):
    res_pdr = {_N: K.correr_isolado("pdr_lia", _N, False, 300) for _N in (2, 3)}
    _linhas = [[_N, r["veredicto"], seg(r["segundos"]), r["iteracoes"], r["consultas"], r.get("clausulas", "-"), r.get("nos", "-"),
                "sim" if r.get("e_modelo_pdr_lia") else "NÃO"] for _N, r in res_pdr.items()]
    mo.vstack(
        [
            mo.md(
                "Resultado para $N=2,3$ (cada linha corre num processo à parte). As iterações são os valores de $N$ (frames) do `PDR`, as "
                "\"obrigações\" são os passos de bloqueio tratados, e a última coluna é a verificação `e_modelo` do próprio `pdr_lia.py` "
                "(o frame satisfaz todas as CHCs):\n\n"
                + tabela(["$N$", "veredicto", "tempo (s)", "frames", "obrigações", "cláusulas", "nós", "`e_modelo`"], _linhas)
                + "\nO invariante para $N=2$ (as variáveis são $w_0,c_0,t_0,w_1,c_1,t_1$):"
            ),
            bloco(res_pdr[2]["invariante_texto"]),
            mo.md(
                "O invariante é válido (passa em `e_modelo`, e na verificação independente da §3.3), mas pouco legível. Contém $\\neg(c_0\\wedge c_1)$ (a propriedade) e cláusulas como "
                "$\\neg(t_1\\wedge c_0)$ e $\\neg(t_1\\wedge w_0\\wedge t_0)$ (quem está na secção crítica tem o testemunho, e não há dois testemunhos), "
                "mais lemas com disjunções de cubos que o MBP produz (alguns com literais contraditórios dentro de um cubo, que ficam sem efeito). Daí o número de cláusulas ser maior do que o do $\\mathit{Inv}_0$ da §2.3."
            ),
        ]
    )
    return (res_pdr,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 3.1b [EXTRA] PDR proposicional (bónus "PDR proposicional")

    Como extra fizemos também o PDR proposicional do Capítulo 4 (2ª parte): *frames* de cubos $F_1\supseteq F_2\supseteq\cdots$ com
    $R_k=\neg F_k$, `get_bad_cube`, bloqueio recursivo com predecessores, expansão do cubo e teste $F_i=F_{i+1}$. Trabalha diretamente com
    os booleanos, sem a tradução para inteiros, e por isso é muito mais rápido. A resposta da alínea 3 é a do professor (§3.1);
    este serve de comparação.

    O enunciado propõe comparar o `pdr_lia.py` com a implementação em `pysmt` da 2ª parte do Capítulo 4 e explicar por que razão ela não
    termina neste problema. Essa implementação não está no repositório do professor (só está lá o ficheiro de notação) e o `pysmt` não está
    instalado, por isso não a corremos. O que fizemos foi ver, no nosso PDR proposicional, o que acontece quando lhe falta a expansão do cubo
    (a generalização). Sem ela cada obrigação bloqueia um estado completo e os frames enchem-se de cubos com $3N$ literais:

    | $N$ | com generalização | sem generalização |
    |---|---|---|
    | 3 | 0,07 s, 3 frames, 446 consultas, 18 literais no invariante | 0,5 s, 5 frames, 1412 consultas, 931 literais |
    | 4 | 0,3 s, 4 frames, 1693 consultas, 49 literais | 4,5 s, 8 frames, 9086 consultas, 6810 literais |
    | 5 | 0,4 s, 5 frames, 2236 consultas, 62 literais | 81 s, 9 frames, 50198 consultas, 49241 literais |

    Sem generalização o algoritmo ainda acaba, porque o espaço é finito, mas o trabalho cresce com o número de estados acessíveis
    ($3N\cdot2^{N-1}$) e não com a estrutura do invariante. É este o ponto que o enunciado pede para discutir: um PDR que bloqueia estados e não
    cubos generalizados não escala neste protocolo. A justificação de que a versão `pysmt` do professor tem esta falta é uma hipótese
    nossa, que não pudemos confirmar sem o ficheiro.
    """
    )
    return


@app.cell(hide_code=True)
def _(P, codigo):
    codigo(P.PDR._bloquear, P.PDR._generalizar, P.PDR._propagar, P.PDR.verificar, titulo="Ver o código do PDR (bloqueio, expansão do cubo, propagação, ciclo principal)")
    return


@app.cell(hide_code=True)
def _(K, bloco, mo, seg, tabela):
    res_nosso = {_N: K.correr_isolado("pdr", _N, False, 120) for _N in (2, 3, 4)}
    _linhas = [
        [
            _N,
            r["veredicto"],
            seg(r["segundos"]),
            r["iteracoes"],
            r["consultas"],
            r["clausulas"],
            r["literais"],
        ]
        for _N, r in res_nosso.items()
    ]
    mo.vstack(
        [
            mo.md(
                "Resultado para $N=2,3,4$ (cada linha corre num processo à parte). Uma \"iteração\" é um nível $k$ de frames; "
                "as consultas são chamadas ao SAT; o invariante é $R_i$, uma conjunção de cláusulas:\n\n"
                + tabela(["$N$", "veredicto", "tempo (s)", "níveis", "consultas SAT", "cláusulas", "literais"], _linhas)
                + "\nO invariante de $N=3$ (cláusulas por ordem de descoberta; $\\neg c_i\\vee t_i$ é $c_i\\to t_i$):"
            ),
            bloco(res_nosso[3]["invariante_texto"]),
            mo.md(
                "É o $\\mathit{Inv}_0$ da §2.3 (mais cláusulas redundantes do género $\\neg c_i\\vee\\neg c_j$). "
                "O PDR descobriu por si o que lá tínhamos escolhido à mão."
            ),
        ]
    )
    return (res_nosso,)


@app.cell(hide_code=True)
def _(K, mo, seg, tabela):
    _linhas = []
    for _N in (4, 5):
        for _g in (True, False):
            r = K.correr_isolado("pdr", _N, False, 150, True, _g)
            _linhas.append([_N, "com" if _g else "sem", r["veredicto"], seg(r["segundos"]), r.get("iteracoes", "-"), r.get("consultas", "-"), r.get("clausulas", "-")])
    mo.md(
        "Um extra: o efeito de expandir os cubos. A expansão é o passo que faz o PDR escalar; sem ela cada estado é bloqueado "
        "isoladamente e o invariante acaba a enumerar estados.\n\n"
        + tabela(["$N$", "expansão", "veredicto", "tempo (s)", "níveis", "consultas SAT", "cláusulas"], _linhas)
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 3.2 Interpolantes e invariantes, com os interpolantes por CHCs

    O algoritmo é o da 1ª parte do Capítulo 4. Desdobra-se o sistema para a frente a partir de $I$ e para trás a partir de $E$
    (com a relação inversa $B=T^{-1}$):

    $$R_n\equiv I(X_0)\wedge T(X_0,X_1)\wedge\cdots\wedge T(X_{n-1},X_n),\qquad
    U_m\equiv E(Y_0)\wedge B(Y_0,Y_1)\wedge\cdots\wedge B(Y_{m-1},Y_m),$$

    e a query $Q_{n,m}\equiv R_n\wedge(X_n=Y_m)\wedge U_m$. Em cada passo:

    1. Se $Q_{n,m}$ é satisfazível, o sistema é inseguro e o modelo dá o traço.
    2. Senão, $C$ é o interpolante do par $A\equiv R_n\wedge(X_n=Y_m)$, $B\equiv U_m$, uma fórmula em $Y_m$. Se $C$ é invariante de $T$,
       o sistema é seguro, pelo resultado do texto ($R_n\to C$, $U_m\to\neg C$, $C$ invariante).
    3. Senão procura-se um majorante $S\supseteq C$ que seja invariante e disjunto de $U_m$ (a rotina do texto: $C^*$ é o interpolante de
       $S(X)\wedge T(X,Y_m)$ e $U_m$; se $C^*\wedge\neg S$ é `unsat` então $S$ é invariante, senão $S\leftarrow S\vee(C^*\wedge\neg S)$).
    4. Se não houver majorante, cresce $n$ ou $m$ (alternadamente) e repete-se.

    $R_n$ e $U_m$ lêem-se como os estados "a $n$ (ou $m$) ou menos transições", como diz o texto. Implementa-se desdobrando com
    $T\vee(X'=X)$, que não muda os estados acessíveis. Com isso $I\subseteq R_n\subseteq C$ e $E\subseteq U_m$, e o $C$ (ou o $S$)
    final é um invariante indutivo no sentido habitual: contém $I$, é preservado por $T$ e não toca em $E$.

    Interpolantes por CHCs. Para $A(x,w)$ e $B(w,y)$ inconsistentes, o interpolante é a solução do sistema de CHCs

    $$A(x,w)\to\mathit{Itp}(w),\qquad \mathit{Itp}(w)\wedge B(w,y)\to\bot.$$

    A primeira cláusula diz que $\mathit{Itp}$ é implicado por $A$, a segunda que é inconsistente com $B$, e o predicado só depende de
    $w$, as variáveis comuns. É o que faz a função `interpolante`, com o Spacer a resolver o sistema; a definição de $\mathit{Itp}$ está
    na resposta do Spacer.
    """
    )
    return


@app.cell(hide_code=True)
def _(H, I, codigo):
    codigo(H.interpolante, I.Interpolantes._rotina_S, I.Interpolantes.verificar, titulo="Ver o código (interpolante por CHCs, rotina do majorante, ciclo principal)")
    return


@app.cell(hide_code=True)
def _(K, bloco, mo, seg, tabela):
    res_itp = {_N: K.correr_isolado("interpolantes", _N, False, 120) for _N in (2, 3, 4)}
    _linhas = [
        [_N, r["veredicto"], seg(r["segundos"]), r["iteracoes"], f'{r["n"]}, {r["m"]}', r["consultas"], r["passos_S"], r["nos"]]
        for _N, r in res_itp.items()
    ]
    mo.vstack(
        [
            mo.md(
                "Resultado para $N=2,3,4$. As iterações são os pares $(n,m)$ visitados, os interpolantes são as chamadas ao Spacer, e "
                "$(n,m)$ é o par em que o algoritmo parou:\n\n"
                + tabela(["$N$", "veredicto", "tempo (s)", "iterações", "$(n,m)$ final", "interpolantes", "passos de $S$", "nós do invariante"], _linhas)
                + "\nO invariante para $N=2$ (as variáveis são $w_0,c_0,t_0,w_1,c_1,t_1$):"
            ),
            bloco(res_itp[2]["invariante_texto"]),
            mo.md(
                "Não é tão limpo como o do PDR, porque é a união $S\\leftarrow S\\vee(C^*\\wedge\\neg S)$ de interpolantes que o Spacer "
                "escolhe. Mas é um invariante indutivo, como se confirma já a seguir."
            ),
        ]
    )
    return (res_itp,)


@app.cell(hide_code=True)
def _(mo, res_itp, res_nosso, res_pdr, tabela):
    mo.md(
        "### 3.3 Verificação independente do invariante\n\n"
        "Cada invariante $\\mathit{Inv}$ (do PDR e dos interpolantes) é confirmado sem usar os algoritmos que o produziram:\n\n"
        "* Z3, em solvers novos: $I\\wedge\\neg\\mathit{Inv}$, $\\ \\mathit{Inv}\\wedge T\\wedge\\neg\\mathit{Inv}'$ e $\\ \\mathit{Inv}\\wedge E$ têm de ser `unsat`.\n"
        "* Enumeração, sem usar o $T$ do Z3: a transição é a semântica em Python (`sucessores_ref`). Em todos os estados acessíveis "
        "$\\mathit{Inv}$ vale; nos $2^{3N}$ estados possíveis, se $\\mathit{Inv}$ vale e há uma transição, $\\mathit{Inv}$ vale no estado "
        "seguinte (indução, sem apelar à acessibilidade); e nenhum estado de $\\mathit{Inv}$ é de erro.\n\n"
        "A enumeração percorre $2^{3N}$ estados, por isso só se faz até $N=4$ (para $N$ maior só se verifica nos estados acessíveis).\n\n"
        + tabela(
            ["algoritmo", "$N$", "Z3 (3 pedidos `unsat`)", "enumeração"],
            [
                [nome, _N, "sim" if r.get("invariante_ok_z3") else "NÃO", ("sim" if r.get("invariante_ok_enum") else "NÃO") if "invariante_ok_enum" in r else "-"]
                for nome, res in (("PDR (pdr_lia.py)", res_pdr), ("PDR booleano (nosso)", res_nosso), ("interpolantes e invariantes", res_itp))
                for _N, r in res.items()
            ],
        )
        + "\nOs testes (§6) incluem verificadores a recusar invariantes maus (fraco de mais, forte de mais, não indutivo), "
        "para ter a certeza de que a verificação não aceita tudo."
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 4. A variante com regeneração do testemunho (alínea 4, R4)

    Acrescenta-se uma quinta regra: um processo à espera e sem testemunho pode criar um testemunho.

    | regra | guarda | efeito |
    |---|---|---|
    | regenerar($i$) | $w_i\wedge\neg t_i$ | $t_i := \top$ |

    O que o invariante $\mathit{Inv}_0$ precisava era de haver um só testemunho, e esta regra pode criar um segundo. Se o processo 0 está
    na secção crítica e o processo 1 pede, regenera o testemunho e entra, ficam os dois na secção crítica.
    """
    )
    return


@app.cell(hide_code=True)
def _(A, bloco, mo):
    _sf = A.Anel(3, True)
    _k, _traco = A.bmc(_sf, 8)
    _nada = A.bmc(_sf, 4)
    mo.vstack(
        [
            mo.md(
                "### 4.1 Traço de erro com BMC\n\n"
                f"Para $N=3$ o BMC procura o traço mais curto do estado inicial a um erro. Encontra um com {_k} transições "
                f"(com 4 transições, o BMC responde {'que não há' if _nada == (None, None) else _nada}), e o traço é um traço verdadeiro "
                f"da semântica em Python? {A.validar_traco(3, _traco, True)}."
            ),
            bloco(A.mostrar_traco(_traco)),
            mo.md(
                "São precisas 5 transições para qualquer $N\\ge2$: 2 para um processo chegar à secção crítica (pedir e entrar) e 3 para outro "
                "chegar lá sem testemunho (pedir, regenerar, entrar). O BMC dá sempre o traço mais curto; os outros algoritmos dão um traço "
                "válido, mas não necessariamente curto."
            ),
        ]
    )
    return


@app.cell(hide_code=True)
def _(K, bloco, mo, seg, tabela):
    res_var = {(_alg, _N): K.correr_isolado(_alg, _N, True, 300) for _N in (3, 4) for _alg in ("pdr_lia", "pdr", "interpolantes", "spacer")}
    _linhas = [
        [K.NOMES[_alg], _N, r["veredicto"], seg(r["segundos"]), "sim" if r.get("traco") else ("-" if _alg == "spacer" else "não")]
        for (_alg, _N), r in res_var.items()
    ]
    mo.vstack(
        [
            mo.md(
                "### 4.2 Os algoritmos detetam a insegurança\n\n"
                + tabela(["algoritmo", "$N$", "veredicto", "tempo (s)", "devolve traço"], _linhas)
                + "\nOs traços do PDR do professor e dos interpolantes para $N=3$ (cada passo é uma transição verdadeira, e ambos acabam em dois "
                "processos na secção crítica):"
            ),
            mo.md("PDR (`pdr_lia.py`):"),
            bloco(res_var[("pdr_lia", 3)]["traco"]),
            mo.md("Interpolantes e invariantes:"),
            bloco(res_var[("interpolantes", 3)]["traco"]),
            mo.md(
                "O Spacer responde `unsafe` (a consulta CHC é `sat`); o traço obtém-se com o BMC acima."
            ),
        ]
    )
    return


@app.cell(hide_code=True)
def _(V, mo, tabela):
    _linhas = []
    for _v, _desc in (("original", "o anel do enunciado"),
                      ("bidirecional", "o testemunho passa para a direita ou para a esquerda"),
                      ("dois_um", "dois testemunhos ($t_0$ e $t_1$) e uma só secção crítica"),
                      ("dois_dois", "dois testemunhos, cada um com o seu recurso (dois anéis independentes)")):
        for _N in (2, 3, 4):
            _n, _t = V.analisa(_v, _N)
            _linhas.append([_v, _desc if _N == 2 else "", _N, _n, "seguro" if _t is None else f"inseguro, {len(_t)} passos: " + ", ".join(_t)])
    mo.md(
        "### 4.3 [EXTRA] Outras variantes (bónus \"outras variantes\")\n\n"
        "Para ver o que a segurança do protocolo realmente usa, experimentámos três variantes. São sistemas pequenos, por isso "
        "explorámos todos os estados acessíveis com uma pesquisa em largura (`variantes.py`), que dá uma resposta exata, sem solver.\n\n"
        + tabela(["variante", "o que muda", "$N$", "estados acessíveis", "resultado"], _linhas)
        + "\nO que se conclui:\n\n"
        "* Bidirecional. Continua seguro. Os estados acessíveis são os mesmos, o que faz sentido: a segurança vem de haver um só testemunho "
        "e de só entrar na secção crítica quem o tem, e isso não depende do sentido em que ele anda. O invariante $\\mathit{Inv}_0$ serve sem alterações.\n"
        "* Dois testemunhos, um recurso. É inseguro, com um traço de 4 passos: dois processos pedem e entram, cada um com o seu testemunho. É o "
        "mesmo defeito da regeneração (§4), só que já presente no estado inicial, e confirma que o invariante $\\mathit{Inv}_0$ (no máximo um testemunho) é "
        "o que segura o protocolo.\n"
        "* Dois testemunhos, dois recursos. Cada anel é uma cópia do original e o erro é dois processos na secção crítica *do mesmo* "
        "recurso, por isso continua seguro. O número de estados é o quadrado do original (por exemplo $36^2=1296$ para $N=3$). O invariante "
        "é a conjunção do invariante de cada anel."
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 5. Comparação para $N$ crescente (alínea 5, R5)

    Comparamos o PDR do professor (`pdr_lia.py`), o algoritmo de interpolantes e invariantes e o Spacer, no anel original (seguro) e na variante com
    regeneração (insegura), para $N$ crescente. O PDR booleano nosso (§3.1b) entra como referência. Cada medição corre num processo à parte, com limite
    de tempo, e o invariante obtido é sempre verificado (Z3). As colunas são:

    * tempo: segundos de relógio no algoritmo (sem contar a verificação);
    * iterações: frames $N$ no PDR do professor, níveis $k$ no PDR nosso, pares $(n,m)$ visitados nos interpolantes, profundidade máxima (`SPACER max depth`) no Spacer;
    * invariante: número de cláusulas (os PDR e o Spacer devolvem um CNF; no do professor, as parcelas da conjunção de topo) e número de nós da fórmula. Nos interpolantes
      o invariante é uma única fórmula (uma disjunção), por isso as cláusulas não se aplicam.

    O PDR do professor é didático e dobra o tempo mais de três vezes por cada processo a mais: 2 s, 17 s, 62 s, 242 s, 752 s para $N=2..6$, e em $N=7$ esgota os 900 s.
    Na variante insegura o limite é $N=7$ (456 s) e $N=8$ esgota os 600 s. Por isso a comparação completa dos três algoritmos fica em $N\le6$, e para os outros três vai-se
    até $N=16$ (o que mostra onde cada um falha).

    ### 5.1 Anel original (seguro)

    As tabelas foram medidas neste computador e guardadas no notebook. A caixa a seguir volta a medir $N=2$ a $4$.
    """
    )
    return


@app.cell(hide_code=True)
def _(mo, seg, tabela):
    # N, algoritmo, tempo (s), iterações, cláusulas, nós
    MEDIDAS = [
        (2, 'pdr_lia', 2.23, 6, 11, 49),
        (2, 'pdr', 0.03, 3, 5, 16),
        (2, 'interpolantes', 0.15, 5, 1, 17),
        (2, 'spacer', 0.03, 6, 4, 13),
        (3, 'pdr_lia', 17.18, 8, 47, 233),
        (3, 'pdr', 0.09, 3, 8, 24),
        (3, 'interpolantes', 0.54, 7, 1, 39),
        (3, 'spacer', 0.08, 7, 12, 25),
        (4, 'pdr_lia', 61.9, 9, 105, 543),
        (4, 'pdr', 0.34, 4, 17, 42),
        (4, 'interpolantes', 1.31, 8, 1, 69),
        (4, 'spacer', 0.15, 8, 24, 41),
        (5, 'pdr_lia', 241.68, 10, 229, 1177),
        (5, 'pdr', 0.52, 5, 29, 59),
        (5, 'interpolantes', 3.36, 9, 1, 103),
        (5, 'spacer', 0.36, 9, 40, 61),
        (6, 'pdr_lia', 751.84, 11, 385, 2039),
        (6, 'pdr', 0.95, 6, 41, 76),
        (6, 'interpolantes', 4.37, 9, 1, 140),
        (6, 'spacer', 0.76, 10, 60, 85),
        (7, 'pdr_lia', None, None, None, None),
        (7, 'pdr', 1.91, 7, 60, 102),
        (7, 'interpolantes', 5.71, 9, 1, 173),
        (7, 'spacer', 1.43, 11, 84, 113),
        (8, 'pdr', 1.71, 8, 74, 123),
        (8, 'interpolantes', 6.69, 7, 1, 243),
        (8, 'spacer', 2.42, 13, 112, 145),
        (9, 'pdr', 4.37, 10, 97, 153),
        (9, 'interpolantes', 15.18, 9, 1, 304),
        (9, 'spacer', 2.77, 13, 144, 181),
        (10, 'pdr', 6.0, 10, 120, 185),
        (10, 'interpolantes', 20.41, 9, 1, 384),
        (10, 'spacer', 4.34, 14, 180, 221),
        (11, 'pdr', 6.35, 12, 134, 200),
        (11, 'interpolantes', 30.25, 9, 1, 489),
        (11, 'spacer', 8.6, 15, 220, 265),
        (12, 'pdr', 6.35, 12, 169, 230),
        (12, 'interpolantes', 40.91, 9, 1, 568),
        (12, 'spacer', 10.76, 16, 264, 313),
        (14, 'pdr', 14.84, 14, 256, 331),
        (14, 'interpolantes', 67.74, 9, 1, 705),
        (14, 'spacer', 16.78, 18, 364, 421),
        (16, 'pdr', 15.68, 16, 286, 369),
        (16, 'interpolantes', None, None, None, None),
        (16, 'spacer', 46.44, 20, 480, 545),
    ]
    _nomes = {"pdr_lia": "PDR (pdr_lia.py)", "pdr": "PDR booleano (nosso)", "interpolantes": "interpolantes", "spacer": "Spacer"}
    _linhas = []
    for _N, _alg, _t, _it, _cl, _nos in MEDIDAS:
        _linhas.append([_N, _nomes[_alg], "limite de tempo" if _t is None else seg(_t), _it if _it is not None else "-",
                        _cl if (_cl is not None and _alg != "interpolantes") else "-", _nos if _nos is not None else "-"])
    mo.md(tabela(["$N$", "algoritmo", "tempo (s)", "iterações", "cláusulas", "nós"], _linhas))
    return (MEDIDAS,)


@app.cell(hide_code=True)
def _(mo):
    refazer = mo.ui.switch(label="Repetir a medição neste computador, $N=2$ a $4$ (cerca de 2 minutos)")
    refazer
    return (refazer,)


@app.cell(hide_code=True)
def _(K, mo, refazer, seg, tabela):
    if not refazer.value:
        _saida = mo.callout(mo.md("Interruptor desligado: a tabela acima é a medição guardada."), kind="neutral")
    else:
        _l = K.tabela(range(2, 5), 300.0)
        _saida = mo.md(
            tabela(
                ["$N$", "algoritmo", "veredicto", "tempo (s)", "iterações", "cláusulas", "nós"],
                [[d["N"], K.NOMES[d["alg"]], d["veredicto"], seg(d.get("segundos")), d.get("iteracoes", "-"),
                  d.get("clausulas", "-") if d["alg"] != "interpolantes" else "-", d.get("nos", "-")] for d in _l],
            )
        )
    _saida
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 5.2 Variante com regeneração (insegura)

    Aqui o veredicto é `unsafe`. O invariante não existe, e a dimensão que se compara é o comprimento do traço de erro (transições). O BMC dá sempre o mais curto (5);
    os outros dão um traço válido (§4.2), nem sempre curto.
    """
    )
    return


@app.cell(hide_code=True)
def _(mo, seg, tabela):
    # N, algoritmo, veredicto, tempo (s), iterações, transições do traço
    MEDIDAS_VAR = [
        (2, 'pdr_lia', 'unsafe', 2.35, 7, 5),
        (2, 'pdr', 'unsafe', 0.03, 3, 5),
        (2, 'interpolantes', 'unsafe', 0.12, 6, 5),
        (2, 'spacer', 'unsafe', 0.12, 7, None),
        (3, 'pdr_lia', 'unsafe', 10.26, 7, 5),
        (3, 'pdr', 'unsafe', 0.14, 3, 9),
        (3, 'interpolantes', 'unsafe', 0.18, 6, 5),
        (3, 'spacer', 'unsafe', 0.07, 7, None),
        (4, 'pdr_lia', 'unsafe', 26.03, 7, 5),
        (4, 'pdr', 'unsafe', 0.21, 3, 5),
        (4, 'interpolantes', 'unsafe', 0.28, 6, 5),
        (4, 'spacer', 'unsafe', 0.21, 7, None),
        (5, 'pdr_lia', 'unsafe', 88.02, 7, 5),
        (5, 'pdr', 'unsafe', 0.49, 3, 5),
        (5, 'interpolantes', 'unsafe', 0.52, 6, 5),
        (5, 'spacer', 'unsafe', 0.57, 7, None),
        (6, 'pdr_lia', 'unsafe', 184.4, 7, 5),
        (6, 'pdr', 'unsafe', 0.54, 3, 7),
        (6, 'interpolantes', 'unsafe', 0.98, 6, 5),
        (6, 'spacer', 'unsafe', 0.84, 7, None),
        (7, 'pdr_lia', 'unsafe', 456.06, 7, 5),
        (7, 'pdr', 'unsafe', 0.49, 2, 7),
        (7, 'interpolantes', 'unsafe', 1.22, 6, 5),
        (7, 'spacer', 'unsafe', 1.04, 7, None),
        (8, 'pdr_lia', 'timeout', None, None, None),
        (8, 'pdr', 'unsafe', 0.94, 3, 5),
        (8, 'interpolantes', 'unsafe', 1.25, 6, 5),
        (8, 'spacer', 'unsafe', 1.82, 7, None),
    ]
    _nomes = {"pdr_lia": "PDR (pdr_lia.py)", "pdr": "PDR booleano (nosso)", "interpolantes": "interpolantes", "spacer": "Spacer"}
    _linhas = []
    for _N, _alg, _v, _t, _it, _tr in MEDIDAS_VAR:
        _linhas.append([_N, _nomes[_alg], "limite de tempo" if _t is None else _v, "-" if _t is None else seg(_t),
                        _it if _it is not None else "-", _tr if _tr is not None else "-"])
    mo.md(tabela(["$N$", "algoritmo", "veredicto", "tempo (s)", "iterações", "traço (transições)"], _linhas))
    return (MEDIDAS_VAR,)


@app.cell(hide_code=True)
def _(A, MEDIDAS, MEDIDAS_VAR, mo, tabela):
    # os algoritmos concordam entre si e com a exploração exaustiva
    _linhas = []
    for _var, _dados in ((False, MEDIDAS), (True, MEDIDAS_VAR)):
        _por_N = {}
        for _r in _dados:
            _N, _alg = _r[0], _r[1]
            _t = _r[2] if not _var else _r[3]
            _v = ("timeout" if _t is None else ("unsafe" if _var else "safe"))
            _por_N.setdefault(_N, {})[_alg] = _v
        for _N in sorted(_por_N):
            _vs = {v for v in _por_N[_N].values() if v != "timeout"}
            _ref = "-"
            if _N <= 5:
                _ref = "unsafe" if any(A.erro_ref(s) for s in A.alcancaveis_ref(_N, _var)) else "safe"
            _linhas.append(["variante" if _var else "original", _N, ", ".join(f"{a}: {v}" for a, v in _por_N[_N].items()), _ref,
                            "sim" if len(_vs) == 1 and (_ref == "-" or _ref in _vs) else "NÃO"])
    mo.md("Os algoritmos concordam? Para cada $N$ comparam-se os veredictos entre si e, para $N\\le5$, com a exploração exaustiva dos estados acessíveis (em largura):\n\n"
          + tabela(["anel", "$N$", "veredictos", "exploração exaustiva", "concordam"], _linhas))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ### 5.3 O que se vê

    * Os algoritmos concordam (tabela acima) e o invariante de cada um passa sempre a verificação independente. Nenhum precisa de $k$ crescente como a $k$-indução da §2.
    * Tempo. O PDR do professor é de longe o mais lento: 62 s em $N=4$, contra 0,34 s do nosso, 1,3 s dos interpolantes e 0,15 s do Spacer, e cresce cerca de 3 a 4 vezes por cada $N$.
      Uma explicação plausível (não a medimos) é que cada consulta dele é sobre aritmética inteira com MBP e a generalização só retira literais, enquanto a nossa versão booleana trabalha com cubos e um SAT incremental.
      Entre os restantes, até $N\approx10$ o Spacer é o mais rápido e o nosso PDR vem logo atrás; a partir de $N=11$ o nosso PDR passa à frente ($N=16$: 16 s contra 46 s). Os interpolantes
      são os mais lentos dos três, e em $N=16$ esgotam os 210 s: cada passo chama o Spacer para interpolantes de fórmulas com $n+m+2$ cópias das $3N$ variáveis.
    * Iterações. Os frames do PDR do professor sobem um por cada $N$ (de 6 em $N=2$ a 11 em $N=6$), e os níveis do nosso PDR acompanham $N$. A profundidade do Spacer é cerca de $N+4$.
      Nos interpolantes o número de pares $(n,m)$ visitados quase não depende de $N$ (cerca de 9, e 6 na variante).
    * Dimensão do invariante. O do PDR do professor cresce depressa (11, 47, 105, 229, 385 cláusulas para $N=2..6$, e 49 a 2039 nós) porque guarda os cubos que o MBP produz.
      O do Spacer tem exatamente $2N(N-1)$ cláusulas de dois literais; o do nosso PDR é mais pequeno (286 contra 480 em $N=16$); o dos interpolantes é uma fórmula única cujo número de nós cresce de forma aproximadamente quadrática.
    * Variante insegura. Os quatro detetam o erro. O Spacer e os interpolantes demoram segundos até $N=8$; o PDR do professor demora 456 s em $N=7$ e esgota o tempo em $N=8$, apesar de acabar sempre em 7 frames: as obrigações tratadas crescem devagar (68 em $N=2$, 620 em $N=7$), mas cada consulta fica cada vez mais cara.
    """
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 6. Testes

    Os testes estão em `test_anel.py` e correm com `pytest` dentro desta pasta (a `pytest.ini` deixa de fora os mais lentos, marcados `slow`).

    | tipo | o que se verifica |
    |---|---|
    | correção do modelo | a transição em Z3 é igual à semântica em Python: para $N=2$ em todos os pares de estados (as duas variantes), para $N=3,4$ numa amostra; só há um estado inicial; o erro é "dois $c$" |
    | acessíveis | o número de estados acessíveis é $3N\cdot2^{N-1}$ ($N=2..7$) e nenhum é de erro; na variante há erros acessíveis |
    | $k$-indução | $N=2$ precisa de $k=5$; $N=3$ falha para $k=1..6$ com contra-exemplos válidos e inacessíveis; o ciclo de dois testemunhos; $P'$ é 1-indutiva |
    | invariantes | o manual passa nos dois verificadores; verificadores recusam um invariante fraco, um forte de mais e um não indutivo |
    | BMC | sem erro no anel original; na variante o traço mínimo tem 5 passos para $N=2..6$ e é validado em Python |
    | PDR do professor | a tradução do CFA reproduz a transição do anel e o domínio $\{0,1\}$ está em todos os ramos; a tradução do invariante volta a booleano; $N=2$ prova a segurança (`e_modelo` e `e_invariante`) e encontra o erro da variante com um traço válido; devolve `unknown` ao esgotar os passos; (lentos) $N=3$ |
    | PDR, interpolantes, Spacer | provam e o invariante confirma-se; na variante deteta-se o erro e os traços são válidos; veredictos iguais entre si e à enumeração; respeitam o timeout; o interpolante por CHC tem as três propriedades |
    | eficiência e escala (lentos) | PDR até $N=9$, interpolantes até $N=7$, Spacer até $N=8$, e $k$-indução a falhar com $k$ maior |
    """
    )
    return


@app.cell(hide_code=True)
def _(mo):
    correr_testes = mo.ui.switch(label="Correr os testes rápidos agora (cerca de 30 s)")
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
        "---\n## 7. Conclusões\n\n"
        + tabela(
            ["Alínea", "Resultado", "Técnica"],
            [
                ["1", "SFOTS proposicional com $3N$ variáveis; os estados acessíveis são $3N\\cdot2^{N-1}$ e nenhum é de erro", "SFOTS em Z3, enumeração em Python"],
                ["2", "$P=\\neg E$ não é $k$-indutiva para $N\\ge3$, qualquer que seja $k$: ciclo inacessível com dois testemunhos. Com $N=2$ fecha em $k=5$", "$k$-indução, contra-exemplos, ciclo explícito"],
                ["3", "Seguro para todos os $N$ medidos. Invariante indutivo extraído por cada algoritmo (PDR do professor, interpolantes, e também Spacer e o nosso PDR) e confirmado por Z3 e, até $N=4$, por enumeração", "PDR do `pdr_lia.py` com tradução booleano→inteiro; interpolantes por CHCs e rotina do majorante"],
                ["4", "A variante é insegura com traço mínimo de 5 transições; PDR, interpolantes e Spacer detetam-no", "BMC; PDR; interpolantes; Spacer"],
                ["5", "O PDR do professor é o mais lento (62 s em $N=4$, 752 s em $N=6$, e esgota 900 s em $N=7$; na variante chega a $N=7$ com 456 s). Sem ele, o Spacer é o mais rápido até $N\\approx10$ e o nosso PDR booleano depois; os interpolantes esgotam o tempo em $N=16$ mas visitam poucos pares $(n,m)$; o invariante do Spacer tem $2N(N-1)$ cláusulas", "medições de $N=2$ a $16$ (PDR do professor até $N=7$)"],
            ],
        )
        + "\nLimitações:\n\n"
        "* O PDR da alínea 3 é o do professor, mas por trabalhar com inteiros precisa da tradução booleano→inteiro (§3.1), e só escala até $N=6$ no anel seguro. O PDR booleano nosso (extra) não tem as otimizações habituais (por exemplo, elevação dos estados antes de os expandir), e por isso as contagens de consultas não são comparáveis com as de outras implementações.\n"
        "* O invariante do PDR do professor é válido mas pouco legível (cubos com literais contraditórios que o MBP produz), por isso não o comparámos em legibilidade com o $\\mathit{Inv}_0$.\n"
        "* Cada execução do Z3 prova a segurança para um $N$ concreto. O argumento de que $\\mathit{Inv}_0$ é invariante vale para todo o $N$, "
        "mas a prova mecanizada para todo $N$ não está feita.\n"
        "* A enumeração exaustiva do invariante só se faz até $N=4$."
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(
        r"""
    ---
    ## 8. Uso de ferramentas LLM

    Usámos o Claude (Anthropic) para nos ajudar na realização do projeto, e para esclarecer os conceitos do Capítulo 4
    (PDR, interpolantes e invariantes, CHCs). O código foi corrido e testado (§6), e os resultados que o notebook mostra são calculados pelo
    Z3 quando se executa, com a exceção da tabela de medições da §5, que está assinalada como guardada.

    A conversa com o Claude onde esclarecemos dúvidas deste exercício está em
    [https://claude.ai/share/b224f8bf-110b-4b84-aad5-cf1cf853a71c](https://claude.ai/share/b224f8bf-110b-4b84-aad5-cf1cf853a71c).
    """
    )
    return


if __name__ == "__main__":
    app.run()
