"""
Extra do Exercício 1: outras variantes do protocolo do anel.

Cada variante é um sistema de transições pequeno, escrito em Python puro e
explorado por pesquisa em largura. Para $N$ pequeno isto é uma resposta exata
(e independente de qualquer solver) à pergunta "esta variante continua segura?".

Variantes:
  bidirecional   o testemunho pode andar para o vizinho da direita ou da esquerda
  dois_um        dois testemunhos a disputar um único recurso (uma só secção crítica)
  dois_dois      dois testemunhos, cada um com o seu recurso (dois anéis independentes)
"""
from __future__ import annotations

from collections import deque

from anel_sfots import erro_ref, estado_inicial_ref, sucessores_ref


def _mover(est, N, i, j, regra, i_para):
    """Regras sair/passar com o destino do testemunho escolhido (j)."""
    w, c, t = est
    t2 = list(t)
    t2[i] = False
    t2[j] = True
    if regra == "sair":
        w2 = w[:i] + (False,) + w[i + 1:]
        c2 = c[:i] + (False,) + c[i + 1:]
        return (w2, c2, tuple(t2))
    return (w, c, tuple(t2))


def sucessores_bidirecional(est, N):
    w, c, t = est
    out = []
    for i in range(N):
        inativo = (not w[i]) and (not c[i])
        if inativo:
            out.append((f"pedir({i})", (w[:i] + (True,) + w[i + 1:], c, t)))
        if w[i] and t[i]:
            out.append((f"entrar({i})", (w[:i] + (False,) + w[i + 1:], c[:i] + (True,) + c[i + 1:], t)))
        for j, lado in (((i + 1) % N, "dir"), ((i - 1) % N, "esq")):
            if c[i]:
                out.append((f"sair({i},{lado})", _mover(est, N, i, j, "sair", i)))
            if inativo and t[i]:
                out.append((f"passar({i},{lado})", _mover(est, N, i, j, "passar", i)))
    return out


def ini_dois_testemunhos(N):
    w, c, t = estado_inicial_ref(N)
    return (w, c, (True, True) + (False,) * (N - 2))


def _bfs(ini, suc, erro):
    """Devolve (n_estados, traco_ate_erro ou None). O traço é uma lista de regras."""
    vistos = {ini: (None, None)}
    fila = deque([ini])
    while fila:
        s = fila.popleft()
        if erro(s):
            regras = []
            while vistos[s][0] is not None:
                s, r = vistos[s][0], vistos[s][1]
                regras.append(r)
            return len(vistos), regras[::-1]
        for r, s2 in suc(s):
            if s2 not in vistos:
                vistos[s2] = (s, r)
                fila.append(s2)
    return len(vistos), None


def analisa(variante: str, N: int):
    """Devolve (estados explorados, traço mais curto até ao erro ou None)."""
    if variante == "original":
        return _bfs(estado_inicial_ref(N), lambda s: sucessores_ref(s, N), erro_ref)
    if variante == "bidirecional":
        return _bfs(estado_inicial_ref(N), lambda s: sucessores_bidirecional(s, N), erro_ref)
    if variante == "dois_um":
        return _bfs(ini_dois_testemunhos(N), lambda s: sucessores_ref(s, N), erro_ref)
    if variante == "dois_dois":
        ini = (estado_inicial_ref(N), estado_inicial_ref(N))

        def suc(par):
            a, b = par
            return ([(f"A:{r}", (x, b)) for r, x in sucessores_ref(a, N)]
                    + [(f"B:{r}", (a, x)) for r, x in sucessores_ref(b, N)])

        return _bfs(ini, suc, lambda par: erro_ref(par[0]) or erro_ref(par[1]))
    raise ValueError(variante)
