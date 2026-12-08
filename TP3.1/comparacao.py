"""
Comparação do PDR, dos interpolantes e invariantes e do Spacer para N crescente.

`correr` executa um algoritmo num anel e devolve um dicionário com tempo, número
de iterações e dimensão do invariante. `correr_isolado` faz o mesmo num processo à
parte (o Spacer e o Z3 podem rebentar dentro de um kernel de notebook, e assim um
timeout ou uma falha não levam o resto consigo).

Uso na linha de comandos:
    python comparacao.py pdr 5            # um algoritmo, um N
    python comparacao.py tabela 2 3 4 5   # os três algoritmos para cada N
"""
from __future__ import annotations

import json
import subprocess
import sys
import time

from anel_sfots import (
    Anel, bits_para_tuplo, mostrar_traco, rotular_estados, verificar_invariante,
    verificar_por_enumeracao,
)

ALGORITMOS = ("pdr_lia", "pdr", "interpolantes", "spacer")
NOMES = {"pdr_lia": "PDR (pdr_lia.py)", "pdr": "PDR booleano (nosso)",
         "interpolantes": "interpolantes e invariantes", "spacer": "Spacer"}


def correr(alg: str, N: int, regenera: bool = False, timeout_s: float = 120.0,
           verificar: bool = True, generalizar: bool = True) -> dict:
    sf = Anel(N, regenera)
    out = {"alg": alg, "N": N, "regenera": regenera}
    try:
        if alg == "pdr_lia":
            from pdr_anel import pdr_professor
            r = pdr_professor(sf, max_N=2 * N + 12, max_passos=20000, generalizar=generalizar)
            out.update(veredicto=r["veredicto"], segundos=r["segundos"],
                       iteracoes=r["iteracoes"], consultas=r["obrigacoes"])
            inv = r.get("invariante")
            if r.get("e_modelo") is not None:
                out["e_modelo_pdr_lia"] = r["e_modelo"]
            if r.get("traco"):
                out["traco"] = mostrar_traco(r["traco"])
        elif alg == "pdr":
            from pdr import pdr
            r = pdr(sf, timeout_s=timeout_s, generalizar=generalizar)
            out.update(veredicto=r.veredicto, segundos=r.estatisticas["segundos"],
                       iteracoes=r.estatisticas["niveis"],
                       consultas=r.estatisticas["consultas_sat"],
                       literais=r.estatisticas.get("literais"))
            inv = r.invariante
            if r.traco:
                est = [bits_para_tuplo(b, N) for b in r.traco]
                out["traco"] = mostrar_traco(rotular_estados(N, est, regenera))
        elif alg == "interpolantes":
            from interp import interpolantes_invariantes
            r = interpolantes_invariantes(sf, timeout_s=timeout_s)
            out.update(veredicto=r.veredicto, segundos=r.estatisticas["segundos"],
                       iteracoes=r.estatisticas["iteracoes"],
                       consultas=r.estatisticas["interpolantes"], n=r.n, m=r.m,
                       passos_S=r.estatisticas["passos_S"])
            inv = r.invariante
            if r.traco:
                out["traco"] = mostrar_traco(r.traco)
        elif alg == "spacer":
            from chc import spacer_sfots
            r = spacer_sfots(sf, int(timeout_s * 1000))
            if r.seguro is None:
                out.update(veredicto="timeout", segundos=r.estatisticas["segundos"])
                return out
            out.update(veredicto="safe" if r.seguro else "unsafe",
                       segundos=r.estatisticas["segundos"],
                       iteracoes=r.estatisticas["niveis"],
                       consultas=r.estatisticas["consultas"])
            inv = r.invariante
        else:
            raise ValueError(alg)
    except Exception as e:                      # timeout do PDR ou dos interpolantes
        out.update(veredicto="timeout", segundos=None, erro=type(e).__name__)
        return out
    if inv is not None:
        out["clausulas"] = inv.clausulas
        out["nos"] = inv.nos
        out["invariante_texto"] = inv.texto(sf.nomes(), limite=60)
        if verificar:
            v = verificar_invariante(sf, inv)
            out["invariante_ok_z3"] = v["ok"]
            if N <= 4:
                out["invariante_ok_enum"] = verificar_por_enumeracao(N, inv)["ok"]
    return out


def correr_isolado(alg: str, N: int, regenera: bool = False, timeout_s: float = 120.0,
                   verificar: bool = True, generalizar: bool = True) -> dict:
    cmd = [sys.executable, __file__, "um", alg, str(N), "1" if regenera else "0",
           str(timeout_s), "1" if verificar else "0", "1" if generalizar else "0"]
    t0 = time.perf_counter()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s + 30)
        return json.loads(p.stdout.strip().splitlines()[-1])
    except subprocess.TimeoutExpired:
        return {"alg": alg, "N": N, "regenera": regenera, "veredicto": "timeout",
                "segundos": time.perf_counter() - t0}
    except Exception as e:
        return {"alg": alg, "N": N, "regenera": regenera, "veredicto": "erro",
                "erro": str(e)[:80], "segundos": None}


def tabela(Ns, timeout_s: float = 120.0, regenera: bool = False, algs=ALGORITMOS) -> list:
    linhas = []
    for N in Ns:
        for a in algs:
            linhas.append(correr_isolado(a, N, regenera, timeout_s))
    return linhas


if __name__ == "__main__":
    modo = sys.argv[1]
    if modo == "um":
        alg, N, reg, to, ver, gen = sys.argv[2:8]
        print(json.dumps(correr(alg, int(N), reg == "1", float(to), ver == "1", gen == "1")))
    elif modo == "tabela":
        for l in tabela([int(x) for x in sys.argv[2:]], 120.0):
            print(json.dumps(l), flush=True)
    else:
        alg, N = modo, int(sys.argv[2])
        print(json.dumps(correr(alg, N), indent=1))
