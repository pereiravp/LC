"""Medições do Spacer no Exercício 2. Cada medição corre num processo à parte.

    python medir.py w modo orientacao delta timeout pos_condicao
        delta = 0 usa B_max, delta = 1 usa B_max + 1; pos_condicao = 0 ou 1
"""
import json
import subprocess
import sys

from raiz_analise import seguro_spacer


def medir(w, modo, orient, delta, timeout_s, pos_condicao=False):
    from raiz_cfa import b_maximo
    r = seguro_spacer(w, b_maximo(w) + delta, modo, orient, pos_condicao, timeout_s)
    return {k: r.get(k) for k in ("w", "B", "modo", "orientacao", "pos_condicao", "veredicto", "segundos", "niveis", "lemas")}


def medir_isolado(w, modo, orient, delta, timeout_s, pos_condicao=False):
    cmd = [sys.executable, __file__, str(w), modo, orient, str(delta), str(timeout_s), "1" if pos_condicao else "0"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s + 40)
        return json.loads(p.stdout.strip().splitlines()[-1])
    except Exception:
        return {"w": w, "modo": modo, "orientacao": orient, "pos_condicao": pos_condicao,
                "veredicto": "timeout", "segundos": timeout_s + 40, "niveis": None}


if __name__ == "__main__":
    w, modo, orient, delta, to, pc = sys.argv[1:7]
    print(json.dumps(medir(int(w), modo, orient, int(delta), float(to), pc == "1"), default=str))
