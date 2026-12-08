"""
Acesso ao PDR do professor (`pdr_lia.py`, repositório LC) sem o reimplementar.

O `pdr_lia.py` é um notebook marimo: as classes `CFA` e `PDR` e as funções `e_modelo`,
`concretiza` e `spacer` estão definidas dentro de células, por isso não se podem
importar com `import`. Este módulo lê o ficheiro, extrai o código dessas definições,
sem o alterar, e executa-o num espaço de nomes próprio. O resultado é o mesmo código
do professor, usado como biblioteca.
"""
from __future__ import annotations

import ast
from pathlib import Path

import z3

_NOMES = ("mbp", "literais", "conj", "CFA", "Limite", "PDR", "e_modelo", "concretiza", "spacer")


def carregar(caminho: str | Path | None = None) -> dict:
    caminho = Path(caminho) if caminho else Path(__file__).with_name("pdr_lia.py")
    arvore = ast.parse(caminho.read_text(encoding="utf-8"))
    defs = {}
    for celula in arvore.body:
        if isinstance(celula, ast.FunctionDef):
            for no in celula.body:
                if isinstance(no, (ast.ClassDef, ast.FunctionDef)) and no.name in _NOMES:
                    defs[no.name] = no
    em_falta = [n for n in _NOMES if n not in defs]
    if em_falta:
        raise RuntimeError(f"definições não encontradas em {caminho.name}: {em_falta}")
    modulo = ast.Module(body=[defs[n] for n in _NOMES], type_ignores=[])
    ast.fix_missing_locations(modulo)
    ns = {"z3": z3}
    exec(compile(modulo, str(caminho), "exec"), ns)
    return {n: ns[n] for n in _NOMES}


_P = carregar()
CFA, PDR, Limite = _P["CFA"], _P["PDR"], _P["Limite"]
e_modelo, concretiza, spacer = _P["e_modelo"], _P["concretiza"], _P["spacer"]
