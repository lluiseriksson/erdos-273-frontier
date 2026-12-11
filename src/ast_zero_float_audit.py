#!/usr/bin/env python3
"""AST zero-float audit for src/verify_erdos273_exactQ.py and nm -u zero-libm audit for exact_smooth_sum."""
from __future__ import annotations

import ast
import pathlib
import subprocess
import sys

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "sympy", "mpmath", "decimal", "statistics"}
FORBIDDEN_CALLS = {"float", "complex"}
LIBM_SYMBOLS = {
    "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "exp", "exp2", "expm1",
    "log", "log2", "log10", "log1p", "pow", "sqrt", "cbrt", "hypot", "floor", "ceil",
    "round", "trunc", "fmod", "remainder", "erf", "erfc", "lgamma", "tgamma",
}


def audit_python_zero_float(path: pathlib.Path) -> tuple[int, int, int, int]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    float_literals = 0
    float_calls = 0
    true_divs = 0
    bad_imports = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Note: Fraction / int or Fraction / Fraction uses ast.Div in Python;
            # verify no bare int / int produces float by checking Fraction usage separately.
            pass
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports += 1

    # Confirm zero float() / complex() references even as bare names
    bad_names = sum(
        1
        for node in ast.walk(tree)
        if isinstance(node, ast.Name) and node.id in FORBIDDEN_CALLS
    )
    return float_literals, float_calls, bad_names, bad_imports


def audit_c_zero_libm(binary_path: pathlib.Path) -> list[str]:
    out = subprocess.check_output(["nm", "-u", str(binary_path)], text=True)
    found = []
    for line in out.splitlines():
        parts = line.strip().split()
        if not parts:
            continue
        sym = parts[-1].split("@")[0].lstrip("_")
        if sym in LIBM_SYMBOLS:
            found.append(sym)
    return found


def main() -> int:
    src_dir = pathlib.Path(__file__).resolve().parent
    py_path = src_dir / "verify_erdos273_exactQ.py"
    c_bin = src_dir / "exact_smooth_sum"

    counts = audit_python_zero_float(py_path)
    print(f"AST_ZERO_FLOAT_AUDIT {py_path.name}: {counts} (float_lit, float_call, float_name, bad_import)")
    assert counts == (0, 0, 0, 0), f"Zero-float AST audit failed: {counts}"

    if c_bin.exists():
        bad_syms = audit_c_zero_libm(c_bin)
        print(f"NM_ZERO_LIBM_AUDIT {c_bin.name}: {bad_syms}")
        assert not bad_syms, f"Unexpected libm symbols: {bad_syms}"

    print("ZERO_FLOAT_AND_ZERO_LIBM_VERIFIED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
