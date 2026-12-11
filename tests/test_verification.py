#!/usr/bin/env python3
"""Pytest verification & adversarial test suite for Erdos Problem #273 frontier certificates."""
from __future__ import annotations

import json
import pathlib
import shutil
import subprocess
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
LEAN = ROOT / "lean"
sys.path.insert(0, str(SRC))

import ast_zero_float_audit as audit  # noqa: E402
import verify_erdos273_exactQ as verifier  # noqa: E402


def _pure_python_smooth_sum_w(
    q_init: int, x_lim: int, p0_min: int, mode_flag: int, excl_pow2: int, w_scale: int
) -> tuple[int, int, int]:
    """Independent pure-Python replay of exact_smooth_sum.c."""
    ps = [p for p in verifier.sieve_primes(q_init) if not (mode_flag == 2 and p == 3)]
    total_scaled = 0
    hits = 0
    scnt = 0

    def dfs(idx: int, cur: int) -> None:
        nonlocal total_scaled, hits, scnt
        scnt += 1
        if cur >= 4 and cur + 1 >= p0_min:
            is_pow2 = (cur & (cur - 1)) == 0
            if not (excl_pow2 and is_pow2):
                if verifier.is_prime_det64(cur + 1):
                    total_scaled += (w_scale + cur - 1) // cur
                    hits += 1
        for j in range(idx, len(ps)):
            p = ps[j]
            if p == 2 and mode_flag in (1, 3):
                continue
            if mode_flag == 3 and cur % p == 0:
                continue
            if cur <= x_lim // p:
                dfs(j, cur * p)
            else:
                break

    dfs(0, 2)
    return total_scaled, hits, scnt


def test_ast_zero_float_and_zero_libm() -> None:
    counts = audit.audit_python_zero_float(SRC / "verify_erdos273_exactQ.py")
    assert counts == (0, 0, 0, 0), f"Zero-float AST audit failed: {counts}"

    c_bin = verifier.ensure_c_binary()
    bad_syms = audit.audit_c_zero_libm(c_bin)
    assert bad_syms == [], f"Unexpected libm symbols in C kernel: {bad_syms}"


def test_c_kernel_matches_pure_python_independent_replay() -> None:
    # Exact bit-for-bit agreement on Theorem 3B (squarefree, Q1=29, X=10^6)
    # and Theorem 3A (4 nmid Q, Q1=37, X=10^6) and Theorem 3C (3 nmid Q, Q1=47, X=10^6)
    cases = [
        (29, 10**6, 5, 3, 1),
        (37, 10**6, 5, 1, 1),
        (47, 10**6, 5, 2, 1),
        (53, 10**6, 307, 0, 0),
    ]
    for q_init, x_lim, p0_min, mode, excl in cases:
        c_res = verifier.exact_smooth_sum_w(q_init, x_lim, p0_min, mode, excl)
        py_res = _pure_python_smooth_sum_w(q_init, x_lim, p0_min, mode, excl, verifier.W)
        assert c_res == py_res, f"Mismatch on case {(q_init, x_lim, p0_min, mode, excl)}: C={c_res} vs Py={py_res}"


def test_all_four_theorems_end_to_end() -> None:
    rc = verifier.main()
    assert rc == 0
    report = json.loads((ROOT / "data" / "cert_erdos273_report.json").read_text(encoding="utf-8"))
    assert report["theorem_1"]["num_moduli"] == 12
    assert report["theorem_1"]["lcm"] == 360
    assert report["theorem_1"]["reciprocal_sum"] == "23/18"
    assert report["theorem_3"]["thm3A_4_divides_Q"]["total_W"] < verifier.W
    assert report["theorem_3"]["thm3B_squarefree"]["total_W"] < verifier.W
    assert report["theorem_3"]["thm3C_3_divides_Q"]["total_W"] < verifier.W
    assert report["theorem_4"]["p_min_upper"] == 293
    assert report["theorem_4"]["total_W"] == 991319507182
    assert report["theorem_4"]["total_W"] < verifier.W


def test_adversarial_tampering_rejected() -> None:
    # 1. Every single class in the 12-modulus Theorem 1B certificate is essential (irredundant)
    full_sys = [
        (0, 2), (1, 4), (3, 6), (1, 10), (7, 12), (11, 18),
        (17, 30), (23, 36), (35, 40), (23, 60), (71, 72), (179, 180),
    ]
    for idx in range(len(full_sys)):
        sub = full_sys[:idx] + full_sys[idx + 1 :]
        uncovered = [x for x in range(360) if not any((x - a) % m == 0 for a, m in sub)]
        assert len(uncovered) >= 1, f"Class {full_sys[idx]} was redundant!"
    # Specifically, removing (179, 180) leaves exactly 179 mod 360 uncovered
    sub_last = full_sys[:-1]
    assert [x for x in range(360) if not any((x - a) % m == 0 for a, m in sub_last)] == [179]

    # 2. Invalid ell >= log(b) must fail verify_exp_lt
    with pytest.raises(AssertionError):
        verifier.verify_exp_lt(8600, 1000, 5132)  # e^8.6 ~ 5431.6 > 5132

    # 3. Valid ell = 8.54 < log(5132) ~ 8.54325 must pass
    assert verifier.verify_exp_lt(8540, 1000, 5132) is True


def test_lean4_standalone_and_axiom_audit() -> None:
    lean_bin = shutil.which("lean")
    if lean_bin is None:
        pytest.skip("lean binary not installed in PATH")
    proc = subprocess.run(
        [lean_bin, "-DwarningAsError=true", str(LEAN / "Erdos273Frontier.lean")],
        capture_output=True,
        text=True,
        check=True,
    )
    out = proc.stdout + proc.stderr
    assert "sorryAx" not in out
    assert "Classical.choice" not in out
    assert "Lean.ofReduceBool" not in out
    assert "Lean.trustCompiler" not in out
    for thm in (
        "even_split_forward",
        "even_split_converse",
        "even_split_dichotomy",
        "erdos_273_variant_three",
        "covering_density_ge_one",
        "mod3_of_prime_minus_one_not_dvd3",
        "mod3_even_char_sum_eq",
        "fermat_composite_2_31",
        "cubic_excess_bound",
        "pos_part_add_le",
        "distortion_fibre_conservation",
        "smooth235_total_lt_one",
    ):
        assert f"Erdos273Frontier.{thm}" in out
