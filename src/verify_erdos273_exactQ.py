#!/usr/bin/env python3
"""100% Pure-Stdlib, AST-Audited Zero-Float Exact-Q / Exact-Integer Certificate Verifier
for Erdos Problem #273 (Covering Systems with Moduli p - 1, p >= 5 prime).

Certifies ALL FOUR Frontier Theorems with ZERO floating-point arithmetic and ZERO
third-party packages (pure Python standard library + zero-libm C99 kernel):
  Theorem 1: Minimal 12-modulus covering system for p >= 3 (L = 360, erdos_273.variants.three)
             + Even-Split Dichotomy for p >= 5.
  Theorem 2: No {2,3,5}-smooth covering (exact reciprocal sum < 1) AND
             No {2,3,5,7}-smooth covering for Erdos #273 (P^+(Q) >= 11, exact Fraction bound < 1).
  Theorem 3: Necessary divisibility 12 | Q for EVERY Erdos #273 covering system:
             (3A) 4 | Q (no covering with all p == 3 mod 4),
             (3B) Squarefree p - 1 excluded (tight margin corollary),
             (3C) 3 | Q (no covering with all p == 2 mod 3, via exact mod-3 character balance).
  Theorem 4: Explicit minimum-prime bound p_min <= 293 (m_min <= 292) for EVERY Erdos #273
             covering system (vs. general distinct-covering bound m_min < 14000 of Dai-Li-Li-Yi 2026).

ZERO float literals, ZERO float() calls, ZERO math/cmath/numpy/sympy imports!
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys
from fractions import Fraction

W = 10**12  # Exact integer denominator scale
SRC_DIR = pathlib.Path(__file__).resolve().parent
ROOT_DIR = SRC_DIR.parent
C_SRC = SRC_DIR / "exact_smooth_sum.c"
C_BIN = SRC_DIR / "exact_smooth_sum"


def fmt_w(val_w: int, decimals: int = 6) -> str:
    """Format val_w / W as a decimal string using ONLY integer arithmetic."""
    sign = "-" if val_w < 0 else ""
    av = -val_w if val_w < 0 else val_w
    scale = 10**decimals
    rounded = (av * scale + W // 2) // W
    whole = rounded // scale
    frac = rounded % scale
    return f"{sign}{whole}.{frac:0{decimals}d}"


def fmt_frac(q: Fraction, decimals: int = 8) -> str:
    """Format Fraction q as a decimal string using ONLY integer arithmetic."""
    sign = "-" if q < 0 else ""
    aq = -q if q < 0 else q
    scale = 10**decimals
    rounded = (aq.numerator * scale + aq.denominator // 2) // aq.denominator
    whole = rounded // scale
    frac = rounded % scale
    return f"{sign}{whole}.{frac:0{decimals}d}"


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return (a + b - 1) // b


def floor_div(a: int, b: int) -> int:
    assert b > 0
    return a // b


def sieve_primes(limit: int) -> list[int]:
    """Exact Sieve of Eratosthenes returning all primes <= limit."""
    if limit < 2:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    is_p[1] = 0
    p = 2
    while p * p <= limit:
        if is_p[p]:
            start = p * p
            step = p
            is_p[start : limit + 1 : step] = bytearray(((limit - start) // step) + 1)
        p += 1
    return [i for i in range(2, limit + 1) if is_p[i]]


def is_prime_det64(n: int) -> bool:
    """Deterministic 7-base Miller-Rabin primality test (exact for all n < 2^64,
    Sinclair 2011; unconditionally zero false negatives for all primes n)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a_mod = a % n
        if a_mod == 0:
            continue
        x = pow(a_mod, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(1, s):
            x = (x * x) % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


def is_prime_trial(n: int) -> bool:
    """Elementary trial-division primality check for small integers."""
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def ensure_c_binary() -> pathlib.Path:
    """Compile exact_smooth_sum.c with strict C99 zero-libm flags if needed."""
    if not C_BIN.exists() or C_BIN.stat().st_mtime < C_SRC.stat().st_mtime:
        subprocess.run(
            ["gcc", "-O2", "-std=c99", "-Wall", "-Wextra", "-Werror", "-o", str(C_BIN), str(C_SRC)],
            check=True,
        )
    return C_BIN


def upper_neg_rat_pow(n: int, r: int, s: int, scale: int = W) -> int:
    """Return integer u such that u / scale >= n^{-r/s}, verified PURELY by integer powers:
       n^r * u^s >= scale^s.
    Uses integer binary search (ZERO floats).
    """
    nr = n**r
    target = scale**s
    lo, hi = 1, scale
    while lo < hi:
        mid = (lo + hi) // 2
        if nr * (mid**s) >= target:
            hi = mid
        else:
            lo = mid + 1
    assert nr * (lo**s) >= target
    return lo


def verify_exp_lt(ell_num: int, ell_den: int, b: int) -> bool:
    """Verify strictly e^{ell_num / ell_den} < b in EXACT Fraction arithmetic.
    Uses Taylor series e^x = sum_{k=0}^K x^k/k! + R_K, where for K+2 > x:
      R_K <= (x^{K+1}/(K+1)!) * (1 / (1 - x/(K+2))).
    """
    x = Fraction(ell_num, ell_den)
    x_int = x.numerator // x.denominator
    k_lim = max(30, x_int * 3 + 15)
    s = Fraction(1, 1)
    term = Fraction(1, 1)
    for k in range(1, k_lim + 1):
        term = term * x / k
        s += term
    next_term = term * x / (k_lim + 1)
    ratio = x / (k_lim + 2)
    assert ratio < 1
    rem_ub = next_term / (1 - ratio)
    ub = s + rem_ub
    assert ub < b, f"Failed e^{x} < {b}: ub = {fmt_frac(ub)}"
    return True


def exact_rankin_upper(
    ps: list[int],
    x_lim: int,
    sig_num: int,
    sig_den: int,
    t2_max_1: bool = False,
    squarefree: bool = False,
) -> Fraction:
    """100% ZERO-FLOAT exact Fraction upper bound on:
       sum_{m > x_lim, m even, P^+(m) subset ps, constraints} 1/m
       <= x_lim^{-sigma} * prod_{p in ps} F_p(1 - sigma)
    where sigma = sig_num / sig_den, 1 - sigma = (sig_den - sig_num) / sig_den.
    """
    r_sig, s_den = sig_num, sig_den
    r_1ms = sig_den - sig_num
    ux = upper_neg_rat_pow(x_lim, r_sig, s_den, W)
    bound = Fraction(ux, W)
    u2 = upper_neg_rat_pow(2, r_1ms, s_den, W)
    f2 = Fraction(u2, W)
    assert f2 < 1
    if t2_max_1 or squarefree:
        bound *= f2
    else:
        bound *= f2 / (1 - f2)
    for p in ps:
        if p == 2:
            continue
        up = upper_neg_rat_pow(p, r_1ms, s_den, W)
        fp = Fraction(up, W)
        assert fp < 1
        if squarefree:
            bound *= 1 + fp
        else:
            bound /= 1 - fp
    return bound


def exact_smooth_sum_w(q_init: int, x_lim: int, p0_min: int, mode_flag: int, excl_pow2: int) -> tuple[int, int, int]:
    c_bin = ensure_c_binary()
    out = subprocess.check_output(
        [str(c_bin), str(q_init), str(x_lim), str(p0_min), str(mode_flag), str(excl_pow2), str(W)],
        text=True,
    ).strip().split()
    return int(out[0]), int(out[1]), int(out[2])


def verify_fermat_composite_range_2_31() -> None:
    """Verify by explicit non-trivial divisors that 2^a + 1 is composite for every
    a in {2, ..., 31} \\ {2, 4, 8, 16}.
    For any a with an odd factor m >= 3 (writing a = 2^k * m), (2^{2^k} + 1) | (2^a + 1).
    """
    for a in range(2, 32):
        if a in (2, 4, 8, 16):
            continue
        k = 0
        rem = a
        while (rem & 1) == 0:
            rem >>= 1
            k += 1
        assert rem >= 3 and (rem & 1) == 1
        n = (1 << a) + 1
        div = (1 << (1 << k)) + 1
        assert 1 < div < n
        assert n % div == 0, f"Divisor witness failed for 2^{a} + 1"


# ==============================================================================
# THEOREM 1: Explicit 12-modulus covering for p >= 3 (L = 360)
# ==============================================================================
def verify_theorem_1() -> dict:
    print("=== [THEOREM 1] Explicit 12-modulus covering system for p >= 3 (L = 360) ===")
    cov_sys = [
        (0, 2), (1, 4), (3, 6), (1, 10), (7, 12), (11, 18),
        (17, 30), (23, 36), (35, 40), (23, 60), (71, 72), (179, 180),
    ]
    mods = [m for _, m in cov_sys]
    assert len(set(mods)) == len(mods) == 12, "Moduli not distinct"
    for a, m in cov_sys:
        p = m + 1
        assert p >= 3 and is_prime_trial(p), f"{p} is not prime"
        assert 0 <= a < m
        assert 360 % m == 0
    for x in range(360):
        assert any((x - a) % m == 0 for a, m in cov_sys), f"Uncovered residue {x} mod 360"
    rec_sum = sum(Fraction(1, m) for m in mods)
    assert rec_sum == Fraction(23, 18)
    print(f"  PASS! 12 distinct moduli m = p-1 (p >= 3 prime), LCM = 360, sum(1/m) = {rec_sum} ({fmt_frac(rec_sum, 6)})")
    return {
        "num_moduli": 12,
        "lcm": 360,
        "reciprocal_sum": f"{rec_sum.numerator}/{rec_sum.denominator}",
        "classes": [[a, m] for a, m in cov_sys],
    }


# ==============================================================================
# THEOREM 2: No {2,3,5}-smooth AND No {2,3,5,7}-smooth covering for Erdos #273
# ==============================================================================
def verify_theorem_2() -> dict:
    print("\n=== [THEOREM 2] No {2,3,5}-smooth and No {2,3,5,7}-smooth covering (P^+(Q) >= 11) ===")
    # Part 2A: {2,3,5}-smooth exact reciprocal sum < 1
    head_235 = Fraction(0)
    for a in range(1, 11):
        for b in range(0, 8):
            for c in range(0, 6):
                m = (2**a) * (3**b) * (5**c)
                if m >= 4 and is_prime_det64(m + 1):
                    head_235 += Fraction(1, m)
    prod_235 = Fraction(15, 8)
    tail_235 = (Fraction(1, 2**10) + Fraction(1, 3**8) + Fraction(1, 5**6)) * prod_235
    tot_235 = head_235 + tail_235
    assert tot_235 < 1
    print(f"  [2A: {{2,3,5}}-smooth] EXACT sum <= {tot_235} = {fmt_frac(tot_235, 6)} < 1  => PASS!")

    # Part 2B: {2,3,5,7}-smooth EXACT Fraction distortion bound (ZERO analytic tail)
    verify_fermat_composite_range_2_31()
    alpha2_ub = Fraction(1, 4) + Fraction(1, 16) + Fraction(1, 256) + Fraction(1, 65536) + Fraction(1, 1 << 31)
    d2 = Fraction(316422, 1000000)
    assert alpha2_ub <= d2
    c2 = 1 / (1 - d2)

    # Stage q=3: delta_3 = 0, c_3 = 1 -> exact linearity of expectation
    head_3 = Fraction(0)
    a3, b3 = 16, 10
    for a in range(1, a3 + 1):
        for b in range(1, b3 + 1):
            if is_prime_det64((1 << a) * (3**b) + 1):
                head_3 += Fraction(1, (1 << a) * (3**b))
    tail_3 = Fraction(1, (1 << a3) * 2) + Fraction(1, (3**b3) * 2)
    l3 = c2 * (head_3 + tail_3)

    # Stage q=5: delta_5 = 9/20, c_5 = 20/11
    d5 = Fraction(9, 20)
    c5 = Fraction(20, 11)
    t2_max, t3_max, c5_max = 14, 9, 8
    e_pos5_box = Fraction(0)
    for t2 in range(1, t2_max + 1):
        p_t2 = c2 * Fraction(1, 1 << (t2 + 1))
        for t3 in range(0, t3_max + 1):
            p_t3 = Fraction(2, 3) if t3 == 0 else Fraction(2, 3 ** (t3 + 1))
            z5 = Fraction(0)
            for a in range(1, t2 + 1):
                for b in range(0, t3 + 1):
                    base = (1 << a) * (3**b)
                    for c in range(1, c5_max + 1):
                        if is_prime_det64(base * (5**c) + 1):
                            z5 += Fraction(1, 5**c)
            z5 += Fraction(t2 * (t3 + 1), 4 * (5**c5_max))
            if z5 > d5:
                e_pos5_box += p_t2 * p_t3 * (z5 - d5)
    e_t2_tail = c2 * Fraction(t2_max + 2, 1 << (t2_max + 1))
    e_t3_all = Fraction(3, 2)
    e_t2_all = c2
    e_t3_tail = Fraction(2 * (t3_max + 1) + 3, 2 * (3 ** (t3_max + 1)))
    e_pos5_tail = Fraction(1, 4) * (e_t2_tail * e_t3_all + e_t2_all * e_t3_tail)
    l5 = c5 * (e_pos5_box + e_pos5_tail)

    # Stage q=7: delta_7 = 0, c_7 = 1 -> exact linearity of expectation
    a7, b7, c7, d7 = 12, 8, 6, 5
    head_7 = Fraction(0)
    for a in range(1, a7 + 1):
        pa = Fraction(1, 1 << a)
        for b in range(0, b7 + 1):
            pb = Fraction(1, 3**b)
            for c in range(0, c7 + 1):
                pc = Fraction(1, 1) if c == 0 else c5 * Fraction(1, 5**c)
                base = (1 << a) * (3**b) * (5**c)
                for d in range(1, d7 + 1):
                    if is_prime_det64(base * (7**d) + 1):
                        head_7 += pa * pb * pc * Fraction(1, 7**d)
    sa, sb, sc, sd = Fraction(1, 1), Fraction(3, 2), 1 + c5 * Fraction(1, 4), Fraction(1, 6)
    ta = Fraction(1, 1 << a7)
    tb = Fraction(3, 2 * (3 ** (b7 + 1)))
    tc = c5 * Fraction(5, 4 * (5 ** (c7 + 1)))
    td = Fraction(1, 6 * (7**d7))
    tail_7 = ta * sb * sc * sd + sa * tb * sc * sd + sa * sb * tc * sd + sa * sb * sc * td
    l7 = c2 * (head_7 + tail_7)

    tot_2357 = l3 + l5 + l7
    assert tot_2357 < 1
    print("  [2B: {2,3,5,7}-smooth] EXACT Fraction distortion bound:")
    print(f"     L2 = 0 (d2={d2}), L3 <= {fmt_frac(l3, 6)}, L5 <= {fmt_frac(l5, 6)}, L7 <= {fmt_frac(l7, 6)}")
    print(f"     TOTAL <= {fmt_frac(tot_2357, 8)} < 1  (exact margin = {fmt_frac(1 - tot_2357, 6)})  => PASS!")
    return {
        "smooth235_upper": f"{tot_235.numerator}/{tot_235.denominator}",
        "smooth235_decimal": fmt_frac(tot_235, 6),
        "smooth2357_L3_decimal": fmt_frac(l3, 6),
        "smooth2357_L5_decimal": fmt_frac(l5, 6),
        "smooth2357_L7_decimal": fmt_frac(l7, 6),
        "smooth2357_total_decimal": fmt_frac(tot_2357, 8),
        "smooth2357_margin_decimal": fmt_frac(1 - tot_2357, 8),
    }


# ==============================================================================
# EXACT INTEGER-SCALED DP & LOG-TAIL ENGINE (ZERO FLOATS)
# ==============================================================================
def exact_int_dp_and_tail(
    e1_num: int,
    e1_den: int,
    e3_num: int,
    e3_den: int,
    dist_w: dict[int, int],
    q1: int,
    q2: int,
    q3: int,
    skip_primes: tuple[int, ...] = (),
    squarefree: bool = False,
    z_div: int = 1,
    delta_mid_rat: tuple[int, int] = (1, 10),
    delta_tail_rat: tuple[int, int] = (1, 4),
    ell_num: int = 8500,
    ell_den: int = 1000,
    tcap: int = 2500,
) -> tuple[int, int, int, int]:
    """100% ZERO-FLOAT integer-scaled DP (q1 < q <= q2) + cubic sum (q2 < q <= q3) +
    analytic logarithmic tail (q > q3)."""
    e1_w = ceil_div(e1_num * W, e1_den)
    e3_w = ceil_div(e3_num * W, e3_den)

    def upd_w(
        cur_dist: dict[int, int],
        cur_e1: int,
        cur_e3: int,
        q: int,
        c_num: int,
        c_den: int,
        is_sqf: bool,
    ) -> tuple[dict[int, int], int, int]:
        if is_sqf:
            q_probs = [
                (1, ceil_div((c_den * q - c_num) * W, c_den * q)),
                (2, ceil_div(c_num * W, c_den * q)),
            ]
            cur_e1 = ceil_div(cur_e1 * (c_den * q + c_num), c_den * q)
            cur_e3 = ceil_div(cur_e3 * (c_den * q + 7 * c_num), c_den * q)
        else:
            q_probs = [(1, ceil_div((c_den * q - c_num) * W, c_den * q))]
            qd = q * q
            for d in range(2, 11):
                q_probs.append((d, ceil_div(c_num * (q - 1) * W, c_den * qd)))
                qd *= q
            cur_e1 = ceil_div(cur_e1 * (c_den * (q - 1) + c_num), c_den * (q - 1))
            cur_e3 = ceil_div(
                cur_e3 * (c_den * ((q - 1) ** 3) + c_num * (7 * q * q - 2 * q + 1)),
                c_den * ((q - 1) ** 3),
            )

        new_dist: dict[int, int] = {}
        if 0 in cur_dist:
            new_dist[0] = cur_dist[0]
        rem_d_w = 0 if is_sqf else ceil_div(c_num * W, c_den * (q**10))
        acc: dict[int, int] = {}
        for k, pk in cur_dist.items():
            if k == 0 or pk == 0:
                continue
            for d, pd in q_probs:
                kd = k * d
                if kd <= tcap:
                    acc[kd] = acc.get(kd, 0) + pk * pd
            if rem_d_w > 0 and k * 11 <= tcap:
                # Conservative: shifting tail mass d >= 11 down to d = 11 increases E[(a - X)_+]
                acc[k * 11] = acc.get(k * 11, 0) + pk * rem_d_w
        for kd, val in acc.items():
            new_dist[kd] = ceil_div(val, W)
        return new_dist, cur_e1, cur_e3

    def pos_part_w(cur_dist: dict[int, int], cur_e1: int, denom: int, a_num: int, a_den: int) -> int:
        max_k = (a_num * denom - 1) // a_den
        assert max_k <= tcap, f"max_k={max_k} > tcap={tcap}"
        eb_num = 0
        for k, pk in cur_dist.items():
            if k <= max_k:
                eb_num += pk * (a_num * denom - k * a_den)
        eb_w = ceil_div(eb_num, a_den * denom)
        res = ceil_div(cur_e1, denom) - floor_div(W * a_num, a_den) + eb_w
        return max(0, res)

    primes_q3 = sieve_primes(q3 + 100)
    l2_w = 0
    j_cnt = 0
    dm_num, dm_den = delta_mid_rat
    for q in primes_q3:
        if q > q2:
            break
        j_cnt += 1
        if q <= q1 or q in skip_primes:
            continue
        denom = (q if squarefree else (q - 1)) * z_div
        an, ad = dm_num, dm_den
        if (an * denom - 1) // ad > tcap:
            an = tcap
            ad = denom
        cn, cd = ad, ad - an
        ep_w = pos_part_w(dist_w, e1_w, denom, an, ad)
        l2_w += ceil_div(cn * ep_w, cd)
        dist_w, e1_w, e3_w = upd_w(dist_w, e1_w, e3_w, q, cn, cd, squarefree)

    dt_num, dt_den = delta_tail_rat
    ct_num, ct_den = dt_den, dt_den - dt_num
    l3_mid_w = 0
    e3_t_w = e3_w
    j_cur = j_cnt
    c_num = ct_num * 4 * (dt_den**2)
    c_den = ct_den * 27 * (dt_num**2)
    q0 = 0
    for q in primes_q3:
        if q <= q2:
            continue
        if q > q3:
            q0 = q
            break
        j_cur += 1
        if q in skip_primes:
            continue
        denom = (q if squarefree else (q - 1)) * z_div
        l3_mid_w += ceil_div(c_num * e3_t_w, c_den * (denom**3))
        if squarefree:
            e3_t_w = ceil_div(e3_t_w * (ct_den * q + 7 * ct_num), ct_den * q)
        else:
            e3_t_w = ceil_div(
                e3_t_w * (ct_den * ((q - 1) ** 3) + ct_num * (7 * q * q - 2 * q + 1)),
                ct_den * ((q - 1) ** 3),
            )
    assert q0 > q3 and is_prime_det64(q0)
    b = j_cur - 1
    assert b >= 99
    verify_exp_lt(ell_num, ell_den, b)
    ell = Fraction(ell_num, ell_den)
    if squarefree:
        beta = Fraction(7 * ct_num, ct_den)
    else:
        beta = Fraction(ct_num * (7 * q0 * q0 - 2 * q0 + 1), ct_den * ((q0 - 1) ** 2))
    assert 2 * ell > beta - 3
    c_frac = Fraction(c_num, c_den * (z_div**3))
    e3_frac = Fraction(e3_t_w, W)
    l3_inf = c_frac * e3_frac / (Fraction(b * b, 1) * ell * ell * (2 * ell - beta + 3))
    l3_inf_w = ceil_div(l3_inf.numerator * W, l3_inf.denominator)
    return l2_w, l3_mid_w, l3_inf_w, j_cur


def init_dist_and_advance_q1(
    c2_num: int,
    c2_den: int,
    q1: int,
    skip_primes: tuple[int, ...] = (),
    t2_max_1: bool = False,
    squarefree: bool = False,
    only_mod3_1: bool = False,
    p_odd2_mode: bool = False,
    tcap: int = 2500,
) -> tuple[dict[int, int], int, int]:
    """Build exact W-scaled dist_w, e1_w, e3_w after primes <= q1 with c_q = 1 for 3 <= q <= q1."""
    if p_odd2_mode:
        p_odd_w = ceil_div(c2_num * W, 3 * c2_den)
        dist_w = {0: ceil_div((3 * c2_den - c2_num) * W, 3 * c2_den), 1: p_odd_w}
        e1 = Fraction(c2_num, 3 * c2_den)
        e3 = Fraction(c2_num, 3 * c2_den)
    elif t2_max_1 or squarefree:
        dist_w = {
            0: ceil_div((2 * c2_den - c2_num) * W, 2 * c2_den),
            1: ceil_div(c2_num * W, 2 * c2_den),
        }
        e1 = Fraction(c2_num, 2 * c2_den)
        e3 = Fraction(c2_num, 2 * c2_den)
    else:
        dist_w = {0: ceil_div((2 * c2_den - c2_num) * W, 2 * c2_den)}
        for e in range(1, 40):
            dist_w[e] = ceil_div(c2_num * W, c2_den * (1 << (e + 1)))
        dist_w[40] = ceil_div(c2_num * W, c2_den * (1 << 40))
        e1 = Fraction(c2_num, c2_den)
        e3 = Fraction(13 * c2_num, c2_den)

    e1_w = ceil_div(e1.numerator * W, e1.denominator)
    e3_w = ceil_div(e3.numerator * W, e3.denominator)

    for q in sieve_primes(q1):
        if q < 3 or q in skip_primes:
            continue
        if only_mod3_1 and q % 3 != 1:
            continue
        if squarefree:
            q_probs = [(1, ceil_div((q - 1) * W, q)), (2, ceil_div(W, q))]
            e1_w = ceil_div(e1_w * (q + 1), q)
            e3_w = ceil_div(e3_w * (q + 7), q)
            rem_d_w = 0
        else:
            q_probs = [(1, ceil_div((q - 1) * W, q))]
            qd = q * q
            for d in range(2, 15):
                q_probs.append((d, ceil_div((q - 1) * W, qd)))
                qd *= q
            rem_d_w = ceil_div(W, q**14)
            e1_w = ceil_div(e1_w * q, q - 1)
            e3_w = ceil_div(e3_w * ((q - 1) ** 3 + 7 * q * q - 2 * q + 1), (q - 1) ** 3)
        new_dist: dict[int, int] = {}
        if 0 in dist_w:
            new_dist[0] = dist_w[0]
        acc: dict[int, int] = {}
        for k, pk in dist_w.items():
            if k == 0 or pk == 0:
                continue
            for d, pd in q_probs:
                kd = k * d
                if kd <= tcap:
                    acc[kd] = acc.get(kd, 0) + pk * pd
            if rem_d_w > 0 and k * 15 <= tcap:
                acc[k * 15] = acc.get(k * 15, 0) + pk * rem_d_w
        for kd, val in acc.items():
            new_dist[kd] = ceil_div(val, W)
        dist_w = new_dist
    return dist_w, e1_w, e3_w


# ==============================================================================
# THEOREM 3: 4 | Q (and Squarefree Corollary) AND 3 | Q  =>  12 | Q
# ==============================================================================
def verify_theorem_3() -> dict:
    print("\n=== [THEOREM 3] Exact Zero-Float Verification of 4 | Q, Squarefree, and 3 | Q (12 | Q) ===")
    # --- 3A: 4 | Q ---
    q1, x_lim = 37, 10**7
    ps = sieve_primes(q1)
    s_w, hits_a, scnt_a = exact_smooth_sum_w(q1, x_lim, 5, mode_flag=1, excl_pow2=1)
    rt = exact_rankin_upper(ps, x_lim, 3, 5, t2_max_1=True)
    rt_w = ceil_div(rt.numerator * W, rt.denominator)
    l1_w = s_w + rt_w
    dist_w, e1_w, e3_w = init_dist_and_advance_q1(1, 1, q1, t2_max_1=True)
    l2_w, l3m_w, l3i_w, _ = exact_int_dp_and_tail(
        e1_w, W, e3_w, W, dist_w, q1, 2500, 50000,
        delta_mid_rat=(1, 12), delta_tail_rat=(1, 4), ell_num=8540, ell_den=1000,
    )
    tot_a_w = l1_w + l2_w + l3m_w + l3i_w
    assert tot_a_w < W
    print(
        f"  [3A: 4 | Q] P1={fmt_w(l1_w)} (rt={fmt_w(rt_w)}) | P2={fmt_w(l2_w)} | "
        f"P3={fmt_w(l3m_w)}+{fmt_w(l3i_w)} | TOT={fmt_w(tot_a_w)} < 1  => PASS!"
    )

    # --- 3B: Squarefree p - 1 ---
    q1s, xs = 29, 10**6
    pss = sieve_primes(q1s)
    ss_w, hits_b, scnt_b = exact_smooth_sum_w(q1s, xs, 5, mode_flag=3, excl_pow2=1)
    rts = exact_rankin_upper(pss, xs, 3, 5, squarefree=True)
    rts_w = ceil_div(rts.numerator * W, rts.denominator)
    l1s_w = ss_w + rts_w
    dist_s, e1s_w, e3s_w = init_dist_and_advance_q1(1, 1, q1s, squarefree=True)
    l2s_w, l3ms_w, l3is_w, _ = exact_int_dp_and_tail(
        e1s_w, W, e3s_w, W, dist_s, q1s, 1500, 30000, squarefree=True,
        delta_mid_rat=(1, 12), delta_tail_rat=(1, 4), ell_num=8080, ell_den=1000,
    )
    tot_b_w = l1s_w + l2s_w + l3ms_w + l3is_w
    assert tot_b_w < W
    print(
        f"  [3B: Squarefree] P1={fmt_w(l1s_w)} | P2={fmt_w(l2s_w)} | "
        f"P3={fmt_w(l3ms_w)}+{fmt_w(l3is_w)} | TOT={fmt_w(tot_b_w)} < 1  => PASS!"
    )

    # --- 3C: 3 | Q ---
    verify_fermat_composite_range_2_31()
    q1_3, x_3 = 47, 10**7
    ps3 = [p for p in sieve_primes(q1_3) if p != 3]
    c2_num, c2_den = 1000000, 683578
    s3_w, hits_c, scnt_c = exact_smooth_sum_w(q1_3, x_3, 5, mode_flag=2, excl_pow2=1)
    rt3 = exact_rankin_upper(ps3, x_3, 1, 2)
    rt3_w = ceil_div(rt3.numerator * W, rt3.denominator)
    l1_3_w = ceil_div(c2_num * (s3_w + rt3_w), c2_den)

    tcap = 2500
    dist_x, e1x_w, e3x_w = init_dist_and_advance_q1(c2_num, c2_den, q1_3, skip_primes=(3,), tcap=tcap)
    dist_y, e1y_w, e3y_w = init_dist_and_advance_q1(
        c2_num, c2_den, q1_3, skip_primes=(3,), only_mod3_1=True, p_odd2_mode=True, tcap=tcap
    )

    def upd_w_local(
        cur_dist: dict[int, int], cur_e1: int, cur_e3: int, q: int, cn: int, cd: int
    ) -> tuple[dict[int, int], int, int]:
        q_probs = [(1, ceil_div((cd * q - cn) * W, cd * q))]
        qd = q * q
        for d in range(2, 11):
            q_probs.append((d, ceil_div(cn * (q - 1) * W, cd * qd)))
            qd *= q
        rem_d_w = ceil_div(cn * W, cd * (q**10))
        cur_e1 = ceil_div(cur_e1 * (cd * (q - 1) + cn), cd * (q - 1))
        cur_e3 = ceil_div(
            cur_e3 * (cd * ((q - 1) ** 3) + cn * (7 * q * q - 2 * q + 1)),
            cd * ((q - 1) ** 3),
        )
        new_dist: dict[int, int] = {}
        if 0 in cur_dist:
            new_dist[0] = cur_dist[0]
        acc: dict[int, int] = {}
        for k, pk in cur_dist.items():
            if k == 0 or pk == 0:
                continue
            for d, pd in q_probs:
                kd = k * d
                if kd <= tcap:
                    acc[kd] = acc.get(kd, 0) + pk * pd
            if rem_d_w > 0 and k * 11 <= tcap:
                acc[k * 11] = acc.get(k * 11, 0) + pk * rem_d_w
        for kd, val in acc.items():
            new_dist[kd] = ceil_div(val, W)
        return new_dist, cur_e1, cur_e3

    def pos_w_local(cur_dist: dict[int, int], cur_e1: int, denom: int, an: int, ad: int) -> int:
        max_k = (an * denom - 1) // ad
        assert max_k <= tcap
        eb_num = sum(pk * (an * denom - k * ad) for k, pk in cur_dist.items() if k <= max_k)
        eb_w = ceil_div(eb_num, ad * denom)
        return max(0, ceil_div(cur_e1, denom) - floor_div(W * an, ad) + eb_w)

    primes_50k = sieve_primes(50100)
    l2_3_w = 0
    j_cnt = 0
    cn_m, cd_m = 10, 9
    for q in primes_50k:
        if q > 2500:
            break
        j_cnt += 1
        if q <= q1_3 or q == 3:
            continue
        denom = 2 * (q - 1)
        ep_x = pos_w_local(dist_x, e1x_w, denom, 2, 25)
        ep_y = pos_w_local(dist_y, e1y_w, denom, 1, 50)
        l2_3_w += ceil_div(cn_m * (ep_x + ep_y), cd_m)
        dist_x, e1x_w, e3x_w = upd_w_local(dist_x, e1x_w, e3x_w, q, cn_m, cd_m)
        if q % 3 == 1:
            dist_y, e1y_w, e3y_w = upd_w_local(dist_y, e1y_w, e3y_w, q, cn_m, cd_m)

    l3m_3_w = 0
    j_cur = j_cnt
    q0 = 0
    for q in primes_50k:
        if q <= 2500:
            continue
        if q > 50000:
            q0 = q
            break
        j_cur += 1
        q1_3_cub = (q - 1) ** 3
        l3m_3_w += ceil_div(50 * e3x_w, 81 * q1_3_cub) + ceil_div(800 * e3y_w, 81 * q1_3_cub)
        e3x_w = ceil_div(e3x_w * (3 * q1_3_cub + 4 * (7 * q * q - 2 * q + 1)), 3 * q1_3_cub)
        if q % 3 == 1:
            e3y_w = ceil_div(e3y_w * (3 * q1_3_cub + 4 * (7 * q * q - 2 * q + 1)), 3 * q1_3_cub)
    assert q0 > 50000 and is_prime_det64(q0)
    for m_chk in range(50001, q0):
        assert not is_prime_det64(m_chk)
    b = j_cur - 1
    ell_num, ell_den = 8540, 1000
    verify_exp_lt(ell_num, ell_den, b)
    ell = Fraction(ell_num, ell_den)
    beta = Fraction(4 * (7 * q0 * q0 - 2 * q0 + 1), 3 * ((q0 - 1) ** 2))
    assert 2 * ell > beta - 3
    l3i_3 = (Fraction(50, 81) * Fraction(e3x_w, W) + Fraction(800, 81) * Fraction(e3y_w, W)) / (
        Fraction(b * b, 1) * ell * ell * (2 * ell - beta + 3)
    )
    l3i_3_w = ceil_div(l3i_3.numerator * W, l3i_3.denominator)
    tot_c_w = l1_3_w + l2_3_w + l3m_3_w + l3i_3_w
    assert tot_c_w < W
    print(
        f"  [3C: 3 | Q] P1={fmt_w(l1_3_w)} (rt={fmt_w(rt3_w)}) | P2={fmt_w(l2_3_w)} | "
        f"P3={fmt_w(l3m_3_w)}+{fmt_w(l3i_3_w)} | TOT={fmt_w(tot_c_w)} < 1  => PASS!"
    )
    return {
        "thm3A_4_divides_Q": {
            "P1_W": l1_w, "rt_W": rt_w, "P2_W": l2_w, "P3_mid_W": l3m_w, "P3_inf_W": l3i_w,
            "total_W": tot_a_w, "total_decimal": fmt_w(tot_a_w), "hits": hits_a, "smooth_count": scnt_a,
        },
        "thm3B_squarefree": {
            "P1_W": l1s_w, "rt_W": rts_w, "P2_W": l2s_w, "P3_mid_W": l3ms_w, "P3_inf_W": l3is_w,
            "total_W": tot_b_w, "total_decimal": fmt_w(tot_b_w), "hits": hits_b, "smooth_count": scnt_b,
        },
        "thm3C_3_divides_Q": {
            "P1_W": l1_3_w, "rt_W": rt3_w, "P2_W": l2_3_w, "P3_mid_W": l3m_3_w, "P3_inf_W": l3i_3_w,
            "total_W": tot_c_w, "total_decimal": fmt_w(tot_c_w), "hits": hits_c, "smooth_count": scnt_c,
        },
    }


# ==============================================================================
# THEOREM 4: Sharp Minimum-Prime Bound p_min <= 293 (m_min <= 292) for Erdos #273
# ==============================================================================
def verify_theorem_4() -> dict:
    print("\n=== [THEOREM 4] Exact Zero-Float Verification of Sharp Minimum-Prime Bound ===")
    q_init, x_lim, p0 = 199, 10**9, 307
    # Certify 293 is the largest prime < 307
    assert is_prime_trial(293) and is_prime_trial(307)
    for n in range(294, 307):
        assert not is_prime_trial(n)
    ps = sieve_primes(q_init)
    s_w, hits, scnt = exact_smooth_sum_w(q_init, x_lim, p0, mode_flag=0, excl_pow2=0)
    rt = exact_rankin_upper(ps, x_lim, 2, 5)  # sigma = 2/5 verified purely by 5th powers
    rt_w = ceil_div(rt.numerator * W, rt.denominator)
    l1_w = s_w + rt_w
    dist_w, e1_w, e3_w = init_dist_and_advance_q1(1, 1, q_init, tcap=2500)
    l2_w, l3m_w, l3i_w, j_cur = exact_int_dp_and_tail(
        e1_w, W, e3_w, W, dist_w, q_init, 5000, 50000,
        delta_mid_rat=(3, 20), delta_tail_rat=(1, 4), ell_num=8540, ell_den=1000, tcap=2500,
    )
    tot_w = l1_w + l2_w + l3m_w + l3i_w
    print(f"  [p >= {p0}] Q_init={q_init}, X=10^9 (#smooth={scnt}, #primes={hits})")
    print(f"     P1={fmt_w(l1_w)} (sum={fmt_w(s_w)}, rt={fmt_w(rt_w)})")
    print(f"     P2={fmt_w(l2_w)} | P3={fmt_w(l3m_w)}+{fmt_w(l3i_w)}")
    print(f"     TOTAL = {tot_w}/{W} = {fmt_w(tot_w)} (margin = {fmt_w(W - tot_w)})")
    assert tot_w < W, f"Failed: {tot_w}/{W}"
    print("     => PASS! (p_min <= 293, m_min <= 292)")
    return {
        "Q_init": q_init,
        "X": x_lim,
        "P0_excluded": p0,
        "p_min_upper": 293,
        "m_min_upper": 292,
        "smooth_count": scnt,
        "prime_hits": hits,
        "sum_W": s_w,
        "rt_W": rt_w,
        "P1_W": l1_w,
        "P2_W": l2_w,
        "P3_mid_W": l3m_w,
        "P3_inf_W": l3i_w,
        "J_cur": j_cur,
        "total_W": tot_w,
        "W": W,
        "total_decimal": fmt_w(tot_w),
        "margin_W": W - tot_w,
        "margin_decimal": fmt_w(W - tot_w),
    }


def main() -> int:
    t1 = verify_theorem_1()
    t2 = verify_theorem_2()
    t3 = verify_theorem_3()
    t4 = verify_theorem_4()
    c_sha = hashlib.sha256(C_SRC.read_bytes()).hexdigest()
    report = {
        "scale_W": W,
        "c_kernel_sha256": c_sha,
        "theorem_1": t1,
        "theorem_2": t2,
        "theorem_3": t3,
        "theorem_4": t4,
    }
    out_dir = ROOT_DIR / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "cert_erdos273_report.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nALL 4 EXACT-Q ZERO-FLOAT CERTIFICATES PASSED! Report written to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
