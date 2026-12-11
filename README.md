# Erdős Problem #273 — Necessary Divisibility, Smoothness Exclusions, and $p_{\min} \le 293$

Companion MIT verification repository for **ARR-2026-0470Q1HM1B94Q9RG** (*Necessary Divisibility, Smoothness Exclusions, and an Explicit Minimum-Prime Bound $p_{\min} \le 293$ for Erdős Problem #273*, Lluis Eriksson, 2026).

- **AIRR.SCIENCE Record:** https://airr.science/papers/ARR-2026-0470Q1HM1B94Q9RG/
- **Canonical PDF:** [`paper/paper.pdf`](paper/paper.pdf) (SHA-256 `2ea0763065da3283d184122aa78fae3e4664b16d4c808acb66300207136fe81a`)

## Main Unconditional Results

For any finite strict (distinct-moduli) covering system $\mathcal{S} = \{(a_i \bmod m_i)\}$ of $\mathbb{Z}$ with moduli $m_i = p_i - 1$ ($p_i \ge 5$ prime), $Q = \operatorname{lcm}_i m_i$, and $p_{\min} = \min_i p_i$:

| Result | Statement | Certified Exact Upper Bound |
| --- | --- | --- |
| **Theorem 1.1(a)** | No $\{2,3,5\}$-smooth covering | $\sum 1/(p-1) \le 52289399249/55987200000 \approx 0.933953 < 1$ |
| **Theorem 1.1(b)** | No $\{2,3,5,7\}$-smooth covering ($P^+(Q) \ge 11$) | $L_2 + L_3 + L_5 + L_7 \le 0.96456107 < 1$ |
| **Theorem 1.2(a)** | $4 \mid Q$ (all $p \equiv 3 \pmod 4$ excluded) | $949{,}711{,}927{,}637 / 10^{12} = 0.949712 < 1$ |
| **Theorem 1.2(b)** | Squarefree $p - 1$ excluded | $660{,}244{,}174{,}402 / 10^{12} = 0.660244 < 1$ |
| **Theorem 1.2(c)** | $3 \mid Q$ (all $p \equiv 2 \pmod 3$ excluded) | $916{,}339{,}464{,}593 / 10^{12} = 0.916339 < 1$ |
| **Theorem 1.4** | $p_{\min} \le 293$ ($m_{\min} \le 292$) | $991{,}319{,}507{,}182 / 10^{12} = 0.991320 < 1$ |
| **Proposition 1.5** | Even-split equivalence + irredundant 12-modulus $p \ge 3$ certificate ($L = 360$, $\sum 1/m_i = 23/18$) | Kernel-verified in Lean 4.36.0 |

## Verification Architecture & Quickstart

1. **Zero-`libm` C99 exact smooth-sum kernel (`src/exact_smooth_sum.c`) + Pure-stdlib AST-audited zero-float verifier (`src/verify_erdos273_exactQ.py`):**
   ```bash
   gcc -O2 -std=c99 -Wall -Wextra -Werror -o src/exact_smooth_sum src/exact_smooth_sum.c
   python3 src/ast_zero_float_audit.py
   python3 src/verify_erdos273_exactQ.py
   ```
2. **Pytest verification & adversarial replay suite (`tests/test_verification.py`):**
   ```bash
   pytest -W error -v tests/test_verification.py
   ```
3. **Standalone `Init`-only Lean 4.36.0 formalization (`lean/Erdos273Frontier.lean`):**
   ```bash
   lean -DwarningAsError=true lean/Erdos273Frontier.lean
   ```
   Verifies all 12 exported theorems with `0 sorryAx`, `0 Classical.choice`, and `0 Lean.ofReduceBool`.

## License

Code, certificates, tests, and Lean 4 formalization are released under the [MIT License](LICENSE). The manuscript (`paper/paper.tex`, `paper/paper.pdf`) is CC-BY-4.0.
