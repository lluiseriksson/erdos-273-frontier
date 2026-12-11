/*
 * exact_smooth_sum.c
 * Zero-float, zero-libm C99 exact integer W-scaled upper bound on:
 *   sum_{m <= X, m even, P^+(m) <= Q_init, m + 1 >= P0, m + 1 prime, constraints} ceil(W / m)
 *
 * Soundness note:
 *   For an UPPER bound over primes p = m + 1, any compositeness test with zero false
 *   negatives on primes is 100% sound (every prime p is guaranteed to be included).
 *   Strong probable-prime testing (Miller-Rabin) never rejects a prime by Fermat's
 *   little theorem and the uniqueness of +/-1 mod p. Furthermore, the 7-base set
 *   {2, 325, 9375, 28178, 450775, 9780504, 1795265022} is deterministic and exact
 *   for all n < 2^64 (Sinclair, 2011).
 *
 * Compile: gcc -O2 -std=c99 -Wall -Wextra -Werror -o exact_smooth_sum exact_smooth_sum.c
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((__uint128_t)a * b % m);
}

static uint64_t powmod(uint64_t a, uint64_t d, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (d > 0) {
        if (d & 1ULL) {
            r = mulmod(r, a, m);
        }
        a = mulmod(a, a, m);
        d >>= 1;
    }
    return r;
}

static int is_prime_u64(uint64_t n) {
    if (n < 2ULL) {
        return 0;
    }
    static const uint64_t small[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) {
        if (n == small[i]) {
            return 1;
        }
        if (n % small[i] == 0ULL) {
            return 0;
        }
    }
    uint64_t d = n - 1ULL;
    int s = 0;
    while ((d & 1ULL) == 0ULL) {
        d >>= 1;
        s++;
    }
    static const uint64_t bases[7] = {
        2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL
    };
    for (int i = 0; i < 7; i++) {
        uint64_t a = bases[i] % n;
        if (a == 0ULL) {
            continue;
        }
        uint64_t x = powmod(a, d, n);
        if (x == 1ULL || x == n - 1ULL) {
            continue;
        }
        int composite = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1ULL) {
                composite = 0;
                break;
            }
        }
        if (composite) {
            return 0;
        }
    }
    return 1;
}

static int g_primes[128];
static int g_nprimes = 0;
static uint64_t g_X_lim = 0;
static uint64_t g_P0_min = 0;
static uint64_t g_W_scale = 0;
static int g_mode_flag = 0; /* 0=all, 1=4nmid, 2=3nmid, 3=squarefree */
static int g_excl_pow2 = 0;
static __uint128_t g_total_scaled = 0;
static uint64_t g_prime_hits = 0;
static uint64_t g_smooth_cnt = 0;

static void dfs(int idx, uint64_t cur) {
    g_smooth_cnt++;
    if (cur >= 4ULL && cur + 1ULL >= g_P0_min) {
        int is_pow2 = ((cur & (cur - 1ULL)) == 0ULL);
        if (!(g_excl_pow2 && is_pow2)) {
            if (is_prime_u64(cur + 1ULL)) {
                /* Rigorous upper bound: ceil(W / cur) = (W + cur - 1) / cur */
                g_total_scaled += (g_W_scale + cur - 1ULL) / cur;
                g_prime_hits++;
            }
        }
    }
    for (int j = idx; j < g_nprimes; j++) {
        uint64_t p = (uint64_t)g_primes[j];
        if (p == 2ULL && (g_mode_flag == 1 || g_mode_flag == 3)) {
            continue;
        }
        if (g_mode_flag == 3 && (cur % p == 0ULL)) {
            continue;
        }
        if (cur <= g_X_lim / p) {
            dfs(j, cur * p);
        } else {
            break;
        }
    }
}

static void print_u128(__uint128_t v) {
    if (v == 0) {
        putchar('0');
        return;
    }
    char buf[64];
    int len = 0;
    while (v > 0) {
        buf[len++] = (char)('0' + (int)(v % 10));
        v /= 10;
    }
    for (int i = len - 1; i >= 0; i--) {
        putchar(buf[i]);
    }
}

int main(int argc, char **argv) {
    /* Args: Q_init X_lim P0_min mode(0=all,1=4nmid,2=3nmid,3=sqf) excl_pow2(0/1) W_scale */
    if (argc < 7) {
        fprintf(stderr, "Usage: %s Q_init X_lim P0_min mode excl_pow2 W_scale\n", argv[0]);
        return 1;
    }
    int Q_init = atoi(argv[1]);
    g_X_lim = strtoull(argv[2], NULL, 10);
    g_P0_min = strtoull(argv[3], NULL, 10);
    g_mode_flag = atoi(argv[4]);
    g_excl_pow2 = atoi(argv[5]);
    g_W_scale = strtoull(argv[6], NULL, 10);

    if (Q_init < 2 || Q_init > 600 || g_W_scale == 0ULL) {
        fprintf(stderr, "Invalid parameters\n");
        return 1;
    }
    for (int p = 2; p <= Q_init; p++) {
        if (g_mode_flag == 2 && p == 3) {
            continue;
        }
        if (is_prime_u64((uint64_t)p)) {
            if (g_nprimes >= 128) {
                fprintf(stderr, "Too many primes\n");
                return 1;
            }
            g_primes[g_nprimes++] = p;
        }
    }
    dfs(0, 2ULL);
    print_u128(g_total_scaled);
    printf(" %llu %llu\n", (unsigned long long)g_prime_hits, (unsigned long long)g_smooth_cnt);
    return 0;
}
