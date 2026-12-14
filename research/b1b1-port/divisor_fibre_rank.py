"""Check M251's quantitative claims.

(a) 251.1: on the domain {(m,n): m,n>U, mn<X}, the detector 1_{mn=c} (c=N-p) is a partial
    permutation matrix with exactly r_c ones, and matrix/tensor rank exactly r_c.
(b) 251.4: the hyperbola-area heuristic  #{(d,e): d,e>U, de<X} ~ ((1-2delta)/2) N log N
    at U = N^delta, X = N/2.
(c) 251.4: K_N = sum_{X<p<N prime} (log p) r_{N-p}  vs  the heuristic sum_{c<X} r_c.
"""
from sympy import isprime
from math import log, isqrt

def divisors(c):
    out = []
    d = 1
    while d * d <= c:
        if c % d == 0:
            out.append(d)
            if d * d != c:
                out.append(c // d)
        d += 1
    return sorted(out)

def r_c(c, U):
    return sum(1 for d in divisors(c) if d > U and c // d > U)

def hyperbola_count(X, U):
    """#{(d,e) : d,e > U, d*e < X}"""
    n = 0
    d = U + 1
    while d * (U + 1) < X:
        # e ranges U+1 .. floor((X-1)/d)
        hi = (X - 1) // d
        if hi > U:
            n += hi - U
        d += 1
    return n

print("=== (a) partial-permutation / rank check ===")
bad = 0
for N in [16, 24, 32, 48, 64, 100]:
    U = int(N ** 0.2)
    X = N // 2
    for p in range(X + 1, N):
        if not isprime(p):
            continue
        c = N - p
        rows, cols, ones = {}, {}, 0
        for m in range(U + 1, X + 1):
            for n in range(U + 1, X + 1):
                if m * n >= X:
                    continue
                if m * n == c:
                    ones += 1
                    if m in rows: bad += 1          # duplicate row -> not partial permutation
                    if n in cols: bad += 1          # duplicate column
                    rows[m] = n
                    cols[n] = m
        if ones != r_c(c, U):
            print(f"  MISMATCH N={N} p={p} c={c}: ones={ones} r_c={r_c(c,U)}")
            bad += 1
print(f"  duplicates / count mismatches: {bad}   (0 = claim holds)")

print()
print("=== (b) hyperbola-area heuristic, U = N^(1/5), X = N/2 ===")
print(f"{'N':>10} {'count':>12} {'((1-2d)/2)NlogN':>18} {'ratio':>8}   {'(3/10)NlogN':>12} {'ratio':>8}")
for N in [10**4, 10**5, 10**6, 10**7, 10**8]:
    U = int(N ** 0.2)
    X = N // 2
    cnt = hyperbola_count(X, U)
    pred = ((1 - 2 * 0.2) / 2) * N * log(N)
    print(f"{N:>10} {cnt:>12} {pred:>18.1f} {cnt/pred:>8.4f}   {0.3*N*log(N):>12.1f} {cnt/(0.3*N*log(N)):>8.4f}")

print()
print("=== (c) K_N actual vs heuristic ===")
print(f"{'N':>9} {'K_N actual':>13} {'sum_c<X r_c':>13} {'ratio':>8}")
for N in [10**4, 10**5, 10**6]:
    U = int(N ** 0.2)
    X = N // 2
    K = sum(log(p) * r_c(N - p, U) for p in range(X + 1, N) if isprime(p))
    H = sum(r_c(c, U) for c in range(1, X))
    print(f"{N:>9} {K:>13.2f} {H:>13} {K/H:>8.4f}")
