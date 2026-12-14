"""M251.4: is the stated K_N heuristic constant right?

M251.4 states

    K_N = sum_{X<p<N, p prime} (log p) * r_{N-p}   ~  ((1-2delta)/2) * N * log N

"from counting {(d,e): d,e>U, de<X}", i.e. K_N ~ sum_{c<X} r_c.

But for even N and p an odd prime, c = N-p is ALWAYS ODD.  The stated heuristic sums r_c over
ALL c, so it over-counts.  Check directly.
"""
from sympy import isprime
from math import log

def divisors(c):
    out, d = [], 1
    while d * d <= c:
        if c % d == 0:
            out.append(d)
            if d * d != c:
                out.append(c // d)
        d += 1
    return out

def r_c(c, U):
    return sum(1 for d in divisors(c) if d > U and c // d > U)

print(f"{'N':>9} {'K_N actual':>13} {'sum_all r_c':>12} {'sum_odd r_c':>12} "
      f"{'K/all':>7} {'K/odd':>7} {'(1-2d)/2':>9} {'(1-2d)/4':>9}")
for N in [10**4, 10**5, 10**6, 2 * 10**6]:
    U = int(N ** 0.2)
    X = N // 2
    K = sum(log(p) * r_c(N - p, U) for p in range(X + 1, N) if isprime(p))
    allc = sum(r_c(c, U) for c in range(1, X))
    oddc = sum(r_c(c, U) for c in range(1, X) if c % 2 == 1)
    lead_all = ((1 - 2 * 0.2) / 2) * N * log(N)
    lead_odd = ((1 - 2 * 0.2) / 4) * N * log(N)
    print(f"{N:>9} {K:>13.1f} {allc:>12} {oddc:>12} {K/allc:>7.3f} {K/oddc:>7.3f} "
          f"{K/lead_all:>9.3f} {K/lead_odd:>9.3f}")
