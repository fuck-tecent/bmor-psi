"""Memory-light check of the family N = p (p + q^2), q < sqrt(p).

For these N the reflected prime power p^2 lies in (N/2, N) and N - p^2 = p q^2, so the
pairs (m, n) = (q^2, p), (p, q^2), (pq, q) contribute -(log p)^2 - 2 log p log q to R_N.
This script sums ALL contributions (over every prime power r^beta in (N/2, N) with r | N)
using divisor enumeration without O(N) sieve arrays.  Other reflected prime powers can add
terms, so the closed form is not expected to hold for every instance; R_N != 0 is the
point of the check.
"""
import math


def factor(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return ds


def moebius(n):
    f = factor(n)
    if any(e > 1 for e in f.values()):
        return 0
    return -1 if len(f) % 2 == 1 else 1


def von_mangoldt(n):
    f = factor(n)
    if len(f) != 1:
        return 0.0
    return math.log(next(iter(f)))


def a_m(U, m):
    return sum(moebius(d) for d in divisors(m) if d > U)


def R_N(N):
    U = int(math.floor(N ** 0.2))
    total = 0.0
    terms = []
    for r in factor(N):
        beta = 1
        while r ** beta < N:
            pw = r ** beta
            if 2 * pw > N:
                k = N - pw
                for m in divisors(k):
                    n = k // m
                    if m > U and n > U:
                        t = a_m(U, m) * von_mangoldt(n) * von_mangoldt(pw)
                        if t != 0:
                            terms.append((r, beta, m, n, t))
                        total += t
            beta += 1
    return U, total, terms


for p, q in [(5003, 37), (5003, 41), (7919, 47), (104729, 61), (1299709, 131)]:
    N = p * (p + q * q)
    U, R, terms = R_N(N)
    pred = -(math.log(p)) ** 2 - 2 * math.log(p) * math.log(q)
    print(f'p = {p:>8}  q = {q:>4}  N = {N:>14}  U = {U:>5}  '
          f'R_N = {R:>14.6f}  -(log p)^2 - 2 log p log q = {pred:>14.6f}  '
          f'diff = {abs(R - pred):.2e}   #terms = {len(terms)}')
    for r, beta, m, n, t in terms:
        print(f'      r^beta = {r}^{beta}, (m, n) = ({m}, {n}), term = {t:+.6f}')
