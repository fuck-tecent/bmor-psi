#!/usr/bin/env python3
"""Measure the divisor-fibre sums T_n(d) = sum_{a in (U,B], d|a} w_U(a)/a.

Question: is |T_n(d)| <= C * tau(d)^A / d with C INDEPENDENT of n achievable?
If max_d |T_n(d)| * d / tau(d) grows like log n, then C must depend on n and the
weak O_eps(R^{2+eps}) route of M199 199.2 does NOT close through M185 (which needs
skirtModelEnergy <= C n g(n) with g(n) = o((log n)^2)).

w_U(a) = lowMoebiusWeight U a = sum_{d | a, d > U} mu(d).
U = floor(n^(1/16)), B = floor(n^(1/4)), exactly as in the port.
"""
import math
import sys

def sieve_moebius(N):
    mu = [1] * (N + 1)
    is_prime = [True] * (N + 1)
    primes = []
    for i in range(2, N + 1):
        if is_prime[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            if i * p > N:
                break
            is_prime[i * p] = False
            if i % p == 0:
                mu[i * p] = 0
                break
            mu[i * p] = -mu[i]
    mu[0] = 0
    return mu

def divisors_upto(N):
    """divs[a] = list of divisors of a, for a <= N."""
    divs = [[] for _ in range(N + 1)]
    for d in range(1, N + 1):
        for m in range(d, N + 1, d):
            divs[m].append(d)
    return divs

def run(n):
    U = int(n ** (1 / 16))
    B = int(n ** (1 / 4))
    mu = sieve_moebius(B)
    divs = divisors_upto(B)
    w = [0.0] * (B + 1)
    for a in range(U + 1, B + 1):
        w[a] = sum(mu[d] for d in divs[a] if d > U)
    # T[d] = sum_{a in (U,B], d|a} w(a)/a
    T = [0.0] * (B + 1)
    for a in range(U + 1, B + 1):
        if w[a] == 0.0:
            continue
        contrib = w[a] / a
        for d in divs[a]:
            T[d] += contrib
    tau = [len(divs[d]) for d in range(B + 1)]
    # the quantity the fibre bound needs: |T(d)| * d / tau(d)^A
    best_A0 = max((abs(T[d]) * d for d in range(1, B + 1)), default=0.0)
    best_A1 = max((abs(T[d]) * d / tau[d] for d in range(1, B + 1)), default=0.0)
    # and without the tau normalisation, to see the raw growth
    best_raw = max((abs(T[d]) for d in range(1, B + 1)), default=0.0)
    dmax_A1 = max(range(1, B + 1), key=lambda d: abs(T[d]) * d / tau[d])
    return dict(n=n, U=U, B=B, A0=best_A0, A1=best_A1, raw=best_raw,
                dmax=dmax_A1, Tdmax=T[dmax_A1], taudmax=tau[dmax_A1])

if __name__ == "__main__":
    print(f"{'n':>12} {'U':>6} {'B':>9} "
          f"{'max|T|d':>12} {'max|T|d/tau':>14} {'max|T|':>12} {'argmax d':>9}")
    print("-" * 82)
    rows = []
    for e in [8, 12, 16, 20, 24]:
        n = 10 ** e
        r = run(n)
        rows.append(r)
        print(f"{r['n']:>12} {r['U']:>6} {r['B']:>9} "
              f"{r['A0']:>12.5f} {r['A1']:>14.5f} {r['raw']:>12.6f} {r['dmax']:>9}")
    print()
    # growth diagnostic: if A1 grows like log n, C is n-dependent
    for i in range(1, len(rows)):
        prev, cur = rows[i - 1], rows[i]
        dl = math.log(cur['n']) - math.log(prev['n'])
        dA1 = cur['A1'] - prev['A1']
        print(f"n {prev['n']:.0e} -> {cur['n']:.0e}: "
              f"d(log n)={dl:.3f}  d(max|T|d/tau)={dA1:+.5f}  "
              f"ratio dA1/dlog={dA1/dl:+.5f}")
    print()
    print("Reference: log(B/U) at n=1e24 =", math.log(rows[-1]['B'] / rows[-1]['U']))
    print("If max|T|d/tau tracks log(B/U), the fibre bound needs C = O(log n),")
    print("which breaks the n-independent C_eps the weak route requires.")
