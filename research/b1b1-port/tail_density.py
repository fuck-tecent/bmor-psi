#!/usr/bin/env python3
"""Exact evaluation of dilatedModelTailDensity and the M186 tail-density sum.

Definitions (mirroring b1b1_port.lean):
  cutoffU n            = floor(n^(1/16))
  lowCut n             = floor(n^(1/4))
  cutoffB n            = floor(n^(1/3))
  longModulusCutoff n  = floor(log2(n / lowCut n))          (Nat.log 2)
  lowMoebiusWeight U a = sum_{d | a, d > U} mu(d)
  dilatedLocalMean q a h = mu(q/gcd(a,q)) / phi(q/gcd(a,q))     (h coprime to q)

  dilatedModelTailDensity n q
      = sum_{a in (U, B1]} |w(a)| * |mu(q/gcd(a,q))| / (phi(q/gcd(a,q)) * a)

  S(n) = sum_{q <= R} q * phi(q) * Theta(n,q)^2

M186 proves  skirtModelEnergy <= (2n/R) * S(n).
The M184/M185 target is skirtModelEnergy <= C n g(n) with g = o(log^2 n),
i.e. S(n) <= (C/2) R g(n), i.e.  S(n)/R = o(log^2 n).

All sums are exact finite sums; no approximation is used anywhere.
"""
import math
from sympy import mobius, totient


def cutoffU(n):
    return int(math.floor(n ** (1 / 16)))


def lowCut(n):
    return int(math.floor(n ** (1 / 4)))


def cutoffB(n):
    return int(math.floor(n ** (1 / 3)))


def longModulusCutoff(n):
    return int(math.floor(math.log2(n // lowCut(n)))) if n // lowCut(n) >= 1 else 0


def divisors(a):
    ds = []
    i = 1
    while i * i <= a:
        if a % i == 0:
            ds.append(i)
            if i * i != a:
                ds.append(a // i)
        i += 1
    return ds


def lowMoebiusWeight(U, a):
    return sum(int(mobius(d)) for d in divisors(a) if d > U)


def tailDensity(n, q):
    U = cutoffU(n)
    B1 = lowCut(n)
    tot = 0.0
    for a in range(U + 1, B1 + 1):
        w = lowMoebiusWeight(U, a)
        if w == 0:
            continue
        d = q // math.gcd(a, q)
        mu = int(mobius(d))
        if mu == 0:
            continue
        tot += abs(w) * abs(mu) / (float(totient(d)) * a)
    return tot


def main():
    print(f"{'n':>14} {'U':>4} {'B1':>6} {'R':>4} {'Th(1)':>9} {'maxTh':>9} "
          f"{'S(n)':>12} {'S/R':>10} {'S/(R log^2 n)':>14} {'2nS/R/n':>10}")
    print("-" * 100)
    for e in [4, 5, 6, 7, 8, 9, 10, 11, 12]:
        n = 10 ** e
        U, B1, R = cutoffU(n), lowCut(n), longModulusCutoff(n)
        th = {q: tailDensity(n, q) for q in range(1, R + 1)}
        S = sum(q * float(totient(q)) * th[q] ** 2 for q in range(1, R + 1))
        logn = math.log(n)
        ratio = S / (R * logn ** 2) if R else float("nan")
        g = 2 * S / R
        print(f"{n:>14} {U:>4} {B1:>6} {R:>4} {th[1]:>9.4f} {max(th.values()):>9.4f} "
              f"{S:>12.4f} {S / R:>10.4f} {ratio:>14.5f} {g:>10.4f}")

    print()
    print("Per-q detail at n = 10^8 (R = %d):" % longModulusCutoff(10 ** 8))
    n = 10 ** 8
    R = longModulusCutoff(n)
    print(f"{'q':>4} {'phi':>5} {'Theta':>10} {'q*phi*Th^2':>12} {'Th*phi':>9}")
    for q in range(1, R + 1):
        th = tailDensity(n, q)
        ph = float(totient(q))
        print(f"{q:>4} {int(ph):>5} {th:>10.5f} {q * ph * th ** 2:>12.5f} {th * ph:>9.5f}")


if __name__ == "__main__":
    main()
