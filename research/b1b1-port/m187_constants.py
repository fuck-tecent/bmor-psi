#!/usr/bin/env python3
"""M187: the four arithmetic constants behind
skirtMajorArcDiscrepancy_dilatedPrimeModel_of_divisorSum.

Definitions (mirroring b1b1_port.lean):
  cutoffU n            = floor(n^(1/16));   lowCut n = floor(n^(1/4))
  longModulusCutoff n  = floor(log2(n / lowCut n))                       (=: R)
  lowMoebiusWeight U a = sum_{d | a, d > U} mu(d)
  Theta_0(n)           = sum_{a in (U,B1]} |w(a)| / a                   (= dilatedModelTailDensity n 1)
  W_g(n)               = sum_{a in (U,B1], g | a} |w(a)| / a            (= dilatedModelTailDivisorSum n g)
  Factor(q)            = sum_{d | q} 1 / ((q/d) * phi(d))                (= dilatedModelTailDivisorFactor q)

The four hypotheses of the M187 theorem, with the constants the exact numerics support:

  hW : W_g(n) * g      <= C * Theta_0(n)     for every g | q, q <= R
  hF : Factor(q)       <= D(n) / phi(q)      for every q <= R
  hS : sum_{q<=R} q/phi(q)  <=  E * R
  hTheta : Theta_0(n)^2 * D(n)^2  <=  F * g(n)   with g = o(log^2 n)

NOTE on hF: D CANNOT be a constant.  At q = p^e the ratio Factor(q)*phi(q) is exactly
(p-1)/p + e, which is unbounded.  Since q <= R ~ 2 log n, the right scale is D ~ log log n.
The table below reports max_{q<=R} Factor(q)*phi(q) for the actual R at each n.

All sums are exact finite sums; no approximation is used anywhere.
"""
import math
from sympy import mobius, totient


def cutoffU(n):
    return int(math.floor(n ** (1 / 16)))


def lowCut(n):
    return int(math.floor(n ** (1 / 4)))


def longModulusCutoff(n):
    r = n // lowCut(n)
    return int(math.floor(math.log2(r))) if r >= 1 else 0


def divisors(a):
    ds, i = [], 1
    while i * i <= a:
        if a % i == 0:
            ds.append(i)
            if i * i != a:
                ds.append(a // i)
        i += 1
    return ds


def w(U, a):
    return sum(int(mobius(d)) for d in divisors(a) if d > U)


def theta0(n):
    U, B1 = cutoffU(n), lowCut(n)
    return sum(abs(w(U, a)) / a for a in range(U + 1, B1 + 1))


def Wg(n, g):
    U, B1 = cutoffU(n), lowCut(n)
    return sum(abs(w(U, a)) / a for a in range(U + 1, B1 + 1) if a % g == 0)


def factor(q):
    return sum(1.0 / ((q // d) * float(totient(d))) for d in divisors(q))


def main():
    print("=== The four M187 constants (exact) ===")
    print(f"{'n':>14} {'R':>4} {'Theta_0':>9} {'C (hW)':>8} {'D (hF)':>8} "
          f"{'E (hS)':>8} {'Th0^2 D^2':>11} {'log^2 n':>9} {'ratio':>8}")
    print("-" * 96)
    for e in [4, 5, 6, 7, 8, 9, 10, 11, 12]:
        n = 10 ** e
        R, T0 = longModulusCutoff(n), theta0(n)
        # hW: the worst g dividing some q <= R
        C = 1.0
        for q in range(1, R + 1):
            for g in divisors(q):
                if g >= 2:
                    C = max(C, Wg(n, g) * g / T0)
        # hF: max over q <= R of Factor(q) * phi(q)
        D = max(factor(q) * float(totient(q)) for q in range(1, R + 1))
        # hS
        E = sum(q / float(totient(q)) for q in range(1, R + 1)) / R
        lhs = T0 ** 2 * D ** 2
        logn = math.log(n)
        print(f"{n:>14} {R:>4} {T0:>9.4f} {C:>8.4f} {D:>8.4f} {E:>8.4f} "
              f"{lhs:>11.4f} {logn**2:>9.2f} {lhs/logn**2:>8.5f}")

    print()
    print("=== hF is NOT uniform: Factor(p^e)*phi(p^e) = (p-1)/p + e ===")
    for p in [2, 3, 5]:
        for e in [1, 2, 3, 4, 6, 10, 20]:
            q = p ** e
            print(f"  q={q:>10}  Factor*phi = {factor(q)*float(totient(q)):>8.4f}   "
                  f"(p-1)/p + e = {(p-1)/p + e:>8.4f}")

    print()
    print("=== hS IS uniform: sum_{q<=R} q/phi(q) / R -> Prod_p (1 + 1/(p(p-1))) = 1.9436 ===")
    for R in [9, 19, 29, 50, 100, 200, 500, 1000, 2000]:
        s = sum(q / float(totient(q)) for q in range(1, R + 1))
        print(f"  R={R:>5}: ratio = {s/R:.4f}")


if __name__ == "__main__":
    main()
