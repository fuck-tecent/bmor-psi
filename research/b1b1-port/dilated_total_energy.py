#!/usr/bin/env python3
"""M238 next step, part 2: end-to-end dilated error energy against the Young-step budget.

With the atom energy A(a,q) validated to scale as H^2/(a q) log^4(N) (see dilated_atom_energy.py),
Cauchy-Schwarz over atoms gives

    E_tot(n) = sum_{q<=B} sum_{a in (U,L]} w_a^2 * A(a,q)

and the Young step needs  E_tot(n) = o(n / log n).

This script computes E_tot exactly (autocorrelation + sinc kernel) at several n and reports
E_tot * log(n) / n, which must tend to 0 for the bridge to be within budget.
"""
import sys
from math import gcd, log, pi

import numpy as np

from dilated_atom_energy import mangoldt_sieve, mobius_phi, atom_energy


def low_moebius_weights(U, L, mu):
    w = np.zeros(L + 2)
    for a in range(1, L + 1):
        s, d = 0, 1
        while d * d <= a:
            if a % d == 0:
                if d > U:
                    s += mu[d]
                e = a // d
                if e != d and e > U:
                    s += mu[e]
            d += 1
        w[a] = s
    return w


def total_energy(n, lam, mu, phi, qmax=None):
    U = max(1, int(n ** (1 / 16)))
    L = max(1, int(n ** (1 / 4)))
    B = max(1, int(n ** (1 / 3)))
    H = 256 * B * (int(log(n + 2, 2))) ** 2
    w = low_moebius_weights(U, L, mu)
    qs = range(1, (qmax or B) + 1)
    tot = 0.0
    for q in qs:
        for a in range(U + 1, L + 1):
            A = atom_energy(lam, mu, phi, n, a, q, U, H)
            tot += w[a] * w[a] * A
    return tot, U, L, B, H, w


def main():
    ns = [int(x) for x in sys.argv[1:]] or [10 ** 4, 3 * 10 ** 4, 10 ** 5]
    print("E_tot(n) = sum_{q<=B} sum_{a in (U,L]} w_a^2 * A(a,q)")
    print("Budget: E_tot = o(n / log n)  <=>  E_tot * log(n) / n -> 0")
    print()
    print("        n      U      L      B          E_tot     E_tot*log(n)/n"
          "   sum w_a^2    sum 1/a")
    for n in ns:
        lam = mangoldt_sieve(n)
        mu, phi = mobius_phi(n)
        tot, U, L, B, H, w = total_energy(n, lam, mu, phi)
        sw2 = float(np.sum(w[U + 1:L + 1] ** 2))
        sinv = sum(1.0 / a for a in range(U + 1, L + 1))
        print(f"  {n:8d} {U:6d} {L:6d} {B:6d}   {tot:12.5e}   {tot*log(n)/n:16.6e}"
              f"   {sw2:10.4f}   {sinv:8.4f}")
    print()
    print("If E_tot*log(n)/n decreases with n, the dilated bridge is within budget.")


if __name__ == "__main__":
    main()
