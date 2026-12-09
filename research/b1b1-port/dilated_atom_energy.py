#!/usr/bin/env python3
"""M238 next step: validate the reduced-modulus rescaling of `per_denominator_energy`.

Atom error at modulus q, numerator h, dilation a, with g = gcd(a,q), r = q/g, N = n/a:

    E_a(q,h,beta) = sum_{j in (U,N]} [ Lambda(j) e(j*a'*h/r) - mu(r)/phi(r) ] e(j*a*beta)
    a' = a/g,  h' = a'*h mod r

which is exactly  poly(N+1, errorCoeff h')(a*beta) - poly(U+1, errorCoeff h')(a*beta).

`per_denominator_energy (n q H)` bounds  sum_{c in ZMod q} int_{-d}^{d} ||poly(n+1,errorCoeff c) s||^2 ds
by  C H^2/q (log n)^4,  with  d = H/(q n).

M238 claims the atom energy scales as  C H^2/(a q) (log N)^4   (H' = H/g, g cancels via
phi(q)/phi(r) <= g, plus 1/a from s = a*beta).
M237 claimed  C a H^2/q (log N)^4   (H' = aH -- wrong).

This script measures the atom energy exactly (autocorrelation + sinc kernel) and reports the ratio
to both predictions.  The two differ by a factor a^2, so the test is decisive.

Usage:  python3 dilated_atom_energy.py [n]
"""
import sys
from math import gcd, log, sin, pi

import numpy as np


def mangoldt_sieve(N):
    """von Mangoldt up to N."""
    spf = np.zeros(N + 1, dtype=np.int64)
    for i in range(2, N + 1):
        if spf[i] == 0:
            spf[i] = i
            if i * i <= N:
                for j in range(i * i, N + 1, i):
                    if spf[j] == 0:
                        spf[j] = i
    lam = np.zeros(N + 1)
    for n in range(2, N + 1):
        m, p, k = n, spf[n], 0
        while m % p == 0:
            m //= p
            k += 1
        lam[n] = log(p) if m == 1 else 0.0
    return lam


def mobius_phi(N):
    mu = np.ones(N + 1, dtype=np.int64)
    phi = np.arange(N + 1, dtype=np.int64)
    is_comp = np.zeros(N + 1, dtype=bool)
    primes = []
    for i in range(2, N + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
            phi[i::i] -= phi[i::i] // i
        for p in primes:
            if i * p > N:
                break
            is_comp[i * p] = True
            if i % p == 0:
                mu[i * p] = 0
                break
            mu[i * p] = -mu[i]
    mu[0] = 0
    return mu, phi


def atom_energy(lam, mu, phi, n, a, q, U, H):
    """sum_{h in (ZMod q)^x} int_{|beta| <= H/(qn)} ||E_a(q,h,beta)||^2 dbeta."""
    g = gcd(a, q)
    r = q // g
    N = n // a
    if N <= U:
        return 0.0
    delta = H / (q * n)          # arc half-width in beta
    D = a * delta                # half-width in s = a*beta
    if r == 0:
        return 0.0
    mu_r = float(mu[r]) / float(phi[r])

    j = np.arange(U + 1, N + 1)
    lamj = lam[U + 1:N + 1]

    M = 1
    while M < 2 * N + 2:
        M *= 2
    d = np.arange(1, N + 1)                       # lags 1..N, aligned with R[1..N]
    kern = 2 * np.sin(d * D) / d                  # int_{-D}^{D} e(d s) ds

    total = 0.0
    for h in range(q):
        if gcd(h, q) != 1:
            continue
        hp = ((a // g) * h) % r
        c = np.zeros(M, dtype=complex)
        c[U + 1:N + 1] = lamj * np.exp(2j * pi * j * hp / r) - mu_r
        F = np.fft.fft(c)
        R = np.fft.ifft(np.abs(F) ** 2)          # R[d] = sum_j conj(c_j) c_{j+d}
        # sum_d R(d) K(d):  R(0)*2D + 2 Re sum_{d>=1} R(d) * 2 sin(dD)/d
        integ = R[0].real * 2 * D + 2.0 * np.sum(R[1:N + 1].real * kern)
        total += integ / a                        # back to beta
    return total


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 5
    lam = mangoldt_sieve(n)
    mu, phi = mobius_phi(n)

    U = max(1, int(n ** (1 / 16)))
    L = max(1, int(n ** (1 / 4)))
    B = max(1, int(n ** (1 / 3)))
    H = 256 * B * (int(log(n + 2, 2))) ** 2

    print(f"n={n}  U={U}  L={L}  B={B}  H={H}")
    print("A(a,q) = sum_{h in (ZMod q)^x} int_{|beta|<=H/(qn)} ||E_a(q,h,beta)||^2 dbeta")
    print()
    print("M238 predicts  A <= C * H^2/(a q) * log^4(N)        (H' = H/g, then 1/a and phi(q)/phi(r)<=g)")
    print("M237 predicts  A <= C * a * H^2/q * log^4(N)        (H' = aH)")
    print()
    print("    a     q     g     r        A(a,q)     A*a*q/(H^2 log^4N)   A*q/(a H^2 log^4N)"
          "   A*a*q*g/(phi(q)/phi(r) H^2 log^4N)")
    for a in sorted(set([U + 1, min(L, U + 2), L // 2, L])):
        if a < U + 1 or a > L:
            continue
        for q in [1, 2, 3, 4, 5, 6, 8, 12]:
            if q > B:
                continue
            g = gcd(a, q)
            r = q // g
            N = n // a
            A = atom_energy(lam, mu, phi, n, a, q, U, H)
            base = H * H * (log(N) ** 4)
            mult = float(phi[q]) / float(phi[r])
            print(f"  {a:4d} {q:5d} {g:5d} {r:5d}   {A:12.5e}   {A*a*q/base:18.5e}"
                  f"   {A*q/(a*base):18.5e}   {A*a*q*g/(mult*base):18.5e}")
    print()
    print("Decisive test: compare A(a,q) across a at FIXED q.")
    print("  M238: A ~ 1/a  ->  A(a1,q)/A(a2,q) ~ a2/a1")
    print("  M237: A ~ a    ->  A(a1,q)/A(a2,q) ~ a1/a2")
    for q in [1, 2, 5]:
        if q > B:
            continue
        vals = [(a, atom_energy(lam, mu, phi, n, a, q, U, H))
                for a in range(U + 1, L + 1)]
        a1, A1 = vals[0]
        a2, A2 = vals[-1]
        print(f"  q={q}: a={a1} A={A1:.5e}   a={a2} A={A2:.5e}   "
              f"observed ratio A(a1)/A(a2) = {A1/A2:8.4f}   "
              f"M238 predicts a2/a1 = {a2/a1:8.4f}   M237 predicts a1/a2 = {a1/a2:8.4f}")


if __name__ == "__main__":
    main()
