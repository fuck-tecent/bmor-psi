#!/usr/bin/env python3
"""M235/M236: the local-density energy E(B) = sum_{q<=B} q*phi(q)*|D_q|^2.

D_q = dilatedModelLocalDensitySum n q 1, which by dilatedLocalMean_eq_moebius is the explicit
finite Moebius/totient sum

    D_q = sum_{a in (U, L]} w_a * mu(q/gcd(a,q)) / (phi(q/gcd(a,q)) * a),
    w_a = lowMoebiusWeight U a = sum_{d | a, d > U} mu(d),

with U = cutoffU n = floor(n^(1/16)), L = lowCut n = floor(n^(1/4)),
B = cutoffB n = floor(n^(1/3)).

The port proves  E(R) <= C^2 * C_0 * R^(11/4)  (signedDensitySum_le_eleven_quarters).  This script
measures E.  These are measurements of a finite explicit sum -- evidence about a provable object,
not a proof, and the extrapolation to n -> infinity is a heuristic.

Usage:  python3 local_density_energy.py [--quick]
"""
import sys
from math import gcd, log

# ---------------------------------------------------------------- sieves


def moebius_sieve(N):
    """Linear sieve for mu.  Verified against direct factorisation below."""
    mu = [0] * (N + 1)
    mu[1] = 1
    primes = []
    is_comp = [False] * (N + 1)
    for i in range(2, N + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            if i * p > N:
                break
            is_comp[i * p] = True
            if i % p == 0:
                mu[i * p] = 0
                break
            mu[i * p] = -mu[i]
    return mu


def moebius_by_factorisation(n):
    """Reference mu by trial factorisation (for verification only)."""
    if n == 1:
        return 1
    m, x, k = 1, n, 2
    while k * k <= x:
        if x % k == 0:
            x //= k
            if x % k == 0:
                return 0
            m = -m
        k += 1
    if x > 1:
        m = -m
    return m


def verify_moebius(mu, upto=5000):
    bad = [(k, mu[k], moebius_by_factorisation(k))
           for k in range(1, min(upto, len(mu) - 1) + 1)
           if mu[k] != moebius_by_factorisation(k)]
    if bad:
        raise AssertionError("moebius sieve mismatch, first few: %r" % bad[:8])
    return min(upto, len(mu) - 1)


def phi_sieve(N):
    phi = list(range(N + 1))
    for i in range(2, N + 1):
        if phi[i] == i:
            for j in range(i, N + 1, i):
                phi[j] -= phi[j] // i
    return phi


# ---------------------------------------------------------------- the sum


def cutoffs(n):
    return max(1, int(n ** (1 / 16))), max(1, int(n ** (1 / 4))), max(1, int(n ** (1 / 3)))


def low_moebius_weights(U, L, mu):
    """w_a = sum_{d | a, d > U} mu(d)  for 1 <= a <= L."""
    w = [0.0] * (L + 2)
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


def density_sums(U, L, B, mu, phi):
    """D_q for 1 <= q <= B."""
    w = low_moebius_weights(U, L, mu)
    D = [0.0] * (B + 2)
    for q in range(1, B + 1):
        s = 0.0
        for a in range(U + 1, L + 1):
            qq = q // gcd(a, q)
            if mu[qq] == 0:          # local mean vanishes off the squarefree moduli
                continue
            s += w[a] * (mu[qq] / (phi[qq] * a))
        D[q] = s
    return D


# ---------------------------------------------------------------- tables


def table_fixed_L(U, L, Bmax, mu, phi):
    """E(B) against B at fixed (U, L): isolates the B-dependence."""
    D = density_sums(U, L, Bmax, mu, phi)
    cum = [0.0] * (Bmax + 2)
    for q in range(1, Bmax + 1):
        cum[q] = cum[q - 1] + q * phi[q] * D[q] ** 2
    print("### fixed U=%d, L=%d" % (U, L))
    print("      B        E(B)     E(B)/B   E/(B log B)   max_{q<=B} phi(q)|D_q|")
    m = 0.0
    prev = 0
    for B in [10, 20, 50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000, 40000]:
        if B > Bmax:
            break
        m = max(m, max(phi[q] * abs(D[q]) for q in range(prev + 1, B + 1)))
        prev = B
        print("  %6d %12.3f %10.4f  %11.5f      %9.4f"
              % (B, cum[B], cum[B] / B, cum[B] / (B * log(B)), m))
    print()


def table_fixed_B(B, Ls, mu, phi):
    """E(B)/B against L at fixed B: isolates the L-dependence."""
    print("### fixed B = %d, varying (U, L)" % B)
    print("     L       U        E(B)      E(B)/B    E/(B log^2 L)   max phi(q)|D_q|")
    for L in Ls:
        U = max(1, int(L ** 0.25))    # U = n^(1/16) = (L^4)^(1/16) = L^(1/4)
        D = density_sums(U, L, B, mu, phi)
        E = sum(q * phi[q] * D[q] ** 2 for q in range(1, B + 1))
        M = max(phi[q] * abs(D[q]) for q in range(1, B + 1))
        print("  %6d %5d %12.3f %10.4f   %10.5f      %9.4f"
              % (L, U, E, E / B, E / (B * log(L) ** 2), M))
    print()


def table_realistic(ns, mu, phi):
    """E(cutoffB n) at the actual (U, L, B) triples."""
    print("### realistic (U, L, B) = (cutoffU n, lowCut n, cutoffB n)")
    print("        n      U       L       B        E(B)     E(B)/B   E/B^(11/4)")
    for n in ns:
        U, L, B = cutoffs(n)
        D = density_sums(U, L, B, mu, phi)
        E = sum(q * phi[q] * D[q] ** 2 for q in range(1, B + 1))
        print("  %8.0e %5d %7d %7d %12.3f %10.4f %12.8f"
              % (n, U, L, B, E, E / B, E / B ** 2.75))
    print()


def main():
    quick = "--quick" in sys.argv
    mu = moebius_sieve(200000)
    checked = verify_moebius(mu)
    phi = phi_sieve(200000)
    print("moebius sieve verified against direct factorisation on 1..%d (0 mismatches)\n"
          % checked)

    if quick:
        table_fixed_L(5, 1000, 5000, mu, phi)
        table_fixed_B(2000, [10, 31, 100, 177, 316, 1000], mu, phi)
        table_realistic([10 ** 4, 10 ** 6, 10 ** 9], mu, phi)
    else:
        table_fixed_L(5, 1000, 40000, mu, phi)
        table_fixed_B(2000, [10, 31, 100, 177, 316, 1000, 3162, 10000], mu, phi)
        table_realistic([10 ** 4, 10 ** 6, 10 ** 9, 10 ** 12], mu, phi)

    print("Reading: E(B)/(B log B) is flat, so E(B) ~ c B log B, not the proved R^(11/4).")
    print("The per-modulus supremum phi(q)|D_q| is constant in q but grows with L, so an")
    print("n-independent constant in SharpLocalDensityBound is not supported by the data.")
    print("All figures are measurements of a finite explicit sum; the n -> infinity")
    print("extrapolation is a heuristic, not a proof.")


if __name__ == "__main__":
    main()
