#!/usr/bin/env python3
"""M209: the exact decomposition of the [1,B] log-weighted form, and the residual.

Verified to 1e-16 (see M209 209.2).  With L = lcm(d,e), 1/lcm(d,e) = gcd(d,e)/(de),
gcd(d,e) = sum_{r|gcd(d,e)} phi(r), and e = r f:

    F(d) := -sum_{e<=U} mu(e)/lcm(d,e) * log(B/lcm(d,e))
          = -(1/d) sum_{r|d} (phi(r) mu(r)/r) * [ log(Br/(dU)) M_r  +  L_r  +  G_r ]

    M_r = sum_{f<=U/r, (f,r)=1} mu(f)/f                  (bare)
    L_r = sum_{f<=U/r, (f,r)=1} mu(f)/f log((U/r)/f)     (log-weighted)
    G_r = sum_{f<=U/r, (f,r)=1} mu(f)/f log gcd(d/r,f)   (NOT in the review's step 3)

G_r is present because lcm(d, r f) = d f / gcd(d/r, f), not d f; the review's
"lcm(d,e) = d f" needs gcd(d/r, f) = 1, which is not automatic.

The residual carrying log(B/U): when d > U/2 we have floor(U/d) = 1, hence
M_d(1) = 1, L_d(1) = 0 and G_d(1) = 0, so the r = d summand is EXACTLY
    -(phi(d) mu(d)/d^2) * log(B/U) ,
which is Theta(log n / d).  For d <= R = longModulusCutoff n this range is inside
d <= R when U < R (n below ~1e30) and outside it when U > R.
"""
import math
from fibre_measure import sieve_moebius, divisors_upto


def totient(q):
    r, m, p = q, q, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            r -= r // p
        p += 1
    if m > 1:
        r -= r // m
    return r


def isprime(m):
    return m >= 2 and all(m % k for k in range(2, int(m ** .5) + 1))


def parts(rr, dr, U, mu):
    """Return (M_r, L_r, G_r) with x = U/r kept REAL."""
    xr = U / rr
    fmax = U // rr
    M = Lw = G = 0.0
    for f in range(1, fmax + 1):
        if mu[f] == 0 or math.gcd(f, rr) != 1:
            continue
        M += mu[f] / f
        Lw += mu[f] / f * math.log(xr / f)
        G += mu[f] / f * math.log(math.gcd(dr, f))
    return M, Lw, G


def decompose(d, U, B, mu, divs):
    tot = lp = lw = g = 0.0
    for rr in divs[d]:
        if U // rr < 1:
            continue
        M, Lw, G = parts(rr, d // rr, U, mu)
        coef = totient(rr) * mu[rr] / rr
        lpv = math.log(B * rr / (d * U)) * M
        tot -= coef * (lpv + Lw + G) / d
        lp -= coef * lpv / d
        lw -= coef * Lw / d
        g -= coef * G / d
    return tot, lp, lw, g


def direct(d, U, B, mu):
    return -sum(mu[e] / math.lcm(d, e) * math.log(B / math.lcm(d, e))
                for e in range(1, U + 1)
                if mu[e] != 0 and math.lcm(d, e) <= B)


if __name__ == "__main__":
    n = 10 ** 16
    U, B = int(n ** (1 / 16)), int(n ** (1 / 4))
    mu = sieve_moebius(B)
    divs = divisors_upto(B)
    print(f"n={n:.0e}  U={U}  B={B}")
    print(f"{'d':>4} {'F direct':>13} {'decomp':>13} {'diff':>9} "
          f"{'log part':>12} {'L_r':>11} {'G_r':>11}")
    print("-" * 80)
    for d in [1, 2, 3, 5, 7, 11, 13, 17, 19, 23]:
        Fd = direct(d, U, B, mu)
        tot, lp, lw, g = decompose(d, U, B, mu, divs)
        print(f"{d:>4} {Fd:>13.8f} {tot:>13.8f} {abs(Fd - tot):>9.2e} "
              f"{lp:>12.8f} {lw:>11.8f} {g:>11.8f}")
    print()
    print("Residual at d prime in (U/2, U]:  the r=d summand is exactly")
    print("  -(phi(d) mu(d)/d^2) log(B/U)  since floor(U/d)=1 so M_d(1)=1, L_d(1)=G_d(1)=0.")
    print(f"{'n':>10} {'U':>5} {'B':>8} {'d':>4} {'r=d summand':>13} {'F(d) total':>12} "
          f"{'|F|d/tau':>10} {'(1/2)log(B/U)':>14}")
    print("-" * 86)
    for e in [12, 16, 20, 24]:
        nn = 10 ** e
        UU, BB = int(nn ** (1 / 16)), int(nn ** (1 / 4))
        m2 = sieve_moebius(BB)
        d2 = divisors_upto(BB)
        ps = [d for d in range(UU // 2 + 1, UU + 1) if isprime(d)]
        if not ps:
            continue
        d = max(ps, key=lambda x: abs(m2[x]))
        Fd = direct(d, UU, BB, m2)
        rd = -(totient(d) * m2[d] / d ** 2) * math.log(BB / UU)
        print(f"{nn:>10.0e} {UU:>5} {BB:>8} {d:>4} {rd:>13.6f} {Fd:>12.6f} "
              f"{abs(Fd) * d / len(d2[d]):>10.5f} {0.5 * math.log(BB / UU):>14.5f}")
    print()
    print("U = floor(n^(1/16)) vs R = longModulusCutoff n ~ (3/4) log_2 n:")
    for e in [16, 20, 24, 30, 34, 40]:
        nn = 10 ** e
        print(f"  n=1e{e}: U={int(nn ** (1/16)):>10}  R~{(3/4)*math.log2(nn):>9.1f}  "
              f"{'U > R' if nn ** (1/16) > (3/4)*math.log2(nn) else 'U < R'}")
