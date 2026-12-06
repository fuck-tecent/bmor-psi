#!/usr/bin/env python3
"""Fixed-d measurement of T_n(d), as M206's review demands.

M206 reported max_d |T_n(d)|*d and observed growth.  But the argmax d moved with n
(3, 5, 7, 11, 17 for U = 3, 5, 10, 17, 31), so that conflates d-variation with
n-variation.  This script measures at FIXED d.

Also measures the two Moebius sums that appear in the hyperbola expression:
  S1(d) = sum_{e<=U} mu(e) * gcd(e,d) / e
  S2(d) = sum_{e<=U} mu(e) / lcm(e,d)
to see whether they decay like 1/log U.
"""
import math
from fibre_measure import sieve_moebius, divisors_upto

FIXED = [1, 2, 3, 5, 7, 11, 13, 17, 19, 23]

def analyse(n, fixed):
    U = int(n ** (1 / 16))
    B = int(n ** (1 / 4))
    mu = sieve_moebius(B)
    divs = divisors_upto(B)
    w = [0.0] * (B + 1)
    for a in range(U + 1, B + 1):
        w[a] = sum(mu[d] for d in divs[a] if d > U)
    T = [0.0] * (B + 1)
    for a in range(U + 1, B + 1):
        if w[a] == 0.0:
            continue
        c = w[a] / a
        for d in divs[a]:
            T[d] += c
    out = dict(n=n, U=U, B=B)
    out['Td'] = {d: T[d] * d for d in fixed if d <= B}
    out['Traw'] = {d: T[d] for d in fixed if d <= B}
    # Moebius sums over e <= U
    S1, S2 = {}, {}
    for d in fixed:
        if d > B:
            continue
        s1 = 0.0
        s2 = 0.0
        for e in range(1, U + 1):
            if mu[e] == 0:
                continue
            g = math.gcd(e, d)
            s1 += mu[e] * g / e
            s2 += mu[e] / (e * d // g)
        S1[d] = s1
        S2[d] = s2
    out['S1'] = S1
    out['S2'] = S2
    out['logU'] = math.log(U) if U > 1 else float('nan')
    out['logBU'] = math.log(B / U)
    return out

if __name__ == "__main__":
    rows = [analyse(10 ** e, FIXED) for e in [8, 12, 16, 20, 24]]

    print("T_n(d) * d at FIXED d")
    hdr = " ".join(f"{'d='+str(d):>9}" for d in FIXED)
    print(f"{'n':>10} {'U':>5} {'B':>8} {hdr}")
    print("-" * (26 + 10 * len(FIXED)))
    for r in rows:
        cells = " ".join(f"{r['Td'].get(d, float('nan')):>9.4f}" for d in FIXED)
        print(f"{r['n']:>10.0e} {r['U']:>5} {r['B']:>8} {cells}")
    print()
    print("max over n of T_n(d)*d, per fixed d (is it bounded?):")
    for d in FIXED:
        vals = [r['Td'][d] for r in rows if d in r['Td']]
        if not vals:
            continue
        mono = all(vals[i] <= vals[i+1] + 1e-12 for i in range(len(vals)-1))
        print(f"  d={d:>3}: " + " ".join(f"{v:>8.4f}" for v in vals) +
              f"   max={max(vals):.4f}  monotone={mono}")
    print()
    print("S1(d) = sum_{e<=U} mu(e) gcd(e,d)/e   (does it decay like 1/log U?)")
    print(f"{'n':>10} {'log U':>7} " + " ".join(f"{'d='+str(d):>9}" for d in FIXED))
    print("-" * (20 + 10 * len(FIXED)))
    for r in rows:
        cells = " ".join(f"{r['S1'].get(d, float('nan')):>9.5f}" for d in FIXED)
        print(f"{r['n']:>10.0e} {r['logU']:>7.3f} {cells}")
    print()
    print("S1(d) * log U  (constant would mean S1 = O(1/log U)):")
    print(f"{'n':>10} " + " ".join(f"{'d='+str(d):>9}" for d in FIXED))
    print("-" * (11 + 10 * len(FIXED)))
    for r in rows:
        cells = " ".join(f"{r['S1'].get(d,0)*r['logU']:>9.5f}" for d in FIXED)
        print(f"{r['n']:>10.0e} {cells}")
    print()
    print("log(B/U):", " ".join(f"{r['logBU']:.3f}" for r in rows))
