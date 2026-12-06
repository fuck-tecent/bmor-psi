#!/usr/bin/env python3
"""Is |T_n(d)| <= C * tau(d)^A / d achievable with C INDEPENDENT of n?

fibre_measure.py showed max_d |T_n(d)|*d/tau(d) grows.  This script checks
  (a) whether raising A helps,
  (b) the prime-d case specifically (where tau(d)=2, so no A can help),
  (c) how much the triangle inequality over the fibre decomposition loses
      against the true |theta_q|.
"""
import math
from fibre_measure import sieve_moebius, divisors_upto

def analyse(n):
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
    tau = [len(divs[d]) for d in range(B + 1)]
    out = dict(n=n, U=U, B=B)
    for A in (0, 1, 2, 3):
        out[f'A{A}'] = max(abs(T[d]) * d / (tau[d] ** A) for d in range(1, B + 1))
    # prime d only
    def is_prime(m):
        return m >= 2 and all(m % k for k in range(2, int(m ** .5) + 1))
    primes = [d for d in range(2, B + 1) if is_prime(d)]
    out['prime_max_Td'] = max(abs(T[d]) * d for d in primes)
    out['prime_argmax'] = max(primes, key=lambda d: abs(T[d]) * d)
    # triangle-inequality loss on |theta_q| for small prime q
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
    losses = []
    for q in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        if q > B:
            continue
        # true theta_q = (1/phi(q)) sum_{d|q} d mu(q/d) T(d)
        true = sum(d * mu[q // d] * T[d] for d in divs[q] if q % d == 0) / totient(q)
        tri = sum(d * abs(T[d]) for d in divs[q] if q % d == 0) / totient(q)
        if abs(true) > 0:
            losses.append((q, abs(true), tri, tri / abs(true)))
    out['losses'] = losses
    return out

if __name__ == "__main__":
    print(f"{'n':>10} {'U':>5} {'B':>8} "
          f"{'A=0':>10} {'A=1':>10} {'A=2':>10} {'A=3':>10} {'prime max|T|d':>15}")
    print("-" * 82)
    rows = []
    for e in [8, 12, 16, 20, 24]:
        r = analyse(10 ** e)
        rows.append(r)
        print(f"{r['n']:>10.0e} {r['U']:>5} {r['B']:>8} "
              f"{r['A0']:>10.4f} {r['A1']:>10.4f} {r['A2']:>10.4f} {r['A3']:>10.4f} "
              f"{r['prime_max_Td']:>15.4f}")
    print()
    print("Raising A does not help: the max is at prime d where tau(d)=2.")
    print("Prime-d growth of |T_n(d)|*d:")
    for i in range(1, len(rows)):
        p, c = rows[i - 1], rows[i]
        dl = math.log(c['n']) - math.log(p['n'])
        dT = c['prime_max_Td'] - p['prime_max_Td']
        print(f"  n {p['n']:.0e} -> {c['n']:.0e}: d(log n)={dl:.3f} "
              f"d(|T|d)={dT:+.4f}  slope={dT/dl:+.4f}")
    print()
    print("Triangle-inequality loss on |theta_q| (true vs sum d|T(d)| / phi(q)):")
    for q, tr, tri, ratio in rows[-1]['losses']:
        print(f"  q={q:>3}: true |theta_q|={tr:.6f}  triangle bound={tri:.6f}  ratio={ratio:.2f}")
    print()
    print("log(B/U) at n=1e24 =", math.log(rows[-1]['B'] / rows[-1]['U']))
