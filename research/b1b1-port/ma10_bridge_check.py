"""Independent numerical cross-check of the sign-normalized character bilinear bridge identity.

Mirrors the definitions formalized in ma10_bridge.lean:

    D_chi = sum_{m,n>U, 2mn<N} a_m Lambda(n) chi(mn)
    P_chi = sum_{N/2 < s < N} Lambda(s) chi(s)
    S_N   = sum_chi chi(-1) D_chi conj(P_chi)
    T^x   = sum_{m,n>U, 2mn<N, (N-mn,N)=1} a_m Lambda(n) Lambda(N-mn)
    splitDot f 1 a b = sum_{w in support} f(w) * [t^1] prod_k (a(w_k) + t b(w_k))

and checks

    S_N = phi(N) T^x        and        splitDot f 1 a b = n(n-1) phi(N) T^x

by brute force over all characters mod N, plus the discrepancy R_N = rawTypeII - T^x.

Memory is O(N) (sieves), so only run this for moderate N (N <= ~10^6).
"""
import itertools
import math
import cmath

import numpy as np


def sieve(N):
    spf = np.zeros(N + 1, dtype=np.int64)
    for i in range(2, N + 1):
        if spf[i] == 0:
            spf[i] = i
            for j in range(i, N + 1, i):
                if spf[j] == 0:
                    spf[j] = i
    return spf


def moebius(N, spf):
    mu = np.ones(N + 1, dtype=np.int64)
    mu[0] = 0
    for n in range(2, N + 1):
        p = spf[n]
        q = n // p
        if q % p == 0:
            mu[n] = 0
        else:
            mu[n] = -mu[q]
    return mu


def von_mangoldt(N, spf):
    lam = np.zeros(N + 1)
    for n in range(2, N + 1):
        p = spf[n]
        q = n
        while q % p == 0:
            q //= p
        if q == 1:
            lam[n] = math.log(p)
    return lam


def factor_prime_powers(N):
    out = []
    n = N
    d = 2
    while d * d <= n:
        if n % d == 0:
            k = 0
            while n % d == 0:
                n //= d
                k += 1
            out.append((d, k))
        d += 1
    if n > 1:
        out.append((n, 1))
    return out


def unit_group_structure(q, p, k):
    """Return (order, [(generator, order), ...]) for (Z/q)^x with q = p^k."""
    units = [u for u in range(1, q) if math.gcd(u, q) == 1]
    order = len(units)
    if p == 2:
        if k == 1:
            return order, []
        if k == 2:
            return order, [(3, 2)]
        return order, [(q - 1, 2), (5, 2 ** (k - 2))]
    for g in range(2, q):
        if math.gcd(g, q) != 1:
            continue
        seen = set()
        x = 1
        for _ in range(order):
            x = (x * g) % q
            seen.add(x)
        if len(seen) == order:
            return order, [(g, order)]
    raise RuntimeError('no primitive root')


def component_table(q, p, k):
    """For each unit u mod q, the vector of character values of the component."""
    order, gens = unit_group_structure(q, p, k)
    units = [u for u in range(1, q) if math.gcd(u, q) == 1]
    exps = {u: None for u in units}
    ranges = [range(o) for _, o in gens]
    for es in itertools.product(*ranges):
        u = 1
        for (g, o), e in zip(gens, es):
            u = (u * pow(g, e, q)) % q
        exps[u] = es
    assert all(v is not None for v in exps.values())
    idx_tuples = list(itertools.product(*[range(o) for _, o in gens]))
    table = np.zeros((q, len(idx_tuples)), dtype=complex)
    for u in units:
        es = exps[u]
        for j, js in enumerate(idx_tuples):
            val = 1.0 + 0j
            for (g, o), e, jj in zip(gens, es, js):
                val *= cmath.exp(2j * math.pi * ((jj * e) % o) / o)
            table[u, j] = val
    return table, len(idx_tuples)


def character_table(N):
    """Matrix T[x, j] = chi_j(x) for x in 0..N-1 (0 on non-units); columns are characters."""
    comps = factor_prime_powers(N)
    qs = [p ** k for p, k in comps]
    tables = [component_table(q, p, k) for q, (p, k) in zip(qs, comps)]
    nchar = 1
    for _, c in tables:
        nchar *= c
    T = np.zeros((N, nchar), dtype=complex)
    units = [x for x in range(N) if math.gcd(x, N) == 1]
    cols = list(itertools.product(*[range(c) for _, c in tables]))
    assert len(cols) == nchar
    for x in units:
        residues = [x % q for q in qs]
        for j, col in enumerate(cols):
            v = 1.0 + 0j
            for (tab, _), r, c in zip(tables, residues, col):
                v *= tab[r, c]
            T[x, j] = v
    return T


def main():
    print('=' * 100)
    print('1. rawTypeII, T^x and R_N  (compare |T^x| with ATG.md MA8 sec.4)')
    print('=' * 100)
    print(f"{'N':>7} {'U':>4} {'rawTypeII':>16} {'T^x':>16} {'R_N':>14} "
          f"{'MA8 |T^x|':>12}")
    ma8 = {2000: 1435.8, 8000: 8195.4, 20000: 13618.9, 50000: 45038.9}
    store = {}
    for N in [12, 24, 30, 60, 100, 120, 200, 1000, 2000, 8000, 20000, 50000]:
        U = int(math.floor(N ** 0.2))
        spf = sieve(N)
        mu = moebius(N, spf)
        lam = von_mangoldt(N, spf)
        a = np.zeros(N + 1)
        for d in range(U + 1, N + 1):
            if mu[d] == 0:
                continue
            for m in range(d, N + 1, d):
                a[m] += mu[d]
        c = np.zeros(N + 1)
        for m in range(U + 1, N + 1):
            if a[m] == 0:
                continue
            for n in range(U + 1, N + 1):
                k = m * n
                if 2 * k >= N:
                    break
                c[k] += a[m] * lam[n]
        raw = 0.0
        tx = 0.0
        for k in range(1, (N - 1) // 2 + 1):
            if lam[N - k] == 0 or c[k] == 0:
                continue
            raw += c[k] * lam[N - k]
            if math.gcd(N - k, N) == 1:
                tx += c[k] * lam[N - k]
        store[N] = dict(U=U, a=a, c=c, lam=lam, raw=raw, tx=tx)
        print(f'{N:>7} {U:>4} {raw:>16.6f} {tx:>16.6f} {raw - tx:>14.6f} '
              f'{ma8.get(N, float("nan")):>12.1f}')

    print()
    print('=' * 100)
    print('2. S_N = sum_chi chi(-1) D_chi conj(P_chi) vs phi(N) T^x, and the brute-force splitDot')
    print('=' * 100)
    for N in [12, 24, 30, 60, 100, 120, 200, 1000, 2000]:
        d = store[N]
        U, a, c, lam, tx = d['U'], d['a'], d['c'], d['lam'], d['tx']
        T = character_table(N)
        phi = T.shape[1]
        assert phi == sum(1 for x in range(N) if math.gcd(x, N) == 1)
        D = np.zeros(phi, dtype=complex)
        P = np.zeros(phi, dtype=complex)
        for k in range(1, (N - 1) // 2 + 1):
            if c[k] != 0:
                D += c[k] * T[k]
        for s in range(N // 2 + 1, N):
            if lam[s] != 0:
                P += lam[s] * T[s]
        sign = T[N - 1]                       # chi(-1)
        S = np.sum(sign * D * np.conj(P))
        target = phi * tx
        rel = abs(S - target) / max(1.0, abs(target))
        out = []
        for n in [2, 3, 4, 5]:
            tot = 0.0 + 0j
            for j in range(phi):
                for sset in itertools.combinations(range(n), 2):
                    w = [None] * n
                    for pos in sset:
                        w[pos] = j
                    sp1 = 0.0 + 0j
                    for kpos in range(n):
                        term = 1.0 + 0j
                        for k2 in range(n):
                            if k2 == kpos:
                                continue
                            term *= (D[j] if w[k2] is not None else 1.0)
                        term *= (np.conj(P[j]) if w[kpos] is not None else 0.0)
                        sp1 += term
                    tot += sign[j] * sp1
            expect = n * (n - 1) * phi * tx
            out.append((n, tot, expect, abs(tot - expect) / max(1.0, abs(expect))))
        print(f'N = {N:>5}  phi = {phi:>5}  S_N = {S.real:>16.6f}{S.imag:+.2e}i   '
              f'phi*T^x = {target:>16.6f}   rel.err = {rel:.2e}')
        for n, tot, expect, err in out:
            print(f'          n = {n}: splitDot = {tot.real:>16.6f}{tot.imag:+.2e}i   '
                  f'n(n-1) phi T^x = {expect:>16.6f}   rel.err = {err:.2e}')


if __name__ == '__main__':
    main()
