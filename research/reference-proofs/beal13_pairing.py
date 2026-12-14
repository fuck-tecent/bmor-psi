"""Beal, Theorem VIII, section 10.1. Deterministic arithmetic certificate.

Run with Python 3.9+ and no packages. Coefficients are low degree first.
The witnesses were extracted from the paper's PARI/GP 2.15.4 replay
(seed 20261213, reference first). Only Q and the field modulus are supplied.
P, the Miller values and the logarithms are recomputed. This computation
does not prove specialization or the global symplectic criterion in Lean.

Source: https://github.com/OurGoldbachProofs/beal-darmon-witt2-closures/blob/ce9656e2019f5da7479730cead8636c173e23d87/paper/main.tex#L1978-L2019
"""

if not __debug__:
    raise RuntimeError("Run without -O so all certificate checks are enabled.")


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def run(q, coeffs, rows):
    n = len(coeffs) - 1
    assert (q, n) in [(17, 156), (29, 39)]
    assert coeffs[-1] == 1 and all(0 <= x < q for x in coeffs)
    lam = 2 if q == 17 else 9
    one, zero = (1,), ()

    def sub(a, b):
        return tuple(trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % q
                           for i in range(max(len(a), len(b)))]))

    def divrem(a, b):
        assert b
        a = list(a)
        quot = [0] * max(0, len(a) - len(b) + 1)
        inv = pow(b[-1], -1, q)
        while len(a) >= len(b):
            k = len(a) - len(b)
            c = a[-1] * inv % q
            quot[k] = c
            for j, v in enumerate(b):
                a[j+k] = (a[j+k] - c*v) % q
            trim(a)
        return tuple(quot), tuple(a)

    def mul(a, b):
        if not a or not b:
            return zero
        c = [0] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    c[i+j] += u*v
        return divrem(trim([u % q for u in c]), coeffs)[1]

    def inv(a):
        assert a, "zero denominator"
        r, s, u, v = coeffs, a, zero, one
        while s:
            d, t = divrem(r, s)
            r, s, u, v = s, t, v, sub(u, mul(d, v))
        assert len(r) == 1
        w = mul(u, (pow(r[0], -1, q),))
        assert mul(w, a) == one
        return w

    def power(a, k):
        out = one
        while k:
            if k % 2:
                out = mul(out, a)
            k //= 2
            if k:
                a = mul(a, a)
        return out

    # Rabin irreducibility test. Invertibility is checked by Euclid.
    x = z = (0, 1)
    for i in range(1, n + 1):
        z = power(z, q)
        if n//i in (2, 3, 13) and n % i == 0:
            inv(sub(z, x))
    assert z == x

    def const(a):
        return (a % q,) if a % q else zero

    def plus(a, b):
        return sub(a, sub(zero, b))

    def frob(P):
        return tuple(power(c, q) for c in P)

    def step(P, Q, T=None):
        # Return sum and evaluation of line divided by the vertical at the sum.
        if P is None or Q is None:
            return (Q if P is None else P), one
        x, y = P
        u, v = Q
        if x == u and not plus(y, v):
            return None, one if T is None else sub(T[0], x)
        if P == Q:
            slope = mul(plus(mul((3,), mul(x, x)), A), inv(plus(y, y)))
        else:
            slope = mul(sub(y, v), inv(sub(x, u)))
        a = sub(sub(mul(slope, slope), x), u)
        b = sub(mul(slope, sub(x, a)), y)
        if T is None:
            return (a, b), one
        line = sub(sub(T[1], y), mul(slope, sub(T[0], x)))
        assert line
        return (a, b), mul(line, inv(sub(T[0], a)))

    def times(k, P):
        R = None
        for bit in bin(k)[2:]:
            R = step(R, R)[0]
            if bit == '1':
                R = step(R, P)[0]
        return R

    def miller(P, T):
        R, f = P, one
        for bit in bin(13)[3:]:
            R, v = step(R, R, T)
            f = mul(mul(f, f), v)
            if bit == '1':
                R, v = step(R, P, T)
                f = mul(f, v)
        assert R is None and f
        return f

    def on_curve(P):
        x, y = P
        return mul(y, y) == plus(mul(x, plus(mul(x, x), A)), B)

    def straight(R, T):
        # The frozen Lean target uses all eleven affine additions, then
        # the vertical closing 12R + R. Cross-check the binary chain.
        S, f, xs = R, one, set()
        for i in range(1, 12):
            assert S is not None and on_curve(S)
            assert i == 1 or S[0] != R[0]
            xs.add(S[0])
            S, g = step(S, R, T)
            f = mul(f, g)
        assert S == (R[0], sub(zero, R[1])) and R[1]
        return mul(f, sub(T[0], R[0])), xs

    ref = None
    for a, b, qx, qy in rows:
        assert len(qx) == len(qy) == n and all(0 <= c < q for c in qx+qy)
        assert (4*a**3 + 27*b**2) % q
        A, B = const(a), const(b)
        Q = tuple(trim(list(qx))), tuple(trim(list(qy)))
        assert on_curve(Q) and times(13, Q) is None
        P = step(frob(Q), times(13-lam, Q))[0]
        assert P and on_curve(P) and times(13, P) is None
        assert frob(P) == times(lam, P)
        assert all(times(j, P) != Q for j in range(13))
        fp, xp = straight(P, Q)
        fq, xq = straight(Q, P)
        assert xp.isdisjoint(xq) and fp and fq
        assert step(P, times(lam, Q))[0] == frob(Q)
        assert fp == miller(P, Q) and fq == miller(Q, P)
        # Direct Weil formula for disjoint cyclic subgroups and odd order.
        w = sub(zero, mul(fp, inv(fq)))
        assert w != one and power(w, 13) == one
        if ref is None:
            ref = w
        logs = [j for j in range(1, 13) if power(ref, j) == w]
        assert len(logs) == 1
        yield (q, n, a, b, logs[0], pow(logs[0], 6, 13))


DATA = [(17,
  [3, 6, 10, 0, 3, 12, 12, 6, 8, 13, 2, 16, 11, 6, 6, 6, 7, 3, 5, 12, 7, 12, 10, 3, 7, 1, 4, 2, 13, 1,
   10, 10, 1, 3, 11, 2, 13, 8, 11, 10, 10, 4, 13, 9, 11, 5, 2, 16, 12, 5, 3, 1, 6, 2, 5, 16, 8, 5, 12,
   9, 5, 10, 15, 10, 8, 1, 13, 1, 10, 15, 7, 0, 1, 13, 3, 2, 15, 8, 3, 2, 6, 5, 8, 15, 2, 3, 14, 10,
   15, 5, 6, 7, 14, 8, 5, 0, 1, 14, 14, 13, 5, 4, 9, 3, 10, 13, 0, 7, 8, 6, 14, 8, 15, 7, 10, 9, 15,
   2, 1, 15, 2, 1, 0, 2, 13, 7, 8, 2, 13, 5, 13, 4, 1, 13, 0, 0, 3, 9, 16, 3, 11, 11, 15, 5, 1, 13,
   14, 3, 10, 15, 0, 0, 10, 0, 1, 1, 1],
  [(-3, 6,
    [3, 15, 1, 9, 10, 6, 3, 2, 14, 9, 0, 15, 1, 1, 1, 0, 16, 3, 1, 11, 9, 1, 3, 2, 9, 0, 6, 15, 12,
     12, 3, 3, 13, 3, 11, 16, 2, 13, 10, 3, 16, 3, 10, 13, 2, 2, 8, 16, 7, 5, 15, 10, 12, 0, 3, 3, 15,
     16, 16, 14, 11, 1, 8, 4, 10, 11, 9, 1, 2, 12, 8, 7, 1, 0, 2, 9, 13, 10, 3, 11, 15, 2, 1, 8, 16,
     4, 11, 3, 14, 12, 6, 15, 4, 10, 3, 3, 15, 15, 1, 7, 10, 2, 4, 15, 14, 11, 6, 2, 15, 7, 15, 16,
     14, 16, 0, 9, 13, 5, 7, 8, 5, 11, 2, 0, 3, 4, 4, 8, 13, 16, 2, 3, 5, 3, 0, 3, 7, 1, 14, 6, 13, 6,
     15, 12, 13, 10, 3, 6, 11, 6, 9, 0, 11, 7, 0, 10],
    [6, 12, 10, 5, 5, 13, 4, 2, 4, 15, 14, 12, 12, 7, 2, 5, 4, 8, 1, 6, 8, 2, 1, 5, 11, 12, 15, 10,
     11, 2, 7, 2, 3, 12, 7, 12, 15, 6, 1, 12, 15, 7, 12, 12, 14, 16, 7, 12, 8, 15, 3, 2, 6, 3, 12, 10,
     1, 3, 4, 8, 16, 10, 3, 4, 14, 10, 10, 13, 9, 0, 8, 11, 14, 7, 12, 4, 13, 12, 1, 13, 2, 13, 16,
     15, 15, 11, 13, 2, 3, 11, 2, 14, 4, 1, 7, 13, 16, 5, 16, 4, 8, 13, 16, 14, 5, 16, 4, 3, 15, 5,
     12, 4, 8, 1, 16, 0, 8, 4, 0, 10, 14, 12, 0, 12, 7, 6, 7, 4, 7, 4, 14, 10, 7, 5, 10, 14, 1, 12, 9,
     13, 5, 8, 3, 9, 14, 16, 3, 6, 13, 13, 14, 6, 8, 5, 4, 4]),
   (16, 1,
    [9, 15, 5, 5, 1, 10, 10, 16, 6, 7, 16, 11, 7, 8, 15, 14, 3, 14, 10, 16, 13, 11, 0, 3, 5, 0, 12, 3,
     6, 13, 4, 8, 11, 9, 14, 6, 16, 15, 4, 0, 3, 9, 16, 13, 3, 10, 14, 10, 3, 15, 1, 13, 2, 5, 12, 8,
     12, 4, 7, 12, 16, 4, 5, 0, 7, 5, 13, 3, 15, 10, 11, 16, 9, 4, 3, 14, 16, 5, 4, 0, 9, 6, 5, 8, 12,
     5, 8, 11, 11, 7, 2, 7, 9, 8, 6, 12, 11, 14, 6, 12, 3, 1, 8, 5, 12, 8, 12, 4, 14, 4, 1, 11, 4, 15,
     6, 2, 16, 3, 10, 2, 8, 0, 2, 15, 0, 16, 5, 6, 0, 16, 13, 4, 12, 11, 10, 8, 4, 0, 16, 13, 7, 12,
     0, 16, 16, 15, 6, 11, 6, 12, 4, 7, 13, 3, 2, 0],
    [5, 3, 14, 9, 8, 12, 15, 15, 16, 11, 9, 8, 5, 1, 7, 3, 16, 10, 16, 16, 8, 12, 8, 7, 12, 10, 3, 14,
     0, 15, 11, 1, 11, 13, 15, 1, 15, 15, 6, 0, 15, 5, 0, 12, 10, 1, 7, 14, 5, 11, 3, 0, 16, 15, 15,
     10, 4, 2, 10, 9, 5, 11, 16, 15, 7, 4, 9, 10, 7, 6, 13, 2, 2, 7, 1, 16, 10, 15, 7, 15, 13, 11, 14,
     15, 12, 16, 13, 6, 3, 5, 5, 14, 8, 0, 4, 2, 11, 2, 2, 2, 0, 6, 11, 11, 10, 0, 14, 5, 3, 15, 8,
     16, 8, 12, 10, 7, 6, 3, 1, 16, 3, 9, 11, 12, 1, 10, 11, 0, 1, 16, 0, 10, 15, 3, 4, 11, 16, 13, 9,
     3, 4, 1, 11, 0, 1, 6, 11, 14, 15, 6, 5, 5, 0, 0, 5, 16])]),
 (29,
  [11, 5, 12, 2, 12, 5, 2, 28, 22, 15, 5, 13, 15, 24, 17, 24, 22, 3, 7, 2, 13, 1, 16, 23, 4, 5, 3, 7,
   22, 18, 5, 16, 18, 23, 17, 19, 3, 24, 16, 1],
  [(24, -16,
    [23, 17, 7, 3, 27, 18, 19, 1, 16, 14, 11, 1, 27, 28, 4, 3, 21, 26, 18, 9, 24, 4, 4, 14, 18, 11,
     25, 0, 26, 16, 17, 22, 10, 16, 0, 8, 7, 22, 1],
    [12, 7, 16, 9, 22, 16, 7, 10, 19, 25, 27, 7, 26, 17, 19, 12, 19, 14, 14, 16, 28, 9, 5, 13, 10, 4,
     21, 21, 20, 6, 23, 2, 1, 10, 13, 14, 24, 18, 5]),
   (28, 26,
    [25, 20, 7, 2, 8, 7, 8, 22, 15, 0, 6, 21, 15, 11, 16, 19, 17, 10, 1, 6, 22, 21, 7, 18, 12, 4, 6,
     19, 13, 4, 9, 27, 21, 15, 10, 25, 25, 11, 6],
    [22, 8, 23, 20, 12, 1, 26, 25, 4, 16, 1, 16, 24, 19, 11, 2, 22, 21, 7, 10, 5, 14, 4, 26, 24, 20,
     13, 23, 28, 1, 13, 11, 5, 6, 5, 1, 16, 4, 14]),
   (9, 26,
    [5, 9, 4, 21, 22, 23, 9, 26, 27, 7, 4, 15, 22, 3, 27, 6, 18, 20, 27, 0, 25, 23, 6, 15, 13, 28, 16,
     5, 5, 28, 26, 1, 24, 2, 13, 15, 3, 12, 4],
    [0, 24, 26, 10, 3, 21, 0, 5, 2, 6, 28, 20, 12, 16, 12, 15, 18, 2, 21, 11, 10, 14, 11, 4, 21, 15,
     20, 26, 2, 24, 28, 12, 0, 7, 13, 0, 25, 6, 9])])]

if __name__ == '__main__':
    result = [r for args in DATA for r in run(*args)]
    assert result == [(17,156,-3,6,1,1), (17,156,16,1,2,12),
                      (29,39,24,-16,1,1), (29,39,28,26,7,12), (29,39,9,26,8,12)]
    print("q degree A B log Legendre_mod_13")
    for row in result:
        print(*row)
