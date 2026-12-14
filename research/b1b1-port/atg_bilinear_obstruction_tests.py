"""Tests of candidate bilinear ATG inequalities against two obstructions:

1. Full-rank Vandermonde obstruction for K_{m,n} = g^(mn) on consecutive
   square blocks of size r <= p-1.
2. The scalar accounting K_N ~ N (root channels) / K_N ~ N log N
   (divisor-fibre channels), together with the rank r_c distribution of the
   contracted detector.

Standard library only.
"""
from math import log, isqrt

def sieve(n):
    bs = bytearray(b'\x01') * (n + 1)
    if n >= 0:
        bs[0] = 0
    if n >= 1:
        bs[1] = 0
    for i in range(2, isqrt(n) + 1):
        if bs[i]:
            bs[i*i:n+1:i] = b'\x00' * (((n - i*i) // i) + 1)
    return bs

def prime_factors(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out

def primitive_root(p):
    fac = prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
    return None

def rank_mod(mat, p):
    a = [row[:] for row in mat]
    if not a:
        return 0
    m, n = len(a), len(a[0])
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if a[r][col] % p:
                piv = r
                break
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        inv = pow(a[rank][col] % p, p - 2, p)
        a[rank] = [(v * inv) % p for v in a[rank]]
        for r in range(m):
            if r != rank and a[r][col] % p:
                f = a[r][col] % p
                a[r] = [(a[r][j] - f * a[rank][j]) % p for j in range(n)]
        rank += 1
    return rank

def r_c(c, U):
    cnt, d = 0, 1
    while d * d <= c:
        if c % d == 0:
            e = c // d
            if d > U and e > U:
                cnt += 1
            if e != d and e > U and d > U:
                cnt += 1
        d += 1
    return cnt

print("=== 1. Full-rank Vandermonde obstruction ===")
print("K_{m,n}=g^(m*n) mod p on blocks of size r <= p-1")
total = 0
bad = 0
for p in [5, 7, 11, 13, 17, 19, 23, 29]:
    g = primitive_root(p)
    for r in range(1, p):
        # block m,n in {0,...,r-1}
        mat0 = [[pow(g, i * j, p) for j in range(r)] for i in range(r)]
        # block m,n in {1,...,r}
        mat1 = [[pow(g, (i + 1) * (j + 1), p) for j in range(r)] for i in range(r)]
        for mat in (mat0, mat1):
            nde = rank_mod(mat, p)
            total += 1
            if nde != r:
                bad += 1
                print(f"  FAIL p={p} r={r} rank={nde} g={g}")
print(f"  checked {total} blocks over p in [5..29]; rank mismatches: {bad}")

print()
print("=== 2. Contracted detector ranks r_c and per-prime gain ===")
print("r_c = #{d | c : d>U, c/d>U}, c=N-p, U=floor(N^(1/5))")
for N in [100, 1000, 5000, 20000]:
    bs = sieve(N)
    U = int(N ** 0.2)
    X = N // 2
    hist = {0: 0, 1: 0, 2: 0}
    ex01 = None
    ex1 = None
    maxr = 0
    for p in range(X + 1, N):
        if not bs[p]:
            continue
        c = N - p
        r = r_c(c, U)
        maxr = max(maxr, r)
        if r == 0:
            hist[0] += 1
            if ex01 is None:
                ex01 = (p, c, r)
        elif r == 1:
            hist[1] += 1
            if ex1 is None:
                ex1 = (p, c, r)
        else:
            hist[2] += 1
    tot = sum(hist.values())
    print(f"N={N:6} U={U:4} primes={tot:5}  r=0:{hist[0]:5} r=1:{hist[1]:5} "
          f"r>=2:{hist[2]:5} maxr={maxr:4}  e.g.(p,c,r)={ex1}")

print()
print("=== 3. Scalar channel accounting K_N ~ N and K_N ~ N log N ===")
print("root channel: K_N = sum_{X<p<N} log p")
print("fibre channel: K_N = sum_{X<p<N} log p * r_{N-p}")
for N in [1000, 10000, 100000]:
    bs = sieve(N)
    U = int(N ** 0.2)
    X = N // 2
    K_root = 0.0
    K_fibre = 0.0
    for p in range(X + 1, N):
        if bs[p]:
            lp = log(p)
            K_root += lp
            K_fibre += lp * r_c(N - p, U)
    lead_fibre = 0.15 * N * log(N)
    print(f"N={N:6}  K_root/N={K_root/N:6.4f}  "
          f"K_fibre/(0.15 N log N)={K_fibre/lead_fibre:6.3f}  "
          f"K_fibre/N={K_fibre/N:7.2f}")

print()
print("=== 4. Verdicts for candidate inequalities ===")
print("A. bounded-rank / root-summand pure mask: FAIL (Vandermonde rank r; root cost p-1 per prime)")
print("B. uniform positive per-prime height gain: FAIL (r_c=0 and r_c=1 both occur; log r_c=0)")
print("C. absolute-channel bound |pairing| <= K_N * Delta_N with bounded Delta_N:")
print("   FAIL from K_N~N (root) / N log N (fibre); would require Delta_N=o(1) for root,")
print("   even stronger for fibre. Signs must be retained.")
print("D. single-copy log-rank height dominating epsilon*N: FAIL since log rank <= log p = O(log N).")
print("   A multiplicity amplification (or an equivalent weighted height) is required.")
