"""MA9 retry - the prescribed two-equal-character support, against the CORRECTED MA8.

Corrected MA8 sec.1 (the bridge that must be used):
    S_N = sum_chi chi(-1) D_chi conj(P_chi)
    I = Chars + {u},  a(chi)=D_chi,  b(chi)=conj(P_chi),  a(u)=1,  b(u)=0
    probe coefficient on S_chi must carry the sign  f(i) = chi(-1)
    =>  F_chi = sum_{w in S_chi} f(w) = C(n,2) * chi(-1)        (NOT constant)
    splitDot f 1 a b = 2 sum_chi F_chi D_chi conj(P_chi) = n(n-1) S_N
    S_N = Phi T^x(N),   T_II = T^x + R_N,   R_N = O_eta(N^eta)

Corrected MA8 sec.4: the target quantifier order is
    forall eps > 0, exists N0, forall N >= N0 : |rawTypeII N| <= eps N
so no fixed-N package may be driven to eps -> 0.

Definitions used throughout (SplitPower.lean:23,88):
    splitPower n j a b i = (prod_k (C(a(i k)) + X C(b(i k)))).coeff j
    splitDot   f j a b   = sum_i f(i) splitPower n j a b i
    PairVanishes f th a b  <=>  splitDot f j a b = 0 for all j <= th n
"""
import itertools
import math
import numpy as np
import sympy as sp

t = sp.symbols('t')
tt = sp.symbols('tt')


# ---------------------------------------------------------------- definitions
def split_power(n, j, a, b, w):
    p = sp.Integer(1)
    for k in range(n):
        p *= a[w[k]] + t * b[w[k]]
    return sp.expand(p).coeff(t, j)


def support(n, chars, u):
    S = {}
    for w in itertools.product(chars + [u], repeat=n):
        nonu = [x for x in w if x != u]
        if len(nonu) == 2 and nonu[0] == nonu[1]:
            S.setdefault(nonu[0], []).append(w)
    return S


def split_dot(n, j, a, b, f, S):
    tot = sp.Integer(0)
    for chi, ws in S.items():
        for w in ws:
            tot += f.get(w, 0) * split_power(n, j, a, b, w)
    return sp.expand(tot)


def ord0(P, deg):
    for j in range(deg + 3):
        if sp.simplify(P.coeff(t, j)) != 0:
            return j
    return 'inf'


def sieve_lam(N):
    spf = np.zeros(N + 1, dtype=np.int64)
    for i in range(2, N + 1):
        if spf[i] == 0:
            spf[i] = i
            for j in range(i, N + 1, i):
                if spf[j] == 0:
                    spf[j] = i
    lam = np.zeros(N + 1)
    for i in range(2, N + 1):
        if spf[i] == i:
            v, lp = i, math.log(i)
            while v <= N:
                lam[v] = lp
                v *= i
    return spf, lam


print('=' * 96)
print('1. COLLAPSE IDENTITY with the SIGN-TWISTED coefficients F_chi = C(n,2)*chi(-1)')
print('   sum_j splitDot f j A B t^j = (A(u)+tB(u))^(n-2) sum_chi F_chi (A(chi)+tB(chi))^2')
print('=' * 96)
print(f"{'n':>3} {'|S_chi|':>8} {'j range':>9} {'verified':>10}")
allok = True
for n, chars in [(2, ['c1', 'c2']), (3, ['c1', 'c2']), (4, ['c1', 'c2']),
                 (5, ['c1', 'c2', 'c3']), (6, ['c1', 'c2'])]:
    u = 'u'
    S = support(n, chars, u)
    assert all(len(ws) == n * (n - 1) // 2 for ws in S.values())
    # sign-normalised probe: f(w) = chi(-1), with chi(-1) = +1 / -1 alternating
    sign = {chi: (1 if i % 2 == 0 else -1) for i, chi in enumerate(chars)}
    f = {w: sign[chi] for chi, ws in S.items() for w in ws}
    F = {chi: sum(f[w] for w in ws) for chi, ws in S.items()}
    A = {x: sp.Symbol(f'A_{x}') for x in chars + [u]}
    B = {x: sp.Symbol(f'B_{x}') for x in chars + [u]}
    closed = sp.expand((A[u] + t * B[u]) ** (n - 2)
                       * sum(F[chi] * (A[chi] + t * B[chi]) ** 2 for chi in chars))
    ok = all(sp.simplify(split_dot(n, j, A, B, f, S) - closed.coeff(t, j)) == 0
             for j in range(n + 2))
    allok &= ok
    print(f'{n:>3} {n*(n-1)//2:>8} {"0..n+1":>9} {str(ok):>10}')
print(f'\nALL VERIFIED: {allok}')

print()
print('=' * 96)
print('2. ORDER CAP.  P = (A(u)+tB(u))^(n-2) * G,  deg G <= 2')
print('   A(u) != 0 or n = 2  =>  ord_0 P <= 2  =>  PairVanishes f th A B needs th*n < 2')
print('=' * 96)
print(f"{'n':>3} {'A(u)':>5} {'B(u)':>5} {'ord0P':>7} {'ord0G':>7} {'cap?':>6}")
for n in [2, 3, 4, 5, 6]:
    chars = ['c1', 'c2']
    u = 'u'
    F = {chi: sp.Integer((n * (n - 1) // 2) * (1 if i == 0 else -1))
         for i, chi in enumerate(chars)}
    A = {x: sp.Symbol(f'A_{x}') for x in chars + [u]}
    B = {x: sp.Symbol(f'B_{x}') for x in chars + [u]}
    G = sp.expand(sum(F[chi] * (A[chi] + t * B[chi]) ** 2 for chi in chars))
    for Au, Bu in [(1, 0), (1, 1), (0, 1), (0, 0)]:
        P = sp.expand((sp.Integer(Au) + t * sp.Integer(Bu)) ** (n - 2) * G)
        oP, oG = ord0(P, n + 2), ord0(G, 3)
        capped = (Au != 0) or (n == 2)
        print(f'{n:>3} {Au:>5} {Bu:>5} {str(oP):>7} {str(oG):>7} {str(capped):>6}')

print()
print('=' * 96)
print('3. BRANCH A: hvan reduces to exactly three linear conditions')
print('   a(u)=1, b(u)=0, F_chi = C(n,2) chi(-1), (a-e)(u) = 1-e(u) != 0')
print('=' * 96)
for n in [3, 4, 5]:
    chars = ['c1', 'c2']
    u = 'u'
    C = sp.Integer(n * (n - 1) // 2)
    F = {chi: C * (1 if i == 0 else -1) for i, chi in enumerate(chars)}
    a = {x: sp.Symbol(f'a_{x}') for x in chars + [u]}
    b = {x: sp.Symbol(f'b_{x}') for x in chars + [u]}
    e = {x: sp.Symbol(f'e_{x}') for x in chars + [u]}
    a[u], b[u] = sp.Integer(1), sp.Integer(0)
    A2 = {x: a[x] - e[x] for x in chars + [u]}
    B2 = {x: b[x] + tt * e[x] for x in chars + [u]}
    G = sp.expand(sum(F[chi] * (A2[chi] + t * B2[chi]) ** 2 for chi in chars))
    print(f'\n  n = {n},  C(n,2) = {C},  (a-e)(u) = {A2[u]}')
    print(f'    G_tt(0)  = {sp.factor(G.coeff(t, 0))}')
    print(f'    G_tt\'(0) = {sp.factor(sp.diff(G, t).subs(t, 0))}')
    print(f'    G_tt"(0) = {sp.factor(sp.diff(G, t, 2).subs(t, 0))}')
print()
print('  => j=0 gives  sum_chi F_chi (a-e)(chi)^2 = 0')
print('  => j=1 gives  sum_chi F_chi (a-e)(chi) (b(chi) + tt e(chi)) = 0 for all tt,')
print('     i.e.  sum_chi F_chi (a-e)(chi) b(chi) = 0  and  sum_chi F_chi (a-e)(chi) e(chi) = 0')

print()
print('=' * 96)
print('4. BRANCH A is NOT forced to vanish identically:  Q = sum_chi chi(-1) P_chi^2 != 0')
print('   G_0 is not identically zero iff sum_chi F_chi b(chi)^2 = C(n,2) conj(Q) != 0')
print('   Q = Phi * sum_{X<s,t<N, st = -1 mod N} Lambda(s) Lambda(t)')
print('=' * 96)
print(f"{'N':>7} {'phi':>7} {'#pairs':>8} {'Q':>20} {'Q!=0':>6}")
data = {}
for N in [2000, 8000, 20000, 50000]:
    spf, lam = sieve_lam(N)
    X = N // 2
    phi = sum(1 for k in range(1, N + 1) if math.gcd(k, N) == 1)
    tot, cnt = 0.0, 0
    for s in range(X + 1, N):
        if lam[s] == 0:
            continue
        try:
            sinv = pow(s, -1, N)
        except ValueError:
            continue
        tinv = N - sinv                      # st = -1 mod N
        if X < tinv < N and lam[tinv] > 0:
            tot += lam[s] * lam[tinv]
            cnt += 1
    Q = phi * tot
    data[N] = dict(phi=phi, X=X, lam=lam, Q=Q)
    print(f'{N:>7} {phi:>7} {cnt:>8} {Q:>20.4f} {str(Q != 0):>6}')

print()
print('=' * 96)
print('5. BRANCH A: norm_splitDot_step is STRICTLY WEAKER than the triangle inequality')
print('   framework exponent  n(D+F+4+H) - (th\'-th)Pn')
print('   triangle  exponent  log(n(n-1)Phi M) + H - P,  M = max_chi |P_chi|')
print('   with (th\'-th)n < 1 the difference is  n(D+F+4) + (n-1)H - log(n(n-1)Phi M) + P(1-(th\'-th)n)')
print('=' * 96)
print(f"{'N':>7} {'n':>3} {'D':>8} {'H':>8} {'framework':>13} {'triangle':>13} "
      f"{'diff':>10} {'framework weaker':>18}")
for N in [2000, 8000, 20000, 50000]:
    d = data[N]
    phi, X, lam = d['phi'], d['X'], d['lam']
    P0 = sum(lam[s] for s in range(X + 1, N) if lam[s] > 0 and math.gcd(s, N) == 1)
    M = sum(lam[s] for s in range(X + 1, N))     # upper bound on max_chi |P_chi|
    D = math.log(phi + 1)
    H = math.log(P0)
    for n in [2, 3, 5]:
        # take the MOST favourable gain for the framework: (th'-th)n = 1 - 1e-9, P = 0
        gain = 1 - 1e-9
        P = 0.0
        fw = n * (D + 4 + H) - gain * P
        tri = math.log(n * (n - 1) * phi * M) + H - P
        print(f'{N:>7} {n:>3} {D:>8.4f} {H:>8.4f} {fw:>13.3f} {tri:>13.3f} '
              f'{fw - tri:>10.3f} {str(fw > tri):>18}')

print()
print('=' * 96)
print('6. BRANCH B (n >= 3, e(u) = 1): P <= H, and th\' < 1, th >= 1/n')
print('   exponent > n(D+F+4) + H ;  need  <= log(n(n-1) Phi N eps)')
print('   =>  log eps > n(D+F+4) + H - log(n(n-1) Phi N)')
print('=' * 96)
print(f"{'N':>7} {'n':>3} {'D':>8} {'H':>8} {'min log eps':>13} {'min eps':>13}")
for N in [2000, 8000, 20000, 50000]:
    d = data[N]
    phi, X, lam = d['phi'], d['X'], d['lam']
    P0 = sum(lam[s] for s in range(X + 1, N) if lam[s] > 0 and math.gcd(s, N) == 1)
    D = math.log(phi + 1)
    H = math.log(P0)
    for n in [3, 4, 5]:
        le = n * (D + 4) + H - math.log(n * (n - 1) * phi * N)
        print(f'{N:>7} {n:>3} {D:>8.4f} {H:>8.4f} {le:>13.4f} '
              f'{math.exp(min(le, 700)):>13.3e}')
print()
print('  Branch B needs eps >> 1 at every tested N and every n >= 3, growing with N.')
print('  Dead for the little-o target, which needs eps arbitrarily small.')

print()
print('=' * 96)
print('7. NONVANISHING becomes a statement about the target indicator only')
print('   IsTarget.zero_or_one (Robust/Spec.lean:84): Y is 0/1 valued')
print('   splitDot f 0 Y Y = C(n,2) Y(u)^(n-2) sum_{chi in supp Y} chi(-1)')
print('=' * 96)
for n in [2, 3, 5]:
    C = n * (n - 1) // 2
    print(f'  n = {n}:  nonzero  <=>  Y(u) != 0  and  sum_{{chi in supp Y}} chi(-1) != 0')
print('  This carries no information about T^x(N) or T_II(N).')
