"""MA9 - the prescribed two-equal-character support, checked from the definitions.

Definitions (openai/math, Tensor/Dual/SplitPower.lean:23,88):

    splitPower n j a b i = (prod_k (C(a(i k)) + X*C(b(i k)))).coeff j
    splitDot   f j a b   = sum_i f(i) * splitPower n j a b i
    PairVanishes f th a b  <=>  splitDot f j a b = 0 for all j <= th*n

Support prescription (MA1 sec.5 / MA8 sec.1):
    I = Chars + {u}, u = padding index, a(u)=1, b(u)=0
    S     = { w : exactly two coordinates equal a common chi in Chars,
                  the other n-2 coordinates equal u }
    S_chi = the class of chi
    F_chi = sum_{w in S_chi} f(w)            (f supported on S)

NOTE on |S_chi|: both positions carry the SAME chi, so a tuple is determined by
the 2-element SET of positions: |S_chi| = C(n,2), not n(n-1).  (n(n-1) is the
count for MA6's ordered pair support, where the two positions carry DIFFERENT
values Qq and Pp.)  With f = 1 on S this gives F_chi = C(n,2) and
splitDot f 1 a b = 2*C(n,2)*sum_chi a(chi) b(chi), which is exactly MA1 sec.5's
hbridge.  MA8 sec.1's "n(n-1)*phi(N)*T_II(N)" is off by a factor of 2.
"""
import itertools
import sympy as sp

t = sp.symbols('t')
tt = sp.symbols('tt')          # the outer parameter of hvan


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


print('=' * 78)
print('1. SUPPORT COUNT  |S_chi| = C(n,2)')
print('=' * 78)
print(f"{'n':>3} {'C(n,2)':>8} {'n(n-1)':>8} {'measured':>10}")
for n in [2, 3, 4, 5, 6, 7]:
    S = support(n, ['c1', 'c2'], 'u')
    print(f'{n:>3} {n*(n-1)//2:>8} {n*(n-1):>8} {len(S["c1"]):>10}')

print()
print('=' * 78)
print('2. COLLAPSE IDENTITY (brute force vs closed form, all j)')
print('   sum_j splitDot f j A B t^j = (A(u)+tB(u))^(n-2) * sum_chi F_chi (A(chi)+tB(chi))^2')
print('=' * 78)
print(f"{'n':>3} {'|Chars|':>7} {'|S_chi|':>8} {'j':>6} {'verified':>10}")
allok = True
for n, chars in [(2, ['c1', 'c2']), (3, ['c1', 'c2']), (4, ['c1', 'c2']),
                 (5, ['c1', 'c2', 'c3']), (6, ['c1', 'c2'])]:
    import random
    rnd = random.Random(n * 17 + len(chars))
    u = 'u'
    S = support(n, chars, u)
    f = {w: rnd.randint(-3, 3) for ws in S.values() for w in ws}
    F = {chi: sum(f[w] for w in ws) for chi, ws in S.items()}
    A = {x: sp.Symbol(f'A_{x}') for x in chars + [u]}
    B = {x: sp.Symbol(f'B_{x}') for x in chars + [u]}
    closed = sp.expand((A[u] + t * B[u]) ** (n - 2)
                       * sum(F[chi] * (A[chi] + t * B[chi]) ** 2 for chi in chars))
    ok = all(sp.simplify(split_dot(n, j, A, B, f, S) - closed.coeff(t, j)) == 0
             for j in range(n + 2))
    allok &= ok
    print(f'{n:>3} {len(chars):>7} {n*(n-1)//2:>8} {"0..n+1":>6} {str(ok):>10}')
print(f'\nALL VERIFIED: {allok}')

print()
print('=' * 78)
print('3. ORDER CAP.  P(t) = (A(u)+tB(u))^(n-2) * G(t),  deg G <= 2')
print('   A(u) != 0  =>  ord_0 P = ord_0 G <= 2  =>  PairVanishes f th A B needs th*n < 2')
print('=' * 78)
print(f"{'n':>3} {'A(u)':>5} {'B(u)':>5} {'degP':>5} {'ord0P':>6} {'ord0G':>6} "
      f"{'cap':>5}")
for n in [2, 3, 4, 5, 6]:
    chars = ['c1', 'c2']
    u = 'u'
    F = {chi: sp.Integer(k + 2) for k, chi in enumerate(chars)}
    A = {x: sp.Symbol(f'A_{x}') for x in chars + [u]}
    B = {x: sp.Symbol(f'B_{x}') for x in chars + [u]}
    G = sp.expand(sum(F[chi] * (A[chi] + t * B[chi]) ** 2 for chi in chars))
    for Au, Bu in [(1, 0), (1, 1), (0, 1), (0, 0)]:
        P = sp.expand((sp.Integer(Au) + t * sp.Integer(Bu)) ** (n - 2) * G)
        dP = sp.Poly(P, t).degree() if P != 0 else -1
        oP, oG = ord0(P, n + 2), ord0(G, 3)
        cap = 'n/a' if Au != 0 else f'>= {n-2}'
        print(f'{n:>3} {Au:>5} {Bu:>5} {dP:>5} {str(oP):>6} {str(oG):>6} {cap:>5}')

print()
print('=' * 78)
print('4. BRANCH CONDITIONS.  hvan: PairVanishes f th (a-e)(b + tt*e), all tt')
print('   bridge normalisation a(u)=1, b(u)=0, F_chi = Fbar')
print('=' * 78)
for n in [3, 4, 5]:
    chars = ['c1', 'c2']
    u = 'u'
    Fbar = sp.Integer(n * (n - 1) // 2)
    a = {x: sp.Symbol(f'a_{x}') for x in chars + [u]}
    b = {x: sp.Symbol(f'b_{x}') for x in chars + [u]}
    e = {x: sp.Symbol(f'e_{x}') for x in chars + [u]}
    a[u] = sp.Integer(1)
    b[u] = sp.Integer(0)
    A2 = {x: a[x] - e[x] for x in chars + [u]}
    B2 = {x: b[x] + tt * e[x] for x in chars + [u]}
    G = sp.expand(sum(Fbar * (A2[chi] + t * B2[chi]) ** 2 for chi in chars))
    P = sp.expand((A2[u] + t * B2[u]) ** (n - 2) * G)
    print(f'\n  n = {n},  Fbar = {Fbar},  (a-e)(u) = {A2[u]}')
    print(f'    G_tt(0)   = {sp.factor(G.coeff(t, 0))}')
    print(f'    G_tt\'(0)  = {sp.factor(sp.diff(G, t).subs(t, 0))}')
    print(f'    G_tt"(0)  = {sp.factor(sp.diff(G, t, 2).subs(t, 0))}')
    print(f'    [t^0] P / (1-e(u))^(n-2) = '
          f'{sp.factor(sp.simplify(P.coeff(t,0) / A2[u]**(n-2)))}')
    print(f'    => Branch A (e(u)!=1): hvan at th*n>=2 forces G_tt = 0 identically,')
    print(f'       whose t^2 coefficient at tt=0 is Fbar*sum_chi b(chi)^2 = 0.')

print()
print('=' * 78)
print('5. sum_chi P_chi^2 > 0, so Branch A cannot reach th*n >= 2')
print('   P_chi = sum_{X<s<N} Lambda(s) chi(s)')
print('   sum_chi P_chi^2 = phi(N) * sum_{X<s,t<N, st = 1 mod N} Lambda(s)Lambda(t)')
print('=' * 78)


def sieve_lam(N):
    spf = [0] * (N + 1)
    for i in range(2, N + 1):
        if spf[i] == 0:
            for j in range(i, N + 1, i):
                if spf[j] == 0:
                    spf[j] = i
    lam = [0.0] * (N + 1)
    import math
    for i in range(2, N + 1):
        if spf[i] == i:
            v, lp = i, math.log(i)
            while v <= N:
                lam[v] = lp
                v *= i
    return lam


import math
print(f"{'N':>7} {'phi(N)':>8} {'sum_chi P_chi^2':>18} {'>0':>5}")
for N in [2000, 8000, 20000, 50000]:
    X = N // 2
    lam = sieve_lam(N)
    # characters mod N via DFT is expensive; use the identity
    #   sum_chi P_chi^2 = phi(N) * sum_{X<s,t<N, st = 1 mod N} Lambda(s)Lambda(t)
    tot = 0.0
    for s in range(X + 1, N):
        if lam[s] == 0:
            continue
        # t = s^{-1} mod N, need X < t < N
        try:
            tinv = pow(s, -1, N)
        except ValueError:
            continue
        if X < tinv < N:
            tot += lam[s] * lam[tinv]
    phi = sum(1 for k in range(1, N + 1) if math.gcd(k, N) == 1)
    val = phi * tot
    print(f'{N:>7} {phi:>8} {val:>18.4f} {str(val > 0):>5}')

print()
print('=' * 78)
print('6. BUDGET ARITHMETIC')
print('=' * 78)
print("""  norm_splitDot_step (SplitPowerLocal.lean:98), c=1 archimedean, read at j=1:
      ||splitDot f 1 a b|| <= exp((D + F + 4 + H - (th'-th)*P) * n)
  bridge:  splitDot f 1 a b = 2*C(n,2)*phi(N)*T_II(N)
  target:  |T_II(N)| <= eps*N
  so       (th'-th)*P*n  >=  n*(D+F+4+H) - log N - log eps - log(2*C(n,2)*phi(N))

  Branch A (e(u)!=1): th'*n < 2 and th*n >= 1  =>  (th'-th)*n < 1
      P  >  n*(D+F+4+H) - log N - log eps - log(2*C(n,2)*phi(N))
      ||e||_inf <= exp(H-P)
      D >= log(phi(N)+1) >= (1/2)log N - O(1);  H >= log max_chi|P_chi| >= log N - O(1)
      =>  ||e||_inf  <~  eps * e^{O(n)} * N^{3 - 3n/2}
      and  T_II(N) = (1/phi(N)) sum_chi e(chi) conj(P_chi)   [from G'(0)=0]
      =>  |T_II(N)|  <~  eps * e^{O(n)} * N^{4 - 3n/2}   for EVERY eps > 0
      =>  T_II(N) = 0.

  Branch B (e(u)=1): ||e||_inf >= 1  =>  exp(H-P) >= 1  =>  P <= H.
      th' <= 1/2 (Multiplicity.lift hypothesis hth'), so (th'-th)*P <= H/2
      exponent >= n*(D+F+4+H/2) >= n*(log N + O(1))
      allowed  <= log N + log eps + log(2*C(n,2)) + log phi(N) <= 2 log N + log eps + O(log n)
      => (n-2) log N <= log eps + O(n + log n)
      n = 2:  8 <= log eps + log 2, i.e. eps >= e^8/2 ~ 1490.5   FAILS for eps < 1490
      n >= 3: FAILS for all eps < 1 and N large.                  DEAD.""")
