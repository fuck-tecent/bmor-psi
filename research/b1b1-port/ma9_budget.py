"""MA9 budget check: the exact eps-requirements for Branch A and Branch B."""
import math
import numpy as np


def sieve(N):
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


print('=' * 92)
print('BRANCH B (e(u)=1): P <= H, so the exponent is >= n*(D+F+4+H/2).')
print('  need  n*(D+F+4+H/2) <= log(2*C(n,2)*phi(N)) + log eps + log N')
print('  =>     log eps >= n*(D+F+4+H/2) - log(2*C(n,2)*phi(N)) - log N')
print('=' * 92)
print(f"{'N':>7} {'phi':>7} {'P_chi0':>12} {'D=log(phi+1)':>13} {'H=log P_chi0':>13} "
      f"{'min log eps (n=2)':>18} {'min eps (n=2)':>16} {'min eps (n=5)':>16}")
for N in [2000, 8000, 20000, 50000]:
    spf, lam = sieve(N)
    X = N // 2
    phi = sum(1 for k in range(1, N + 1) if math.gcd(k, N) == 1)
    # principal-character prime sum: X < s < N, (s,N)=1
    P0 = sum(lam[s] for s in range(X + 1, N) if lam[s] > 0 and math.gcd(s, N) == 1)
    D = math.log(phi + 1)
    H = math.log(P0)
    out = []
    for n in [2, 5]:
        lhs = n * (D + 4 + H / 2)
        rhs = math.log(2 * (n * (n - 1) // 2) * phi) + math.log(N)
        logeps = lhs - rhs
        out.append((logeps, math.exp(min(logeps, 700))))
    print(f'{N:>7} {phi:>7} {P0:>12.2f} {D:>13.4f} {H:>13.4f} '
          f'{out[0][0]:>18.4f} {out[0][1]:>16.3e} {out[1][1]:>16.3e}')

print()
print('  Every entry is astronomically > 1, and grows with N.  Branch B is dead')
print('  for all n >= 2 and all eps < 1.')
print()
print('=' * 92)
print('BRANCH A (e(u)!=1): th\'*n < 2 and th*n >= 1, so (th\'-th)*n < 1.')
print('  ||e||_inf <= exp(H-P) with P > n*(D+F+4+H) - log N - log eps - log(2C(n,2)phi)')
print('  T_II(N) = (1/phi(N)) sum_chi e(chi) conj(P_chi)   [from the vanishing condition]')
print('  => |T_II(N)| <= ||e||_inf * max_chi|P_chi|')
print('=' * 92)
print(f"{'N':>7} {'n':>3} {'H-P upper (log)':>17} {'||e||_inf':>14} "
      f"{'max|P_chi|':>12} {'|T_II| bound':>14} {'vs target eps*N':>16}")
for N in [2000, 8000, 20000, 50000]:
    spf, lam = sieve(N)
    X = N // 2
    phi = sum(1 for k in range(1, N + 1) if math.gcd(k, N) == 1)
    P0 = sum(lam[s] for s in range(X + 1, N) if lam[s] > 0 and math.gcd(s, N) == 1)
    maxP = sum(lam[s] for s in range(X + 1, N))          # crude: sum of all Lambda
    D = math.log(phi + 1)
    H = math.log(P0)
    for n in [2, 3, 5]:
        # P > n*(D+F+4+H) - log N - log eps - log(2 C(n,2) phi);  take F=0, eps=1
        P = n * (D + 4 + H) - math.log(N) - math.log(2 * (n * (n - 1) // 2) * phi)
        Hp = H - P
        e_inf = math.exp(Hp)
        bound = e_inf * maxP
        print(f'{N:>7} {n:>3} {Hp:>17.3f} {e_inf:>14.3e} {maxP:>12.2f} '
              f'{bound:>14.3e} {bound / N:>16.3e}')
print()
print('  The |T_II| bound is O(1) or far below, for EVERY eps > 0 (eps enters only')
print('  through log eps in P, i.e. as a factor eps).  Hence Branch A would prove')
print('  T_II(N) = 0.  MA5.3 measured |T^x| = 1435.8, 8195.4, 13618.9, 45038.9 at')
print('  N = 2000, 8000, 20000, 50000, so Branch A\'s hypotheses are unsatisfiable.')
