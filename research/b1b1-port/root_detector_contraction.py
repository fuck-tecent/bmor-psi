"""Check M250.1's contraction step.

M250.1 defines the auxiliary tensor

    R_N(i,j,zeta) = zeta^(N-1) - zeta^(ij+1)        = zeta^(N-1) - zeta*(zeta^i)^j

and claims that "contracting the root coordinate gives"

    D_N(i,j) = (1/(p-1)) * sum_{zeta in mu_{p-1}} zeta^(N-1-ij)

and that D_N is the exact detector for p = N - ij.

Test: compare (a) the root average of R_N as defined, (b) the claimed formula,
(c) the true indicator.
"""
from sympy import isprime

def check(N, p):
    A = p - 1
    assert isprime(p) and 2 * p > N
    bad = []
    for i in range(1, A):          # positive i
        for j in range(1, A):      # positive j
            if i * j >= N // 2:    # M250.1 range: ij < N/2
                continue
            target = 1 if p == N - i * j else 0
            # (b) the CLAIMED formula, via orthogonality: 1 iff (p-1) | (N-1-ij)
            claimed = 1 if (N - 1 - i * j) % A == 0 else 0
            # (a) the root average of R_N AS DEFINED:
            #     (1/A) sum_zeta [zeta^(N-1) - zeta^(ij+1)]
            #   = [A | (N-1)] - [A | (ij+1)]
            actual = (1 if (N - 1) % A == 0 else 0) - (1 if (i * j + 1) % A == 0 else 0)
            if actual != target or claimed != target:
                bad.append((i, j, target, claimed, actual))
    return bad

print("N   p   mismatches (i,j, target, claimed-formula, avg-of-R_N-as-defined)")
for N in [8, 10, 12, 16, 20, 24, 30, 36, 40, 50, 60, 100]:
    for p in range(N // 2 + 1, N + 2):
        if not isprime(p):
            continue
        bad = check(N, p)
        nbad_claimed = sum(1 for b in bad if b[3] != b[2])
        nbad_actual = sum(1 for b in bad if b[4] != b[2])
        if bad:
            print(f"{N:3} {p:3}  total {len(bad):4}   claimed-formula wrong: {nbad_claimed:4}"
                  f"   avg-of-R_N wrong: {nbad_actual:4}   e.g. {bad[0]}")
        else:
            print(f"{N:3} {p:3}  no mismatch in range")
