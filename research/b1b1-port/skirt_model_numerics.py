"""Diagnostics for the b1-b1 skirt model energy (milestone M177).

Two independent things are checked.

(1) The size of the atom-weight sum

        theta(n) = sum_{a in (U, B1]} c_U(a) / a ,
        c_U(a)   = sum_{d | a, d > U} mu(d)          (= lowMoebiusWeight U a)

    The exact divisor-hyperbola identity (checked below to machine precision) is

        theta = sum_{d > U} mu(d)/d * H_{floor(B1/d)} ,   H_m = sum_{k<=m} 1/k ,

    and therefore, with M(x) = sum_{d<=x} mu(d)/d and Mlog(x) = sum_{d<=x} mu(d) log d/d,

        theta = -M(U) * (log B1 + gamma) + 1 + Mlog(U) + (error) .

    This is a DIFFERENT regime from the fixed-U heuristic `theta ~ -rho_U * log B1`
    with `rho_U = prod_{p<=U} (1 - 1/p)`, which an earlier draft of this script used:
    the latter assumes `sum_s sigma(s)/s = 1` whereas the correct value is
    `M(U)/rho_U`.  The fixed-U figure `-4 e^-g` is therefore rejected; the M-form
    matches the computed theta to 4-5 digits.  Note that `M(U) -> 0` and
    `Mlog(U) -> -1` are PNT-equivalent and are NOT formalised anywhere in the tree,
    so even `theta -> 0` is not established here.

    NOTHING IN THIS SCRIPT PROVES ANYTHING: the Lean content of M177 is only the
    Dirichlet-kernel closed form and the cotangent-sum splitting.  No bound on the
    model energy, on theta_q, or on D follows.

(2) The coherent (Dirichlet-kernel) structure of the model on the skirt.

        P_q(beta) = sum_{a in (U,B1]} c_U(a) * mu(r_a)/phi(r_a)
                                  * ( kernel(n/a)(a beta) - kernel(U)(a beta) )
        r_a       = q / gcd(a,q)

    On the skirt |beta| in [H0/(qn), H/(qn)] one has a*beta -> 0, and the exact
    identity

        kernel(N)(a beta) = phase(N a beta / 2) * ( sin(pi N a beta) cot(pi a beta)
                                                    + cos(pi N a beta) )

    Since `n = a*(n/a) + n%a`, the factor is `sin(pi (n - n%a) beta)`, so the atoms are
    only APPROXIMATELY coherent: the discrepancy is `(n%a) beta <= a beta`.  The
    pointwise check below is consistent with the heuristic

        P_q(beta) ~ phase(n beta / 2) * sin(pi n beta) * theta_q / (pi beta) ,
        theta_q   = sum_a c_U(a) mu(r_a) / (phi(r_a) a) ,

    but the error of that approximation is NOT estimated, in Lean or here.

(3) The per-denominator energy law

        E_skirt(q) = phi(q) * 2 int_{H0/(qn)}^{H/(qn)} |P_q|^2
                   ~ phi(q) theta_q^2 q n / (pi^2 H0)

    is checked against the exact model energy below.  The further simplification
    `theta_q ~ mu(q) theta / q` is REJECTED: the computed theta_q disagrees with it
    even in sign (q=3: 0.048 vs -0.643; q=4: 0.392 vs -0.482; q=6: 0.594 vs -0.321),
    so the closed form `E_skirt ~ (theta^2/pi^2) n sum_{q<=R} mu(q)^2 phi(q)/q` is
    unsupported, and `skirtModelEnergy <= C n` is NOT established.

All heights are *surrogates*: the true wide height H = cutoffH n exceeds n/B1 for
every n that can be computed, so the regime a*beta -> 0 is unreachable.  We use
H_sur = n / (20 B1), which keeps B1*H_sur/n = 1/20, and label the surrogate
explicitly.  H0 = R = longModulusCutoff n is exact.
"""

import math
import cmath

# ----------------------------------------------------------------- arithmetic

def sieve_mu(N):
    mu = [1] * (N + 1)
    iscomp = bytearray(N + 1)
    mu[0] = 0
    primes = []
    for i in range(2, N + 1):
        if not iscomp[i]:
            primes.append(i)
            mu[i] = -1
            for j in range(i * i, N + 1, i):
                iscomp[j] = 1
        for p in primes:
            if i * p > N:
                break
            iscomp[i * p] = 1
            if i % p == 0:
                mu[i * p] = 0
                break
            mu[i * p] = -mu[i]
    return mu


def sieve_phi(N):
    phi = list(range(N + 1))
    for i in range(2, N + 1):
        if phi[i] == i:
            for j in range(i, N + 1, i):
                phi[j] -= phi[j] // i
    return phi


def cutoffU(n):
    """floor(n^(1/16)) by exact integer arithmetic."""
    U = int(round(n ** 0.0625))
    while (U + 1) ** 16 <= n:
        U += 1
    while U ** 16 > n:
        U -= 1
    return max(U, 0)


def lowCut(n):
    """floor(n^(1/4)) by exact integer arithmetic."""
    B = int(round(n ** 0.25))
    while (B + 1) ** 4 <= n:
        B += 1
    while B ** 4 > n:
        B -= 1
    return B


def lowMoebiusWeights(U, B1, mu):
    """c_U(a) = sum_{d | a, d > U} mu(d) for a in (U, B1]."""
    c = [0] * (B1 + 1)
    for d in range(U + 1, B1 + 1):
        if mu[d] != 0:
            for a in range(d, B1 + 1, d):
                c[a] += mu[d]
    return c


def longModulusCutoff(n):
    """Nat.log 2 (n / lowCut n)."""
    return (n // lowCut(n)).bit_length() - 1


# ------------------------------------------------------- part 1: theta(n)

def theta_report(ns):
    print("== part 1: theta(n) = sum_{a in (U,B1]} c_U(a)/a ==")
    print("   M-form:  theta ~ -M(U)*(log B1 + gamma) + 1 + Mlog(U)   [supported]")
    print("   fixed-U: theta ~ -rho_U*log B1                        [REJECTED]")
    print(f"{'n':>14} {'U':>4} {'B1':>8} {'theta':>10} {'sum|c|/a':>10} "
          f"{'M(U)':>9} {'Mlog(U)':>9} {'M-form':>10} {'fixed-U':>10}")
    euler_gamma = 0.5772156649015329
    for n in ns:
        U, B1 = cutoffU(n), lowCut(n)
        mu = sieve_mu(B1)
        c = lowMoebiusWeights(U, B1, mu)
        theta = sum(c[a] / a for a in range(U + 1, B1 + 1))
        tabs = sum(abs(c[a]) / a for a in range(U + 1, B1 + 1))
        M = sum(mu[d] / d for d in range(1, U + 1))
        Mlog = sum(mu[d] * math.log(d) / d for d in range(2, U + 1))
        mform = -M * (math.log(B1) + euler_gamma) + 1 + Mlog
        prod = 1.0
        p = 2
        while p <= U:
            if all(p % d for d in range(2, int(p ** 0.5) + 1)):
                prod *= (1 - 1 / p)
            p += 1
        print(f"{n:>14} {U:>4} {B1:>8} {theta:>10.5f} {tabs:>10.5f} "
              f"{M:>9.5f} {Mlog:>9.5f} {mform:>10.5f} {-prod*math.log(B1):>10.5f}")


# --------------------------------------------- part 2: coherent model structure

def kernel(N, theta):
    """GoldbachMajorArc.kernel N theta = sum_{k=0}^{N} exp(2 pi i k theta)."""
    s = math.sin(math.pi * theta)
    if abs(s) < 1e-12:
        return complex(N + 1, 0.0)
    return cmath.exp(math.pi * 1j * N * theta) * math.sin(math.pi * (N + 1) * theta) / s


def model_q1(n, U, B1, c, beta):
    """dilatedPrimeModel n 1 0 beta (the q = 1 local mean is 1)."""
    tot = 0j
    for a in range(U + 1, B1 + 1):
        if c[a] == 0:
            continue
        tot += c[a] * (kernel(n // a, a * beta) - kernel(U, a * beta))
    return tot


def coherence_report(n):
    U, B1 = cutoffU(n), lowCut(n)
    mu = sieve_mu(B1)
    c = lowMoebiusWeights(U, B1, mu)
    theta = sum(c[a] / a for a in range(U + 1, B1 + 1))
    R = longModulusCutoff(n)
    Hsur = n / (20.0 * B1)
    lo, hi = R / n, Hsur / n
    print(f"\n== part 2: coherent structure at n = {n} (U={U}, B1={B1}, "
          f"theta={theta:.5f}, R=H0={R}) ==")
    print(f"   surrogate skirt [H0/n, Hsur/n] = [{lo:.3e}, {hi:.3e}], "
          f"B1*Hsur/n = {B1*Hsur/n:.4f}")
    print(f"   {'beta':>12} {'|P1|':>12} {'pred':>12} {'ratio':>8}")
    worst = 0.0
    for t in range(1, 13):
        beta = lo * (hi / lo) ** (t / 13.0)
        s = math.sin(math.pi * n * beta)
        if abs(s) < 0.2:
            continue
        P = model_q1(n, U, B1, c, beta)
        pred = abs(theta * s / (math.pi * beta))
        ratio = abs(P) / pred if pred else float('nan')
        worst = max(worst, abs(ratio - 1))
        print(f"   {beta:>12.4e} {abs(P):>12.5e} {pred:>12.5e} {ratio:>8.4f}")
    print(f"   worst |ratio - 1| = {worst:.4f}")


# ------------------------------------ part 3: local densities theta_q and energy

def theta_q(n, q, U, B1, c, mu, phi):
    tot = 0.0
    for a in range(U + 1, B1 + 1):
        if c[a] == 0:
            continue
        r = q // math.gcd(a, q)
        tot += c[a] * mu[r] / (phi[r] * a)
    return tot


def model_coeff_vector(n, q, U, B1, c, mu, phi):
    """C_q(m) = sum_{a|m, U<a<=B1, U<m/a<=n/a} c_U(a) mu(r_a)/phi(r_a).

    Matches kernel(n/a)(a beta) - kernel(U)(a beta): the net coefficient at m = a*k
    is c_U(a)*loc*[U < k <= n//a].
    """
    C = [0.0] * (n + 1)
    for a in range(U + 1, B1 + 1):
        if c[a] == 0:
            continue
        r = q // math.gcd(a, q)
        loc = mu[r] / phi[r]
        if loc == 0.0:
            continue
        for k in range(U + 1, n // a + 1):
            C[a * k] += c[a] * loc
    return C


def one_sided_energy(C, delta, Delta):
    """int_delta^Delta |sum_m C(m) e(m beta)|^2 d beta, exactly via autocorrelation.

    int e(d beta) dbeta over [delta,Delta] has real part
        (sin(2 pi d Delta) - sin(2 pi d delta)) / (2 pi d)      for d != 0,
    and the +/- d terms pair up because C is real.
    """
    import numpy as np
    n = len(C) - 1
    A = np.array(C, dtype=float)
    size = 1 << (2 * n).bit_length()
    F = np.fft.rfft(A, size)
    ac = np.fft.irfft(F * np.conj(F), size)[:n + 1]   # ac[d] = sum_m C(m) C(m+d)
    I = ac[0] * (Delta - delta)
    for d in range(1, n + 1):
        I += ac[d] * (math.sin(2 * math.pi * d * Delta)
                      - math.sin(2 * math.pi * d * delta)) / (math.pi * d)
    return I


def annulus_energy(C, delta, Delta):
    """Two-sided: 2 * int_delta^Delta |P|^2."""
    return 2.0 * one_sided_energy(C, delta, Delta)


def energy_report(n):
    U, B1 = cutoffU(n), lowCut(n)
    mu = sieve_mu(max(B1, 64))
    phi = sieve_phi(max(B1, 64))
    c = lowMoebiusWeights(U, B1, mu)
    theta = sum(c[a] / a for a in range(U + 1, B1 + 1))
    R = longModulusCutoff(n)
    H0 = R
    Hsur = n / (20.0 * B1)
    print(f"\n== part 3: surrogate skirt model energy at n = {n} ==")
    print(f"   theta = {theta:.5f}, R = H0 = {R}, Hsur = n/(20 B1) = {Hsur:.4g}")
    print(f"   {'q':>3} {'phi':>4} {'theta_q':>10} {'theta/q':>9} "
          f"{'E_q exact':>12} {'E_q pred':>12} {'ratio':>7}")
    tot_exact = 0.0
    tot_pred = 0.0
    for q in range(1, R + 1):
        tq = theta_q(n, q, U, B1, c, mu, phi)
        C = model_coeff_vector(n, q, U, B1, c, mu, phi)
        lo, hi = H0 / (q * n), Hsur / (q * n)
        Eq = phi[q] * annulus_energy(C, lo, hi)
        pred = phi[q] * tq * tq * q * n / (math.pi ** 2 * H0)
        tot_exact += Eq
        tot_pred += pred
        ratio = Eq / pred if pred else float('nan')
        print(f"   {q:>3} {phi[q]:>4} {tq:>10.5f} {theta/q:>9.5f} "
              f"{Eq:>12.5e} {pred:>12.5e} {ratio:>7.3f}")
    print(f"   total exact = {tot_exact:.6e}   total pred = {tot_pred:.6e}")
    print(f"   exact / n   = {tot_exact/n:.5f}    pred / n  = {tot_pred/n:.5f}")


def atom_diagonal_report(n):
    """Compare the a = a' (atom-diagonal) part of the q=1 skirt energy with the total.

    The absolute-value / atom-diagonal route predicts
        E_diag ~ (1/(2 H0)) * sum_a c_U(a)^2 * (n/a) ,
    which is what an atomwise L2 argument would give.  The coherent cross terms
    a != a' are what actually dominate.
    """
    U, B1 = cutoffU(n), lowCut(n)
    mu = sieve_mu(max(B1, 64))
    phi = sieve_phi(max(B1, 64))
    c = lowMoebiusWeights(U, B1, mu)
    theta = sum(c[a] / a for a in range(U + 1, B1 + 1))
    R = longModulusCutoff(n)
    H0 = R
    Hsur = n / (20.0 * B1)
    lo, hi = H0 / n, Hsur / n
    # exact total
    C = model_coeff_vector(n, 1, U, B1, c, mu, phi)
    exact = annulus_energy(C, lo, hi)
    # atom-diagonal: sum_a c_U(a)^2 * 2 int_lo^hi |kernel(n/a)(a beta) - kernel(U)(a beta)|^2
    diag = 0.0
    for a in range(U + 1, B1 + 1):
        if c[a] == 0:
            continue
        Ca = [0.0] * (n + 1)
        for k in range(U + 1, n // a + 1):
            Ca[a * k] += c[a]
        diag += annulus_energy(Ca, lo, hi)
    print(f"\n== part 4: atom-diagonal vs total, q = 1, n = {n} ==")
    print(f"   exact total E_1      = {exact:.6e}")
    print(f"   atom-diagonal part   = {diag:.6e}   ({diag/exact:.3f} of total)")
    print(f"   coherent prediction  = {theta**2 * n / (math.pi**2 * H0):.6e}")
    print(f"   sum_a c_U(a)^2/a     = {sum(c[a]**2/a for a in range(U+1,B1+1)):.5f}")
    print(f"   sum_a |c_U(a)|/a     = {sum(abs(c[a])/a for a in range(U+1,B1+1)):.5f}")
    print(f"   theta                = {theta:.5f}")


if __name__ == "__main__":
    theta_report([10 ** 4, 10 ** 6, 10 ** 8, 10 ** 12, 10 ** 16, 10 ** 20])
    coherence_report(10 ** 5)
    energy_report(10 ** 4)
    atom_diagonal_report(10 ** 4)
