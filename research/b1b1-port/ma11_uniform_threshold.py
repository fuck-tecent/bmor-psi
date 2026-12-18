#!/usr/bin/env python3
"""MA11 numerical support: the span-compression threshold and the character budget.

Two independent computations.

(1) Threshold.  The library's span-compression step (`eventually_compress` in
    `Tensor/Dual/Symmetric.lean`) claims, eventually in the copy number `n`,

        for every symmetric family A and every U in span(A),
        U = sum_{i<k} c_i T_i  with  T_i in A  and  log2(k) <= eps*n.

    The symmetric space on words of length n over an alphabet of size c has
    dimension C(n+c-1, c-1) = number of word types.  So the displayed claim can
    only hold once  C(n+c-1, c-1) <= 2^(eps*n).  We compute the least such n,
    n*(c, eps), and check the lower bound n*(c,eps) > c/2 for eps <= 1 and
    n*(c,eps) >= c/2^eps in general.

(2) Budget.  For the sign-normalized character bridge (MA10),
        splitDot f 1 a b = n(n-1)*phi(N)*T^X(N),
    and `norm_splitDot_step` at the Archimedean place.  With the necessary
    condition on P coming from the vanishing family (MA8 §3 / MA9 §4),
        Branch A:  P <= 2H - log|T^X|,      Branch B:  P <= H,
    the framework's estimate is
        n(n-1) phi(N) |T^X| <= exp(n (log(phi(N)+1) + 4 + (1-2 Delta) H)) |T^X|^(n Delta)
    (F >= 0, D >= log(phi(N)+1)).  For n >= 4 this is weaker than the trivial
    bound |T^X| <= N (log N)^2.  We print the comparison.

Nothing here is a proof; the Lean file `ma11_uniform_threshold.lean` carries the
kernel-checked part (the threshold lower bound).
"""

from math import comb, log, log2, exp, lgamma, gcd


def log2_types(c, n):
    """log2 C(n+c-1, c-1), by lgamma."""
    return (lgamma(n + c) - lgamma(n + 1) - lgamma(c)) / log(2)


def n_star(c, eps, nmax=None):
    """Least n >= 1 with C(n+c-1, c-1) <= 2^(eps n)."""
    if nmax is None:
        nmax = 200 * c + 1000
    n = 1
    while n <= nmax:
        if log2_types(c, n) <= eps * n + 1e-12:
            return n
        n += 1
    return None


def phi(N):
    return sum(1 for k in range(1, N + 1) if gcd(k, N) == 1)


def section_threshold():
    print("== (1) span-compression threshold ==")
    print("eps = g/404 in the assembler (eventually_extract uses eps = g/4,")
    print("eventually_tp_span divides by w+1 = 101).")
    print()
    print(f"{'c':>8} {'eps':>6} {'n*(c,eps)':>10} {'c/2':>8} {'c/2^eps':>9}")
    for c in [10, 50, 100, 400, 1000]:
        for eps in [0.25, 0.5, 1.0, 2.0]:
            ns = n_star(c, eps)
            print(f"{c:>8} {eps:>6} {ns:>10} {c/2:>8.1f} {c/2**eps:>9.1f}")
    print()
    print("character format: c = phi(N)+1")
    print(f"{'N':>8} {'phi(N)+1':>10} {'g':>6} {'eps=g/404':>10} {'n*':>8} {'c/2':>8}")
    for N in [100, 1000, 8000, 20000, 50000]:
        c = phi(N) + 1
        for g in [360, 404, 808]:
            eps = g / 404
            ns = n_star(c, eps)
            print(f"{N:>8} {c:>10} {g:>6} {eps:>10.3f} {ns:>8} {c/2:>8.1f}")
    print()


def section_budget():
    print("== (2) character budget ==")
    print("smallest eps for which the framework estimate can give |T^X| <= eps*N:")
    print("  log eps_min(n) = n(log(phi+1)+4) - log(n(n-1)) - log phi - log N")
    print("  (Delta dropped, F=H=0: the weakest possible adversary)")
    print()
    print(f"{'N':>8} {'phi':>7} " + " ".join(f"n={n:<6}" for n in [2, 3, 4, 5, 6, 8]))
    for N in [12, 100, 2000, 8000, 50000]:
        p = phi(N)
        row = []
        for n in [2, 3, 4, 5, 6, 8]:
            v = n * (log(p + 1) + 4) - log(n * (n - 1)) - log(p) - log(N)
            row.append(f"{v:>8.2f}")
        print(f"{N:>8} {p:>7} " + " ".join(row))
    print()
    print("positive entry  <=>  the framework can only reach eps > 1 (useless)")
    print()
    print("framework bound vs trivial bound, log|T^X| <= log N + 2 log log N:")
    print(f"{'N':>8} {'n':>3} {'Delta':>7} {'framework':>14} {'trivial':>14}")
    for N in [2000, 50000]:
        p = phi(N)
        triv = log(N) + 2 * log(log(N))
        for n in [4, 5, 6]:
            for Delta in [0.0, 0.1, 0.2]:
                if n * Delta >= 1:
                    print(f"{N:>8} {n:>3} {Delta:>7} {'no bound':>14} {triv:>14.2f}")
                    continue
                num = n * (log(p + 1) + 4) - log(n * (n - 1)) - log(p)
                val = num / (1 - n * Delta)
                print(f"{N:>8} {n:>3} {Delta:>7} {val:>14.2f} {triv:>14.2f}")
    print()


def section_types():
    print("== (3) word types: exact count and the C(c,n) lower bound ==")
    print(f"{'c':>5} {'n':>4} {'C(n+c-1,c-1)':>14} {'C(c,n)':>10} {'2^n':>8}")
    for c in [4, 6, 10]:
        for n in [1, 2, 3, 5]:
            print(f"{c:>5} {n:>4} {comb(n+c-1,c-1):>14} {comb(c,n):>10} {2**n:>8}")
    print()


if __name__ == "__main__":
    section_threshold()
    section_budget()
    section_types()
