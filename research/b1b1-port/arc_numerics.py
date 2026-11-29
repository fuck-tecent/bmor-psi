#!/usr/bin/env python3
"""Denominator-wise diagnostics for the formal b1-b1 shifted arc sum.

For d(k) = sum_{m1+m2=n+k} tau(m1) tau(m2), an unclipped arc contributes

    A_q = sum_k d(k) c_q(k) * 2*rho_q*sinc(2*k*rho_q),

where c_q is Ramanujan's sum and sinc(x) = sin(pi*x)/(pi*x).  This is an
exact finite-sum formula (up to floating point error), not arc quadrature.

The script also reports the M33 disjointness certificate.  When that certificate
fails, the computed sum is only the formal arc-family sum, not a verified integral
over the union of wide arcs.
"""

from __future__ import annotations

import argparse
import math
from dataclasses import dataclass

import numpy as np


@dataclass
class ArcData:
    n: int
    q_cut: int
    log_sq: int
    height: int
    diagonal: float
    arcs: np.ndarray
    disjoint_certificate: bool

    @property
    def total(self) -> float:
        return float(self.arcs.sum())

    @property
    def residual(self) -> float:
        return self.diagonal - self.total


def floor_root(n: int, exponent: int) -> int:
    x = int(n ** (1.0 / exponent))
    while x**exponent > n:
        x -= 1
    while (x + 1) ** exponent <= n:
        x += 1
    return x


def sieve_lambda(n: int) -> list[float]:
    lam = [0.0] * (n + 1)
    spf = list(range(n + 1))
    for i in range(2, math.isqrt(n) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    for m in range(2, n + 1):
        p = spf[m]
        cofactor = m
        while cofactor % p == 0:
            cofactor //= p
        if cofactor == 1:
            lam[m] = math.log(p)
    return lam


def sieve_mu_phi(n: int) -> tuple[list[int], list[int]]:
    mu = [0] * (n + 1)
    phi = [0] * (n + 1)
    if n >= 1:
        mu[1] = phi[1] = 1
    composite = bytearray(n + 1)
    primes: list[int] = []
    for i in range(2, n + 1):
        if not composite[i]:
            primes.append(i)
            mu[i] = -1
            phi[i] = i - 1
        for p in primes:
            v = i * p
            if v > n:
                break
            composite[v] = 1
            if i % p == 0:
                mu[v] = 0
                phi[v] = phi[i] * p
                break
            mu[v] = -mu[i]
            phi[v] = phi[i] * (p - 1)
    return mu, phi


def tau_coefficients(n: int, u: int, b1: int) -> tuple[np.ndarray, list[int]]:
    mu, _ = sieve_mu_phi(b1)
    lam = sieve_lambda(n)
    c = [0] * (b1 + 1)
    for d in range(u + 1, b1 + 1):
        if mu[d]:
            for a in range(d, b1 + 1, d):
                c[a] += mu[d]
    tau = [0.0] * (n + 1)
    for a in range(u + 1, b1 + 1):
        if c[a]:
            for r in range(u + 1, n // a + 1):
                if lam[r]:
                    tau[a * r] += c[a] * lam[r]
    return np.asarray(tau, dtype=np.float64), c


def self_convolution(x: np.ndarray, direct_limit: int = 12000) -> np.ndarray:
    if len(x) <= direct_limit:
        return np.convolve(x, x)
    required = 2 * len(x) - 1
    fft_len = 1 << (required - 1).bit_length()
    spectrum = np.fft.rfft(x, fft_len)
    return np.fft.irfft(spectrum * spectrum, fft_len)[:required]


def ramanujan_vector(q: int, n: int, mu: list[int], phi: list[int]) -> np.ndarray:
    k = np.arange(-n, n + 1, dtype=np.int64)
    reduced = q // np.gcd(k, q)
    return (phi[q] * np.asarray(mu, dtype=np.int64)[reduced]
            // np.asarray(phi, dtype=np.int64)[reduced])


def compute(n: int) -> tuple[ArcData, float]:
    if n < 4 or n % 2:
        raise ValueError("use an even n >= 4")
    u = floor_root(n, 16)
    b1 = floor_root(n, 4)
    q_cut = floor_root(n, 3)
    log_sq = math.floor(math.log2(n + 2)) ** 2
    height = 256 * q_cut * log_sq
    tau, c = tau_coefficients(n, u, b1)
    convolution = self_convolution(tau)
    direct_diagonal = float(np.dot(tau, tau[::-1]))
    diagonal = float(convolution[n])
    if not math.isclose(diagonal, direct_diagonal, rel_tol=1e-9, abs_tol=1e-5):
        raise ArithmeticError((diagonal, direct_diagonal))
    mu, phi = sieve_mu_phi(q_cut)
    arcs = np.zeros(q_cut + 1, dtype=np.float64)
    k = np.arange(-n, n + 1, dtype=np.int64)
    for q in range(1, q_cut + 1):
        rho = height / (q * n)
        kernel = 2.0 * rho * np.sinc(2.0 * k * rho)
        arcs[q] = np.dot(convolution, ramanujan_vector(q, n, mu, phi) * kernel)
    certificate = 512 * q_cut**2 * log_sq < n
    data = ArcData(n, q_cut, log_sq, height, direct_diagonal, arcs, certificate)
    theta = sum(c[a] / a for a in range(u + 1, b1 + 1))
    return data, theta


def report(data: ArcData, theta: float) -> None:
    n = data.n
    print(f"\nn={n}  Q1={data.q_cut}  H={data.height}  rho_1={data.height/n:.6g}")
    print(f"D/n={data.diagonal/n:.9g}  formal_W/n={data.total/n:.9g}  "
          f"(D-formal_W)/n={data.residual/n:.9g}  theta={theta:.9g}")
    print(f"M33_disjointness_certificate={data.disjoint_certificate}")
    if not data.disjoint_certificate:
        print("WARNING: pre-asymptotic/overlapping regime; formal arc sum only.")
    small = min(data.q_cut, data.log_sq)
    print(f"q<={small}: signed/n={data.arcs[1:small+1].sum()/n:.9g}; "
          f"q>{small}: signed/n={data.arcs[small+1:].sum()/n:.9g}")
    print("q range       signed A_q/n       sum |A_q|/n")
    ranges = [(1, 1)]
    lo = 2
    while lo <= data.q_cut:
        hi = min(data.q_cut, 2 * lo - 1)
        ranges.append((lo, hi))
        lo = hi + 1
    for lo, hi in ranges:
        block = data.arcs[lo:hi + 1]
        print(f"{lo:6d}..{hi:<6d}  {block.sum()/n:17.9g}  {np.abs(block).sum()/n:17.9g}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("n", nargs="*", type=int,
                        default=[1000, 5000, 10000, 20000])
    args = parser.parse_args()
    for n in args.n:
        data, theta = compute(n)
        report(data, theta)


if __name__ == "__main__":
    main()
