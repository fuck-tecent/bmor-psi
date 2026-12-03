#!/usr/bin/env python3
"""Exact finite diagnostics for the dilated model singular kernels.

The computation uses the atom coordinates from M127--M143.  For each q it forms

    M_q(x) = sum_a mu(q/gcd(a,q))/phi(q/gcd(a,q)) * v_a(x),
    v_a(a*j) = lowMoebiusWeight(a)                  (U < j <= n/a),

and evaluates the signed nonzero model by a single convolution per denominator.
The atom-coprime part uses only gcd(a,q)=1.  Subtracting it from the full model
is exactly the exceptional-pair contribution; no triangle inequality is used.

The reported quadruple caps are the M143 estimates summed with absolute atom
weights over every supported pair.  They are diagnostics of the cap losses, not
estimates of the exact signed model contribution.
"""

from __future__ import annotations

import argparse
import math
from dataclasses import dataclass

import numpy as np

from arc_numerics import (
    floor_root,
    self_convolution,
    sieve_mu_phi,
    tau_coefficients,
)


@dataclass
class ModelData:
    n: int
    q_cut: int
    height: int
    diagonal: float
    nonzero: dict[str, float]
    zero: dict[str, float]
    absolute_nonzero: dict[str, float]
    joint_mass: float
    weighted_joint_mass: float
    shell_mass: dict[int, float]
    unit_diagonal: float
    principal_residual: float
    denominator_tail: float
    cap_inv: float
    cap_radius: float

    @property
    def full_nonzero(self) -> float:
        return sum(self.nonzero.values())

    @property
    def full_zero(self) -> float:
        return sum(self.zero.values())

    @property
    def wide_model(self) -> float:
        return self.full_nonzero + self.full_zero

    @property
    def main_residual(self) -> float:
        return self.diagonal - self.wide_model


def ramanujan_at_target(q: int, n: int, mu: list[int], phi: list[int]) -> float:
    r = q // math.gcd(q, n)
    return phi[q] * mu[r] / phi[r]


def compute(n: int) -> ModelData:
    if n < 16 or n % 2:
        raise ValueError("use an even n >= 16")
    u = floor_root(n, 16)
    b1 = floor_root(n, 4)
    q_cut = floor_root(n, 3)
    log_sq = math.floor(math.log2(n + 2)) ** 2
    height = 256 * q_cut * log_sq
    tau, weights = tau_coefficients(n, u, b1)
    mu, phi = sieve_mu_phi(max(q_cut, b1))

    atoms = []
    unit_mass = np.zeros(n + 1, dtype=np.float64)
    for a in range(u + 1, b1 + 1):
        if weights[a] == 0:
            continue
        js = np.arange(u + 1, n // a + 1, dtype=np.int64)
        if len(js) == 0:
            continue
        xs = a * js
        values = np.full(len(js), weights[a], dtype=np.float64)
        atoms.append((a, xs, values))
        unit_mass[xs] += abs(weights[a])

    def model_wave(q: int, coprime_only: bool) -> np.ndarray:
        wave = np.zeros(n + 1, dtype=np.float64)
        for a, xs, values in atoms:
            if coprime_only and math.gcd(a, q) != 1:
                continue
            reduced = q // math.gcd(a, q)
            factor = mu[reduced] / phi[reduced]
            if factor:
                wave[xs] += factor * values
        return wave

    categories = ("coprime", "exceptionalSquarefree", "exceptionalHigherPower")
    nonzero = {key: 0.0 for key in categories}
    zero = {key: 0.0 for key in categories}
    absolute_nonzero = {key: 0.0 for key in categories}
    joint_mass = 0.0
    weighted_joint_mass = 0.0
    shell_mass: dict[int, float] = {}
    unit_diagonal = 0.0
    principal_nonzero = 0.0
    h = np.arange(-n, n + 1, dtype=np.int64)
    absolute_h = np.abs(h)
    nonzero_mask = h != 0

    for q in range(1, q_cut + 1):
        rho = height / (q * n)
        kernel = 2.0 * rho * np.sinc(2.0 * h * rho)
        target_phase = ramanujan_at_target(q, n, mu, phi)

        full_conv = self_convolution(model_wave(q, False))
        cop_conv = self_convolution(model_wave(q, True))
        full_values = target_phase * full_conv * kernel
        cop_values = target_phase * cop_conv * kernel
        exceptional_values = full_values - cop_values

        absolute_conv = np.abs(full_conv)
        joint_mass += abs(target_phase) * float(absolute_conv[nonzero_mask].sum())
        shell = np.floor(np.log2(absolute_h[nonzero_mask])).astype(np.int64)
        geometric = 1.0 / (math.pi * np.power(2.0, shell))
        shell_values = abs(target_phase) * absolute_conv[nonzero_mask]
        weighted_joint_mass += float(np.dot(shell_values, geometric))
        for ell, mass in zip(shell.tolist(), (shell_values * geometric).tolist()):
            shell_mass[ell] = shell_mass.get(ell, 0.0) + mass

        if q == 1:
            unit_diagonal = float(full_conv[n])
            principal_nonzero = float(full_values[nonzero_mask].sum())

        if mu[q] != 0:
            cop_contribution = float(cop_values[nonzero_mask].sum())
            exc_contribution = float(exceptional_values[nonzero_mask].sum())
            nonzero["coprime"] += cop_contribution
            nonzero["exceptionalSquarefree"] += exc_contribution
            zero["coprime"] += float(cop_values[n])
            zero["exceptionalSquarefree"] += float(exceptional_values[n])
            absolute_nonzero["coprime"] += abs(cop_contribution)
            absolute_nonzero["exceptionalSquarefree"] += abs(exc_contribution)
        else:
            # The classical coprime coefficient vanishes.  Keep the full value in
            # the exceptional higher-power component, as in M137--M138.
            contribution = float(full_values[nonzero_mask].sum())
            nonzero["exceptionalHigherPower"] += contribution
            zero["exceptionalHigherPower"] += float(full_values[n])
            absolute_nonzero["exceptionalHigherPower"] += abs(contribution)

    unit_conv = self_convolution(unit_mass)
    cap_inv = ((1 + math.log(q_cut)) ** 2 / math.pi) * float(
        np.sum(unit_conv[nonzero_mask] / absolute_h[nonzero_mask])
    )
    cap_radius = ((1 + math.log(q_cut)) ** 2 * 2 * height / n) * float(unit_conv.sum())
    diagonal = float(np.dot(tau, tau[::-1]))
    full_nonzero = sum(nonzero.values())
    principal_residual = unit_diagonal - principal_nonzero
    denominator_tail = full_nonzero - principal_nonzero
    return ModelData(n, q_cut, height, diagonal, nonzero, zero,
                     absolute_nonzero, joint_mass, weighted_joint_mass,
                     shell_mass, unit_diagonal, principal_residual,
                     denominator_tail, cap_inv, cap_radius)


def report(data: ModelData) -> None:
    n = data.n
    print(f"\nn={n}  B={data.q_cut}  H={data.height}")
    print(f"D/n={data.diagonal/n:.9g}  modeledWide/n={data.wide_model/n:.9g}  "
          f"(D-modeledWide)/n={data.main_residual/n:.9g}")
    print(f"zeroMode/n={data.full_zero/n:.9g}  "
          f"(D-nonzeroModel)/n={(data.diagonal-data.full_nonzero)/n:.9g}")
    print(f"signed nonzero/n={data.full_nonzero/n:.9g}  "
          f"totalJointMass/n={data.joint_mass/n:.9g}  "
          f"M147 weightedMass/n={data.weighted_joint_mass/n:.9g}")
    print(f"unit diagonal/n={data.unit_diagonal/n:.9g}  "
          f"principal residual/n={data.principal_residual/n:.9g}  "
          f"denominator tail/n={data.denominator_tail/n:.9g}  "
          f"unit residual/n={(data.principal_residual-data.denominator_tail)/n:.9g}")
    largest = sorted(data.shell_mass.items(), key=lambda item: item[1], reverse=True)[:4]
    print("largest M147 shell masses/n: " + ", ".join(
        f"2^{ell}: {mass/n:.6g}" for ell, mass in largest))
    for key in ("coprime", "exceptionalSquarefree", "exceptionalHigherPower"):
        print(f"{key:24s} nonzero/n={data.nonzero[key]/n:17.9g}  "
              f"zero/n={data.zero[key]/n:13.9g}  "
              f"sum_q|A_q|/n={data.absolute_nonzero[key]/n:13.9g}")
    print(f"M143 quadruple oscillatory cap/n={data.cap_inv/n:.9g}")
    print(f"M143 quadruple radius cap/n={data.cap_radius/n:.9g}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("n", nargs="*", type=int, default=[1000, 5000, 10000])
    args = parser.parse_args()
    for n in args.n:
        report(compute(n))


if __name__ == "__main__":
    main()
