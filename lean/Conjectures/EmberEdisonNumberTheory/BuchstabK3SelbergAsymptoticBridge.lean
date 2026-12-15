import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail.External.EulerProductV.ProductAsymptotic
import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail.External.MertensSums.ReciprocalPrimeSums
import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail.Sieve.MertensTwoVar
import Conjectures.EmberEdisonNumberTheory.BuchstabK3OddSquarefreeBounds.Sieve.OddSquarefreeBounds
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergDiagonalization.Sieve.SelbergDiagonalization
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergAsymptoticBridge.Sieve.SelbergAsymptoticBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergAsymptoticBridge.Sieve.SelbergAsymptoticBridge.CouplingAndJOdd
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergAsymptoticBridge.Sieve.SelbergAsymptoticBridge.DiscreteJFull
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergAsymptoticBridge.Sieve.SelbergAsymptoticBridge.MonotoneVJ
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergAsymptoticBridge.Sieve.SelbergAsymptoticBridge.TwoPrimePartition
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergAsymptoticBridge.Sieve.SelbergAsymptoticBridge.UniformRayVJ

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/SelbergAsymptoticBridge/TwoPrimePartition.lean#L9
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergAsymptoticBridge :
    let J_full := fun (z : ℕ) (xi : ℝ) => BuchstabSwitching.selbergJ (fun p => 1 / ((p : ℝ) - 1)) ((Finset.range z).filter (fun p => p.Prime ∧ 2 < p)) (Nat.floor xi)
    ∀ (z_nat : ℕ) {xi : ℝ} (hxi0 : 0 ≤ xi) (hxi_lt : Nat.floor xi < z_nat ^ 3), let xi_nat := Nat.floor xi
      let Q_z := (Finset.Ico z_nat (max z_nat (xi_nat + 1))).filter (fun p => p.Prime ∧ 2 < p)
      BuchstabSwitching.J_odd xi - ∑ q ∈ Q_z, (1 / ((q : ℝ) - 2)) * BuchstabSwitching.J_odd (xi / (q : ℝ)) + ∑ q₁ ∈ Q_z, ∑ q₂ ∈ Q_z.filter (q₁ < ·), (1 / (((q₁ : ℝ) - 2) * ((q₂ : ℝ) - 2))) * BuchstabSwitching.J_odd (xi / ((q₁ * q₂ : ℕ) : ℝ)) ≤ J_full z_nat xi := by
  exact @BuchstabSwitching.J_full_two_prime_ie_ge
