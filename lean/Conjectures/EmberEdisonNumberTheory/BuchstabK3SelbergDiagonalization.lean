import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.Sieve.AbstractSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergDiagonalization.Sieve.SelbergDiagonalization
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergDiagonalization.Sieve.SelbergDiagonalization.OptimalBound
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergDiagonalization.Sieve.SelbergDiagonalization.QuadraticForm
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergDiagonalization.Sieve.SelbergDiagonalization.TwoPrimeIE
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergDiagonalization.Sieve.SelbergDiagonalization.Weights
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergDiagonalization.Sieve.SelbergLambdaSq

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/SelbergDiagonalization/OptimalBound.lean#L229
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergDiagonalization :
    let D_xi := fun (P : Finset ℕ) (xi : ℕ) => (P.powerset.image (fun S => ∏ p ∈ S, p)).filter (· ≤ xi); let gProd := fun (g : ℕ → ℝ) (d : ℕ) => ∏ p ∈ d.primeFactors, g p; let selbergH := fun (g : ℕ → ℝ) (d : ℕ) => ∏ p ∈ d.primeFactors, (g p / (1 - g p)); let selbergJ := fun (g : ℕ → ℝ) (P : Finset ℕ) (xi : ℕ) => ∑ d ∈ D_xi P xi, selbergH g d; ∀ (I P : Finset ℕ) (a : ℕ → ℝ) (g : ℕ → ℝ) (xi : ℕ) (hP : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) (ha : ∀ n ∈ I, 0 ≤ a n) (hxi : 1 ≤ xi), BuchstabSwitching.sieveCount I a P ≤ BuchstabSwitching.sieveMass I a / selbergJ g P xi + ∑ L ∈ D_xi P (xi ^ 2), (3 : ℝ) ^ L.primeFactors.card * |BuchstabSwitching.sieveRem I a (gProd g) L| := by
  exact @BuchstabSwitching.selberg_optimal_upper_bound
