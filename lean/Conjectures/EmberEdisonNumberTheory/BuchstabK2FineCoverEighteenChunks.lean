import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.CoverBridge

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.CoverBridge (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

open scoped ArithmeticFunction.Omega

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks :
    (∀ (hCellSound : ∀ ch ∈ [BuchstabSwitchingK2.FiniteSlabs.chunk01, BuchstabSwitchingK2.FiniteSlabs.chunk02, BuchstabSwitchingK2.FiniteSlabs.chunk03, BuchstabSwitchingK2.FiniteSlabs.chunk04, BuchstabSwitchingK2.FiniteSlabs.chunk05, BuchstabSwitchingK2.FiniteSlabs.chunk06, BuchstabSwitchingK2.FiniteSlabs.chunk07, BuchstabSwitchingK2.FiniteSlabs.chunk08, BuchstabSwitchingK2.FiniteSlabs.chunk09, BuchstabSwitchingK2.FiniteSlabs.chunk10, BuchstabSwitchingK2.FiniteSlabs.chunk11, BuchstabSwitchingK2.FiniteSlabs.chunk12, BuchstabSwitchingK2.FiniteSlabs.chunk13, BuchstabSwitchingK2.FiniteSlabs.chunk14, BuchstabSwitchingK2.FiniteSlabs.chunk15, BuchstabSwitchingK2.FiniteSlabs.chunk16, BuchstabSwitchingK2.FiniteSlabs.chunk17, BuchstabSwitchingK2.FiniteSlabs.chunk18], ∀ c ∈ ch.certs,
      BuchstabSwitchingK2.FiniteSlabs.checkCellCert BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.sharedHeads ch.dpTab ch.envTab ch.qrTab c = true →
      0 < c.netMarginLo →
      ∀ N : ℕ, Even N →
        (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
        Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
        ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ m.primeFactorsList.length ≤ 2),
∀ N : ℕ, 4 * 10 ^ 18 ≤ N → N ≤ 10 ^ 1600 → Even N →
      ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ m.primeFactorsList.length ≤ 2) := by
  exact BuchstabSwitchingK2.FiniteSlabs.finite_slab_4e18_to_1e1600_of_cell_sound
