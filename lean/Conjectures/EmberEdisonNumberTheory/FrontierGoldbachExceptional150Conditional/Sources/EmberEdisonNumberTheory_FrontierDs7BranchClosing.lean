import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry.Goldbach.DoubleSieve7FiniteGridDefs
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs6BranchClosing_Goldbach_DoubleSieve6Closing

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Join.target_of_certificate.
Adapted for Goldbach Proofs.
-/

open Goldbach

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs7BranchClosing :
    (∀ {w : Goldbach.DS6.Witness}, Goldbach.DS7.Certificate w →
      (∀ a : ℝ, (w.exponent : ℝ) < a → a < 1 / 6 →
        ∃ (B : (Fin w.terms.length ⊕ Bool) → Goldbach.DS6.Branch) (p : Goldbach.SRParams),
          Goldbach.DS6.physicalComparison B ∧
          Goldbach.DS6.modelLowerBound B p ((w.margin : ℝ) / 8) ∧
          ∀ i, Goldbach.DS6.branchBound (B i) p a) →
      ∀ θ : ℝ, (w.exponent : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
          ((Goldbach.sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ) := by
  intro w hc hAnalytic θ hθ
  have ht₀q : (0 : ℚ) ≤ w.exponent :=
    (by norm_num : (0 : ℚ) ≤ 1 / 8).trans hc.range.1.le
  have ht₀ : (0 : ℝ) ≤ (w.exponent : ℝ) := Rat.cast_nonneg.mpr ht₀q
  have htCapq : w.exponent < (1 / 6 : ℚ) := hc.range.2.trans (by norm_num)
  have htCap : (w.exponent : ℝ) < 1 / 6 := by
    have hCast : (w.exponent : ℝ) < ((1 / 6 : ℚ) : ℝ) := Rat.cast_lt.mpr htCapq
    simpa using hCast
  obtain ⟨a, ha, haCap⟩ := exists_between (lt_min hθ htCap)
  obtain ⟨haθ, haSixth⟩ := lt_min_iff.mp haCap
  obtain ⟨B, p, hPhysical, hModel, hBranches⟩ := hAnalytic a ha haSixth
  have hc₀ : 0 < (w.margin : ℝ) / 8 :=
    div_pos (Rat.cast_pos.mpr hc.margin.1) (by norm_num)
  have hGap := ds6_centered_gap_of B p ((w.margin : ℝ) / 8) hPhysical hModel
  obtain ⟨X₀, _, hNo⟩ := ds6_no_subset_of B p a ((w.margin : ℝ) / 8) hc₀ hGap hBranches
  have hCard (X : ℕ) (hX : X₀ ≤ X) : (dsTargetSet X).card < ⌈x X ^ a⌉₊ := by
    by_contra! h
    obtain ⟨A, hA, hSize⟩ := Finset.exists_subset_card_eq h
    exact hNo X hX A ⟨hA, hSize⟩
  obtain ⟨C, hC, hBound⟩ := ds5_cover_of a X₀ (ht₀.trans ha.le) hCard
  refine ⟨C, hC, fun X hX => (hBound X hX).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (SieveRangeClosing.one_le_x hX) haθ.le) hC.le
