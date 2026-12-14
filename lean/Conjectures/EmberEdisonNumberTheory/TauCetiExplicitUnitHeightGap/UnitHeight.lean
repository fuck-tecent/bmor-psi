import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiIntegralBoundedHouseCount.Counting
import Conjectures.EmberEdisonNumberTheory.TauCetiHouseLeExponentialHeight.House

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Adapted to the archived bounded-house count.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/UnitHeight.lean
-/

namespace Goldbach.TauCeti

open Height

def poweredIntegerCount (d : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (d + 1), k * (2 * 4 ^ k + 1) ^ k

theorem explicit_logHeight₁_gap {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : IsIntegral ℤ x) (hx₀ : x ≠ 0) (hxord : ¬ IsOfFinOrder x) :
    Real.log 2 / ((poweredIntegerCount (Module.finrank ℚ K) : ℝ) + 1) ≤ logHeight₁ x := by
  classical
  let d := Module.finrank ℚ K
  let N := poweredIntegerCount d
  let S := {z : K | IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ NumberField.house z ≤ 2}
  have hS : S.Finite ∧ S.ncard ≤ N := bounded_house_count K d
  change Real.log 2 / ((N : ℝ) + 1) ≤ logHeight₁ x
  by_contra! hsmall
  have hmul : ((N : ℝ) + 1) * logHeight₁ x < Real.log 2 :=
    (lt_div_iff₀' (by positivity : (0 : ℝ) < N + 1)).mp hsmall
  have hpowers (i : ℕ) (hi : i < N + 1) : x ^ i ∈ S := by
    refine ⟨hx.pow i, minpoly.natDegree_le _, ?_⟩
    have hheight : logHeight₁ (x ^ i) < Real.log 2 := by
      rw [logHeight₁_pow]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le)
        (zero_le_logHeight₁ _)).trans_lt hmul
    exact (house_le_exp_logHeight₁ (x ^ i)).trans <|
      by simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
        (Real.exp_lt_exp.mpr hheight).le
  have hinj : Function.Injective fun i : ℕ => x ^ i := by
    have hxord' : ¬ IsOfFinOrder (Units.mk0 x hx₀) := by
      simpa only [← Units.isOfFinOrder_val, Units.val_mk0] using hxord
    intro i j h
    apply (injective_pow_iff_not_isOfFinOrder.mpr hxord')
    apply Units.val_injective
    simpa using h
  have htoo := Set.le_ncard_of_inj_on_range (fun i => x ^ i) hpowers
    (fun _ _ _ _ h => hinj h) hS.1
  omega

end Goldbach.TauCeti
