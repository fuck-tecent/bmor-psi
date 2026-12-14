import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from The Tau Ceti contributors. Proof uses the base number-field height formula.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/Height/House.lean
-/

namespace Goldbach.TauCeti

open NumberField
open scoped Real

theorem house_le_exp_logHeight₁ {K : Type*} [Field K] [NumberField K]
    (x : K) : NumberField.house x ≤ Real.exp (Height.logHeight₁ x) := by
  by_cases hx : x = 0
  · simp [hx, NumberField.house]
  rw [NumberField.house, canonicalEmbedding]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun φ => ?_
  let w : InfinitePlace K := InfinitePlace.mk φ
  have hpos : 0 < w x := InfinitePlace.pos_iff.mpr hx
  have hnonneg (v : InfinitePlace K) : 0 ≤ (v.mult : ℝ) * log⁺ (v x) :=
    mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hm : (1 : ℝ) ≤ w.mult := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr w.mult_ne_zero)
  have hmultiplicity : log⁺ (w x) ≤ (w.mult : ℝ) * log⁺ (w x) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm
      (show 0 ≤ log⁺ (w x) from Real.posLog_nonneg)
  have hsum : (w.mult : ℝ) * log⁺ (w x) ≤
      ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ) * log⁺ (v x))
      (fun v _ => hnonneg v) (Finset.mem_univ w)
  have hfinite : 0 ≤ ∑ᶠ v : FinitePlace K, log⁺ (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  have hlog : Real.log (w x) ≤ Height.logHeight₁ x := by
    rw [NumberField.logHeight₁_eq]
    calc
      Real.log (w x) ≤ log⁺ (w x) := le_max_right _ _
      _ ≤ (w.mult : ℝ) * log⁺ (w x) := hmultiplicity
      _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v x) := hsum
      _ ≤ _ := le_add_of_nonneg_right hfinite
  change w x ≤ Real.exp (Height.logHeight₁ x)
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr hlog

end Goldbach.TauCeti
