import Conjectures.Goldbach.Ogp03IntervalOne.Excise
import Conjectures.Goldbach.Ogp03IntervalOne.Smooth
import Conjectures.Goldbach.Anon03Single.AsInnerTrim
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsInnerTrim.
Account for the terms removed from the two Vaughan sums with a general coefficient.
-/

open Finset Filter ArithmeticFunction ASingle
open scoped Classical ArithmeticFunction.Moebius
open private ASingle.TI.trim_scales from Conjectures.Goldbach.Anon03Single.AsInnerTrim
namespace Ogp
open ASingle.TI (Cut Wall Valid)
open ADouble.TI (Weight)
variable (pos : Bool)

private lemma trim_loss [Weight] {ε : ℝ} {H X h k z S W : ℕ} {F : ℕ → ℂ} {D : ℝ}
    (hF : ∀ v, ‖F v‖ ≤ 1) (hz : 4 ≤ z) (hc : Compatible z Weight.val)
    (hs : (((Icc 1 X).filter (fun n => S ≤ ChowlaCore.smoothPart z n)).card : ℝ) ≤ D)
    (hw : ((S * W : ℕ) : ℝ) ≤ D) (hq : 2 * (X : ℝ) / z ≤ D) :
    |realSum pos ε H k X h F - trimmed pos ε H k X h z S W F| ≤ 3 * D := by
  let U := (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (step pos h n))
  let V := (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (step pos h n) ∧
    ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n)
  let E := (Icc 1 X).filter (fun n => S ≤ ChowlaCore.smoothPart z n)
  let f (n : ℕ) := Weight.val n * (F (step pos h n)).re
  have hf (v : ℕ) : |(F v).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hF v)
  have hsub : V ⊆ U := by
    intro n hn
    obtain ⟨hn', hc, ht, _, _⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn', hc, ht⟩
  have hloss : U \ V ⊆ E ∪ Icc 1 (S * W) := by
    intro n hn
    obtain ⟨hu, hv⟩ := mem_sdiff.mp hn
    obtain ⟨hn', hc, ht⟩ := mem_filter.mp hu
    obtain ⟨hn0, hnX⟩ := mem_Ioo.mp hn'
    rw [mem_union]
    by_cases hlarge : S ≤ ChowlaCore.smoothPart z n
    · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn0, hnX.le⟩, hlarge⟩)
    · have hsmall := le_of_not_ge hlarge
      have hr : ChowlaCore.roughPart z n ≤ W :=
        le_of_not_gt fun ht' => hv (mem_filter.mpr ⟨hn', hc, ht, hsmall, ht'⟩)
      refine Or.inr (mem_Icc.mpr ⟨hn0, ?_⟩)
      rw [← ChowlaCore.smoothPart_mul_roughPart z n hn0]
      exact Nat.mul_le_mul hsmall hr
  have hdrop : |realSum pos ε H k X h F - ∑ n ∈ V, f n| ≤ D + D := by
    change |(∑ n ∈ U, f n) - ∑ n ∈ V, f n| ≤ _
    rw [← sum_sdiff_eq_sub hsub]
    calc
      _ ≤ ∑ n ∈ U \ V, |f n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ U \ V, (1 : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        unfold f
        rw [abs_mul]
        exact (mul_le_mul (Weight.bd n)
          (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = ((U \ V).card : ℝ) := by simp
      _ ≤ ((E.card + (Icc 1 (S * W)).card : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hloss).trans (card_union_le _ _)
      _ = (E.card : ℝ) + ((S * W : ℕ) : ℝ) := by simp [Nat.card_Icc]
      _ ≤ D + D := add_le_add hs hw
  have hexc : |(∑ n ∈ V, f n) - trimmed pos ε H k X h z S W F| ≤ D :=
    (excise hz hc V (filter_subset _ _) (fun n => (F (step pos h n)).re) (fun _ => hf _)).trans hq
  exact (abs_sub_le _ _ _).trans ((add_le_add hdrop hexc).trans_eq (by ring))

lemma inner_trim {ε B A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
      1 ≤ X ∧ h ≤ X ∧ 1 ≤ Wall X ∧ ∀ [ρ : Weight], Compatible (bigZ ε H) Weight.val → ∀ k : ℕ, ∀ F : ℕ → ℂ, (∀ v, ‖F v‖ ≤ 1) →
        |realSum pos ε H k X h F - trimmed pos ε H k X h (bigZ ε H) (Cut ε H) (Wall X) F| ≤
          3 * ((X : ℝ) / (Real.log H) ^ A) := by
  filter_upwards [ASingle.TI.trim_scales he he1 hB hA, smooth_tail he he1 hA, big_lower he he1]
    with H hscale hs ⟨_,hl,_⟩ X h hv
  obtain ⟨hX, hh, hW, hz, hw, hq⟩ := hscale X h hv
  refine ⟨hX,hh,hW,?_⟩
  intro ρ hc k F hF
  apply trim_loss pos hF (hz.trans hl) hc (hs X) hw
  exact (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (by omega))
    (Nat.cast_le.mpr hl)).trans hq

end Ogp
