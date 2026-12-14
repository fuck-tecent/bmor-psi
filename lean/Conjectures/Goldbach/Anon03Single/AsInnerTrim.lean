import Conjectures.Goldbach.Anon03Single.AsCombineDefs
import Conjectures.Goldbach.Anon03Single.AsISmoothTail
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuGcd
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuShortMajorAux

/-!
Adapted from Goldbach-Proofs, CuTypicalCore.lean and CuShortMajorAux.lean
(Apache-2.0). The real part of any bounded complex weight is admissible.
The cutoff for the rough variable is now the ceiling of X to the power 1/40.
-/

open Finset Filter ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
namespace ASingle.TI

private lemma trim_scales {ε B A : ℝ} (he : 0 < ε) (he1 : ε < 1)
    (hB : 0 < B) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
      1 ≤ X ∧ h ≤ X ∧ 1 ≤ Wall X ∧ 4 ≤ Zed ε H ∧
      ((Cut ε H * Wall X : ℕ) : ℝ) ≤ (X : ℝ) / (Real.log H) ^ A ∧
      2 * (X : ℝ) / Zed ε H ≤ (X : ℝ) / (Real.log H) ^ A := by
  have ht : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop (by positivity : 0 < ε / 16)).comp ht
  filter_upwards [CU.ShortMajor.eventually_limits he (A + B + 1) 0,
    ht.eventually_ge_atTop 100, ht'.eventually_ge_atTop 100,
    eventually_ge_atTop 1] with H hl hL heps hH X h hv
  obtain ⟨_, _, hh, hx, _⟩ := hv
  let L := Real.log (H : ℝ)
  change 100 ≤ L at hL
  change 100 ≤ L ^ (ε / 16) at heps
  have hL0 : 0 < L := by linarith only [hL]
  have hH0 : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hx0 : 0 < (X : ℝ) := lt_of_lt_of_le (by positivity) hx
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp hx0)
  have hlow : Real.exp (L / 100) ≤ (X : ℝ) ^ (1 / 50 : ℝ) :=
    hl.x_lower (by rw [Real.exp_log hH0]; exact hx)
  have hpow : L ^ (A + B + 1) ≤ (X : ℝ) ^ (1 / 50 : ℝ) := hl.column.trans hlow
  have hhx : (h : ℝ) ≤ X := by
    refine hh.trans ((Real.rpow_le_rpow_of_exponent_le hl.one
      (by linarith only [hA] : B ≤ A + B + 1)).trans (hpow.trans ?_))
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 50 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  obtain ⟨hz, _, hcomp⟩ := hl.z_bounds he1 (by linarith only [hA, hB])
  have hz4 : 4 ≤ Zed ε H := le_trans (by norm_num : 4 ≤ 8) hz
  refine ⟨Nat.one_le_cast.mp hx1, Nat.cast_le.mp hhx,
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hx0 _), hz4, ?_, ?_⟩
  · have hs : (Cut ε H : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left heps (Real.rpow_nonneg hL0.le (1 - ε / 16))
      rw [← Real.rpow_add hL0, sub_add_cancel, Real.rpow_one] at hm
      exact (Nat.floor_le (Real.exp_nonneg _)).trans
        ((Real.exp_le_exp.mpr (by linarith only [hm] : L ^ (1 - ε / 16) ≤ L / 100)).trans hlow)
    have ht2 : 2 ≤ (X : ℝ) ^ (1 / 40 : ℝ) := by
      have he2 : 2 ≤ Real.exp (L / 100) := by
        linarith only [hL, Real.add_one_le_exp (L / 100)]
      exact he2.trans (hlow.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
    have hw : (Wall X : ℝ) ≤ (X : ℝ) ^ (1 / 40 : ℝ) * (X : ℝ) ^ (1 / 40 : ℝ) := by
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (X : ℝ) ^ (1 / 40 : ℝ))).le.trans ?_
      nlinarith only [ht2]
    have ha : L ^ A ≤ (X : ℝ) ^ (1 / 50 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hl.one (by linarith only [hB])).trans hpow
    rw [Nat.cast_mul, le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
    refine (mul_le_mul (mul_le_mul hs hw (Nat.cast_nonneg _) (by positivity)) ha
      (Real.rpow_nonneg hL0.le _) (by positivity)).trans ?_
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num :
      (1 / 50 : ℝ) + (1 / 40 + 1 / 40) + 1 / 50 ≤ 1)).trans_eq (Real.rpow_one _)
  · have hz2 : 2 * L ^ A ≤ (Zed ε H : ℝ) := by
      have hp : 64 * L ^ (3 * (A + B + 1) + 1) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) :=
        hl.prime.trans hcomp
      have hle := Real.rpow_le_rpow_of_exponent_le hl.one
        (by linarith only [hA, hB] : A ≤ 3 * (A + B + 1) + 1)
      have hf : Real.exp (L ^ (1 / 2 - ε / 16)) < (Zed ε H : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith only [hp, hle, hf, Real.one_le_rpow hl.one hA.le]
    have hz0 : 0 < (Zed ε H : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hz0 (Real.rpow_pos_of_pos hL0 _), mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz2 hx0.le

private lemma trim_loss {ε : ℝ} {H X h k z S W : ℕ} {F : ℕ → ℂ} {D : ℝ}
    (hF : ∀ v, ‖F v‖ ≤ 1) (hz : 4 ≤ z)
    (hs : (((Icc 1 X).filter (fun n => S ≤ ChowlaCore.smoothPart z n)).card : ℝ) ≤ D)
    (hw : ((S * W : ℕ) : ℝ) ≤ D) (hq : 2 * (X : ℝ) / z ≤ D) :
    |realSum ε H k X h F - trimmed ε H k X h z S W F| ≤ 3 * D := by
  let U := (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n - h))
  let V := (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n - h) ∧
    ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n)
  let E := (Icc 1 X).filter (fun n => S ≤ ChowlaCore.smoothPart z n)
  let f (n : ℕ) := (liouville n : ℝ) * (F (n - h)).re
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
  have hdrop : |realSum ε H k X h F - ∑ n ∈ V, f n| ≤ D + D := by
    change |(∑ n ∈ U, f n) - ∑ n ∈ V, f n| ≤ _
    rw [← sum_sdiff_eq_sub hsub]
    calc
      _ ≤ ∑ n ∈ U \ V, |f n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ U \ V, (1 : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        unfold f
        rw [abs_mul]
        exact (mul_le_mul (ChowlaLiouvilleTypeI.abs_liouville_real_le_one n)
          (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = ((U \ V).card : ℝ) := by simp
      _ ≤ ((E.card + (Icc 1 (S * W)).card : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hloss).trans (card_union_le _ _)
      _ = (E.card : ℝ) + ((S * W : ℕ) : ℝ) := by simp [Nat.card_Icc]
      _ ≤ D + D := add_le_add hs hw
  have hexc : |(∑ n ∈ V, f n) - trimmed ε H k X h z S W F| ≤ D :=
    (CU.excise_non_sqfree_rough_bound (h := h) hz V (filter_subset _ _)
      (fun v => (F v).re) hf).trans hq
  exact (abs_sub_le _ _ _).trans ((add_le_add hdrop hexc).trans_eq (by ring))

lemma inner_trim {ε B A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
      1 ≤ X ∧ h ≤ X ∧ 1 ≤ Wall X ∧ ∀ k : ℕ, ∀ F : ℕ → ℂ, (∀ v, ‖F v‖ ≤ 1) →
        |realSum ε H k X h F - trimmed ε H k X h (Zed ε H) (Cut ε H) (Wall X) F| ≤
          3 * ((X : ℝ) / (Real.log H) ^ A) := by
  filter_upwards [trim_scales he he1 hB hA, smooth_tail he he1 hA] with H hscale hs X h hv
  obtain ⟨hX, hh, hW, hz, hw, hq⟩ := hscale X h hv
  exact ⟨hX, hh, hW, fun _ _ hF => trim_loss hF hz (hs X) hw hq⟩

end ASingle.TI
