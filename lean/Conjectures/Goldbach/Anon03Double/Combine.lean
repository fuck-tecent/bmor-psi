import Conjectures.Goldbach.Anon03Double.Defs
import Conjectures.Goldbach.Anon03Single.AsIFunded
import Conjectures.Goldbach.Anon03Double.Vaughan

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors,
Anon03Single.AsInnerLift,
Anon03Single.AsInnerTrim,
Anon03Single.AsInnerSplit,
Anon03Single.AsCombine.

The second orientation is restricted to integers missed by the first.
We keep an arbitrary bounded weight on the smooth part throughout the split.
-/

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (Valid)
open scoped ComplexConjugate

private lemma rotation (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (c*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨conj z / (‖z‖:ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hp.le,
      div_self hp.ne']
  · rw [div_mul_eq_mul_div, mul_comm (conj z), Complex.mul_conj, Complex.div_ofReal_re,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq, mul_div_cancel_right₀ _ hp.ne']

private def restrictWeight (h : ℕ) (c : ℂ) (F : ℕ → ℂ) (v : ℕ) : ℂ :=
  if v.Coprime h then c * F v else 0

private lemma restrict_good {ε : ℝ} {H : ℕ} (h : ℕ) {F σ : ℕ → ℂ} (hF : Good ε H F σ)
    {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Good ε H (restrictWeight h c F) (fun p => if p.Coprime h then σ p else 0) := by
  constructor
  · simp [restrictWeight,hF.zero]
  · intro v
    unfold restrictWeight
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hF.bd v)
    · simp
  · intro p
    split
    · exact hF.weight p
    · simp
  · intro j hj p hp t hpt
    unfold restrictWeight
    by_cases hph : p.Coprime h
    · rw [ite_eq_left hph]
      by_cases hth : t.Coprime h
      · rw [ite_eq_left (hph.mul_left hth), ite_eq_left hth, hF.mul j hj p hp t hpt,
          mul_left_comm]
      · rw [ite_eq_right (mt (fun hv => (Nat.coprime_mul_iff_left.mp hv).2) hth),
          ite_eq_right hth, mul_zero]
    · rw [ite_eq_right (mt (fun hv => (Nat.coprime_mul_iff_left.mp hv).1) hph),
        ite_eq_right hph, zero_mul]

private lemma restrict_cop (h : ℕ) (c : ℂ) (F : ℕ → ℂ) (v : ℕ)
    (hv : restrictWeight h c F v ≠ 0) : v.Coprime h := by
  by_contra hn
  exact hv (ite_eq_right hn)

private lemma realSum_rotate {ε : ℝ} {H k₀ k X h : ℕ} {F σ : ℕ → ℂ}
    (hF : Good ε H F σ) (c : ℂ) :
    realSum ε H k₀ k X h (restrictWeight h c F) =
      (c * ∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n + h) ∧ ¬ Typical ε H k₀ n),
        (liouville n : ℂ) * F (n + h)).re := by
  rw [realSum,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun n hn => ?_
  have he : restrictWeight h c F (n + h) = c * F (n + h) := by
    exact ite_eq_left (Nat.coprime_add_self_left.mpr (mem_filter.mp hn).2.1)
  rw [he,mul_left_comm c (liouville n : ℂ),← Complex.ofReal_intCast,Complex.mul_re (↑(liouville n : ℝ)) _,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma inner_lift (k₀ : ℕ) (hreal : ∀ {ε B A : ℝ}, 0 < ε → ε < 1 → 0 < B → 0 < A →
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
      ∀ F σ : ℕ → ℂ, Good ε H F σ → (∀ v, F v ≠ 0 → v.Coprime h) →
      |realSum ε H k₀ k X h F| ≤ (X:ℝ)/(Real.log H)^A) : ADouble.Core k₀ := by
  intro ε B A he he1 hB hA
  obtain ⟨k,hk,hk'⟩ := hreal he he1 hB hA
  refine ⟨k,hk,?_⟩
  filter_upwards [hk'] with H hbound
  intro X h hh hd hb hl hx F σ hF
  obtain ⟨c,hc,heq⟩ := rotation (∑ n ∈ (Ioo 0 X).filter
    (fun n => n.Coprime h ∧ Typical ε H k (n + h) ∧ ¬ Typical ε H k₀ n), (liouville n : ℂ) * F (n + h))
  have hr := hbound X h ⟨hh,hd,hb,hl,hx⟩ _ _ (restrict_good h hF hc) (restrict_cop h c F)
  rw [realSum_rotate hF c,heq,abs_of_nonneg (norm_nonneg _)] at hr
  exact hr

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (Zed Cut Wall Valid funded)
open ASingle.TI (smooth_tail)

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

private lemma trim_loss {ε : ℝ} {H X h k₀ k z S W : ℕ} {F : ℕ → ℂ} {D : ℝ}
    (hF : ∀ v, ‖F v‖ ≤ 1) (hz : 4 ≤ z)
    (hp : ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p ≤ z)
    (hs : (((Icc 1 X).filter (fun n => S ≤ ChowlaCore.smoothPart z n)).card : ℝ) ≤ D)
    (hw : ((S * W : ℕ) : ℝ) ≤ D) (hq : 2 * (X : ℝ) / z ≤ D) :
    |realSum ε H k₀ k X h F - @trimmed (missedWeight ε H k₀) ε H k X h z S W F| ≤ 3 * D := by
  let U := (Ioo 0 X).filter (fun n => n.Coprime h ∧ (Typical ε H k (n + h) ∧ ¬ Typical ε H k₀ n))
  let V := (Ioo 0 X).filter (fun n => n.Coprime h ∧ (Typical ε H k (n + h) ∧ ¬ Typical ε H k₀ n) ∧
    ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n)
  let E := (Icc 1 X).filter (fun n => S ≤ ChowlaCore.smoothPart z n)
  let f (n : ℕ) := (liouville n : ℝ) * (F (n + h)).re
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
  have hdrop : |realSum ε H k₀ k X h F - ∑ n ∈ V, f n| ≤ D + D := by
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
  have hexc : |(∑ n ∈ V, f n) - @trimmed (missedWeight ε H k₀) ε H k X h z S W F| ≤ D := by
    let V' := (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n+h) ∧
      ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n)
    have hv : V = V'.filter (fun n => ¬ Typical ε H k₀ n) := by
      ext n
      simp only [V, V', mem_filter]
      tauto
    let muR (n : ℕ) := (moebius (ChowlaCore.roughPart z n) : ℝ)
    have hmask : @trimmed (missedWeight ε H k₀) ε H k X h z S W F =
        ∑ n ∈ V, (liouville (ChowlaCore.smoothPart z n):ℝ) * muR n * (F (n+h)).re := by
      rw [hv, sum_filter]
      refine sum_congr rfl fun n hn => ?_
      have hn₀ := (mem_Ioo.mp (mem_filter.mp hn).1).1
      have ht : Typical ε H k₀ n ↔ Typical ε H k₀ (ChowlaCore.smoothPart z n) := by
        have ht := ChowlaLiouvilleTop.typ_smooth_rough_iff (k := k₀)
          (s := ChowlaCore.smoothPart z n) hp (ChowlaCore.roughPart_isRough z n)
        rw [ChowlaCore.smoothPart_mul_roughPart z n hn₀] at ht
        exact ht
      change (if ¬ Typical ε H k₀ (ChowlaCore.smoothPart z n) then
        (liouville (ChowlaCore.smoothPart z n):ℝ) else 0) * muR n * (F (n+h)).re = _
      simp only [ht,ite_mul,zero_mul]
    rw [hmask]
    have he := ChowlaLiouvilleTop.excise_non_sqfree_rough_bound hz V (filter_subset _ _)
      (fun v => (F (X-v+h)).re) (fun _ => hf _)
    have heq (a : ℕ → ℝ) :
        (∑ n ∈ V, a n * (F (X-(X-n)+h)).re) = ∑ n ∈ V, a n * (F (n+h)).re := by
      exact sum_congr rfl fun n hn => by
        rw [Nat.sub_sub_self (mem_Ioo.mp (mem_filter.mp hn).1).2.le]
    rw [heq (fun n => (liouville n:ℝ)),
      heq (fun n => (liouville (ChowlaCore.smoothPart z n):ℝ) * muR n)] at he
    exact he.trans hq
  exact (abs_sub_le _ _ _).trans ((add_le_add hdrop hexc).trans_eq (by ring))

lemma inner_trim {ε B A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
      1 ≤ X ∧ h ≤ X ∧ 1 ≤ Wall X ∧ ∀ k₀ k : ℕ, ∀ F : ℕ → ℂ, (∀ v, ‖F v‖ ≤ 1) →
        |realSum ε H k₀ k X h F - @trimmed (missedWeight ε H k₀) ε H k X h (Zed ε H) (Cut ε H) (Wall X) F| ≤
          3 * ((X : ℝ) / (Real.log H) ^ A) := by
  filter_upwards [trim_scales he he1 hB hA, smooth_tail he he1 hA, funded he he1 hB hA] with H hscale hs hfund X h hv
  obtain ⟨hX, hh, hW, hz, hw, hq⟩ := hscale X h hv
  have hpool := (hfund X h hv).2.2
  exact ⟨hX, hh, hW, fun _ _ _ hF => trim_loss hF hz
    (fun j hj p hp => (hpool j hj p hp).2.2.2) (hs X) hw hq⟩

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (rough smooth)
variable [Weight]

private lemma split_vaughan {X h z S W : ℕ}
    (hX : 1 ≤ X) (hh : 1 ≤ h) (hle : h ≤ X) (hW : 1 ≤ W) (F : ℕ → ℂ) :
    (∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧
        ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n),
      (Weight.val (ChowlaCore.smoothPart z n)) *
        (moebius (ChowlaCore.roughPart z n) : ℝ) * (F (n + h)).re) =
    -first z S W h X F + second z S W h X F := by
  have hs := ADouble.TI.vaughan_smooth_rough_split (z := z) (S₀ := S) hX hh hle hW
    ∅ (by simp) (fun _ => True) (fun n => (F n).re)
  have hsm : (Icc 1 S).filter (fun s => ChowlaCore.isSmooth z s ∧ s ≤ S ∧
      s.Coprime h) = smooth z S h := by
    ext s
    simp only [ASingle.TI.smooth, mem_filter, mem_Icc]
    tauto
  simpa only [first, second, ASingle.TI.rough, Finset.notMem_empty, false_implies,
    implies_true, true_and, and_true, hsm] using hs

private lemma sum_masked {ε : ℝ} {H k : ℕ} (hk : 1 ≤ k) (F : ℕ → ℂ) (v : ℕ) :
    (if Typical ε H k v then (F v).re else 0) =
      ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
        (masked ε H F J (skipSet J) v).re := by
  have ht : (if Typical ε H k v then (1 : ℝ) else 0) =
      ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
        if ChowlaCore.phiJ (hitH ε H) J v then (1 : ℝ) else 0 :=
    by
      rw [← ChowlaCore.typ_eq_sum_phiJ (poolB ε H) (3*k) (by omega) (hitH ε H) v]
      simp only [Typical, ChowlaCore.hitSet]
      congr 1
  have hphi (J : Finset ℕ) : ChowlaCore.phiJ (hitH ε H) J v ↔
      (∀ j ∈ J, hitH ε H j v) ∧ (∀ j ∈ skipSet J, ¬ hitH ε H j v) := by
    simp only [skipSet, Finset.mem_sdiff, Finset.mem_range, Finset.lt_sup_iff, id_eq, and_imp,
      ChowlaCore.phiJ]
  calc
    _ = (if Typical ε H k v then (1 : ℝ) else 0) * (F v).re := by
      split <;> simp
    _ = _ := by
      rw [ht, sum_mul]
      refine sum_congr rfl fun J _ => ?_
      by_cases hp : ChowlaCore.phiJ (hitH ε H) J v
      · rw [masked, ite_eq_left hp, ite_eq_left ((hphi J).mp hp), one_mul]
      · rw [masked, ite_eq_right hp, ite_eq_right (mt (hphi J).mpr hp), zero_mul, Complex.zero_re]

lemma inner_split {ε : ℝ} {H X h k z S W : ℕ} (hk : 1 ≤ k) (hX : 1 ≤ X)
    (hh : 1 ≤ h) (hle : h ≤ X) (hW : 1 ≤ W) (F : ℕ → ℂ) :
    trimmed ε H k X h z S W F =
      ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
        (-first z S W h X (masked ε H F J (skipSet J)) +
          second z S W h X (masked ε H F J (skipSet J))) := by
  let U := (Ioo 0 X).filter (fun n => n.Coprime h ∧
    ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n)
  have hdom : (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n + h) ∧
      ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n) =
      U.filter (fun n => Typical ε H k (n + h)) := by
    ext n
    simp only [U, mem_filter]
    tauto
  rw [trimmed, hdom, sum_filter]
  calc
    _ = ∑ n ∈ U, (Weight.val (ChowlaCore.smoothPart z n)) *
        (moebius (ChowlaCore.roughPart z n) : ℝ) *
          ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
            (masked ε H F J (skipSet J) (n + h)).re := by
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_masked hk F (n + h)]
      split <;> simp
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun J _ =>
        split_vaughan hX hh hle hW (masked ε H F J (skipSet J))

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (Zed Cut Wall)

/-- Even the full powerset of pool indices has size at most log H. -/
private lemma count_patterns {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) {H : ℕ}
    (hL : 1 ≤ Real.log H) (k : ℕ) :
    (((range (poolB ε H)).powersetCard (3*k)).card : ℝ) ≤ Real.log H := by
  have hs : (range (poolB ε H)).powersetCard (3*k) ⊆ (range (poolB ε H)).powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  have hc := card_le_card hs
  rw [card_powerset, card_range] at hc
  have hlog := Real.log_nonneg hL
  have htwo := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hp : 0 ≤ (1/2 - ε/4 : ℝ) := by linarith
  have hfloor : (poolB ε H : ℝ) ≤ (1/2 - ε/4) * Real.log (Real.log H) / Real.log 2 :=
    Nat.floor_le (by positivity)
  calc
    _ ≤ (2:ℝ) ^ poolB ε H := by exact_mod_cast hc
    _ ≤ Real.log H := by
      apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le hL)).mp
      rw [Real.log_pow]
      exact ((le_div_iff₀ htwo).mp hfloor).trans (mul_le_of_le_one_left hlog (by linarith))

private lemma combine_budget {L X A : ℝ} (hL : 5 ≤ L) (hX : 0 ≤ X) :
    3 * (X / L^(A+10)) + L * (X / L^(A+10) + X / L^(A+10)) ≤ X / L^A := by
  have hp : 0 < L := by linarith
  have hu : 3 + 2*L ≤ L^(10:ℝ) := by
    calc
      _ ≤ L^(2:ℕ) := by nlinarith
      _ = L^(2:ℝ) := (Real.rpow_two _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc
    _ = (3 + 2*L) * (X / L^(A+10)) := by ring
    _ ≤ L^(10:ℝ) * (X / L^(A+10)) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = X / L^A := by rw [Real.rpow_add hp]; field_simp

theorem combine (k₀ : ℕ) (one : TypeOne) (two : TypeTwo) : ADouble.Core k₀ := by
  refine inner_lift k₀ ?_
  intro ε B A he he1 hB hA
  have hA' : 0 < A + 10 := by linarith
  obtain ⟨k, hk, htwo⟩ := two he he1 hB hA'
  have hone := one he he1 hB hA' k hk
  refine ⟨k, hk, ?_⟩
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  unfold Test at hone htwo
  filter_upwards [hone, htwo, inner_trim he he1 hB hA', ht.eventually_ge_atTop 5]
    with H hfirst hsecond htr hL
  intro X h hv F σ hF hcop
  obtain ⟨hX, hle, hW, herror⟩ := htr X h hv
  letI ρ := missedWeight ε H k₀
  have hmain := herror k₀ k F hF.bd
  have h1 := @hfirst ρ X h hv F σ hF hcop
  have h2 := @hsecond ρ X h hv F σ hF hcop
  let U := (X:ℝ) / (Real.log H)^(A+10)
  have hl : 1 ≤ Real.log (H:ℝ) := le_trans (by norm_num) hL
  have hp : 0 < Real.log (H:ℝ) := zero_lt_one.trans_le hl
  have hu : 0 ≤ U := by unfold U; positivity
  have hsmall : |trimmed ε H k X h (Zed ε H) (Cut ε H) (Wall X) F| ≤ Real.log H * (U+U) := by
    rw [inner_split hk hX hv.1 hle hW F]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ((range (poolB ε H)).powersetCard (3*k)).card • (U+U) := by
        refine sum_le_card_nsmul _ _ _ fun J hJ => ?_
        have hsup : J.sup id ≤ poolB ε H := Finset.sup_le fun j hj =>
          (mem_range.mp ((mem_powersetCard.mp hJ).1 hj)).le
        have hs : skipSet J ⊆ range (poolB ε H) := fun i hi =>
          mem_range.mpr ((mem_range.mp (mem_sdiff.mp hi).1).trans_le hsup)
        have hd : Disjoint J (skipSet J) := disjoint_sdiff
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        exact add_le_add (h1 J hJ _ hs hd) (h2 J hJ _ hs hd)
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (count_patterns he he1 hl k) (add_nonneg hu hu)
  have htriangle := abs_sub_le (realSum ε H k₀ k X h F)
    (trimmed ε H k X h (Zed ε H) (Cut ε H) (Wall X) F) 0
  simp only [sub_zero] at htriangle
  exact htriangle.trans ((add_le_add hmain hsmall).trans (combine_budget hL (Nat.cast_nonneg X)))

end ADouble.TI
end
end
