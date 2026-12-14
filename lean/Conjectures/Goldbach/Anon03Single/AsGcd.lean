import Conjectures.Goldbach.Anon03Single.AsCore

/-
SPDX-License-Identifier: Apache-2.0
The divisor decomposition adapts the Goldbach-Proofs contributors'
ChowlaLiouvilleUniformShifts.CuGcd to one Liouville factor and a complex weight.
-/

open Finset Filter ArithmeticFunction ChowlaPoolTypeI
open scoped Classical
namespace ASingle

private lemma Good.dilate_dvd {ε : ℝ} {H g : ℕ} {F σ : ℕ → ℂ}
    (hF : Good ε H F σ) (hg : g ∣ H) : Good ε H (fun t => F (g * t)) σ := by
  refine ⟨by simpa using hF.zero, fun t => hF.bd _, hF.weight, ?_⟩
  intro j hj p hp t hpt
  obtain ⟨hpr, hpH⟩ := (mem_filter.mp hp).2
  have hpg : p.Coprime g := hpr.coprime_iff_not_dvd.mpr fun hd => hpH (hd.trans hg)
  rw [mul_left_comm g p t, hF.mul j hj p hp (g * t) (hpg.mul_right hpt)]

private lemma typical_mul_dvd {ε : ℝ} {H g k : ℕ} (hg : g ∣ H) (v : ℕ) :
    Typical ε H k (g * v) ↔ Typical ε H k v := by
  simp only [Typical, ChowlaLiouvilleTop.hitH_mul_of_dvd_H hg]

/-- Split the initial sum through T by the exact gcd with the shift. -/
private lemma typical_split {ε : ℝ} {H h : ℕ} (hh : 1 ≤ h) (hd : h ∣ H)
    (k T : ℕ) (F : ℕ → ℂ) :
    (∑ n ∈ (Ioo 0 (T + 1)).filter (fun n => Typical ε H k (n - h)),
      (liouville n : ℂ) * F (n - h)) =
    ∑ g ∈ h.divisors, (liouville g : ℂ) *
      ∑ m ∈ (Ioo 0 (T / g + 1)).filter
        (fun m => m.Coprime (h / g) ∧ Typical ε H k (m - h / g)),
        (liouville m : ℂ) * F (g * (m - h / g)) := by
  have hmaps : ∀ n ∈ (Ioo 0 (T + 1)).filter (fun n => Typical ε H k (n - h)),
      Nat.gcd n h ∈ h.divisors :=
    fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n h, Nat.ne_of_gt hh⟩
  rw [← sum_fiberwise_of_maps_to (g := fun n => Nat.gcd n h) hmaps]
  refine sum_congr rfl fun g hg => ?_
  have hgh := (Nat.mem_divisors.mp hg).1
  have hgpos := Nat.pos_of_mem_divisors hg
  have hgH := hgh.trans hd
  have hsub (m : ℕ) : g * m - h = g * (m - h / g) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hgh]
  have hgn {n : ℕ} (hng : Nat.gcd n h = g) : g ∣ n := hng ▸ Nat.gcd_dvd_left n h
  rw [mul_sum]
  symm
  refine sum_nbij' (fun m => g * m) (fun n => n / g) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hmI, hcop, htyp⟩ := mem_filter.mp hm
    obtain ⟨hm0, hmT⟩ := mem_Ioo.mp hmI
    have hle : g * m ≤ T := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hgpos).mp (Nat.le_of_lt_succ hmT)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr
      ⟨Nat.mul_pos hgpos hm0, Nat.lt_succ_of_le hle⟩, ?_⟩, ?_⟩
    · rwa [hsub, typical_mul_dvd hgH]
    · rw [← Nat.mul_div_cancel' hgh, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · intro n hn
    obtain ⟨hn', hng⟩ := mem_filter.mp hn
    obtain ⟨hnI, htyp⟩ := mem_filter.mp hn'
    obtain ⟨hn0, hnT⟩ := mem_Ioo.mp hnI
    have hpos := Nat.div_pos (Nat.le_of_dvd hn0 (hgn hng)) hgpos
    have hlt : n / g < T / g + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hnT))
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨hpos, hlt⟩, ?_, ?_⟩
    · rw [← hng]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n hh)
    · rwa [← typical_mul_dvd hgH, ← hsub, Nat.mul_div_cancel' (hgn hng)]
  · exact fun m _ => Nat.mul_div_cancel_left m hgpos
  · exact fun n hn => Nat.mul_div_cancel' (hgn (mem_filter.mp hn).2)
  · intro m _
    rw [liouville_apply_mul, Int.cast_mul, hsub, mul_assoc]

private lemma norm_liouville_le (n : ℕ) : ‖(liouville n : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact ChowlaLiouvilleTypeI.abs_liouville_real_le_one n

/-- Allow shorter initial sums by charging them at the ambient scale. -/
private lemma core_all_lengths (core : Core) {ε B A : ℝ}
    (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hA : 0 < A) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, 1 ≤ h → h ∣ H →
      (h : ℝ) ≤ (Real.log H)^B → X ≤ H →
      ∀ F σ : ℕ → ℂ, Good ε H F σ →
      ‖∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n - h)),
          (liouville n : ℂ) * F (n - h)‖ ≤ (H : ℝ)/(Real.log H)^A := by
  obtain ⟨k, hk, hcore⟩ := core he he1 hB hA
  obtain ⟨L₀, hL₀, hexp⟩ := exp_rpow_beats_poly (C := 1) (α := A) (c := 1)
    (β := 3/5) zero_le_one zero_lt_one (by norm_num)
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨k, hk, ?_⟩
  filter_upwards [hcore, ht.eventually (eventually_ge_atTop L₀)] with H hc hL
  have hLp : 0 < Real.log H := lt_of_lt_of_le (by linarith : 0 < L₀) hL
  have hp := Real.rpow_pos_of_pos hLp A
  intro X h hh hd hb hX F σ hF
  by_cases hx : (H : ℝ) * Real.exp (-((Real.log H)^(3/5 : ℝ))) ≤ X
  · exact (hc X h hh hd hb hx hX F σ hF).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hX) hp.le)
  have hsmall : (X : ℝ) ≤ (H : ℝ)/(Real.log H)^A := by
    apply (le_of_not_ge hx).trans
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg H) hp
    simpa only [one_mul] using hexp (Real.log H) hL
  let S := (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n - h))
  have hcard : S.card ≤ X :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ioo]; omega)
  calc
    _ ≤ ∑ n ∈ S, ‖(liouville n : ℂ) * F (n - h)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, (1 : ℝ) := by
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_liouville_le n)).trans (hF.bd _)
    _ = (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := (Nat.cast_le.mpr hcard).trans hsmall

/-- Remove the coprimality restriction using one estimate for each divisor.
The extra logarithmic saving absorbs all divisors of the shift. -/
theorem typical_unrestricted (core : Core) {ε B A : ℝ}
    (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hA : 0 < A) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, 1 ≤ h → h ∣ H →
      (h : ℝ) ≤ (Real.log H)^B → X ≤ H →
      ∀ F σ : ℕ → ℂ, Good ε H F σ →
      ‖∑ n ∈ (Ioo 0 X).filter (fun n => Typical ε H k (n - h)),
          ((liouville n : ℤ) : ℂ) * F (n - h)‖ ≤ (H : ℝ)/(Real.log H)^A := by
  obtain ⟨k, hk, hcore⟩ := core_all_lengths core he he1 hB (add_pos hA hB)
  refine ⟨k, hk, ?_⟩
  filter_upwards [hcore, eventually_ge_atTop 2] with H hc hH
  have hL := Real.log_pos (show (1 : ℝ) < H by exact_mod_cast (show 1 < H from hH))
  have hA' := Real.rpow_pos_of_pos hL A
  have hB' := Real.rpow_pos_of_pos hL B
  intro X h hh hd hb hX F σ hF
  cases X with
  | zero =>
    rw [Ioo_self, filter_empty, sum_empty, norm_zero]
    exact div_nonneg (Nat.cast_nonneg _) hA'.le
  | succ T =>
    rw [typical_split hh hd]
    refine (norm_sum_le _ _).trans ?_
    trans ∑ _g ∈ h.divisors, (H : ℝ)/(Real.log H)^(A + B)
    · refine sum_le_sum fun g hg => ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_liouville_le g)).trans ?_
      have hgh := (Nat.mem_divisors.mp hg).1
      have hgpos := Nat.pos_of_mem_divisors hg
      have hdiv : 1 ≤ h / g := (Nat.one_le_div_iff hgpos).mpr (Nat.le_of_dvd hh hgh)
      have hdivH := (Nat.div_dvd_of_dvd hgh).trans hd
      have hdB : ((h / g : ℕ) : ℝ) ≤ (Real.log H)^B :=
        (Nat.cast_le.mpr (Nat.div_le_self h g)).trans hb
      have hTH : T / g + 1 ≤ H := (Nat.succ_le_succ (Nat.div_le_self T g)).trans hX
      exact hc (T / g + 1) (h / g) hdiv hdivH hdB hTH (fun t => F (g * t)) σ
        (hF.dilate_dvd (hgh.trans hd))
    · rw [sum_const, nsmul_eq_mul]
      have hcard : (h.divisors.card : ℝ) ≤ (Real.log H)^B :=
        (Nat.cast_le.mpr (Nat.card_divisors_le_self h)).trans hb
      refine (mul_le_mul_of_nonneg_right hcard
        (div_nonneg (Nat.cast_nonneg H) (Real.rpow_nonneg hL.le (A+B)))).trans_eq ?_
      rw [Real.rpow_add hL]
      field_simp

end ASingle
