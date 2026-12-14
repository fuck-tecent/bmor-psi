import Conjectures.Goldbach.Anon03Single.AsIBox
import Conjectures.Goldbach.Anon03Single.AsITau

open Finset

namespace ASingle.TI

lemma amp_cop {z S W h p r : ℕ} (ha : amp z S W h p r ≠ 0) :
    p.Coprime r ∧ h.Coprime r := by
  rw [amp, ← sum_filter] at ha
  obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨hb, hp, hr⟩ := mem_filter.mp hi
  exact ⟨hp.of_dvd_right hr, (scale_cop hb).symm.of_dvd_right hr⟩

private lemma amp_major (z S W h p r : ℕ) :
    |amp z S W h p r| ≤
      ∑ i ∈ (box z S W h).filter (fun i => r ∣ scale i), (1 : ℝ) / scale i := by
  rw [amp, ← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i ∈ (box z S W h).filter
    (fun i => p.Coprime (scale i) ∧ r ∣ scale i), (1 : ℝ) / scale i) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (wt_le i) (Nat.cast_nonneg _)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩

lemma amp_coarse {z S W h X : ℕ} (hX : 1 ≤ X) (hS : S ≤ X) (hW : W ≤ X) (p r : ℕ) :
    |amp z S W h p r| ≤ Lg X ^ 4 := by
  let J := Icc 1 X
  have hsub : (box z S W h).filter (fun i => r ∣ scale i) ⊆ J ×ˢ J ×ˢ J ×ˢ J := by
    intro i hi
    have hi' := (mem_filter.mp hi).1
    simp only [box, smooth, rough, mem_product, mem_filter, mem_Icc] at hi'
    simp only [J, mem_product, mem_Icc]
    exact ⟨⟨hi'.1.1.1, hi'.1.1.2.trans hS⟩, ⟨hi'.2.1.1.1, hi'.2.1.1.2.trans hS⟩,
      ⟨hi'.2.2.1.1.1, hi'.2.2.1.1.2.trans hW⟩, hi'.2.2.2.1.1, hi'.2.2.2.1.2.trans hW⟩
  refine (amp_major z S W h p r).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  refine le_trans (b := (∑ n ∈ J, (1 : ℝ) / n) ^ 4) ?_
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
      (ChowlaCore.harmonic_sum_le X hX) 4)
  apply le_of_eq
  simp only [sum_product, scale, Nat.cast_mul, show (4 : ℕ) = 1 + (1 + (1 + 1)) by rfl,
    pow_add, pow_one, sum_mul_sum, mul_assoc]
  simp only [mul_sum, div_mul_div_comm, one_mul]

lemma amp_fine {z S W h X r : ℕ} (hX : 1 ≤ X) (hQ : S*S*W*W ≤ X) (hr : 1 ≤ r) (p : ℕ) :
    |amp z S W h p r| ≤ (r.divisors.card:ℝ)^3 * Lg X ^ 8 / (r:ℝ) := by
  let U := (box z S W h).filter fun i => r ∣ scale i
  have hmap : ∀ i ∈ U, scale i / r ∈ Icc 1 X := by
    intro i hi
    obtain ⟨hb, hd⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (scale_pos hb) hd) hr,
      (Nat.div_le_self _ _).trans ((scale_le hb).trans hQ)⟩
  refine (amp_major z S W h p r).trans ?_
  rw [← sum_fiberwise_of_maps_to (g := fun i => scale i / r) hmap, mul_comm _ (Lg X ^ 8),
    mul_div_assoc, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harm 3 hX) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  let V := U.filter fun i => scale i / r = m
  have hf (i : Ix) (hi : i ∈ V) : scale i = r*m := by
    obtain ⟨hu, hm⟩ := mem_filter.mp hi
    rw [← hm, Nat.mul_div_cancel' (mem_filter.mp hu).2]
  have hcard : V.card ≤ (r.divisors.card * m.divisors.card)^3 := by
    refine le_trans ?_ ((fiber_le z S W h (r*m)).trans
      (Nat.pow_le_pow_left (ChowlaCore.divisors_card_mul_le r m) 3))
    refine card_le_card fun i hi => mem_filter.mpr ⟨?_, hf i hi⟩
    exact (mem_filter.mp (mem_filter.mp hi).1).1
  rw [sum_congr (s₂ := V) (g := fun _ => (1 : ℝ) / (↑(r*m : ℕ) : ℝ)) rfl
    (fun i hi => by rw [hf i hi]), sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_mul_div_comm, ← mul_pow, Nat.cast_mul]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end ASingle.TI
