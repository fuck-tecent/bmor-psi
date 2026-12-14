import Conjectures.Goldbach.Anon03Single.AsIExpandDefs
import Conjectures.Goldbach.Anon03Single.AsITau

open Finset
open scoped Classical
namespace ASingle.TI

/-- A positive multiple of a square has a positive quotient. This avoids
an endpoint error when the square exceeds the length of the interval. -/
private lemma repr_square_card {X h R : ℕ} (hX : 1 ≤ X) (hR : 1 ≤ R)
    (P : Finset ℕ) (hP : P ⊆ Ioc R X) :
    (((Icc 1 X).filter (fun n => h < n ∧ ∃ p ∈ P, p ^ 2 ∣ n - h)).card : ℝ) ≤
      (X : ℝ) / R * Lg X := by
  let S (p : ℕ) := (Icc 1 (X / p ^ 2)).image fun j => p ^ 2 * j + h
  have hsub : (Icc 1 X).filter (fun n => h < n ∧ ∃ p ∈ P, p ^ 2 ∣ n - h) ⊆ P.biUnion S := by
    intro n hn
    obtain ⟨hnX, hn, p, hp, hd⟩ := mem_filter.mp hn
    have hn1 : 0 < n - h := Nat.sub_pos_of_lt hn
    have hp2 := Nat.pos_of_dvd_of_pos hd hn1
    refine mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨(n - h) / p ^ 2,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hd) hp2,
        Nat.div_le_div_right ((Nat.sub_le _ _).trans (mem_Icc.mp hnX).2)⟩, ?_⟩⟩
    rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel hn.le]
  have hS (p : ℕ) (hp : p ∈ P) : ((S p).card : ℝ) ≤ (X : ℝ) / R * (1 / p) := by
    have hpR := (mem_Ioc.mp (hP hp)).1
    have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
    have hp' : (R : ℝ) ≤ p := Nat.cast_le.mpr hpR.le
    have hp0 := hr.trans_le hp'
    calc
      _ ≤ ((X / p ^ 2 : ℕ) : ℝ) := by
        exact Nat.cast_le.mpr (card_image_le.trans (by simp [Nat.card_Icc]))
      _ ≤ (X : ℝ) / (p : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X (p ^ 2)
      _ ≤ (X : ℝ) / R * (1 / p) := by
        rw [div_mul_div_comm, mul_one, sq]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_right hp' hp0.le)
  have hpx : P ⊆ Icc 1 X := fun p hp =>
    mem_Icc.mpr ⟨hR.trans (mem_Ioc.mp (hP hp)).1.le, (mem_Ioc.mp (hP hp)).2⟩
  calc
    _ ≤ ((∑ p ∈ P, (S p).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ p ∈ P, ((S p).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ p ∈ P, (X : ℝ) / R * (1 / p) := sum_le_sum hS
    _ ≤ (X : ℝ) / R * Lg X := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hpx (fun _ _ _ => by positivity)).trans
          (ChowlaCore.harmonic_sum_le X hX)) (by positivity)

/-- The square-exception contribution with the fourth divisor-power weight. -/
lemma repr_count {X h R : ℕ} (hX : 1 ≤ X) (hR : 1 ≤ R)
    (P : Finset ℕ) (hP : P ⊆ Ioc R X) :
    (∑ n ∈ (Icc 1 X).filter (fun n => h < n ∧ ∃ p ∈ P, p ^ 2 ∣ n - h),
      2 * (n.divisors.card : ℝ) ^ 4) ^ 2 ≤
      4 * (X : ℝ) ^ 2 * Lg X ^ 257 / R := by
  let E := (Icc 1 X).filter (fun n => h < n ∧ ∃ p ∈ P, p ^ 2 ∣ n - h)
  have hc : (E.card : ℝ) ≤ (X : ℝ) / R * Lg X := repr_square_card hX hR P hP
  have hm : (∑ n ∈ E, ((n.divisors.card : ℝ) ^ 4) ^ 2) ≤ (X : ℝ) * Lg X ^ 256 := by
    simp_rw [← pow_mul]
    exact (sum_le_sum_of_subset_of_nonneg (show E ⊆ Icc 1 X from filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (tau_sum 8 hX)
  rw [← mul_sum, mul_pow]
  calc
    _ ≤ 2 ^ 2 * ((E.card : ℝ) * ∑ n ∈ E, ((n.divisors.card : ℝ) ^ 4) ^ 2) :=
      mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (by norm_num)
    _ ≤ 2 ^ 2 * (((X : ℝ) / R * Lg X) * ((X : ℝ) * Lg X ^ 256)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hc hm (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans hc))
        (by norm_num)
    _ = _ := by ring

end ASingle.TI
