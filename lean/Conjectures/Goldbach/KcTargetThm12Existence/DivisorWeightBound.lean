import Conjectures.Goldbach.KcTargetThm12Existence.V26Defs

noncomputable section

open Finset
open scoped BigOperators Classical

namespace KcThm26

private theorem two_pow_primeFactors_card_le {u : ℕ} (hu : 0 < u) : 2 ^ u.primeFactors.card ≤ u := by
  calc
    _ = ∏ _ ∈ u.primeFactors, (2 : ℕ) := (prod_const (s := u.primeFactors) (2 : ℕ)).symm
    _ ≤ ∏ p ∈ u.primeFactors, p := prod_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ u := Nat.le_of_dvd hu u.prod_primeFactors_dvd

theorem norm_divisorWeight_le {N k u : ℕ} {lam : ℕ → ℝ} (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (hu : 0 < u) (huN : u ≤ N)
    (hV : ((1 : ℝ) / 2) ^ k ≤ Vmass N k lam) :
    ‖(1 / (Vmass N k lam : ℂ)) *
      ∑ a ∈ (Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ u), c (u / a)‖ ≤
      (4 : ℝ) ^ k * Real.log (N : ℝ) ^ k := by
  let D := (Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ u)
  have hinj : Set.InjOn Nat.primeFactors (↑D : Set ℕ) := by
    intro a ha b hb he
    have hsa := (mem_filter.mp ha).2.1.1
    have hsb := (mem_filter.mp hb).2.1.1
    rw [← Nat.prod_primeFactors_of_squarefree hsa, ← Nat.prod_primeFactors_of_squarefree hsb, he]
  have hmaps : Set.MapsTo Nat.primeFactors (↑D : Set ℕ) (↑(u.primeFactors.powersetCard k) : Set (Finset ℕ)) := by
    intro a ha
    obtain ⟨_, haA, hau⟩ := mem_filter.mp ha
    exact mem_powersetCard.mpr ⟨Nat.primeFactors_mono hau hu.ne', haA.2.1⟩
  have hDcard : D.card ≤ u.primeFactors.card ^ k := by
    apply (Finset.card_le_card_of_injOn Nat.primeFactors hmaps hinj).trans
    rw [card_powersetCard]
    exact Nat.choose_le_pow _ _
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ u.primeFactors.card)
    (show (2 : ℝ) ^ u.primeFactors.card ≤ (N : ℝ) by
      exact_mod_cast (two_pow_primeFactors_card_le hu).trans huN)
  rw [Real.log_pow] at hl
  have hlog : (u.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] :
      (1 : ℝ) / 2 ≤ Real.log 2) (Nat.cast_nonneg u.primeFactors.card)
    linarith
  have hVpos := (by positivity : (0 : ℝ) < ((1 : ℝ) / 2) ^ k).trans_le hV
  have hVin : ‖(1 / (Vmass N k lam : ℂ))‖ ≤ (2 : ℝ) ^ k := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hVpos.le, div_le_iff₀ hVpos]
    calc
      _ = (2 : ℝ) ^ k * ((1 : ℝ) / 2) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)
  have hsum : ‖∑ a ∈ D, c (u / a)‖ ≤ (2 * Real.log (N : ℝ)) ^ k := by
    calc
      _ ≤ ∑ a ∈ D, ‖c (u / a)‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ D, (1 : ℝ) := sum_le_sum fun _ _ => hc _
      _ = (D.card : ℝ) := by simp
      _ ≤ (u.primeFactors.card : ℝ) ^ k := by exact_mod_cast hDcard
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hlog k
  change ‖(1 / (Vmass N k lam : ℂ)) * ∑ a ∈ D, c (u / a)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ (2 : ℝ) ^ k * (2 * Real.log (N : ℝ)) ^ k := mul_le_mul hVin hsum (norm_nonneg _) (by positivity)
    _ = _ := by rw [← mul_pow, show (2 : ℝ) * (2 * Real.log (N : ℝ)) =
      4 * Real.log (N : ℝ) by ring, mul_pow]

end KcThm26
