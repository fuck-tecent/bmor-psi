import Mathlib

namespace TwinPowerfulModuli

open Finset
open scoped Classical

/-- The exponent of each prime in a powerful number is a sum of a multiple
of two and either zero or three. -/
private theorem square_cube {q : ℕ} (hq : q ≠ 0)
    (h : ∀ p ∈ q.primeFactors, p^2 ∣ q) :
    ∃ a b : ℕ, q = a^2 * b^3 := by
  refine ⟨∏ p ∈ q.primeFactors, p ^ (q.factorization p / 2 - q.factorization p % 2),
    ∏ p ∈ q.primeFactors, p ^ (q.factorization p % 2), ?_⟩
  refine (Nat.prod_primeFactors_pow_factorization hq).trans ?_
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have he := ((Nat.mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization hq).mp (h p hp)
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- The number of powerful moduli up to a real cutoff is O(√Y). For each
cube base b the admissible square bases occupy at most √Y / b^(3/2) places. -/
theorem card_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (Y : ℝ), 0 ≤ Y →
      let S := (Icc 1 N).filter (fun q : ℕ => (q:ℝ) ≤ Y ∧ ∀ p ∈ q.primeFactors, p^2 ∣ q)
      (S.card : ℝ) ≤ K * Real.sqrt Y := by
  let w := fun b : ℕ => (b:ℝ) ^ (-(3/2:ℝ))
  have hw (b : ℕ) : 0 ≤ w b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  have htotal : 0 ≤ ∑' b, w b := tsum_nonneg hw
  refine ⟨1 + ∑' b, w b, by positivity, ?_⟩
  intro N Y hY S
  let M := fun b : ℕ => ⌊Real.sqrt Y * w b⌋₊
  let row := fun b : ℕ => (Icc 1 (M b)).image (fun a => a^2 * b^3)
  have cover : S ⊆ (Icc 1 N).biUnion row := by
    intro q hq
    simp only [S,mem_filter] at hq
    obtain ⟨hr,hcut,hfull⟩ := hq
    obtain ⟨hq1,hqN⟩ := mem_Icc.mp hr
    obtain ⟨a,b,hab⟩ := square_cube (by omega) hfull
    have ha : 0 < a := by by_contra! hz; simp [show a = 0 by omega] at hab; omega
    have hb : 0 < b := by by_contra! hz; simp [show b = 0 by omega] at hab; omega
    have hbq : b ≤ q := Nat.le_of_dvd hq1 (hab ▸
      (dvd_pow_self b (by decide : 3 ≠ 0)).trans (Nat.dvd_mul_left (b^3) (a^2)))
    refine mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨hb,hbq.trans hqN⟩, mem_image.mpr ⟨a, mem_Icc.mpr ⟨ha,?_⟩, hab.symm⟩⟩
    have hroot := Real.sqrt_le_sqrt hcut
    rw [hab, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg a),Real.sqrt_eq_rpow ((b:ℝ)^3),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg b)] at hroot
    have hr : (a:ℝ) * (b:ℝ)^(3/2:ℝ) ≤ Real.sqrt Y := by
      convert hroot using 2; norm_num
    apply Nat.le_floor
    change (a:ℝ) ≤ Real.sqrt Y * (b:ℝ)^(-(3/2:ℝ))
    rw [Real.rpow_neg (Nat.cast_nonneg b), ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hb) _)).mpr hr
  have hrow (b : ℕ) : (row b).card ≤ M b := card_image_le.trans_eq (by simp [Nat.card_Icc])
  have hn : S.card ≤ ∑ b ∈ Icc 1 N, M b :=
    (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun b _ => hrow b))
  calc
    (S.card:ℝ) ≤ ∑ b ∈ Icc 1 N, (M b:ℝ) := by exact_mod_cast hn
    _ ≤ ∑ b ∈ Icc 1 N, Real.sqrt Y * w b :=
      sum_le_sum fun b _ => Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) (hw b))
    _ = Real.sqrt Y * ∑ b ∈ Icc 1 N, w b := (mul_sum ..).symm
    _ ≤ Real.sqrt Y * ∑' b, w b := mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum _ fun b _ => hw b) (Real.sqrt_nonneg _)
    _ ≤ _ := by nlinarith only [Real.sqrt_nonneg Y]

end TwinPowerfulModuli
