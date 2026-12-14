import Conjectures.Goldbach.Anon03Single.AsIDefs

/-!
Divisor moments by iterated factorization. The argument generalizes
ChowlaCore.sum_divisors_card_sq_div_le in ChowlaTypicalLiouvilleCancellation.lean
(Goldbach-Proofs, Apache-2.0) to arbitrary natural exponents.
-/

open Finset
namespace ASingle.TI

/-- Splitting off one divisor embeds the summation into a square of the previous moment. -/
private lemma tau_step (X k : ℕ) :
    (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ (k + 1) / (n : ℝ)) ≤
      (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ k / (n : ℝ)) ^ 2 := by
  have hsplit : (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ (k + 1) / (n : ℝ)) =
      ∑ n ∈ Icc 1 X, ∑ _d ∈ n.divisors, (n.divisors.card : ℝ) ^ k / (n : ℝ) := by
    refine sum_congr rfl fun n _ => ?_
    rw [sum_const, nsmul_eq_mul, pow_succ', mul_div_assoc]
  rw [hsplit, sum_sigma', sq, sum_mul_sum, ← sum_product']
  refine sum_le_sum_of_injOn (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 / p.2))
    ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro p hp q hq he
    have hmul := congrArg (fun x : ℕ × ℕ => x.1 * x.2) he
    dsimp only at hmul
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1,
      Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hq).2).1] at hmul
    exact Sigma.ext hmul (heq_of_eq (congrArg Prod.fst he))
  · intro x hx
    obtain ⟨⟨n, d⟩, hd, rfl⟩ := mem_image.mp hx
    have hn := mem_Icc.mp (mem_sigma.mp hd).1
    have hdv : d ∣ n := (Nat.mem_divisors.mp (mem_sigma.mp hd).2).1
    have hd1 := Nat.pos_of_dvd_of_pos hdv hn.1
    have hdn := Nat.le_of_dvd hn.1 hdv
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd1, hdn.trans hn.2⟩,
      mem_Icc.mpr ⟨Nat.div_pos hdn hd1, (Nat.div_le_self n d).trans hn.2⟩⟩
  · rintro ⟨n, d⟩ hd
    have hdv : d ∣ n := (Nat.mem_divisors.mp (mem_sigma.mp hd).2).1
    have ht := ChowlaCore.divisors_card_mul_le d (n / d)
    rw [Nat.mul_div_cancel' hdv] at ht
    dsimp only
    rw [div_mul_div_comm, ← mul_pow, ← Nat.cast_mul d (n / d), Nat.mul_div_cancel' hdv]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht) k) (Nat.cast_nonneg _)

lemma tau_harm (k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ k / (n : ℝ)) ≤ Lg X ^ (2 ^ k : ℕ) := by
  induction k with
  | zero =>
    simpa only [pow_zero, pow_one, Lg] using ChowlaCore.harmonic_sum_le X hX
  | succ k ih =>
    rw [pow_succ 2 k, pow_mul]
    exact (tau_step X k).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ih 2)

lemma tau_sum (k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ k) ≤ (X : ℝ) * Lg X ^ (2 ^ k : ℕ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harm k hX) (Nat.cast_nonneg X))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hn).2
  rw [← mul_div_assoc, le_div_iff₀ hn0, mul_comm (X : ℝ)]
  exact mul_le_mul_of_nonneg_left hnX (by positivity)

end ASingle.TI
