import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.WeightF

open Finset ArithmeticFunction

namespace Slim

private theorem omega_prod_count (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p) :
    cardFactors t.val.prod = t.card := by
  have h0 : t.val.prod ≠ 0 := by
    rw [t.prod_val]
    exact prod_ne_zero_iff.mpr fun p hp => (ht p hp).ne_zero
  rw [cardFactors_multiset_prod h0]
  have hmap : t.val.map cardFactors = t.val.map (fun _ => 1) := by
    exact Multiset.map_congr rfl fun p hp => cardFactors_apply_prime (ht p hp)
  rw [hmap]
  simp

theorem omega_moment_eq (k : ℕ) {n : ℕ} (hn : Squarefree n) :
    (1 + ((2 : ℝ)^k)⁻¹)^cardFactors n = ∑ d ∈ n.divisors, F k d := by
  rw [← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).2 hn,
    cardDistinctFactors_eq_card_primeFactors, ← prod_const,
    Finset.prod_one_add (f := fun _ => ((2 : ℝ)^k)⁻¹),
    ← Nat.divisors_filter_squarefree_of_squarefree hn,
    Nat.sum_divisors_filter_squarefree hn.ne_zero, Nat.factors_eq]
  apply sum_congr rfl
  intro t ht
  have htp : ∀ p ∈ t, Nat.Prime p := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
  rw [prod_const, F, omega_prod_count t htp, pow_mul, inv_pow]

private theorem omega_moment_le_indicator (k : ℕ) {n u Z : ℕ} (hn : Squarefree n)
    (hd : n ∣ u) (hle : n ≤ Z) :
    (1 + ((2 : ℝ)^k)⁻¹)^cardFactors n ≤
      ∑ d ∈ Icc 1 Z, if d ∣ u then F k d else 0 := by
  rw [omega_moment_eq k hn, ← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => F_nonneg k d)
  intro d h
  have hd' := (Nat.mem_divisors.mp h).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.ne_zero) hd').trans hle⟩, hd'.trans hd⟩

theorem omega_moment (k : ℕ) {S : Finset ℕ} {B E : ℝ} {Z : ℕ}
    (hE : 0 ≤ E) (hd : DivBound S B E Z) (s : ℕ → ℕ)
    (hs : ∀ u ∈ S, Squarefree (s u) ∧ s u ∣ u ∧ s u ≤ Z) :
    ∑ u ∈ S, (1 + ((2 : ℝ)^k)⁻¹)^cardFactors (s u) ≤ B * harm k Z + E * Z := by
  calc
    _ ≤ ∑ u ∈ S, ∑ d ∈ Icc 1 Z, if d ∣ u then F k d else 0 := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨hf, hv, hz⟩ := hs u hu
      exact omega_moment_le_indicator k hf hv hz
    _ = ∑ d ∈ Icc 1 Z, ((S.filter (fun u => d ∣ u)).card : ℝ) * F k d := by
      rw [sum_comm]
      exact sum_congr rfl fun d _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ Icc 1 Z, (B * (F k d / d) + E) := by
      apply sum_le_sum
      intro d hd'
      obtain ⟨hd₀, hdZ⟩ := mem_Icc.mp hd'
      calc
        _ ≤ (B / d + E) * F k d :=
          mul_le_mul_of_nonneg_right (hd d hd₀ hdZ) (F_nonneg k d)
        _ = B * (F k d / d) + E * F k d := by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right hE (F_le_one k d))
    _ = B * harm k Z + E * Z := by
      rw [harm, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel, mul_comm (Z : ℝ) E]

end Slim
