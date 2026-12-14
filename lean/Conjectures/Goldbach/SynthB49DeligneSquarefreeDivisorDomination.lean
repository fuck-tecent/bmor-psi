import Mathlib


theorem Conjectures.Goldbach.SynthB49DeligneSquarefreeDivisorDomination : (letI := Classical.propDecidable;
∀ (S : Finset ℕ) (f : ℕ → ℝ),
  (∀ p : ℕ, Nat.Prime p → |f p| ≤ 2) →
  (∀ n ∈ S, Squarefree n ∧ 0 < n ∧ |f n| = Finset.prod n.primeFactors (fun p => |f p|)) →
  (∀ n ∈ S, |f n| ≤ (2 : ℝ) ^ n.primeFactors.card) ∧
  ((Finset.sum S (fun n => |f n|)) ^ 2 ≤ (S.card : ℝ) * Finset.sum S (fun n => (4 : ℝ) ^ n.primeFactors.card))) := by
  intro S f hf hS
  have h1 : ∀ n ∈ S, |f n| ≤ (2 : ℝ) ^ n.primeFactors.card := by
    intro n hn
    rw [(hS n hn).2.2]
    calc ∏ p ∈ n.primeFactors, |f p| ≤ ∏ _p ∈ n.primeFactors, (2 : ℝ) := by
          first
            | (gcongr with p hp
               exact hf p (Nat.prime_of_mem_primeFactors hp))
            | (apply Finset.prod_le_prod <;> intro p hp <;>
                first | exact abs_nonneg _ | exact hf p (Nat.prime_of_mem_primeFactors hp))
      _ = 2 ^ n.primeFactors.card := by rw [Finset.prod_const]
  refine ⟨h1, ?_⟩
  calc (∑ n ∈ S, |f n|) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, |f n| ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (S.card : ℝ) * ∑ n ∈ S, (4 : ℝ) ^ n.primeFactors.card := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro n hn
        have h := h1 n hn
        have e : (4 : ℝ) ^ n.primeFactors.card = ((2 : ℝ) ^ n.primeFactors.card) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [e]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
