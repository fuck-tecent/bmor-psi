import Mathlib

theorem Conjectures.Goldbach.ExploreRankinSaddlePointFiniteCountBound : (letI := Classical.propDecidable;
∀ (S : Finset ℕ) (x σ : ℝ), 0 < x → 0 < σ → (∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ x) → (S.card : ℝ) ≤ x ^ σ * Finset.sum S (fun n => (n : ℝ) ^ (-σ)) ∧ (∀ B : ℝ, 0 < B → 1 < x → 2 * Real.sqrt (B * Real.log x) ≤ σ * Real.log x + B / σ)) := by
  intro S x σ hx hσ hS
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨h1, h2⟩ := hS n hn
    have hn0 : (0:ℝ) < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < (n:ℝ) ^ σ := Real.rpow_pos_of_pos hn0 σ
    have hle : (n:ℝ) ^ σ ≤ x ^ σ := Real.rpow_le_rpow hn0.le h2 hσ.le
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, one_le_div hpos]
    exact hle
  · intro B hB hx1
    have hL : 0 < Real.log x := Real.log_pos hx1
    have hsB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
    have hsL : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt hL.le
    have key : 0 ≤ (σ * Real.sqrt (Real.log x) - Real.sqrt B) ^ 2 := sq_nonneg _
    have e : (σ * Real.sqrt (Real.log x) - Real.sqrt B) ^ 2
        = σ ^ 2 * Real.log x - 2 * σ * (Real.sqrt B * Real.sqrt (Real.log x)) + B := by
      rw [sub_sq, mul_pow, hsL, hsB]; ring
    rw [Real.sqrt_mul hB.le, add_div' _ _ _ hσ.ne', le_div_iff₀ hσ]
    nlinarith [key, e]
