import Mathlib

theorem Conjectures.Goldbach.ExploreB48GaussSumPrimeMajorArcDamping : (letI := Classical.propDecidable;
∀ (p : ℕ) (tau_norm : ℝ),
  Nat.Prime p → 3 ≤ p → tau_norm = Real.sqrt (p : ℝ) →
  (tau_norm / (Nat.totient p : ℝ) = Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) ∧
  (tau_norm / (Nat.totient p : ℝ) ≤ 3 / (2 * Real.sqrt (p : ℝ))) ∧
  ((tau_norm / (Nat.totient p : ℝ)) ^ 2 ≤ 9 / (4 * (p : ℝ)))) := by
  intro p t hp h ht
  subst t
  rw [Nat.totient_prime hp, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast h
  have hpos : 0 < (p:ℝ) - 1 := by linarith
  have hs : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.2 (by linarith)
  have he := Real.sq_sqrt (show 0 ≤ (p:ℝ) by linarith)
  refine ⟨rfl, (div_le_div_iff₀ hpos (by positivity)).2 ?_, ?_⟩
  · nlinarith
  · rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (by positivity)).2
    rw [he]
    nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-3 by linarith) (show 0 ≤ 5*(p:ℝ)-3 by linarith)]
