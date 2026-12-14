import Mathlib

theorem Conjectures.Goldbach.ExploreBrunTitchmarshSumOverModuliReciprocalTotient : (letI := Classical.propDecidable;
∀ (Q : Finset ℕ) (f : ℕ → ℝ) (C x δ : ℝ), 0 < C → 1 < x → 0 < δ → (∀ q ∈ Q, 1 ≤ q) → (∀ q ∈ Q, f q ≤ C * x / ((Nat.totient q : ℝ) * Real.log x)) → Finset.sum Q f ≤ (C * x / Real.log x) * Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) ∧ Finset.sum Q (fun q => 1 / (q : ℝ)) ≤ Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) ∧ ((∀ q ∈ Q, δ * (q : ℝ) ≤ (Nat.totient q : ℝ)) → Finset.sum Q f ≤ (C * x / (δ * Real.log x)) * Finset.sum Q (fun q => 1 / (q : ℝ)))) := by
  intro Q f C x δ hC hx hδ hQ hf
  have hL : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  have hCx : 0 ≤ C * x := by positivity
  have hφpos : ∀ q ∈ Q, (0 : ℝ) < (Nat.totient q : ℝ) := by
    intro q hq
    have h1 := hQ q hq
    have h2 : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    exact_mod_cast h2
  have hφle : ∀ q ∈ Q, (Nat.totient q : ℝ) ≤ (q : ℝ) := by
    intro q hq
    exact_mod_cast Nat.totient_le q
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hp := hφpos q hq
    have e : C * x / ((Nat.totient q : ℝ) * Real.log x) = C * x / Real.log x * (1 / (Nat.totient q : ℝ)) := by
      ring
    rw [← e]
    exact hf q hq
  · apply Finset.sum_le_sum
    intro q hq
    exact one_div_le_one_div_of_le (hφpos q hq) (hφle q hq)
  · intro hδq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hp := hφpos q hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQ q hq
    have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
    have e : C * x / (δ * Real.log x) * (1 / (q : ℝ)) = C * x / (δ * (q : ℝ) * Real.log x) := by
      ring
    rw [e]
    refine le_trans (hf q hq) ?_
    apply div_le_div_of_nonneg_left hCx (by positivity)
    exact mul_le_mul_of_nonneg_right (hδq q hq) hL.le
