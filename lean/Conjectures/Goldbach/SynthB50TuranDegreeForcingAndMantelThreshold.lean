import Mathlib

theorem Conjectures.Goldbach.SynthB50TuranDegreeForcingAndMantelThreshold : (letI := Classical.propDecidable;
∀ (V : Finset ℕ) (deg : ℕ → ℝ) (r : ℕ) (e : ℝ),
  V.Nonempty → 2 ≤ r →
  (2 * e = Finset.sum V (fun v => deg v)) →
  ((1 : ℝ) / 2 - (1 - (1 : ℝ) / (r : ℝ)) / 2 = 1 / (2 * (r : ℝ))) ∧
  ((∀ v ∈ V, (1 - (1 : ℝ) / (r : ℝ)) * (V.card : ℝ) < deg v) →
    (1 - (1 : ℝ) / (r : ℝ)) * (V.card : ℝ) ^ 2 / 2 < e) ∧
  ((∀ v ∈ V, (V.card : ℝ) / 2 < deg v) → (V.card : ℝ) ^ 2 / 4 < e)) := by
  intro V deg r e hV _ hsum
  refine ⟨?_, ?_, ?_⟩
  · ring
  · intro h
    have h1 := Finset.sum_lt_sum_of_nonempty hV h
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have e1 : (1 - (1 : ℝ) / (r : ℝ)) * (V.card : ℝ) ^ 2 / 2 =
        ((V.card : ℝ) * ((1 - (1 : ℝ) / (r : ℝ)) * (V.card : ℝ))) / 2 := by ring
    rw [e1]
    linarith
  · intro h
    have h1 := Finset.sum_lt_sum_of_nonempty hV h
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have e1 : (V.card : ℝ) ^ 2 / 4 = ((V.card : ℝ) * ((V.card : ℝ) / 2)) / 2 := by ring
    rw [e1]
    linarith
