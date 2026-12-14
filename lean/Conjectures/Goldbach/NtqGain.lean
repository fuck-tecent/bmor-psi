import Mathlib

theorem Conjectures.Goldbach.NtqGain : (by
  classical
  exact
    let W := fun (t : ℕ) (u : ℝ) => (1-(t:ℝ))*u^2
    ∀ (s : Finset ℕ) (t : ℕ → ℕ) (u v : ℕ → ℝ),
    let S := fun r : ℝ => ∑ i ∈ s, W (t i) (u i + r*v i)
    let B := ∑ i ∈ s, (1-(t i:ℝ))*u i*v i
    let C := ∑ i ∈ s, ((t i:ℝ)-1)*(v i)^2
    0 < C → S (B/C) = S 0 + B^2/C ∧ ∀ r : ℝ, S r ≤ S (B/C)) := by
  intro W s t u v S B C h
  have expand (r : ℝ) : S r = S 0 + (2*r)*B - r^2*C := by
    unfold S B C
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [W]
    ring
  have gain : S (B/C) = S 0 + B^2/C := by
    rw [expand]
    field_simp
    <;> ring
  refine ⟨gain, fun r => ?_⟩
  rw [gain, expand]
  field_simp
  nlinarith only [sq_nonneg (B-r*C)]
