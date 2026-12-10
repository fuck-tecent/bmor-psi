import Mathlib

theorem Conjectures.Cuts.Refuteadd8edfd3553702090f88f7d : ¬ (by
    classical
    exact ∀ (A B : Set ℕ),
      min 1 (schnirelmannDensity A + schnirelmannDensity B) ≤
        schnirelmannDensity {x : ℕ | ∃ a ∈ A, ∃ b ∈ B, a + b = x}) := by
  classical
  intro h
  let test : (A : Set ℕ) → DecidablePred (fun n : ℕ => n ∈ A) :=
    fun A n => Classical.propDecidable (n ∈ A)
  let d : Set ℕ → ℝ := fun A => @schnirelmannDensity A (test A)
  let s : Set ℕ := {x : ℕ | ∃ a ∈ (Set.univ : Set ℕ), ∃ b ∈ (∅ : Set ℕ), a + b = x}
  have hu : d Set.univ = 1 := by
    exact (@schnirelmannDensity_eq_one_iff_of_zero_mem (Set.univ : Set ℕ) (test Set.univ)
      (by simp)).2 (by simp)
  have he : d ∅ = 0 := by
    exact @schnirelmannDensity_eq_zero_of_one_notMem (∅ : Set ℕ) (test ∅) (by simp)
  have hs : d s = 0 := by
    exact @schnirelmannDensity_eq_zero_of_one_notMem s (test s) (by simp [s])
  have H := h (Set.univ : Set ℕ) (∅ : Set ℕ)
  change min 1 (d Set.univ + d ∅) ≤ d s at H
  rw [hu, he, hs] at H
  norm_num at H
