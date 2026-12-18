import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs

theorem Conjectures.Goldbach.Gs05MaxGluing : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ n : ℕ, ∀ h : ℕ → ℝ, (∀ i < n, h i ∈ Set.Icc (0:ℝ) 2) → ∀ u : ℕ → ℝ, (∀ i < n, u i ∈ Set.Icc (0:ℝ) 1) → ∀ v : ℕ → ℝ, (∀ i < n, v i ∈ Set.Icc (0:ℝ) 1) → (∀ i < n, 0 ≤ D (h i) (u i) (u ((i+30) % n)) (u ((i+n-30) % n))) → (∀ i < n, 0 ≤ D (h i) (v i) (v ((i+30) % n)) (v ((i+n-30) % n))) → let w := fun i => max (u i) (v i); (∀ i < n, 0 ≤ D (h i) (w i) (w ((i+30) % n)) (w ((i+n-30) % n)))) := by
  intro D n h _ u _ v _ hu hv w i hi
  unfold w
  cases le_total (u i) (v i) with
  | inl e =>
    rw [max_eq_right e]
    exact (hv i hi).trans (sub_le_sub (add_le_add
      (add_le_add (le_max_right _ _) (le_max_right _ _)) le_rfl) le_rfl)
  | inr e =>
    rw [max_eq_left e]
    exact (hu i hi).trans (sub_le_sub (add_le_add
      (add_le_add (le_max_left _ _) (le_max_left _ _)) le_rfl) le_rfl)
