import Mathlib

theorem Conjectures.Goldbach.Gs05BoundedOrbitLimit : (by
  classical
  exact
    ∀ f : ℕ → ℝ, Monotone f → (∀ j, f j ∈ Set.Icc (0:ℝ) 1) → ∃ x ∈ Set.Icc (f 0) 1, Filter.Tendsto f Filter.atTop (nhds x)) := by
  intro f hf h
  have hb : BddAbove (Set.range f) := ⟨1, by
    rintro _ ⟨j, rfl⟩
    exact (h j).2⟩
  exact ⟨⨆ j, f j, ⟨le_ciSup hb 0, ciSup_le fun j => (h j).2⟩,
    tendsto_atTop_ciSup hf hb⟩
