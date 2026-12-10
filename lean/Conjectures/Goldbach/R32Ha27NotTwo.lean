import Mathlib

theorem Conjectures.Goldbach.R32Ha27NotTwo : (by
    classical
    exact ¬ ∃ a b : ℕ, (a = 0 ∨ a.Prime) ∧ (b = 0 ∨ b.Prime) ∧ a + b = 27) := by
  rintro ⟨a, b, ha, hb, hab⟩
  have hcheck : ∀ x ∈ Finset.range 28, ¬ ((x = 0 ∨ x.Prime) ∧ (27 - x = 0 ∨ (27 - x).Prime)) := by
    decide
  have hmem : a ∈ Finset.range 28 := Finset.mem_range.mpr (by omega)
  have hbeq : b = 27 - a := by omega
  subst hbeq
  exact hcheck a hmem ⟨ha, hb⟩
