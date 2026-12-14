import Mathlib

theorem Conjectures.Goldbach.AcantPrimesS08 : (by
  classical
  exact ∀ n : ℕ, Even n → (((∃ p : ℕ, p.Prime ∧ p+p=n)) ↔ (n/2).Prime)) := by
  intro n hn
  obtain ⟨k,rfl⟩ := hn
  constructor
  · rintro ⟨p,hp,h⟩
    convert hp using 1 <;> omega
  · intro hp
    refine ⟨k,?_,rfl⟩
    convert hp using 1 <;> omega
