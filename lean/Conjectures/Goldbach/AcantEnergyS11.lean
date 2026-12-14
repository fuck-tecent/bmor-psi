import Mathlib

theorem Conjectures.Goldbach.AcantEnergyS11 : (by
  classical
  exact ∀ A : Finset ℤ, 0 < ((Fintype.piFinset (fun _ : Fin 4 => (A))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card ↔ A.Nonempty) := by
  classical
  intro A
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Finset.card_pos.mp h
    exact ⟨f 0, Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 0⟩
  · rintro ⟨a, ha⟩
    have hm : (![a, a, a, a] : Fin 4 → ℤ) ∈ (Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun f => f 0 + f 1 = f 2 + f 3) := by
      rw [Finset.mem_filter]
      exact ⟨Fintype.mem_piFinset.mpr (fun i => by fin_cases i <;> simpa using ha), by simp⟩
    exact Finset.card_pos.mpr ⟨_, hm⟩
