import Mathlib

theorem Conjectures.Goldbach.R32EnergyCauchy : (by
    classical
    exact ∀ A : Finset ℤ, A.card ^ 2 ≤
      ((Fintype.piFinset (fun _ : Fin 4 => A)).filter
        (fun f : Fin 4 → ℤ => f 0 + f 1 = f 2 + f 3)).card) := by
  intro A
  classical
  -- 每个有序对 (a, b) 都给出一个解 (a, b, a, b)，该映射为单射
  let phi : ℤ × ℤ → (Fin 4 → ℤ) := fun p => ![p.1, p.2, p.1, p.2]
  have hmem : Set.MapsTo phi ↑(A ×ˢ A)
      ↑((Fintype.piFinset (fun _ : Fin 4 => A)).filter
        (fun f : Fin 4 → ℤ => f 0 + f 1 = f 2 + f 3)) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_product] at hp
    obtain ⟨ha, hb⟩ := hp
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [phi, ha, hb]
    · simp [phi]
  have hinj : (↑(A ×ˢ A) : Set (ℤ × ℤ)).InjOn phi := by
    intro p hp q hq hpq
    have e0 : phi p 0 = phi q 0 := by rw [hpq]
    have e1 : phi p 1 = phi q 1 := by rw [hpq]
    simp only [phi, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    exact Prod.ext e0 e1
  have h := Finset.card_le_card_of_injOn phi hmem hinj
  rw [Finset.card_product] at h
  simpa [pow_two] using h
