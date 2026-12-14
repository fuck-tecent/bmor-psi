import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

private lemma mem_sum3 (A : Finset ℤ) (y : ℤ) :
    y ∈ (Fintype.piFinset (fun _ : Fin 3 => A)).image (fun f : Fin 3 → ℤ => ∑ j, f j) ↔
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = y := by
  simp only [Finset.mem_image, Fintype.mem_piFinset, Fin.sum_univ_three]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f 0, hf 0, f 1, hf 1, f 2, hf 2, rfl⟩
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    refine ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then b else c, ?_, rfl⟩
    intro i; rcases i with ⟨_ | _ | _ | _, hi⟩
    · exact ha
    · exact hb
    · exact hc
    · omega

theorem Conjectures.Goldbach.AcantBasisF09 : (by
  classical
  exact ((Fintype.piFinset (fun _ : Fin 3 => ({-2, 0, 2, 5} : Finset (ℤ)))).image (fun f : Fin 3 → ℤ => ∑ j, f j)) = ({-6, -4, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15} : Finset (ℤ))) := by
  classical
  ext y
  rw [mem_sum3]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    exact (by decide : ∀ x ∈ ({-2, 0, 2, 5} : Finset ℤ), ∀ z ∈ ({-2, 0, 2, 5} : Finset ℤ), ∀ w ∈ ({-2, 0, 2, 5} : Finset ℤ), x + z + w ∈ ({-6, -4, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15} : Finset ℤ)) a ha b hb c hc
  · intro hy
    exact (by decide : ∀ z ∈ ({-6, -4, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15} : Finset ℤ), ∃ x ∈ ({-2, 0, 2, 5} : Finset ℤ), ∃ w ∈ ({-2, 0, 2, 5} : Finset ℤ), ∃ u ∈ ({-2, 0, 2, 5} : Finset ℤ), x + w + u = z) y hy
