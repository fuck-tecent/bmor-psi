import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

private lemma mem_sum2 (A : Finset ℤ) (y : ℤ) :
    y ∈ (Fintype.piFinset (fun _ : Fin 2 => A)).image (fun f : Fin 2 → ℤ => ∑ j, f j) ↔
      ∃ a ∈ A, ∃ b ∈ A, a + b = y := by
  simp only [Finset.mem_image, Fintype.mem_piFinset, Fin.sum_univ_two]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f 0, hf 0, f 1, hf 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨fun i => if i.1 = 0 then a else b, ?_, rfl⟩
    intro i; rcases i with ⟨_ | _, _⟩
    · exact ha
    · exact hb

theorem Conjectures.Goldbach.AcantBasisF07 : (by
  classical
  exact ((Fintype.piFinset (fun _ : Fin 2 => ({-3, -1, 2} : Finset (ℤ)))).image (fun f : Fin 2 → ℤ => ∑ j, f j)) = ({-6, -4, -2, -1, 1, 4} : Finset (ℤ))) := by
  classical
  ext y
  rw [mem_sum2]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (by decide : ∀ x ∈ ({-3, -1, 2} : Finset ℤ), ∀ z ∈ ({-3, -1, 2} : Finset ℤ), x + z ∈ ({-6, -4, -2, -1, 1, 4} : Finset ℤ)) a ha b hb
  · intro hy
    exact (by decide : ∀ z ∈ ({-6, -4, -2, -1, 1, 4} : Finset ℤ), ∃ x ∈ ({-3, -1, 2} : Finset ℤ), ∃ w ∈ ({-3, -1, 2} : Finset ℤ), x + w = z) y hy
