import Mathlib

theorem Conjectures.Goldbach.AcantBasisS05 : (by
  classical
  exact ∀ (a : ℤ) (h : ℕ),
    ((Fintype.piFinset (fun _ : Fin h => ({a} : Finset ℤ))).image
      (fun f : Fin h → ℤ => ∑ j, f j)) = ({h * a} : Finset ℤ)) := by
  classical
  intro a h
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
    rw [Finset.mem_singleton]
    have hf' : ∀ j : Fin h, f j = a := by
      intro j
      have hj : f j ∈ ({a} : Finset ℤ) :=
        (Fintype.mem_piFinset.mp hf) j
      simpa using hj
    calc
      (∑ j : Fin h, f j) = ∑ _j : Fin h, a := by
        apply Finset.sum_congr rfl
        intro j _
        exact hf' j
      _ = h * a := by simp
  · intro hz
    rw [Finset.mem_singleton] at hz
    subst z
    refine Finset.mem_image.mpr ⟨(fun _ : Fin h => a), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      simp
    · simp
