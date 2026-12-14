import Mathlib



theorem Conjectures.Goldbach.AcantBasisS02 : (by
  classical
  exact ∀ (A : Finset ℤ) (h : ℕ) (t : ℤ), t ≠ 0 → ((Fintype.piFinset (fun _ : Fin (h) => (A.image (fun x => t*x)))).image (fun f : Fin (h) → ℤ => ∑ j, f j)) = (((Fintype.piFinset (fun _ : Fin (h) => (A))).image (fun f : Fin (h) → ℤ => ∑ j, f j))).image (fun x => t*x)) := by
  classical
  intro A h t ht
  ext n
  constructor
  · intro hn
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hn
    have hh (i : Fin h) : ∃ a ∈ A, t * a = f i :=
      Finset.mem_image.mp (Fintype.mem_piFinset.mp hf i)
    choose g hg he using hh
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr hg, rfl⟩,
      by simp only [Finset.mul_sum, he]⟩
  · intro hn
    obtain ⟨_, hz, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨fun i => t * f i, Fintype.mem_piFinset.mpr
      (fun i => Finset.mem_image.mpr ⟨f i, Fintype.mem_piFinset.mp hf i, rfl⟩), by rw [Finset.mul_sum]⟩
