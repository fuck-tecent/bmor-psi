import Mathlib

theorem Conjectures.Goldbach.AcantBasisS01 : (by
  classical
  exact ∀ (A : Finset ℤ) (h k : ℕ), ((Fintype.piFinset (fun _ : Fin (h+k) => (A))).image (fun f : Fin (h+k) → ℤ => ∑ j, f j)) = (((((Fintype.piFinset (fun _ : Fin (h) => (A))).image (fun f : Fin (h) → ℤ => ∑ j, f j))) ×ˢ (((Fintype.piFinset (fun _ : Fin (k) => (A))).image (fun f : Fin (k) → ℤ => ∑ j, f j)))).image (fun x : ℤ × ℤ => x.1+x.2))) := by
  classical
  intro A h k
  ext z
  constructor
  · intro hz
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
    have hmem := Fintype.mem_piFinset.mp hf
    let u := fun i : Fin h => f (Fin.castAdd k i)
    let v := fun i : Fin k => f (Fin.natAdd h i)
    apply Finset.mem_image.mpr
    refine ⟨(∑ i, u i, ∑ i, v i), Finset.mem_product.mpr ⟨?_, ?_⟩, (Fin.sum_univ_add f).symm⟩
    · exact Finset.mem_image.mpr ⟨u, Fintype.mem_piFinset.mpr (fun i => hmem _), rfl⟩
    · exact Finset.mem_image.mpr ⟨v, Fintype.mem_piFinset.mpr (fun i => hmem _), rfl⟩
  · intro hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨Fin.append u v, Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using Fintype.mem_piFinset.mp hu j
      · simpa only [Fin.append_right] using Fintype.mem_piFinset.mp hv j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
