import Mathlib

theorem Conjectures.Goldbach.AcantEnergyS03 : (by
  classical
  exact ∀ (A : Finset ℤ) (t : ℤ), t ≠ 0 → ((Fintype.piFinset (fun _ : Fin 4 => (A.image (fun x => t*x)))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card = ((Fintype.piFinset (fun _ : Fin 4 => (A))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card) := by
  classical
  intro A t ht
  symm
  let f : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun x i => t*x i
  refine Finset.card_nbij f ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, hs⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    apply Finset.mem_coe.mpr
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_), ?_⟩
    · exact Finset.mem_image.mpr ⟨x i, Fintype.mem_piFinset.mp hx i, rfl⟩
    · change t*x 0 + t*x 1 = t*x 2 + t*x 3
      rw [← mul_add, ← mul_add, hs]
  · intro x _ y _ h
    funext i
    exact mul_left_cancel₀ ht (congrFun h i)
  · intro x hx
    obtain ⟨hx, hs⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have pre (i : Fin 4) : ∃ a ∈ A, t*a = x i :=
      Finset.mem_image.mp (Fintype.mem_piFinset.mp hx i)
    let g : Fin 4 → ℤ := fun i => Classical.choose (pre i)
    have hg (i : Fin 4) : g i ∈ A ∧ t*g i = x i :=
      Classical.choose_spec (pre i)
    refine ⟨g, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => (hg i).1), ?_⟩),
      funext (fun i => (hg i).2)⟩
    apply mul_left_cancel₀ ht
    simpa only [mul_add, (hg 0).2, (hg 1).2, (hg 2).2, (hg 3).2] using hs
