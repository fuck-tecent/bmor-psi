import Mathlib

theorem Conjectures.Goldbach.AcantEnergyG3 : (by
  classical
  exact ∀ (A : Finset ℤ) (t : ℤ), ((Fintype.piFinset (fun _ : Fin 4 => (A.image (fun x => x+t)))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card = ((Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card) := by
  intro A t
  rw [← Finset.card_image_of_injective
    ((Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3))
    (f := fun f : Fin 4 → ℤ => fun i => f i + t)
    (by
      intro f g h
      funext i
      have := congrFun h i
      simpa using this)]
  congr 1
  ext g
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image]
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨fun i => g i - t, ⟨fun i => ?_, ?_⟩, ?_⟩
    · obtain ⟨a, ha, hai⟩ := hg i
      show g i - t ∈ A
      rw [← hai]
      simpa using ha
    · show g 0 - t + (g 1 - t) = g 2 - t + (g 3 - t)
      linarith
    · funext i
      simp
  · rintro ⟨f, ⟨hf, h⟩, rfl⟩
    refine ⟨fun i => ⟨f i, hf i, rfl⟩, ?_⟩
    show f 0 + t + (f 1 + t) = f 2 + t + (f 3 + t)
    linarith
