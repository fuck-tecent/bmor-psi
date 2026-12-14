import Mathlib

theorem Conjectures.Goldbach.AcantBasisS09 : (by
  classical
  exact ∀ (A : Finset ℤ) (h k : ℕ), ((Fintype.piFinset (fun _ : Fin (h*k) => (A))).image (fun f : Fin (h*k) → ℤ => ∑ j, f j)) = ((Fintype.piFinset (fun _ : Fin (h) => (((Fintype.piFinset (fun _ : Fin (k) => (A))).image (fun f : Fin (k) → ℤ => ∑ j, f j))))).image (fun f : Fin (h) → ℤ => ∑ j, f j))) := by
  intro A h k
  ext x
  simp only [Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf_mem, rfl⟩
    refine ⟨fun i => ∑ j : Fin k, f (finProdFinEquiv (i, j)), ?_, ?_⟩
    · intro i
      exact ⟨fun j => f (finProdFinEquiv (i, j)), fun j => hf_mem _, rfl⟩
    · calc ∑ i : Fin h, ∑ j : Fin k, f (finProdFinEquiv (i, j))
          = ∑ p : Fin h × Fin k, f (finProdFinEquiv p) :=
            (Fintype.sum_prod_type (fun p : Fin h × Fin k => f (finProdFinEquiv p))).symm
        _ = ∑ q : Fin (h * k), f q := Fintype.sum_equiv finProdFinEquiv _ f (fun _ => rfl)
  · rintro ⟨g, hg_mem, rfl⟩
    choose u hu_mem hu_sum using hg_mem
    let f : Fin (h * k) → ℤ := fun q => u (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
    refine ⟨f, fun q => hu_mem _ _, ?_⟩
    calc ∑ q : Fin (h * k), f q
        = ∑ p : Fin h × Fin k, f (finProdFinEquiv p) :=
          (Fintype.sum_equiv finProdFinEquiv _ f (fun _ => rfl)).symm
      _ = ∑ p : Fin h × Fin k, u p.1 p.2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp [f]
          rw [Equiv.symm_apply_apply]
      _ = ∑ i : Fin h, ∑ j : Fin k, u i j :=
          Fintype.sum_prod_type (fun p : Fin h × Fin k => u p.1 p.2)
      _ = ∑ i : Fin h, g i := Finset.sum_congr rfl fun i _ => hu_sum i
