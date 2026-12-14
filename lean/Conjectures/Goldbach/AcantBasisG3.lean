import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AcantBasisG3 : (by
  classical
  exact ∀ (A : Finset ℤ) (h : ℕ) (t : ℤ), ((Fintype.piFinset (fun _ : Fin h => (A.image (fun x => x+t)))).image (fun f : Fin h → ℤ => ∑ i, f i)) = (((Fintype.piFinset (fun _ : Fin h => A)).image (fun f : Fin h → ℤ => ∑ i, f i)).image (fun x => x+(h:ℤ)*t))) := by
  classical
  intro A h t
  ext y
  simp only [Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf, rfl⟩
    choose g hg using hf
    refine ⟨∑ i : Fin h, g i, ⟨g, fun i => (hg i).1, rfl⟩, ?_⟩
    have hsum : ∑ i : Fin h, f i = (∑ i : Fin h, g i) + (h : ℤ) * t := by
      calc ∑ i : Fin h, f i
          = ∑ i : Fin h, (g i + t) := Finset.sum_congr rfl (fun i _ => (hg i).2.symm)
        _ = (∑ i : Fin h, g i) + ∑ _i : Fin h, t := Finset.sum_add_distrib
        _ = (∑ i : Fin h, g i) + (h : ℤ) * t := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hsum.symm
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨fun i => g i + t, fun i => ⟨g i, hg i, rfl⟩, ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
