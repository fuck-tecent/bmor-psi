import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.Gs01UnionStarts : (by
  classical
  exact
    ∀ T : Finset (ℕ × ℕ),
      let U := fun T : Finset (ℕ × ℕ) => T.biUnion (fun z => Finset.Ico z.1 z.2)
      let R := fun A : Finset ℕ => A.filter (fun x => x = 0 ∨ x-1 ∉ A)
      R (U T) ⊆ T.image Prod.fst) := by
  classical
  intro T U R x hx
  obtain ⟨hmem, hstart⟩ := Finset.mem_filter.mp hx
  obtain ⟨z, hz, hcover⟩ := Finset.mem_biUnion.mp hmem
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hcover
  refine Finset.mem_image.mpr ⟨z, hz, ?_⟩
  rcases hstart with hzero | hprev
  · omega
  · by_contra hne
    apply hprev
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
