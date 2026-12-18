import Mathlib

theorem Conjectures.EhMomentFrontier.EhFiniteMaxPower : (by
  classical
  exact ∀ {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (p : ℝ),
  (∀ i ∈ s, 0 ≤ f i) → (s.sup' hs f)^p ≤ ∑ i ∈ s, f i^p) := by
  classical
  intro ι s hs f p hnn
  obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hsup]
  exact Finset.single_le_sum (fun j hj => Real.rpow_nonneg (hnn j hj) p) hi
