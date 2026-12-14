import Mathlib

theorem Conjectures.Goldbach.AcantBasisG4 : (by
  classical
  exact ∀ (A B : Finset ℤ) (n : ℤ), (((A ×ˢ B).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card ≤ A.card) ∧ (((A ×ˢ B).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card ≤ B.card)) := by
  intro A B n
  constructor
  · refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    · intro x hx y hy h
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact Prod.ext h (by omega)
  · refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro x hx
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
    · intro x hx y hy h
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact Prod.ext (by omega) h
