import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Prod

theorem Conjectures.Goldbach.AcantReprS06 : (by
  classical
  exact ∀ A B C : Finset ℤ, ∀ n : ℤ, ((A ∪ C) ×ˢ B).filter (fun x : ℤ × ℤ => x.1+x.2=n) = (((A ×ˢ B).filter (fun x : ℤ × ℤ => x.1+x.2=n)) ∪ ((C ×ˢ B).filter (fun x : ℤ × ℤ => x.1+x.2=n)))) := by
  intro A B C n
  apply Finset.ext
  rintro ⟨x, y⟩
  constructor
  · intro h
    have hf := Finset.mem_filter.mp h
    have hp := Finset.mem_product.mp hf.1
    have hy := hp.2
    rcases Finset.mem_union.mp hp.1 with hx | hx
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hf.2⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hf.2⟩))
  · intro h
    rcases Finset.mem_union.mp h with hA | hC
    · have hf := Finset.mem_filter.mp hA
      have hp := Finset.mem_product.mp hf.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_union.mpr (Or.inl hp.1), hp.2⟩, hf.2⟩
    · have hf := Finset.mem_filter.mp hC
      have hp := Finset.mem_product.mp hf.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_union.mpr (Or.inr hp.1), hp.2⟩, hf.2⟩
