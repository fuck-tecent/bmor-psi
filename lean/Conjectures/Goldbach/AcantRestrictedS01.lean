import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedS01 : (by
  classical
  exact ∀ A B : Finset ℤ, Disjoint A B → ((((A) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2))) := by
  classical
  intro A B h
  have hf : ((A ×ˢ B).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)) = A ×ˢ B := by
    apply Finset.filter_true_of_mem
    intro x hx he
    have hm := Finset.mem_product.mp hx
    exact (Finset.disjoint_left.mp h) hm.1 (by simpa only [he] using hm.2)
  rw [hf]
