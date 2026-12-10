import Mathlib

namespace Conjectures.Goldbach.Ruzsa1996TriangleInequalitySumsetsAux

open scoped Pointwise

theorem main (inst : DecidableEq ℤ) (A B C : Finset ℤ) :
    A.card * (@Finset.image _ _ inst (fun x : ℤ × ℤ => x.1 - x.2) (B.product C)).card ≤
      (@Finset.image _ _ inst (fun x : ℤ × ℤ => x.1 - x.2) (A.product B)).card *
      (@Finset.image _ _ inst (fun x : ℤ × ℤ => x.1 - x.2) (A.product C)).card := by
  have e : ∀ X Y : Finset ℤ,
      @Finset.image _ _ inst (fun x : ℤ × ℤ => x.1 - x.2) (X.product Y) = X - Y := by
    intro X Y
    rw [← Finset.image_sub_product]
    congr
  rw [e, e, e]
  have h := Finset.ruzsa_triangle_inequality_sub_sub_sub B A C
  have h1 : (B - A).card = (A - B).card := by
    rw [← Finset.card_neg, neg_sub]
  have h2 : (C - A).card = (A - C).card := by
    rw [← Finset.card_neg, neg_sub]
  rw [h1, h2, mul_comm] at h
  exact h

end Conjectures.Goldbach.Ruzsa1996TriangleInequalitySumsetsAux

theorem Conjectures.Goldbach.Ruzsa1996TriangleInequalitySumsets : (letI := Classical.propDecidable;
∀ A B C : Finset ℤ,
  A.card * ((B.product C).image (fun x : ℤ × ℤ => x.1 - x.2)).card ≤
    ((A.product B).image (fun x : ℤ × ℤ => x.1 - x.2)).card *
    ((A.product C).image (fun x : ℤ × ℤ => x.1 - x.2)).card) := by
  intro A B C
  exact Conjectures.Goldbach.Ruzsa1996TriangleInequalitySumsetsAux.main _ A B C
