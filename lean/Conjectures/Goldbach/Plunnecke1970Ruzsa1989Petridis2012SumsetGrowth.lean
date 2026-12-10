import Mathlib

open scoped Pointwise

theorem Conjectures.Goldbach.Plunnecke1970Ruzsa1989Petridis2012SumsetGrowth : (letI := Classical.propDecidable;
∀ A B : Finset ℤ, A.Nonempty → B.Nonempty →
  ∀ K : ℝ, 0 < K →
    (((A.product B).image (fun x : ℤ × ℤ => x.1 + x.2)).card : ℝ) ≤ K * (A.card : ℝ) →
    (((B.product B).image (fun x : ℤ × ℤ => x.1 + x.2)).card : ℝ) ≤ (K ^ 2) * (A.card : ℝ) ∧
    (((B.product B).image (fun x : ℤ × ℤ => x.1 - x.2)).card : ℝ) ≤ (K ^ 2) * (A.card : ℝ)) := by
  classical
  letI := Classical.propDecidable
  intro A B hA _ K hK h
  have addImage (U V : Finset ℤ) :
      (U.product V).image (fun x => x.1 + x.2) = U + V := by
    ext x
    simp only [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨⟨a,b⟩, hab, rfl⟩
      exact ⟨a,(Finset.mem_product.mp hab).1,b,(Finset.mem_product.mp hab).2,rfl⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  have subImage : (B.product B).image (fun x => x.1 - x.2) = B - B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sub]
    constructor
    · rintro ⟨⟨a,b⟩, hab, rfl⟩
      exact ⟨a,(Finset.mem_product.mp hab).1,b,(Finset.mem_product.mp hab).2,rfl⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  rw [addImage] at h
  rw [addImage, subImage]
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have bound (s : Finset ℤ) (hs : s.card * A.card ≤ (A + B).card * (A + B).card) :
      (s.card : ℝ) ≤ K ^ 2 * A.card := by
    have hreal : (s.card : ℝ) * A.card ≤ ((A+B).card : ℝ) * (A+B).card := by exact_mod_cast hs
    have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ (A+B).card) h
    apply le_of_mul_le_mul_right _ hpos
    nlinarith [hreal.trans hsq]
  constructor
  · apply bound (B+B)
    simpa only [add_comm B A] using Finset.ruzsa_triangle_inequality_add_add_add B A B
  · apply bound (B-B)
    simpa only [add_comm B A] using Finset.ruzsa_triangle_inequality_sub_add_add B A B
