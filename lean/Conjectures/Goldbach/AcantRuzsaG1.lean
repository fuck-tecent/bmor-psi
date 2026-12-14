import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

open scoped Pointwise

private lemma sumset_eq_add (X Y : Finset ℤ) :
    ((X ×ˢ Y).image (fun x : ℤ × ℤ => x.1 + x.2)) = X + Y := by
  ext z
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_add]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩
    exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨(a, b), ⟨ha, hb⟩, h⟩

theorem Conjectures.Goldbach.AcantRuzsaG1 : (by
  classical
  exact ∀ A B C : Finset ℤ, C.card * (((A ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)).card) ≤ (((A ×ˢ C).image (fun x : ℤ × ℤ => x.1+x.2)).card) * (((B ×ˢ C).image (fun x : ℤ × ℤ => x.1+x.2)).card)) := by
  classical
  intro A B C
  have h := Finset.ruzsa_triangle_inequality_add_add_add A C B
  rw [sumset_eq_add, sumset_eq_add, sumset_eq_add, add_comm B C, mul_comm]
  exact h
