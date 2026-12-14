import Mathlib

/-
Acant bases, statement 02.

Translating the targets and the first summand set by the same shift carries
every covering over: a representation `x = a + b` becomes `x + t = (a + t) + b`.
-/

theorem Conjectures.Goldbach.AcantBasesS02 : (by
  classical
  exact ∀ (A B T : Finset ℤ) (t : ℤ), T ⊆ (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)) → T.image (fun x => x+t) ⊆ ((A.image (fun x => x+t)) ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)) := by
  intro A B T t hT y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨a, b⟩, hab, hsum⟩ := Finset.mem_image.mp (hT hx)
  refine Finset.mem_image.mpr ⟨(a + t, b), ?_, ?_⟩
  · simp only [Finset.mem_product] at hab ⊢
    exact ⟨Finset.mem_image.mpr ⟨a, hab.1, rfl⟩, hab.2⟩
  · rw [← hsum]
    ring
