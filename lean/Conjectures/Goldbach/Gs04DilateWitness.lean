import Mathlib

theorem Conjectures.Goldbach.Gs04DilateWitness : (by
  classical
  exact
    ∀ (A : Finset ℕ) (b t : ℕ), 0 < b →
      ((∃ S : Finset ℕ, S ⊆ A.image (fun x => b*x) ∧ (∑ x ∈ S, x)=t) ↔
        ∃ U : Finset ℕ, U ⊆ A ∧ b*(∑ x ∈ U, x)=t)) := by
  intro A b t hb
  have inj : Function.Injective (fun x : ℕ => b*x) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left hb h
  have hs (U : Finset ℕ) :
      (∑ x ∈ U.image (fun x => b*x), x) = b*(∑ x ∈ U, x) := by
    rw [Finset.sum_image inj.injOn, Finset.mul_sum]
  constructor
  · rintro ⟨S, hS, ht⟩
    let U := A.filter (fun x => b*x ∈ S)
    have he : U.image (fun x => b*x) = S := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hS hy)
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hy⟩, rfl⟩
    refine ⟨U, Finset.filter_subset _ _, ?_⟩
    rw [← hs U, he, ht]
  · rintro ⟨U, hU, ht⟩
    exact ⟨_, Finset.image_mono (fun x => b*x) hU, (hs U).trans ht⟩
