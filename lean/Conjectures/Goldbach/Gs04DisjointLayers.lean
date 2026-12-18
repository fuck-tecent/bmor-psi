import Mathlib

theorem Conjectures.Goldbach.Gs04DisjointLayers : (by
  classical
  exact
    let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
    ∀ (A B : Finset ℕ) (b : ℕ), C A → C B → 0<b → b≤1+(∑ a ∈ A,a) →
      Disjoint A (B.image (fun x => b*x)) → C (A ∪ B.image (fun x => b*x))) := by
  classical
  intro C A B b hA hB hb hbound hd t ht
  have scale (U : Finset ℕ) :
      (∑ x ∈ U.image (fun x => b*x), x) = b * ∑ x ∈ U, x := by
    rw [Finset.sum_image, Finset.mul_sum]
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hb h
  rw [Finset.sum_union hd, scale] at ht
  obtain ⟨q, hq, hlow, hhigh⟩ :
      ∃ q : ℕ, q ≤ ∑ x ∈ B, x ∧ b*q ≤ t ∧ t - b*q ≤ ∑ x ∈ A, x := by
    by_cases h : t / b ≤ ∑ x ∈ B, x
    · refine ⟨t / b, h, Nat.mul_div_le t b, ?_⟩
      have hdiv := Nat.mod_add_div t b
      have := Nat.mod_lt t hb
      omega
    · refine ⟨_, le_rfl, ?_, by omega⟩
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hb).mp (le_of_not_ge h)
  obtain ⟨S, hs, es⟩ := hA _ hhigh
  obtain ⟨T, ht', et⟩ := hB _ hq
  have hi := Finset.image_subset_image (f := fun x => b*x) ht'
  refine ⟨S ∪ T.image (fun x => b*x), Finset.union_subset_union hs hi, ?_⟩
  rw [Finset.sum_union (hd.mono hs hi), es, scale, et, Nat.sub_add_cancel hlow]
