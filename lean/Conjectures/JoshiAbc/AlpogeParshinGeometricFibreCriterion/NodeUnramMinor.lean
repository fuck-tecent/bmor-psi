import Mathlib

/-!
# Every square minor of an `(m+1) × (m+2)` matrix lies in the ideal of maximal minors
-/

open Matrix

namespace ParshinFibre.NodeUnram

theorem minor_cols_mem_span {R : Type} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m+1)) (Fin (m+2)) R) (b : Fin (m+1) → Fin (m+2)) :
    (M.submatrix id b).det ∈
      Ideal.span (Set.range fun j : Fin (m+2) => (M.submatrix id j.succAbove).det) := by
  classical
  by_cases hb : Function.Injective b
  · have hcard : ¬ Function.Surjective b := by
      intro hs
      have := Fintype.card_le_of_surjective b hs
      simp at this
    obtain ⟨j, hj⟩ : ∃ j, ∀ i, b i ≠ j := by
      by_contra h
      push Not at h
      exact hcard fun j => by
        obtain ⟨i, hi⟩ := h j
        exact ⟨i, hi⟩
    have hex : ∀ i, ∃ z, j.succAbove z = b i := fun i => Fin.exists_succAbove_eq (hj i)
    choose e he using hex
    have he_inj : Function.Injective e := by
      intro x y hxy
      apply hb
      rw [← he x, ← he y, hxy]
    let τ : Equiv.Perm (Fin (m+1)) :=
      Equiv.ofBijective e (Finite.injective_iff_bijective.mp he_inj)
    have hsub : M.submatrix id b = (M.submatrix id j.succAbove).submatrix id τ := by
      ext r c
      simp [τ, he]
    rw [hsub, det_permute']
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · simp only [Function.Injective, not_forall] at hb
    obtain ⟨x, y, hxy, hne⟩ := hb
    rw [det_zero_of_column_eq hne (fun r => by simp [hxy])]
    exact Ideal.zero_mem _

theorem minor_mem_span {R : Type} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m+1)) (Fin (m+2)) R) (a : Fin (m+1) → Fin (m+1))
    (b : Fin (m+1) → Fin (m+2)) :
    (M.submatrix a b).det ∈
      Ideal.span (Set.range fun j : Fin (m+2) => (M.submatrix id j.succAbove).det) := by
  classical
  by_cases ha : Function.Injective a
  · let σ : Equiv.Perm (Fin (m+1)) := Equiv.ofBijective a (Finite.injective_iff_bijective.mp ha)
    have hsub : M.submatrix a b = (M.submatrix id b).submatrix σ id := by
      ext r c
      simp [σ]
    rw [hsub, det_permute]
    exact Ideal.mul_mem_left _ _ (minor_cols_mem_span M b)
  · simp only [Function.Injective, not_forall] at ha
    obtain ⟨x, y, hxy, hne⟩ := ha
    rw [det_zero_of_row_eq hne (funext fun c => by simp [hxy])]
    exact Ideal.zero_mem _

end ParshinFibre.NodeUnram
