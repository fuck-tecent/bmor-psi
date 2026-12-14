import Mathlib

open Polynomial


theorem Conjectures.Goldbach.Liouville1844AlgebraicIrrationalityExponent : (letI := Classical.propDecidable;
∀ (P : Polynomial ℤ), Irreducible P → 2 ≤ P.natDegree →
  ∀ (α : ℝ), Polynomial.aeval α P = 0 →
    ∃ (c : ℝ), 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
      c / (q : ℝ) ^ P.natDegree ≤ |α - (p : ℝ) / (q : ℝ)|) := by
  classical
  intro P hP hd α hα
  let Q := P.map (algebraMap ℤ ℚ)
  have hirr : Irreducible Q :=
    ((hP.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hP
  have hdeg : Q.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective
    (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ)) _
  have ha : Irrational α := by
    rintro ⟨x,rfl⟩
    apply hirr.not_isRoot_of_natDegree_ne_one (by omega) (x := x)
    apply Polynomial.isRoot_of_aeval_algebraMap_eq_zero (S := ℝ)
    rw [show algebraMap ℚ ℝ x = (x : ℝ) from rfl]
    change Polynomial.aeval (x : ℝ) (P.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap]
    exact hα
  have hroot : (P.map (algebraMap ℤ ℝ)).eval α = 0 := by
    rwa [Polynomial.eval_map_algebraMap]
  obtain ⟨A,hA,h⟩ := Liouville.exists_pos_real_of_irrational_root ha hP.ne_zero hroot
  refine ⟨1/A,by positivity,?_⟩
  intro p q hq
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  push_cast
  apply (div_le_iff₀ (by positivity)).mpr
  apply (div_le_iff₀ hA).mpr
  calc
    1 ≤ _ := h p b
    _ = _ := by ring
