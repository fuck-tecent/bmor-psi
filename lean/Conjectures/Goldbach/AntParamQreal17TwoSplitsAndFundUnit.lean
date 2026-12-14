import Mathlib

namespace Q17Aux

abbrev K := QuadraticAlgebra ℤ 4 1

private lemma norm_three_two : QuadraticAlgebra.norm (⟨3, 2⟩ : K) = -1 := by
  rw [QuadraticAlgebra.norm_def]
  norm_num

private lemma norm_one_one : QuadraticAlgebra.norm (⟨1, 1⟩ : K) = -2 := by
  rw [QuadraticAlgebra.norm_def]
  norm_num

private lemma norm_two_neg_one : QuadraticAlgebra.norm (⟨2, -1⟩ : K) = -2 := by
  rw [QuadraticAlgebra.norm_def]
  norm_num

private lemma isUnit_of_norm_natAbs_eq_one {z : K} (h : z.norm.natAbs = 1) : IsUnit z := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  exact Int.isUnit_iff_natAbs_eq.mpr h

private lemma irreducible_of_prime_norm (z : K) (h : z.norm.natAbs.Prime) : Irreducible z := by
  refine ⟨?_, ?_⟩
  · intro hz
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit] at hz
    have h1 : z.norm.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hz
    exact h.ne_one h1
  · intro a b hab
    have hnorm : a.norm * b.norm = z.norm := by
      rw [hab]
      exact (map_mul QuadraticAlgebra.norm a b).symm
    have h2 : a.norm.natAbs * b.norm.natAbs = z.norm.natAbs := by
      rw [← hnorm, Int.natAbs_mul]
    have hdvd : a.norm.natAbs ∣ z.norm.natAbs := ⟨b.norm.natAbs, h2.symm⟩
    rcases h.eq_one_or_self_of_dvd (a.norm.natAbs) hdvd with h1 | hp
    · exact Or.inl (isUnit_of_norm_natAbs_eq_one h1)
    · right
      have hb : b.norm.natAbs = 1 := by
        rw [hp] at h2
        exact Nat.eq_of_mul_eq_mul_left (Nat.Prime.pos h) (by rw [h2, mul_one])
      exact isUnit_of_norm_natAbs_eq_one hb

end Q17Aux

theorem Conjectures.Goldbach.AntParamQreal17TwoSplitsAndFundUnit : (by
  classical
  exact IsUnit (⟨3, 2⟩ : QuadraticAlgebra ℤ 4 1) ∧
    QuadraticAlgebra.norm (⟨3, 2⟩ : QuadraticAlgebra ℤ 4 1) = -1 ∧
    ((⟨2, 0⟩ : QuadraticAlgebra ℤ 4 1) = -(⟨1, 1⟩ * ⟨2, -1⟩)) ∧
    Irreducible (⟨1, 1⟩ : QuadraticAlgebra ℤ 4 1) ∧
    Irreducible (⟨2, -1⟩ : QuadraticAlgebra ℤ 4 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Q17Aux.isUnit_of_norm_natAbs_eq_one (by rw [Q17Aux.norm_three_two]; decide)
  · exact Q17Aux.norm_three_two
  · decide
  · exact Q17Aux.irreducible_of_prime_norm _ (by rw [Q17Aux.norm_one_one]; decide)
  · exact Q17Aux.irreducible_of_prime_norm _ (by rw [Q17Aux.norm_two_neg_one]; decide)