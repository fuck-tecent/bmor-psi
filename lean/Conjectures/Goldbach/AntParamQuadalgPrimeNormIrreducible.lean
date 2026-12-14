import Mathlib

theorem Conjectures.Goldbach.AntParamQuadalgPrimeNormIrreducible : (by
  classical
  exact ∀ (a b : ℤ) (z : QuadraticAlgebra ℤ a b),
    (QuadraticAlgebra.norm z).natAbs.Prime → Irreducible z) := by
  intro a b z hz
  refine ⟨?_, ?_⟩
  · intro hu
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq] at hu
    rw [hu] at hz; exact Nat.not_prime_one hz
  · intro x y hxy
    rw [hxy, map_mul, Int.natAbs_mul] at hz
    rcases (Nat.prime_mul_iff.mp hz) with ⟨_, h⟩ | ⟨_, h⟩
    · right; rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq]; exact h
    · left; rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq]; exact h
