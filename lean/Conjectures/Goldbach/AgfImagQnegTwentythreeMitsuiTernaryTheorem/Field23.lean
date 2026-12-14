import Mathlib

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

noncomputable section
namespace D23

open NumberField

abbrev R := QuadraticAlgebra ℤ (-6) 1
abbrev K := QuadraticAlgebra ℚ ((-6 : ℤ) : ℚ) ((1 : ℤ) : ℚ)

instance noRatRoot : Fact (∀ r : ℚ, r ^ 2 ≠ ((-6 : ℤ) : ℚ) + ((1 : ℤ) : ℚ) * r) := by
  constructor
  intro r h
  norm_num at h
  nlinarith [sq_nonneg (2*r - 1)]

instance nf : NumberField K where

theorem rankTwo : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _

theorem omega_eq : (QuadraticAlgebra.omega : K)^2 = -6 + QuadraticAlgebra.omega := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  norm_num

instance tc : IsTotallyComplex K where
  isComplex v := by
    refine InfinitePlace.not_isReal_iff_isComplex.mp (fun hv => ?_)
    let f := InfinitePlace.embedding_of_isReal hv
    have h := congrArg f omega_eq
    simp only [map_pow, map_add, map_neg, map_ofNat] at h
    nlinarith [sq_nonneg (2 * f QuadraticAlgebra.omega - 1)]

theorem discFund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-6 : ℤ) 1) := by
  rw [QuadraticAlgebra.discr_def, Int.isFundamentalDiscr_iff_squarefree]
  left
  norm_num
  exact (by decide : Prime (-23 : ℤ)).squarefree

def intEquiv : R ≃+* 𝓞 K :=
  (QuadraticAlgebra.Int.algEquivIntegralClosure discFund).toRingEquiv

@[simp] theorem intEquiv_coe (z : R) :
    (intEquiv z : K) = algebraMap R K z :=
  QuadraticAlgebra.Int.coe_algEquivIntegralClosure_apply discFund z

end D23
