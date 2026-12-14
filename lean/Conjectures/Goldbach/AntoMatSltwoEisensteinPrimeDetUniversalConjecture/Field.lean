import Mathlib

-- Apache-2.0. Adapted to discriminant -3 from ji-jia,
-- AgfImagQnegTwentythreeMitsuiTernaryTheorem.Field23, b636d4789.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

noncomputable section
namespace SLEis

open NumberField

abbrev R := QuadraticAlgebra ℤ (-1) 1
abbrev K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) ((1 : ℤ) : ℚ)

instance noRatRoot : Fact (∀ r : ℚ, r ^ 2 ≠ ((-1 : ℤ) : ℚ) + ((1 : ℤ) : ℚ) * r) := by
  constructor
  intro r h
  norm_num at h
  nlinarith [sq_nonneg (2*r - 1)]

instance nf : NumberField K where

theorem rankTwo : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _

theorem omega_eq : (QuadraticAlgebra.omega : K)^2 = -1 + QuadraticAlgebra.omega := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  norm_num

instance tc : IsTotallyComplex K where
  isComplex v := by
    refine InfinitePlace.not_isReal_iff_isComplex.mp (fun hv => ?_)
    let f := InfinitePlace.embedding_of_isReal hv
    have h := congrArg f omega_eq
    simp only [map_pow, map_add, map_neg, map_one] at h
    nlinarith [sq_nonneg (2 * f QuadraticAlgebra.omega - 1)]

theorem discFund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-1 : ℤ) 1) := by
  rw [QuadraticAlgebra.discr_def, Int.isFundamentalDiscr_iff_squarefree]
  left
  norm_num
  exact (by decide : Prime (-3 : ℤ)).squarefree

def intEquiv : R ≃+* 𝓞 K :=
  (QuadraticAlgebra.Int.algEquivIntegralClosure discFund).toRingEquiv

@[simp] theorem intEquiv_coe (z : R) :
    (intEquiv z : K) = algebraMap R K z :=
  QuadraticAlgebra.Int.coe_algEquivIntegralClosure_apply discFund z



theorem finiteUnits : Finite (𝓞 K)ˣ := by
  classical
  let f : (𝓞 K)ˣ → (Finset.Icc (-1 : ℤ) 1) × (Finset.Icc (-1 : ℤ) 1) := fun u =>
    let z := intEquiv.symm u.val
    have hn := (le_abs_self _).trans
      (Int.isUnit_iff_abs_eq.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp
        (u.isUnit.map intEquiv.symm))).le
    have he : z.re ^ 2 + z.re * z.im + z.im ^ 2 ≤ 1 := by
      unfold z
      rw [QuadraticAlgebra.norm_def] at hn
      linarith
    have hr : z.re^2 ≤ 1 := by
      have : 3*z.re^2 ≤ 4 := by nlinarith [sq_nonneg (2*z.im + z.re)]
      omega
    have hi : z.im^2 ≤ 1 := by
      have : 3*z.im^2 ≤ 4 := by nlinarith [sq_nonneg (2*z.re + z.im)]
      omega
    (⟨z.re, Finset.mem_Icc.mpr ⟨by nlinarith,by nlinarith⟩⟩,
      ⟨z.im, Finset.mem_Icc.mpr ⟨by nlinarith,by nlinarith⟩⟩)
  exact Finite.of_injective f (fun u v h => Units.ext (intEquiv.symm.injective
    (QuadraticAlgebra.ext (congrArg (fun p => (p.1:ℤ)) h) (congrArg (fun p => (p.2:ℤ)) h))))

abbrev O := 𝓞 K

def w : O := intEquiv QuadraticAlgebra.omega

lemma w_sq : w^2 = w - 1 := by
  rw [w,← map_pow,sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp; ring

end SLEis
end
