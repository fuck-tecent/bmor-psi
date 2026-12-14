import Conjectures.Goldbach.Anon16Fermat5p11.Part081
import Mathlib.NumberTheory.NumberField.Discriminant.Different

noncomputable section
namespace F511Quintic
open F511Field F511Half Polynomial NumberField Module
open scoped NumberField Real nonZeroDivisors
local instance hirPrincipal : Fact (Irreducible F511Half.f) := F511Quintic.hir

private theorem g_deriv :
    aeval theta (derivative gZ) = 5*theta^4+4*theta^3-12*theta^2-6*theta+3 := by
  norm_num [gZ,derivative_pow,derivative_mul,derivative_ofNat,map_ofNat]
  ring

theorem different : (2-theta)^4 ∈ differentIdeal ℤ O := by
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K theta adjoin_T
  have h₁ : aeval theta (derivative gZ) ∈ differentIdeal ℤ O := by
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd theta.isIntegral theta_aeval
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  rw [g_deriv] at h₁
  have h₂ : (2-theta)^4 = (12*theta^4 - 3*theta^3 - 41*theta^2 + 12*theta + 14) *
      (5*theta^4+4*theta^3-12*theta^2-6*theta+3) := by
    have ht := theta_eq
    unfold g at ht
    linear_combination (-60*theta^3 + 27*theta^2 + 94*theta - 26)*ht
  rw [h₂]
  exact Ideal.mul_mem_left _ _ h₁

theorem discr_bound : (NumberField.discr K).natAbs ≤ 11^4 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different)
  rw [Ideal.absNorm_span_singleton,map_pow,Int.natAbs_pow] at h
  have hne : 2-theta ≠ 0 := by
    intro e
    have ht := theta_eq
    rw [← sub_eq_zero.mp e] at ht
    norm_num [g] at ht
  have hp : (Algebra.norm ℤ (2-theta)).natAbs ^ 4 ≠ 0 :=
     pow_ne_zero _ (Int.natAbs_ne_zero.mpr (mt Algebra.norm_eq_zero_iff.mp hne))
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K O,
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hp) h).trans (Nat.pow_le_pow_left norm_theta 4)

theorem pid : IsPrincipalIdealRing O := class_of_discr discr_bound
theorem class_one : NumberField.classNumber K = 1 := NumberField.classNumber_eq_one_iff.mpr pid

open IsDedekindDomain

def EvenValuation (x : K) : Prop :=
  ∀ v : HeightOneSpectrum O, ∃ z : K, v.valuation K x = v.valuation K z ^ 2

theorem representatives {x : K} (hx : x ≠ 0) (he : EvenValuation x)
    (hr : ∀ P : Places K, Ordered P T → Allowed (signs P x)) :
    ∃ e : O, candidates theta e ∧ ∃ z : K, x = (e:K) * z ^ 2 := by
  have := pid
  obtain ⟨P,ho,hp⟩ := places_exist
  exact global_class degree theta_eq hp hx he (hr P ho)

theorem square_of_positive {x : K} (he : EvenValuation x)
    (hr : ∀ P : Places K, Ordered P T → signs P x = (false,false,false,false,false)) :
    IsSquare x := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx,mul_zero]⟩
  have := pid
  obtain ⟨P,ho,hp⟩ := places_exist
  exact all_positive degree theta_eq hp hx he (hr P ho)
end F511Quintic
