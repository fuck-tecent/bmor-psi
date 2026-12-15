import Conjectures.Goldbach.Anon16Fermat5p13.BReal

/- The class number argument follows the structure of Anon16Fermat5p11,
Parts 081 and 086, with the sextic polynomial and new Bézout certificates. -/
noncomputable section
namespace F513Real
open Polynomial NumberField Module
open scoped NumberField Real nonZeroDivisors

set_option maxHeartbeats 1000000 in
theorem tiny {F : Type*} [Field F] [Fintype F] (t : F)
    (h : t^6-13*t^5+65*t^4-156*t^3+182*t^2-91*t+13=0) :
    10 ≤ Fintype.card F := by
  by_contra! he
  have hl := Fintype.one_lt_card (α:=F)
  have hc := Nat.cast_card_eq_zero F
  have hp := FiniteField.pow_card t
  apply one_ne_zero (α:=F)
  generalize hcard : Fintype.card F = n at *
  interval_cases n
  · norm_num at hc
    linear_combination (1)*h + (t^4+t^2+t+1)*hp +
      (-t^6+7*t^5-33*t^4+78*t^3-91*t^2+46*t-6)*hc
  · norm_num at hc
    linear_combination (-t^2+t+1)*h + (t^5+t^4)*hp +
      (-5*t^7+26*t^6-69*t^5+91*t^4-39*t^3-26*t^2+26*t-4)*hc
  · norm_num at hc
    linear_combination (t^3+2*t^2+t+1)*h + (-t^5-t^4+t^2+t+2)*hp +
      (3*t^8-10*t^7+9*t^6+19*t^5-46*t^4+36*t^3-29*t^2+20*t-3)*hc
  · norm_num at hc
    linear_combination (t^4-t^3-2*t^2+t+2)*h + (-t^5-t^4-t^3-t^2+2*t+1)*hp +
      (3*t^9-15*t^8+39*t^7-40*t^6-16*t^5+57*t^4-8*t^3-49*t^2+34*t-5)*hc
  · norm_num at hc
    linear_combination (t^5+2*t^4-2*t^3-2*t^2+t+1)*h + (-t^5-t^4-t^3+2*t^2-t)*hp +
      (2*t^10-6*t^9+39*t^7-74*t^6+28*t^5+41*t^4-30*t^3-11*t^2+13*t-2)*hc
  · norm_num at hc
    linear_combination (-3*t^6-t^4+2*t^3+t^2+3*t-1)*h + (3*t^5+3*t^4-t-3)*hp +
      (-6*t^11+28*t^10-69*t^9+91*t^8-78*t^7+73*t^6-72*t^5+78*t^4-91*t^3+63*t^2-19*t+2)*hc
  · norm_num at hc
    linear_combination (t^7+3*t^6-2*t^5-2*t^4+t^3+2*t^2+t-3)*h + (-t^5+2*t^4+t^2-3*t-2)*hp +
      (t^12-3*t^11-8*t^10+49*t^9-78*t^8+34*t^7+23*t^6-16*t^5+13*t^4-60*t^3+76*t^2-36*t+5)*hc
  · norm_num at hc
    linear_combination (-2*t^8+2*t^7-2*t^6+t^4-4*t^3-4*t^2+3*t-2)*h + (2*t^5-t^4-4*t^3+4*t-4)*hp +
      (-3*t^13+18*t^12-52*t^11+89*t^10-93*t^9+51*t^8+17*t^7-53*t^6-3*t^5+105*t^4-130*t^3+77*t^2-25*t+3)*hc

theorem no_small_ideal {I : (Ideal R)⁰} (h : (I:Ideal R).IsPrime) :
    10 ≤ Ideal.absNorm (I:Ideal R) := by
  let P : Ideal R := I
  let hM := h.isMaximal (nonZeroDivisors.coe_ne_zero I)
  let _ := Ideal.Quotient.field P
  have hcard := Ideal.absNorm_eq_natCard P
  let _ : Finite (R ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  let _ := Fintype.ofFinite (R ⧸ P)
  rw [Nat.card_eq_fintype_card] at hcard
  change 10 ≤ Ideal.absNorm P
  rw [hcard]
  apply tiny (Ideal.Quotient.mk P lam)
  simpa only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
     congrArg (Ideal.Quotient.mk P) lam_eq


private theorem f_deriv :
    aeval lam (derivative fZ) = 6*lam^5-65*lam^4+260*lam^3-468*lam^2+364*lam-91 := by
  norm_num [fZ,derivative_pow,derivative_mul,derivative_ofNat,map_ofNat]
  ring

theorem different : lam^5 ∈ differentIdeal ℤ R := by
  have had : Algebra.adjoin ℚ ({algebraMap R K lam} : Set K) = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top (f := f)
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K lam had
  have h₁ : aeval lam (derivative fZ) ∈ differentIdeal ℤ R := by
    have he : aeval lam fZ = 0 := by
      simp only [fZ,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
      exact lam_eq
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd lam.isIntegral he
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  rw [f_deriv] at h₁
  have h₂ : lam^5 = (33*lam^5-319*lam^4+1089*lam^3-1568*lam^2+882*lam-132) *
      (6*lam^5-65*lam^4+260*lam^3-468*lam^2+364*lam-91) := by
    linear_combination (-198*lam^4+1485*lam^3-3674*lam^2+3402*lam-924)*lam_eq
  rw [h₂]
  exact Ideal.mul_mem_left _ _ h₁

theorem discr_bound : (NumberField.discr K).natAbs ≤ 13^5 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different)
  rw [← Ideal.span_singleton_pow,map_pow,lam_norm] at h
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K R,
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact Nat.le_of_dvd (by decide) h

theorem pid :
    IsPrincipalIdealRing R := by
  have hd := discr_bound
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hm
  have hd' : |(NumberField.discr K:ℝ)| ≤ 13^5 := by
    have hc : |NumberField.discr K| ≤ 13^5 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hd
    exact_mod_cast hc
  have hs : √|(NumberField.discr K:ℝ)| ≤ 610 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hd'.trans (by norm_num)⟩
  have hx : 10 ≤ (Ideal.absNorm (I:Ideal R):ℝ) := by exact_mod_cast no_small_ideal hI
  rw [degree,IsTotallyReal.nrComplexPlaces_eq_zero] at hm
  norm_num [Nat.factorial] at hm
  linarith

end F513Real
