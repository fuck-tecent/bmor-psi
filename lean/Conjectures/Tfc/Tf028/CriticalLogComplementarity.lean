import Conjectures.Tfc.Tf028.CriticalLogDensityEuler
import Conjectures.Tfc.Tf028.CriticalLogZeroVariation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Genuine original density zero-set inequality and positive-part law

F045 / TF028, source Section 2 equations (2.1)-(2.2). The actual
one-sided finite-indicator variation pays every finite-set integral
inequality and local integrability on the zero set. Mathlib's genuine
sigma-finite AE criterion then derives the zero-set inequality. It is
combined with the already proved positive-set Euler equality, actual
energy/local-exponent positivity and beta>1 to obtain the source positive
part formula. No threshold, boundedness, support or zero law is assumed.
The Gamma-normalized potential and energy retain the SAME original factor.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- The actual one-sided variation controls every zero point AE, rather
than infer anything from the identically zero square-root equation. -/
theorem DensityClass.densityEuler_on_zero_set {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho) (hmeas : Measurable rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon) :
    ∀ᵐ x ∂lebesgue N, rho x = 0 →
      SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x ≤
        CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho *
          densityMassExponent N beta epsilon / 2 := by
  let Z : Set (Space N) := {x | rho x = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun hmeas measurable_const
  letI : SigmaFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hfinite (S : Set (Space N)) (hS : MeasurableSet S)
      (hSf : ((lebesgue N).restrict Z) S < ∞) :
      IntegrableOn (zeroDensityResidual N beta epsilon rho) (S ∩ Z) (lebesgue N) ∧
        0 ≤ ∫ x in S ∩ Z, zeroDensityResidual N beta epsilon rho x ∂lebesgue N := by
    have hT : MeasurableSet (S ∩ Z) := hS.inter hZ
    have hTf : lebesgue N (S ∩ Z) ≠ ∞ := by
      simpa only [Measure.restrict_apply hS] using hSf.ne
    have hzero : ∀ᵐ x ∂lebesgue N, x ∈ S ∩ Z → rho x = 0 :=
      Eventually.of_forall fun _x hx => hx.2
    exact hrho.zeroResidual_integrableOn_and_integral_nonneg hN hb he hedual hmax hT hTf hzero
  have hnonneg : (0 : Profile N) ≤ᵐ[(lebesgue N).restrict Z]
      zeroDensityResidual N beta epsilon rho := by
    apply ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    · intro S hS hSf
      change Integrable (zeroDensityResidual N beta epsilon rho)
        (((lebesgue N).restrict Z).restrict S)
      rw [Measure.restrict_restrict hS]
      exact (hfinite S hS hSf).1
    · intro S hS hSf
      change 0 ≤ ∫ x, zeroDensityResidual N beta epsilon rho x
        ∂(((lebesgue N).restrict Z).restrict S)
      rw [Measure.restrict_restrict hS]
      exact (hfinite S hS hSf).2
  have hAE : ∀ᵐ x ∂lebesgue N, x ∈ Z → 0 ≤ zeroDensityResidual N beta epsilon rho x :=
    (ae_restrict_iff' hZ).mp hnonneg
  filter_upwards [hAE] with x hx
  intro hxzero
  have hres : 0 ≤ zeroDensityResidual N beta epsilon rho x := hx hxzero
  change 0 ≤ CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho *
    densityMassExponent N beta epsilon -
      2 * SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x at hres
  linarith only [hres]

/-- Original finite-alpha complementarity at every full-class maximizer,
including all beta between one and two. Actual scalar inverses are legal. -/
theorem DensityClass.density_positive_part_formula {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho) (hmeas : Measurable rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon) :
    ∀ᵐ x ∂lebesgue N, rho x =
      (max ((2 * SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x /
          CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho -
        densityMassExponent N beta epsilon) / (beta * densityLocalExponent N beta epsilon)) 0) ^
          (1 / (beta - 1)) := by
  let D : ℝ := CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho
  let a : ℝ := densityMassExponent N beta epsilon
  let b : ℝ := densityLocalExponent N beta epsilon
  let V : Profile N := SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho
  have hparams := p2_parameters_admissible hN hb he
    (epsilon_lt_dimension_of_dual hb he hedual) hedual
  have hD : 0 < D := by
    dsimp only [D]
    rw [rieszDensityEnergy_eq_gamma_raw, hmax]
    exact mul_pos (rieszConstant_pos hparams.alpha_pos hparams.alpha_lt_N)
      (unitDensitySupremum_pos hN hb he hedual)
  have hb0 : 0 < beta := zero_lt_one.trans hb
  have hbp : 0 < b := by
    change 0 < densityLocalExponent N beta epsilon
    rw [← original_localExponent_eq hN hb]
    exact AlphaZero.localExponent_pos hparams
  have hden : 0 < beta * b := mul_pos hb0 hbp
  have hbm : 0 < beta - 1 := sub_pos.mpr hb
  have hpos := hrho.densityEuler_on_positive_set hN hb he hedual hmeas hmax
  have hzero := hrho.densityEuler_on_zero_set hN hb he hedual hmeas hmax
  change ∀ᵐ x ∂lebesgue N, rho x = (max ((2 * V x / D - a) / (beta * b)) 0) ^ (1 / (beta - 1))
  filter_upwards [hrho.nonnegative, hpos, hzero] with x hxnn hxpos hxzero
  change 0 ≤ rho x at hxnn
  by_cases hx : rho x = 0
  · have hVzero : V x ≤ D * a / 2 := hxzero hx
    have hratio : 2 * V x / D ≤ a := by
      apply (div_le_iff₀ hD).mpr
      nlinarith only [hVzero]
    have hquot : (2 * V x / D - a) / (beta * b) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hratio) hden.le
    rw [max_eq_right hquot, Real.zero_rpow (one_div_pos.mpr hbm).ne', hx]
  · have hr : 0 < rho x := lt_of_le_of_ne hxnn (Ne.symm hx)
    have hVpos : V x = D * (a / 2 + beta * b / 2 * rho x ^ (beta - 1)) := hxpos hr
    have hquot : (2 * V x / D - a) / (beta * b) = rho x ^ (beta - 1) := by
      rw [hVpos]
      field_simp [hD.ne', hb0.ne', hbp.ne'] <;> ring
    rw [hquot, max_eq_left (Real.rpow_nonneg hxnn (beta - 1)),
      ← Real.rpow_mul hxnn, one_div, mul_inv_cancel₀ hbm.ne', Real.rpow_one]

end TfcTf000.CriticalLog
