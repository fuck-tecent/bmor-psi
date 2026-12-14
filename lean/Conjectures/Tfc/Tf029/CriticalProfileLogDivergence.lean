import Conjectures.Tfc.Tf029.CriticalProfileTranslation
import Conjectures.Tfc.Tf029.CriticalProfileExterior
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual logarithmic divergence at the origin, for every N >= 1

F042 / TF029, Section 4. Haar-to-sphere integrability reduces the literal
norm^(-N) on ANY positive ball to r^(-1) on (0,R); Mathlib's exact real
power integrability criterion rules that out. Continuity of the ACTUAL
L2 autocorrelation then turns finite weighted near form into recovery
of the unit L2 mass. The finite weighted form is a supporting input,
paid by the changing-alpha Fatou consumer, not a final compactness oracle.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

def singularCore (N : ℕ) (R : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) R).indicator (fun z => ‖z‖ ^ (-(N : ℝ)))

theorem singularCore_aestronglyMeasurable (N : ℕ) (R : ℝ) :
    AEStronglyMeasurable (singularCore N R) (lebesgue N) :=
  (measurable_norm.pow_const (-(N : ℝ))).aestronglyMeasurable.indicator measurableSet_ball

/-- The logarithmic divergence is an actual all-dimensional Lebesgue
nonintegrability theorem, not a supplied radial integral or infinity. -/
theorem singularCore_not_integrable {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    ¬ Integrable (singularCore N R) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  intro hint
  have hOn : IntegrableOn (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
      (Metric.ball (0 : Space N) R) (lebesgue N) :=
    (integrable_indicator_iff measurableSet_ball).mp hint
  have hradial := (integrableOn_fun_norm_addHaar (lebesgue N)
    (f := fun r : ℝ => r ^ (-(N : ℝ))) (r := R)).mp hOn
  have hweighted : IntegrableOn (fun r : ℝ => r ^ (N - 1) * r ^ (-(N : ℝ)))
      (Ioo 0 R) volume := by
    simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using hradial
  have hlog : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioo 0 R) volume := by
    apply hweighted.congr_fun _ measurableSet_Ioo
    intro r hr
    calc
      _ = r ^ ((N : ℝ) - 1 + (-(N : ℝ))) := by
        change r ^ (N - 1) * r ^ (-(N : ℝ)) = r ^ ((N : ℝ) - 1 + (-(N : ℝ)))
        rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one,
          Real.rpow_add hr.1]
      _ = r ^ (-1 : ℝ) := by congr 1; ring
  have himpossible := (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mp hlog
  norm_num at himpossible

/-- The bare critical near kernel itself is not integrable at zero. -/
theorem criticalNearKernel_zero_not_integrable {N : ℕ} (hN : 1 ≤ N) :
    ¬ Integrable (AlphaZero.criticalNearKernel N 0) (lebesgue N) := by
  have heq : AlphaZero.criticalNearKernel N 0 = singularCore N 1 := by
    funext z
    simp only [AlphaZero.criticalNearKernel, singularCore, zero_sub]
  rw [heq]
  exact singularCore_not_integrable hN (by norm_num)

/-- All actual finite-L2 correlations under the Fatou bound have a
nonnegative bracket; the literal near kernel remains nonnegative too. -/
theorem critical_limit_integrand_nonneg {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) (hM : massL2 rho ≤ 1) (z : Space N) :
    0 ≤ AlphaZero.criticalNearKernel N 0 z * (2 - 2 * AlphaZero.correlation rho z) := by
  have hcorr : AlphaZero.correlation rho z ≤ 1 :=
    (le_abs_self _).trans ((AlphaZero.correlation_abs_le hrho z).trans hM)
  have hbracket : 0 ≤ 2 - 2 * AlphaZero.correlation rho z := by linarith
  have hK : 0 ≤ AlphaZero.criticalNearKernel N 0 z := by
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · simpa only [AlphaZero.criticalNearKernel, indicator_of_mem hz] using
        Real.rpow_nonneg (norm_nonneg z) (0 - (N : ℝ))
    · simp only [AlphaZero.criticalNearKernel, indicator_of_notMem hz, le_refl]
  exact mul_nonneg hK hbracket

/-- The source concentration contradiction: a mass strictly below one
would dominate a positive multiple of the ACTUAL divergent near kernel.
The next module derives this integrability input from moving-order Fatou. -/
theorem finite_critical_limit_integrand_forces_unit_mass {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : MemLp rho 2 (lebesgue N)) (hM : massL2 rho ≤ 1)
    (hint : Integrable (fun z => AlphaZero.criticalNearKernel N 0 z *
      (2 - 2 * AlphaZero.correlation rho z)) (lebesgue N)) :
    massL2 rho = 1 := by
  apply le_antisymm hM
  by_contra hnot
  have hlt : massL2 rho < 1 := lt_of_not_ge hnot
  let c : ℝ := 1 - massL2 rho
  have hc : 0 < c := sub_pos.mpr hlt
  have hthreshold : massL2 rho < (massL2 rho + 1) / 2 := by linarith
  have hnear : {z : Space N | AlphaZero.correlation rho z < (massL2 rho + 1) / 2} ∈ 𝓝 0 :=
    (tendsto_correlation_zero hrho).eventually (gt_mem_nhds hthreshold)
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let R : ℝ := min delta 1
  have hR : 0 < R := lt_min hdelta (by norm_num)
  have hscaled := hint.const_mul (1 / c)
  have hbound : ∀ᵐ z ∂lebesgue N, ‖singularCore N R z‖ ≤
      (1 / c) * (AlphaZero.criticalNearKernel N 0 z * (2 - 2 * AlphaZero.correlation rho z)) := by
    filter_upwards with z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hzdelta : z ∈ Metric.ball (0 : Space N) delta :=
        Metric.ball_subset_ball (min_le_left delta 1) hz
      have hzone : z ∈ Metric.ball (0 : Space N) 1 :=
        Metric.ball_subset_ball (min_le_right delta 1) hz
      have hgap : c ≤ 2 - 2 * AlphaZero.correlation rho z := by
        have hzbound : AlphaZero.correlation rho z < (massL2 rho + 1) / 2 := hball hzdelta
        dsimp only [c]
        linarith [hzbound]
      have hpow : 0 ≤ ‖z‖ ^ (-(N : ℝ)) := Real.rpow_nonneg (norm_nonneg z) _
      have hprod := mul_le_mul_of_nonneg_left hgap hpow
      change ‖(Metric.ball (0 : Space N) R).indicator (fun z => ‖z‖ ^ (-(N : ℝ))) z‖ ≤ _
      rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg hpow]
      simp only [AlphaZero.criticalNearKernel, indicator_of_mem hzone, zero_sub]
      calc
        _ ≤ (‖z‖ ^ (-(N : ℝ)) * (2 - 2 * AlphaZero.correlation rho z)) / c :=
          (le_div_iff₀ hc).mpr hprod
        _ = _ := by ring
    · simp only [singularCore, indicator_of_notMem hz, norm_zero]
      exact mul_nonneg (one_div_pos.mpr hc).le (critical_limit_integrand_nonneg hrho hM z)
  have hsingular : Integrable (singularCore N R) (lebesgue N) :=
    hscaled.mono' (singularCore_aestronglyMeasurable N R) hbound
  exact singularCore_not_integrable hN hR hsingular

end TfcTf000.CriticalProfile
