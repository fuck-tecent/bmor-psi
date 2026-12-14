import Conjectures.Tfc.Tf039.AlphaZeroCriticalFatou
import Conjectures.Tfc.Tf039.CriticalProfileExterior
import Conjectures.Tfc.Tf039.CriticalProfileMovingNear
import Conjectures.Tfc.Tf039.CriticalProfileRadialCompactness
import Conjectures.Tfc.Tf039.CriticalProfileTranslation
import Conjectures.Tfc.Tf039.CriticalProfileTranslationLoss
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual changing-order Fatou, concentration exclusion, and strong L2

F042 / TF029, original Section 4 through finite near form. The genuine
moving-alpha integrands converge at every NONZERO displacement by the
paid disjoint-core argument. Extended-valued Fatou and the derived moving
near bound make the literal weighted limit integrable. Actual logarithmic
divergence excludes a lost L2 mass. Weak pairings and quadratic integral
algebra then prove actual full L2 error tends to zero. The original-ground
consumer pays ALL these inputs on the SAME Helly subsequence for arbitrary
state choices. No ground existence, full Lm recovery or limiting-maximizer
premise is introduced. Those broader original obligations remain separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- Every missing limit/Fatou/integrability input is derived from actual
unit density moments and exterior errors; the near exponent really moves. -/
theorem moving_near_limit_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℕ → ℝ} {f : ℕ → Profile N} {rho : Profile N} {C : ℝ}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hapos : ∀ n, 0 < alpha n) (haN : ∀ n, alpha n < (N : ℝ))
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hMf : ∀ n, massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, AlphaZero.nearTranslationIntegral (alpha n) (f n) ≤ C) :
    Integrable (fun z => AlphaZero.criticalNearKernel N 0 z *
      (2 - 2 * AlphaZero.correlation rho z)) (lebesgue N) ∧
      (∫ z, AlphaZero.criticalNearKernel N 0 z *
        (2 - 2 * AlphaZero.correlation rho z) ∂lebesgue N) ≤ C := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let F : ℕ → Space N → ℝ≥0∞ := fun n z => ENNReal.ofReal
    (AlphaZero.criticalNearKernel N (alpha n) z * AlphaZero.translationError (f n) z)
  let H : Profile N := fun z => AlphaZero.criticalNearKernel N 0 z *
    (2 - 2 * AlphaZero.correlation rho z)
  have hF : ∀ n, AEMeasurable (F n) (lebesgue N) := fun n =>
    (AlphaZero.nearTranslation_integrable hN (hapos n) (haN n) (hf n)).aemeasurable.ennreal_ofReal
  have htotal (n : ℕ) : (∫⁻ z, F n z ∂lebesgue N) =
      ENNReal.ofReal (AlphaZero.nearTranslationIntegral (alpha n) (f n)) :=
    (AlphaZero.nearTranslationIntegral_ofReal_eq hN (hapos n) (haN n) (hf n)).symm
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto (fun n => F n z) atTop
      (𝓝 (ENNReal.ofReal (H z))) := by
    filter_upwards [hne] with z hz
    have hK := AlphaZero.criticalNearKernel_tendsto ha hz
    have hE := (unit_density_fixed_translation_limits hN hf hMf hrho hMrho hexterior hz).2
    exact ENNReal.tendsto_ofReal (hK.mul hE)
  have heq : (∫⁻ z, ENNReal.ofReal (H z) ∂lebesgue N) =
      ∫⁻ z, liminf (fun n => F n z) atTop ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [hpoint] with z hz
    exact hz.liminf_eq.symm
  have hfatou : (∫⁻ z, ENNReal.ofReal (H z) ∂lebesgue N) ≤ ENNReal.ofReal C := by
    have hb : ∀ᶠ n in atTop, (∫⁻ z, F n z ∂lebesgue N) ≤ ENNReal.ofReal C := by
      filter_upwards [hbound] with n hn
      rw [htotal n]
      exact ENNReal.ofReal_le_ofReal hn
    have hlim : liminf (fun n => ∫⁻ z, F n z ∂lebesgue N) atTop ≤ ENNReal.ofReal C := by
      simpa only [liminf_const] using liminf_le_liminf hb
    rw [heq]
    exact (lintegral_liminf_le' (u := atTop) hF).trans hlim
  have hKmeas : Measurable (AlphaZero.criticalNearKernel N 0) :=
    (measurable_norm.pow_const (0 - (N : ℝ))).indicator measurableSet_ball
  have hHmeas : Measurable H := by
    dsimp only [H]
    exact hKmeas.mul (measurable_const.sub ((continuous_correlation hrho).measurable.const_mul 2))
  have hHnonneg : ∀ᵐ z ∂lebesgue N, 0 ≤ H z :=
    Eventually.of_forall fun z => critical_limit_integrand_nonneg hrho hMrho z
  have hI : Integrable H (lebesgue N) :=
    ⟨hHmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hHnonneg).2
      (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  have hC : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hbound.exists
    exact (AlphaZero.nearTranslationIntegral_nonneg (alpha n) (f n)).trans hn
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rw [ENNReal.toReal_ofReal hC] at hreal
  refine ⟨hI, ?_⟩
  change (∫ z, H z ∂lebesgue N) ≤ C
  rw [integral_eq_lintegral_of_nonneg_ae (f := H) hHnonneg hHmeas.aestronglyMeasurable]
  exact hreal

/-- Actual quadratic integral algebra with the ERROR pairing, useful before
or after recovering moments; finite products are proved from L2 inputs. -/
theorem massL2_sub_eq_error_pairing {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) :
    massL2 (f - g) = massL2 f - massL2 g - 2 * l2Pairing (f - g) g := by
  have hi : Integrable (fun x => |f x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hf.integrable_norm_pow (p := 2) (by decide)
  have hj : Integrable (fun x => |g x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hg.integrable_norm_pow (p := 2) (by decide)
  have heg : Integrable (fun x => (f x - g x) * g x) (lebesgue N) := by
    simpa only [Pi.sub_apply, sub_zero] using
      AlphaZero.crossCorrelation_integrable (hf.sub hg) hg (0 : Space N)
  have hdiff : Integrable (fun x => |f x| ^ 2 - |g x| ^ 2) (lebesgue N) :=
    (hi.sub hj).congr (Eventually.of_forall fun x => rfl)
  calc
    _ = ∫ x, |f x| ^ 2 - |g x| ^ 2 - 2 * ((f x - g x) * g x) ∂lebesgue N := by
      apply integral_congr_ae
      filter_upwards with x
      change |f x - g x| ^ (2 : ℕ) = |f x| ^ 2 - |g x| ^ 2 - 2 * ((f x - g x) * g x)
      simp only [sq_abs]
      ring
    _ = _ := by
      rw [integral_sub hdiff (heg.const_mul 2), integral_sub hi hj, integral_const_mul]
      simp only [massL2, l2Pairing, Pi.sub_apply]

/-- Source Section 4 with all desired compactness properties as conclusions.
The only bound supplied is the actual moving positive-alpha near integral,
which the original-ground consumer below derives independently. -/
theorem unit_density_no_concentration {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℕ → ℝ} {f : ℕ → Profile N} {rho : Profile N} {C : ℝ}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hapos : ∀ n, 0 < alpha n) (haN : ∀ n, alpha n < (N : ℝ))
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hMf : ∀ n, massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, AlphaZero.nearTranslationIntegral (alpha n) (f n) ≤ C) :
    massL2 rho = 1 ∧ Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0) ∧
      FiniteNearForm rho ∧ AlphaZero.nearTranslationIntegral 0 rho ≤ C := by
  obtain ⟨hI, hHC⟩ := moving_near_limit_integrable hN ha hapos haN hf hMf hrho hMrho hexterior hbound
  have hM : massL2 rho = 1 := finite_critical_limit_integrand_forces_unit_mass hN hrho hMrho hI
  have hweak := density_error_pairing_tendsto_zero hN hf hMf hrho hMrho hrho hexterior
  have herr (n : ℕ) : massL2 (f n - rho) = -2 * l2Pairing (f n - rho) rho := by
    rw [massL2_sub_eq_error_pairing (hf n) hrho, hMf n, hM]
    ring
  have hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0) := by
    have hlim := hweak.const_mul (-2)
    have hlim' := hlim.congr (fun n => (herr n).symm)
    simpa only [mul_zero] using hlim'
  have heq (z : Space N) : AlphaZero.criticalNearKernel N 0 z *
      (2 - 2 * AlphaZero.correlation rho z) = nearIntegrand rho z := by
    simp only [nearIntegrand, AlphaZero.translationError_eq hrho z, hM, mul_one]
  have hfinite : FiniteNearForm rho := hI.congr (Eventually.of_forall heq)
  have hintegral : (∫ z, AlphaZero.criticalNearKernel N 0 z *
      (2 - 2 * AlphaZero.correlation rho z) ∂lebesgue N) =
      AlphaZero.nearTranslationIntegral 0 rho :=
    integral_congr_ae (Eventually.of_forall heq)
  exact ⟨hM, hstrong, hfinite, hintegral ▸ hHC⟩

/-- EVERY supplied original ground choice along EVERY alpha_j->0 has the
SAME actual Helly subsequence with full strong L2 density convergence and
finite limiting near form. The Lm integral remains AT MOST one here; its
recovery and full nonradial maximization are separate original consumers. -/
theorem every_original_ground_strong_density_subsequence {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto
        (fun n => centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) x)
        atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N) ∧ localLq (2 / p) rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho = 1 ∧
      Tendsto (fun n => massL2
        (centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) - rho)) atTop (𝓝 0) ∧
      FiniteNearForm rho := by
  obtain ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hAtwo, hexterior⟩ :=
    every_original_ground_exterior_subsequence hN hp hu
  have hpos : ∀ n, 0 < alpha n := fun n => (hu n).isAdmissible.alpha_pos
  obtain ⟨C, hC⟩ := every_original_ground_sequence_near_bound hN hp ha hpos hu
  let f : ℕ → Profile N := fun n => centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n))
  have hclass (n : ℕ) : DensityClass N (2 / p) (f n) :=
    every_original_centered_density_class (hu (sigma n))
  have hbound : ∀ᶠ n in atTop, AlphaZero.nearTranslationIntegral (alpha (sigma n)) (f n) ≤ C :=
    hsigma.tendsto_atTop.eventually hC
  have halpha : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (0 : ℝ)) := ha.comp hsigma.tendsto_atTop
  have hapos : ∀ n, 0 < alpha (sigma n) := fun n => hpos (sigma n)
  have haN : ∀ n, alpha (sigma n) < (N : ℝ) := fun n => (hu (sigma n)).isAdmissible.alpha_lt_N
  obtain ⟨hM, hstrong, hfinite, _⟩ := unit_density_no_concentration hN halpha hapos haN
    (fun n => (hclass n).memLp_two) (fun n => (hclass n).moment_two)
    hrho_two hAtwo hexterior hbound
  exact ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hM, hstrong, hfinite⟩

end TfcTf000.CriticalProfile
end
end
