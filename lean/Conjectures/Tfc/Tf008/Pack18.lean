import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf008.Pack01
import Conjectures.Tfc.Tf008.Pack02
import Conjectures.Tfc.Tf008.Pack06
import Conjectures.Tfc.Tf008.Pack13
import Conjectures.Tfc.Tf008.Pack17

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual critical first-order upper limit, with the negative near sign

F040, original shape-proof (5.2)-(5.3). Nonnegative extended near Fatou and
the genuine Gamma coefficient limit imply an eventual upper bound for the
NEGATIVE near contribution, even when the positive near integrals diverge.
The actual original first-order identity and the paid whole far convergence
then give the original energy quotient upper limit. It is stated as the
exact eventual upper-bound property, valid also for a minus-infinite upper
limit; no unjustified finite-real limsup convention or bounded near energy
is introduced. Only the alleged density-ball L2 limit is conditional, as
in the source contradiction. The improving fixed trial remains separate.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

/-- Extended lower limits retain a possibly infinite positive near term.
Transport through a nonnegative convergent coefficient preserves exactly
the eventual upper bound after negation; no upper bound on v is required. -/
theorem negative_near_eventual_upper {c v : ℕ → ℝ} {c0 A : ℝ}
    (hc : ∀ n, 0 ≤ c n) (hv : ∀ n, 0 ≤ v n) (hc0 : 0 ≤ c0) (hA : 0 ≤ A)
    (hclim : Tendsto c atTop (𝓝 c0))
    (hfatou : ENNReal.ofReal A ≤ liminf (fun n => ENNReal.ofReal (v n)) atTop) :
    ∀ epsilon > 0, ∀ᶠ n in atTop, -(c n * v n) < -(c0 * A) + epsilon := by
  have hce := ENNReal.tendsto_ofReal hclim
  have hprod : ENNReal.ofReal (c0 * A) ≤
      liminf (fun n => ENNReal.ofReal (c n * v n)) atTop := by
    calc
      _ = ENNReal.ofReal c0 * ENNReal.ofReal A := ENNReal.ofReal_mul hc0
      _ ≤ ENNReal.ofReal c0 * liminf (fun n => ENNReal.ofReal (v n)) atTop :=
        mul_le_mul_right hfatou _
      _ = liminf (fun n => ENNReal.ofReal (c n)) atTop *
          liminf (fun n => ENNReal.ofReal (v n)) atTop := by rw [hce.liminf_eq]
      _ ≤ liminf (fun n => ENNReal.ofReal (c n) * ENNReal.ofReal (v n)) atTop := by
        have hmul := ENNReal.le_liminf_mul (u := fun n => ENNReal.ofReal (c n))
          (v := fun n => ENNReal.ofReal (v n)) (f := atTop)
        have hfun : ((fun n : ℕ => ENNReal.ofReal (c n)) *
            (fun n : ℕ => ENNReal.ofReal (v n))) =
            (fun n : ℕ => ENNReal.ofReal (c n) * ENNReal.ofReal (v n)) := by
          funext n
          rfl
        rw [hfun] at hmul
        exact hmul
      _ = _ := by
        apply liminf_congr
        exact Eventually.of_forall fun n => (ENNReal.ofReal_mul (hc n)).symm
  intro epsilon hepsilon
  by_cases hpositive : 0 < c0 * A
  · have hlt : ENNReal.ofReal (c0 * A - epsilon) <
        liminf (fun n => ENNReal.ofReal (c n * v n)) atTop :=
      ((ENNReal.ofReal_lt_ofReal_iff hpositive).mpr (sub_lt_self _ hepsilon)).trans_le hprod
    filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
    have hreal : c0 * A - epsilon < c n * v n :=
      (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1
    linarith
  · have hzero : c0 * A = 0 := le_antisymm (le_of_not_gt hpositive) (mul_nonneg hc0 hA)
    exact Eventually.of_forall fun n => by
      have hnonneg : 0 ≤ c n * v n := mul_nonneg (hc n) (hv n)
      rw [hzero]
      linarith

/-- The finite actual zero-alpha ball near integral identifies the extended
Fatou target; its finiteness was paid by the ball boundary-layer proof. -/
theorem ballTrial_zero_near_ofReal_eq {N : ℕ} (hN : 1 ≤ N) :
    ENNReal.ofReal (nearTranslationIntegral 0 (ballTrial N)) =
      extendedNearTranslationIntegral 0 (ballTrial N) :=
  ofReal_integral_eq_lintegral_ofReal (ballTrial_zero_near_integrable hN)
    (Eventually.of_forall fun z => criticalNearIntegrand_nonneg 0 (ballTrial N) z)

/-- The actual original energy quotient satisfies the source upper-limit
property for EVERY critical sequence under its alleged density-ball limit.
Near divergence is allowed and strengthens the negative contribution. -/
theorem original_ground_critical_first_order_upper_of_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n))
    (hlimit : Tendsto (fun n => massL2
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ))) :
    ∀ epsilon > 0, ∀ᶠ n in atTop,
      (interaction (zeroParameters N p (2 * p) (alpha n))
        (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - 1) / alpha n <
          criticalForm (ballTrial N) + epsilon := by
  let rho : ℕ → Profile N := fun n =>
    absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))
  let v : ℕ → ℝ := fun n => nearTranslationIntegral (alpha n) (rho n)
  let c : ℕ → ℝ := fun n => rieszConstant N (alpha n) / (2 * alpha n)
  let c0 : ℝ := 1 / (2 * sphereCoefficient N)
  let A : ℝ := nearTranslationIntegral 0 (ballTrial N)
  let H : ℕ → ℝ := fun n => (kernelMassFactor N (alpha n) - 1) / alpha n +
    (rieszConstant N (alpha n) / alpha n) * farCorrelationIntegral (alpha n) (rho n)
  let H0 : ℝ := firstCoefficient N + (1 / sphereCoefficient N) * farCorrelationIntegral 0 (ballTrial N)
  have hapos : ∀ n, 0 < alpha n := fun n => (hu n).isAdmissible.alpha_pos
  have hright : Tendsto alpha atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hapos⟩
  have hmass := (kernelMassFactor_first_order hN).comp hright
  have hratio := (rieszConstant_div_alpha_tendsto hN).comp hright
  have hfar := original_ground_critical_far_tendsto_of_ball_limit hN hp ha hu hlimit
  have hH : Tendsto H atTop (𝓝 H0) := by
    simpa only [H, H0, Function.comp_def] using hmass.add (hratio.mul hfar)
  have hc : ∀ n, 0 ≤ c n := by
    intro n
    exact (div_pos (rieszConstant_pos (hapos n) (hu n).isAdmissible.alpha_lt_N)
      (mul_pos two_pos (hapos n))).le
  have hc0 : 0 ≤ c0 := (div_pos zero_lt_one (mul_pos two_pos (sphereCoefficient_pos hN))).le
  have hclim : Tendsto c atTop (𝓝 c0) := by
    have hhalf := hratio.div_const 2
    simpa only [c, c0, Function.comp_def, div_div, mul_comm] using hhalf
  have hv : ∀ n, 0 ≤ v n := fun n => nearTranslationIntegral_nonneg (alpha n) (rho n)
  have hA : 0 ≤ A := nearTranslationIntegral_nonneg 0 (ballTrial N)
  have hfatou : ENNReal.ofReal A ≤ liminf (fun n => ENNReal.ofReal (v n)) atTop := by
    change ENNReal.ofReal (nearTranslationIntegral 0 (ballTrial N)) ≤ _
    rw [ballTrial_zero_near_ofReal_eq hN]
    exact original_ground_critical_near_fatou_of_ball_limit hN ha hu hlimit
  have hnegative := negative_near_eventual_upper hc hv hc0 hA hclim hfatou
  have hidentity (n : ℕ) :
      (interaction (zeroParameters N p (2 * p) (alpha n))
        (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - 1) / alpha n =
          H n - c n * v n := by
    have hraw := (ground_critical_first_order_identity (hu n) rfl).2.2
    have hscalar :
        (interaction (zeroParameters N p (2 * p) (alpha n))
          (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - 1) / alpha n =
        (kernelMassFactor N (alpha n) - 1) / alpha n -
          c n * v n + (rieszConstant N (alpha n) / alpha n) * farCorrelationIntegral (alpha n) (rho n) := by
      exact Eq.mp (by rfl) hraw
    rw [hscalar]
    dsimp only [H]
    ring
  have hJ : criticalForm (ballTrial N) = H0 - c0 * A := by
    dsimp only [criticalForm, H0, c0, A]
    rw [ballTrial_massL2 hN]
    ring
  intro epsilon hepsilon
  have heps2 : 0 < epsilon / 2 := half_pos hepsilon
  have hHupper : ∀ᶠ n in atTop, H n < H0 + epsilon / 2 :=
    hH.eventually (gt_mem_nhds (lt_add_of_pos_right H0 heps2))
  filter_upwards [hHupper, hnegative (epsilon / 2) heps2] with n hHn hneg
  rw [hidentity n, hJ]
  linarith

end TfcTf000.AlphaZero
end S01

section S02
/-!
# Actual fixed-trial Gamma interaction expansion

F040, original (6.1). A measurable real L1/L2 trial with an actual linear
translation-error bound has a finite zero-alpha near energy. Genuine DCT
pays the near limit. The actual L1 bounded-kernel pair criterion pays an
integrable correlation majorant for the whole far limit. The proved exact
original Gamma first-order identity then yields the literal interaction
quotient limit. These explicit analytic inputs are later paid by the
concrete finite combination of interior ball indicators; they are not
extra hypotheses of the original critical separation theorem.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

theorem correlation_measurable_of_measurable {N : ℕ} {rho : Profile N}
    (hrho : Measurable rho) : Measurable (correlation rho) := by
  have hF : Measurable (fun zx : Space N × Space N => rho zx.2 * rho (zx.2 - zx.1)) :=
    (hrho.comp measurable_snd).mul (hrho.comp (measurable_snd.sub measurable_fst))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem translationError_measurable_of_measurable {N : ℕ} {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N)) :
    Measurable (translationError rho) := by
  have heq : translationError rho = fun z => 2 * massL2 rho - 2 * correlation rho z := by
    funext z
    exact translationError_eq h2 z
  rw [heq]
  exact measurable_const.sub (measurable_const.mul (correlation_measurable_of_measurable hrho))

/-- A proved linear displacement estimate pays the actual singular near
integrability at alpha=0. No zero-alpha finiteness is an input. -/
theorem fixedTrial_zero_near_integrable {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Integrable (fun z => criticalNearKernel N 0 z * translationError rho z) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let f : Profile N := fun z => criticalNearKernel N 0 z * translationError rho z
  have hmeas : Measurable f :=
    ((measurable_norm.pow_const (0 - (N : ℝ))).indicator measurableSet_ball).mul
      (translationError_measurable_of_measurable hrho h2)
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hdecay : ∀ᵐ z ∂(lebesgue N).restrict (Metric.ball (0 : Space N) 1),
      ‖f z‖ ≤ C * ‖z‖ ^ (-((N : ℝ) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with z hz hz0
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hp : ‖z‖ ^ (0 - (N : ℝ)) * ‖z‖ = ‖z‖ ^ (-((N : ℝ) - 1)) := by
      calc
        _ = ‖z‖ ^ (0 - (N : ℝ)) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖z‖ ^ ((0 - (N : ℝ)) + 1) := (Real.rpow_add hn _ _).symm
        _ = _ := by congr 1; ring
    change ‖criticalNearKernel N 0 z * translationError rho z‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (criticalNearIntegrand_nonneg 0 rho z),
      criticalNearKernel, indicator_of_mem hz]
    calc
      _ ≤ ‖z‖ ^ (0 - (N : ℝ)) * (C * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hlinear z) (Real.rpow_nonneg (norm_nonneg z) _)
      _ = C * (‖z‖ ^ (0 - (N : ℝ)) * ‖z‖) := by ring
      _ = _ := by rw [hp]
  have hI : IntegrableOn f (Metric.ball (0 : Space N) 1) (lebesgue N) :=
    integrableOn_ball_of_norm_le_rpow (by simpa only [finrank_euclideanSpace_fin] using hN)
      (by simp only [finrank_euclideanSpace_fin]; linarith) hdecay hmeas.aestronglyMeasurable
  have hsupp : (Metric.ball (0 : Space N) 1).indicator f = f := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, f, criticalNearKernel, indicator_of_notMem hz, zero_mul]
  simpa only [hsupp] using hI.integrable_indicator measurableSet_ball

theorem fixedTrial_near_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Tendsto (fun alpha : ℝ => nearTranslationIntegral alpha rho) (𝓝[>] (0 : ℝ))
      (𝓝 (nearTranslationIntegral 0 rho)) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let bound : Profile N := fun z => criticalNearKernel N 0 z * translationError rho z
  have hI : Integrable bound (lebesgue N) := fixedTrial_zero_near_integrable hN hrho h2 hlinear
  have hmeas : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun z => criticalNearKernel N alpha z * translationError rho z) (lebesgue N) := by
    apply Eventually.of_forall
    intro alpha
    exact (((measurable_norm.pow_const (alpha - (N : ℝ))).indicator measurableSet_ball).mul
      (translationError_measurable_of_measurable hrho h2)).aestronglyMeasurable
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hbound : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖criticalNearKernel N alpha z * translationError rho z‖ ≤ bound z := by
    filter_upwards [self_mem_nhdsWithin] with alpha ha
    filter_upwards [hne] with z hz0
    rw [Real.norm_eq_abs, abs_of_nonneg (criticalNearIntegrand_nonneg alpha rho z)]
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hn1 : ‖z‖ ≤ 1 := by
        exact (show ‖z‖ < 1 by simpa only [Metric.mem_ball, dist_zero_right] using hz).le
      have hp := Real.rpow_le_rpow_of_exponent_ge hn hn1
        (show 0 - (N : ℝ) ≤ alpha - (N : ℝ) by linarith [show 0 < alpha from ha])
      simpa only [bound, criticalNearKernel, indicator_of_mem hz, translationError] using
        mul_le_mul_of_nonneg_right hp (massL2_nonneg (rho - translate z rho))
    · simp only [bound, criticalNearKernel, indicator_of_notMem hz, zero_mul, le_refl]
  have halpha : Tendsto (fun alpha : ℝ => alpha) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (tendsto_id : Tendsto (fun alpha : ℝ => alpha) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
      nhdsWithin_le_nhds
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun alpha : ℝ => criticalNearKernel N alpha z * translationError rho z)
      (𝓝[>] (0 : ℝ)) (𝓝 (bound z)) := by
    filter_upwards [hne] with z hz0
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · have hp := (Real.continuousAt_const_rpow (norm_pos_iff.mpr hz0).ne').tendsto.comp
        (halpha.sub_const (N : ℝ))
      simpa only [bound, criticalNearKernel, indicator_of_mem hz, Function.comp_def] using
        hp.mul (tendsto_const_nhds : Tendsto (fun _alpha : ℝ => translationError rho z)
          (𝓝[>] (0 : ℝ)) (𝓝 (translationError rho z)))
    · simp only [bound, criticalNearKernel, indicator_of_notMem hz, zero_mul]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hI hpoint

/-- L1 pays an actual integrable majorant for the whole signed correlation. -/
theorem correlation_integrable_of_L1 {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) : Integrable (correlation rho) (lebesgue N) := by
  have h := weighted_correlation_integrable
    (pairIntegrable_L1_bounded (K := fun _ : Space N => (1 : ℝ)) h1 measurable_const
      zero_le_one (fun _ => by norm_num))
  simpa only [one_mul] using h

theorem fixedTrial_far_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h1 : Integrable rho (lebesgue N)) :
    Tendsto (fun alpha : ℝ => farCorrelationIntegral alpha rho) (𝓝[>] (0 : ℝ))
      (𝓝 (farCorrelationIntegral 0 rho)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hmeas : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun z => criticalFarKernel N alpha z * correlation rho z) (lebesgue N) :=
    Eventually.of_forall fun alpha =>
      ((criticalFarKernel_measurable N alpha).mul
        (correlation_measurable_of_measurable hrho)).aestronglyMeasurable
  have hsmall : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), alpha < (N : ℝ) :=
    (gt_mem_nhds hNr).filter_mono nhdsWithin_le_nhds
  have hbound : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖criticalFarKernel N alpha z * correlation rho z‖ ≤ |correlation rho z| := by
    filter_upwards [hsmall] with alpha ha
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (criticalFarKernel_abs_le_one ha.le z) (abs_nonneg (correlation rho z))
  have halpha : Tendsto (fun alpha : ℝ => alpha) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (tendsto_id : Tendsto (fun alpha : ℝ => alpha) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
      nhdsWithin_le_nhds
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun alpha : ℝ => criticalFarKernel N alpha z * correlation rho z)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalFarKernel N 0 z * correlation rho z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hn : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
      have hp := (Real.continuousAt_const_rpow (zero_lt_one.trans_le hn).ne').tendsto.comp
        (halpha.sub_const (N : ℝ))
      simpa only [criticalFarKernel, indicator_of_mem hz, Function.comp_def] using
        hp.mul (tendsto_const_nhds : Tendsto (fun _alpha : ℝ => correlation rho z)
          (𝓝[>] (0 : ℝ)) (𝓝 (correlation rho z)))
    · simp only [criticalFarKernel, indicator_of_notMem hz, zero_mul]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence (fun z => |correlation rho z|)
    hmeas hbound (by simpa only [Real.norm_eq_abs] using (correlation_integrable_of_L1 h1).norm) hpoint

theorem fixedTrial_pair_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (h2 : MemLp rho 2 (lebesgue N)) (h1 : Integrable rho (lebesgue N)) :
    Integrable (pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  have hn := pairIntegrable_L2_L1 h2 (rieszNear_integrable hN ha haN)
  have hf := pairIntegrable_L1_bounded h1 (criticalFarKernel_measurable N alpha)
    zero_le_one (criticalFarKernel_abs_le_one haN.le)
  apply (hn.add (hf.const_mul (rieszConstant N alpha))).congr
  exact Eventually.of_forall fun z => by
    simp only [pairIntegrand, Pi.add_apply]
    rw [congrFun (rieszKernel_eq_near_add_far N alpha) (z.1 - z.2),
      congrFun (rieszFar_eq_coefficient_raw haN) (z.1 - z.2)]
    ring

/-- Actual source fixed-trial expansion in the full real alpha variable,
with original Gamma coefficient and no supplied expansion or J value. -/
theorem fixedTrial_pairEnergy_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N))
    (h1 : Integrable rho (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Tendsto (fun alpha : ℝ =>
      (pairEnergy (rieszKernel N alpha) rho rho - massL2 rho) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm rho)) := by
  have hn := fixedTrial_near_tendsto hN hrho h2 hlinear
  have hf := fixedTrial_far_tendsto hN hrho h1
  have hc := rieszConstant_div_alpha_tendsto hN
  have hm := kernelMassFactor_first_order hN
  have hlim := ((hm.mul_const (massL2 rho)).sub ((hc.div_const 2).mul hn)).add (hc.mul hf)
  have hresult : Tendsto (fun alpha : ℝ =>
      ((kernelMassFactor N alpha - 1) / alpha) * massL2 rho -
        (rieszConstant N alpha / (2 * alpha)) * nearTranslationIntegral alpha rho +
        (rieszConstant N alpha / alpha) * farCorrelationIntegral alpha rho)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm rho)) := by
    convert hlim using 1
    · funext alpha
      ring
    · dsimp only [criticalForm]
      ring
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hsmall : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), alpha < (N : ℝ) :=
    (gt_mem_nhds hNr).filter_mono nhdsWithin_le_nhds
  apply hresult.congr'
  filter_upwards [self_mem_nhdsWithin, hsmall] with alpha ha haN
  exact (pairEnergy_first_order_identity hN ha haN h2
    (fixedTrial_pair_integrable hN ha haN h2 h1)).2.symm

/-- The actual volume-one ball pays every analytic fixed-trial input. -/
theorem ballTrial_pairEnergy_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun alpha : ℝ => (pairEnergy (rieszKernel N alpha) (ballTrial N) (ballTrial N) - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm (ballTrial N))) := by
  simpa only [ballTrial_massL2 hN] using fixedTrial_pairEnergy_first_order_tendsto hN
    (ballTrial_measurable N) (ballTrial_memLp N 2) (ballTrial_integrable N)
    (ballTrial_translationError_linear hN)

end TfcTf000.AlphaZero
end S02

section S03
/-!
# The actual original Newton center second derivative

F027 / G1.2. A genuine right limit of the density gives the weighted local
mass limit by integration between constant density bounds. OriginalCore pays
that limit for every original weak-radial ground state at all admissible p.
The actual Newton derivative on both sides of a ray then has derivative
-L/N at zero. The raw radial witness value at zero is not prescribed and no
second derivative is assumed. A spatial Hessian extension is separate.
-/



open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCenterSecond

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonCenter

private theorem radialMass_between {N : ℕ} (hN : 1 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {a b r : ℝ} (hr : 0 < r)
    (hb : ∀ s ∈ Ioc (0 : ℝ) r, a ≤ rho s ∧ rho s ≤ b) :
    a * (r ^ N / (N : ℝ)) ≤ radialMass N rho r ∧
      radialMass N rho r ≤ b * (r ^ N / (N : ℝ)) := by
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hI : IntervalIntegrable (fun s : ℝ => s ^ ((N : ℝ) - 1)) volume 0 r := by
    have hnat : Continuous (fun s : ℝ => s ^ (N - 1)) := by fun_prop
    have hnati : IntervalIntegrable (fun s : ℝ => s ^ (N - 1)) volume 0 r :=
      hnat.intervalIntegrable 0 r
    simpa only [← hcast, Real.rpow_natCast] using
      hnati
  have hIp : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1)) (Ioc (0 : ℝ) r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1 hI
  have hpow : (∫ s in (0 : ℝ)..r, s ^ ((N : ℝ) - 1)) = r ^ N / (N : ℝ) := by
    have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
    have hden : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsucc
    calc
      _ = ∫ s in (0 : ℝ)..r, s ^ (N - 1) := by
        simp only [← hcast, Real.rpow_natCast]
      _ = _ := by
        simpa only [hsucc, hden, zero_pow (by omega : N ≠ 0), sub_zero] using
          (integral_pow (a := (0 : ℝ)) (b := r) (N - 1))
  constructor
  · calc
      _ = ∫ s in (0 : ℝ)..r, a * s ^ ((N : ℝ) - 1) := by
        rw [intervalIntegral.integral_const_mul, hpow]
      _ ≤ radialMass N rho r := by
        simp only [radialMass, intervalIntegral.integral_of_le hr.le]
        apply setIntegral_mono_on (hIp.const_mul a)
          (hmass.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        intro s hs
        calc
          _ = s ^ ((N : ℝ) - 1) * a := mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hb s hs).1
            (Real.rpow_nonneg hs.1.le _)
  · calc
      radialMass N rho r ≤ ∫ s in (0 : ℝ)..r, b * s ^ ((N : ℝ) - 1) := by
        simp only [radialMass, intervalIntegral.integral_of_le hr.le]
        apply setIntegral_mono_on (hmass.mono_set Ioc_subset_Ioi_self)
          (hIp.const_mul b) measurableSet_Ioc
        intro s hs
        calc
          _ ≤ s ^ ((N : ℝ) - 1) * b := mul_le_mul_of_nonneg_left (hb s hs).2
            (Real.rpow_nonneg hs.1.le _)
          _ = _ := mul_comm _ _
      _ = _ := by rw [intervalIntegral.integral_const_mul, hpow]

/-- The source local mass expansion follows from the genuine density right
limit; no Taylor or mass asymptotic is assumed. -/
theorem radialMass_scaled_tendsto_origin {N : ℕ} (hN : 1 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {L : ℝ} (hlim : Tendsto rho (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => radialMass N rho r / r ^ N) (𝓝[>] 0) (𝓝 (L / (N : ℝ))) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro eps heps
  let eta : ℝ := eps * (N : ℝ) / 2
  have heta : 0 < eta := div_pos (mul_pos heps hNr) (by norm_num)
  obtain ⟨delta, hd, hdelta⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim eta heta
  refine ⟨delta, hd, ?_⟩
  intro r hr hdist
  have hr0 : 0 < r := hr
  have hrdelta : r < delta := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hr0] using hdist
  have hb : ∀ s ∈ Ioc (0 : ℝ) r, L - eta ≤ rho s ∧ rho s ≤ L + eta := by
    intro s hs
    have hsd : dist s (0 : ℝ) < delta := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_lt hrdelta
    have hc := hdelta hs.1 hsd
    rw [Real.dist_eq] at hc
    have hh := abs_lt.mp hc
    constructor <;> linarith
  have hi := radialMass_between hN hmass hr0 hb
  have hpr : 0 < r ^ N := pow_pos hr0 _
  have hlo : (L - eta) / (N : ℝ) ≤ radialMass N rho r / r ^ N := by
    apply (le_div_iff₀ hpr).mpr
    calc
      _ = (L - eta) * (r ^ N / (N : ℝ)) := by ring
      _ ≤ _ := hi.1
  have hhi : radialMass N rho r / r ^ N ≤ (L + eta) / (N : ℝ) := by
    apply (div_le_iff₀ hpr).mpr
    calc
      _ ≤ (L + eta) * (r ^ N / (N : ℝ)) := hi.2
      _ = _ := by ring
  have hetaval : eta / (N : ℝ) = eps / 2 := by
    dsimp only [eta]
    field_simp [hNr.ne']
  rw [sub_div, hetaval] at hlo
  rw [add_div, hetaval] at hhi
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

private theorem radialSlope_div_eq {N : ℕ} {rho : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    radialSlope N rho r / r = -(radialMass N rho r / r ^ N) := by
  have hpow : r ^ ((N : ℝ) - 1) * r = r ^ N := by
    have he : ((N : ℝ) - 1) + 1 = (N : ℝ) := by ring
    calc
      _ = r ^ ((N : ℝ) - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (N : ℝ) := by rw [← Real.rpow_add hr, he]
      _ = _ := Real.rpow_natCast r N
  rw [radialSlope_eq_quotient hr, div_div, hpow, neg_div]

/-- The first-order source expansion of the actual integrated slope at zero. -/
theorem radialSlope_div_tendsto_origin {N : ℕ} (hN : 1 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {L : ℝ} (hlim : Tendsto rho (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => radialSlope N rho r / r) (𝓝[>] 0) (𝓝 (-L / (N : ℝ))) := by
  have ht : Tendsto (fun r => -(radialMass N rho r / r ^ N))
      (𝓝[>] 0) (𝓝 (-L / (N : ℝ))) := by
    simpa only [neg_div] using (radialMass_scaled_tendsto_origin hN hmass hlim).neg
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (radialSlope_div_eq (mem_Ioi.mp hr)).symm

private theorem solution_potential_hasDerivAt_neg {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : r < 0) :
    HasDerivAt (fun t : ℝ => potential params u (t • theta.1))
      (-radialSlope params.N (fun s => |w.radial s| ^ params.p) (-r)) r := by
  have hd : HasDerivAt
      (fun t : ℝ => radialPotential params.N (fun s => |w.radial s| ^ params.p) (-t))
      (-radialSlope params.N (fun s => |w.radial s| ^ params.p) (-r)) r := by
    simpa only [Function.comp_def, id_eq, mul_neg_one] using
      (radialPotential_hasDerivAt_of_mass hN (solution_radialMass_integrable hu hp hN w)
        (neg_pos.mpr hr)).comp r (hasDerivAt_id' r).neg
  apply hd.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hr] with t ht
  have ht0 : t < 0 := mem_Iio.mp ht
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hnorm : ‖t • theta.1‖ = -t := by
    rw [norm_smul, Real.norm_eq_abs, htheta, abs_of_neg ht0, mul_one]
  have hx : t • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact neg_pos.mpr ht0)
  rw [solution_potential_eq_newton hu hp hN ha w hx, hnorm]

/-- OriginalCore supplies the genuine positive origin density limit. The
actual potential derivative then has second derivative -L/N at zero on every
unit ray, without an assumed center derivative or raw radial value. -/
theorem ground_potential_hasDerivAt_deriv_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun r : ℝ => |w.radial r| ^ params.p) (𝓝[>] 0) (𝓝 L) ∧
      HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
        (-L / (params.N : ℝ)) 0 := by
  obtain ⟨L, hL, hlim⟩ := TfcTf000.OriginalPositiveInverse.ground_radial_density_origin w hu
  have ht := radialSlope_div_tendsto_origin (by omega : 1 ≤ params.N)
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w) hlim
  have htfull := ht.comp tendsto_abs_nhdsNE_zero
  change Tendsto (fun r : ℝ =>
    radialSlope params.N (fun s => |w.radial s| ^ params.p) |r| / |r|)
    (𝓝[≠] 0) (𝓝 (-L / (params.N : ℝ))) at htfull
  refine ⟨L, hL, hlim, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field,
    solution_potential_deriv_zero hu.isSolution hu.isAdmissible hN ha w theta.1]
  simp only [sub_zero]
  apply htfull.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrne : r ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hr
  rcases lt_or_gt_of_ne hrne with hrneg | hrpos
  · rw [(solution_potential_hasDerivAt_neg hu.isSolution hu.isAdmissible hN ha w theta hrneg).deriv,
      abs_of_neg hrneg, div_neg, neg_div]
  · rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hrpos).deriv,
      abs_of_pos hrpos]

/-- The literal second derivative at zero equals the negative actual origin
density limit divided by N in every original admissible p sector. -/
theorem ground_potential_second_deriv_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun r : ℝ => |w.radial r| ^ params.p) (𝓝[>] 0) (𝓝 L) ∧
      deriv (deriv (fun t : ℝ => potential params u (t • theta.1))) 0 =
        -L / (params.N : ℝ) := by
  obtain ⟨L, hL, hlim, hd⟩ := ground_potential_hasDerivAt_deriv_zero hu hN ha w theta
  exact ⟨L, hL, hlim, hd.deriv⟩

end TfcTf000.NewtonCenterSecond
end S03

section S04
/-!
# The original Newton ODE at every actual positive interior radius

F027 / G1.3. Frozen canonical branch representatives pay the radial density
continuity input. Positive-half-line weighted L1 pays the local measurable
FTC input; no global measurability of the unconstrained negative-radius weak
witness is imposed. The actual potential derivative satisfies the source ODE
in all original p regimes, away from the actual compact-support interface.
No ODE or interior density continuity is assumed in the ground consumers.
-/



open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInterior

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.OriginalPositiveInverse

/-- The original weighted positive-half-line mass pays the FTC local
measurability requirement; no measurable negative-radius extension is needed. -/
theorem radialMass_hasDerivAt_of_mass {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) (hc : ContinuousAt rho r) :
    HasDerivAt (radialMass N rho) (r ^ ((N : ℝ) - 1) * rho r) r := by
  have hi : IntervalIntegrable (fun s => s ^ ((N : ℝ) - 1) * rho s) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
      (hmass.mono_set Ioc_subset_Ioi_self)
  exact intervalIntegral.integral_hasDerivAt_right hi
    ⟨Ioi (0 : ℝ), Ioi_mem_nhds hr, hmass.aestronglyMeasurable⟩
    ((continuousAt_id.rpow_const (Or.inl hr.ne')).mul hc)

/-- Differentiate the concrete source mass quotient using only its genuine
positive-half-line integrability and continuity at the interior point. -/
theorem radialSlope_hasDerivAt_of_mass {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) (hc : ContinuousAt rho r) :
    HasDerivAt (radialSlope N rho)
      (-((N : ℝ) - 1) / r * radialSlope N rho r - rho r) r := by
  have he : (1 - (N : ℝ)) - 1 = -(N : ℝ) := by ring
  have hp : HasDerivAt (fun t : ℝ => t ^ (1 - (N : ℝ)))
      ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) r := by
    simpa only [he] using Real.hasDerivAt_rpow_const (x := r) (p := 1 - (N : ℝ))
      (Or.inl hr.ne')
  have hcancel : r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr]
    have he' : ((N : ℝ) - 1) + (1 - (N : ℝ)) = 0 := by ring
    rw [he', Real.rpow_zero]
  have hcd : r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) = rho r := by
    calc
      _ = (r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) * rho r := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hdiv : r ^ (1 - (N : ℝ)) / r = r ^ (-(N : ℝ)) := by
    calc
      _ = r ^ ((1 - (N : ℝ)) - 1) := by
        simpa only [Real.rpow_one] using (Real.rpow_sub hr (1 - (N : ℝ)) 1).symm
      _ = _ := by rw [he]
  apply ((radialMass_hasDerivAt_of_mass hmass hr hc).neg.mul hp).congr_deriv
  change -(r ^ ((N : ℝ) - 1) * rho r) * r ^ (1 - (N : ℝ)) +
      (-radialMass N rho r) * ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) =
    -((N : ℝ) - 1) / r * (-radialMass N rho r * r ^ (1 - (N : ℝ))) - rho r
  calc
    _ = -(r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) +
        radialMass N rho r * ((1 - (N : ℝ)) * r ^ (-(N : ℝ)))) := by ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * r ^ (-(N : ℝ)) := by rw [hcd]; ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * (r ^ (1 - (N : ℝ)) / r) := by rw [hdiv]
    _ = _ := by simp only [div_eq_mul_inv]; ring

private theorem ground_radial_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hi : params.p < 2 ∨ r < w.supportRadius) : ContinuousAt w.radial r := by
  have hray : Continuous (fun t : ℝ => t • theta.1) := by fun_prop
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hcan := ground_canonical_p_lt_two w hu hp2
    have hc : ContinuousAt (fun t : ℝ => positiveGroundRepresentative params u (t • theta.1)) r :=
      (hcan.2.1.comp hray).continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht0 := mem_Ioi.mp ht
    have hn := norm_positive_smul_sphere theta ht0
    simpa only [hn, positiveGroundRepresentative] using
      ground_radial_inverse_p_lt_two w hu hp2 (x := t • theta.1) (by rwa [hn])
  · have hrR : r < w.supportRadius := hi.resolve_left (by rw [hp2]; exact lt_irrefl 2)
    have hcan := ground_canonical_p_eq_two w hu hp2
    have hc : ContinuousAt
        (fun t : ℝ => quadraticGroundRepresentative (params := params) w (t • theta.1)) r :=
      (hcan.2.1.comp hray).continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr, Iio_mem_nhds hrR] with t ht htR
    have ht0 := mem_Ioi.mp ht
    have htR' := mem_Iio.mp htR
    have hn := norm_positive_smul_sphere theta ht0
    have hxb : t • theta.1 ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using htR'
    simp only [quadraticGroundRepresentative, Set.indicator_of_mem hxb]
    simpa only [hn] using ground_radial_inverse_p_eq_two w hu hp2
      (x := t • theta.1) (by rwa [hn]) (by rwa [hn])
  · have hrR : r < w.supportRadius := hi.resolve_left (not_lt_of_ge hp2.le)
    have hcan := ground_canonical_p_gt_two w hu hp2
    have hn := norm_positive_smul_sphere theta hr
    have hxb : r • theta.1 ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using hrR
    have hvc : ContinuousAt (jumpGroundRepresentative (params := params) w) (r • theta.1) :=
      hcan.2.1.continuousAt (Metric.isOpen_ball.mem_nhds hxb)
    have hc : ContinuousAt
        (fun t : ℝ => jumpGroundRepresentative (params := params) w (t • theta.1)) r :=
      ContinuousAt.comp (f := fun t : ℝ => t • theta.1) (x := r) hvc hray.continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr, Iio_mem_nhds hrR] with t ht htR
    have ht0 := mem_Ioi.mp ht
    have htR' := mem_Iio.mp htR
    have hnt := norm_positive_smul_sphere theta ht0
    have hxt : t • theta.1 ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right, hnt] using htR'
    simp only [jumpGroundRepresentative, Set.indicator_of_mem hxt]
    simpa only [hnt] using ground_radial_inverse_p_gt_two w hu hp2
      (x := t • theta.1) (by rwa [hnt]) (by rwa [hnt])

/-- Frozen original branch representatives pay the density continuity input
at every actual positive interior radius in all three p regimes. -/
theorem ground_radial_density_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hi : params.p < 2 ∨ r < w.supportRadius) :
    ContinuousAt (fun s : ℝ => |w.radial s| ^ params.p) r :=
  (ground_radial_continuousAt hu w theta hr hi).abs.rpow_const (Or.inr hu.isAdmissible.p_pos.le)

/-- The actual original ray derivative satisfies the source interior equation;
the required continuity and mass integrability are conclusions of original inputs. -/
theorem ground_potential_hasDerivAt_deriv_interior {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (-((params.N : ℝ) - 1) / r *
        deriv (fun t : ℝ => potential params u (t • theta.1)) r - |w.radial r| ^ params.p) r := by
  have hd := radialSlope_hasDerivAt_of_mass
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w) hr
    (ground_radial_density_continuousAt hu w theta hr hi)
  rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hr).deriv]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta
    (mem_Ioi.mp ht)).deriv

/-- G1.3 for the unchanged actual potential of every original weak-radial
ground state, on the entire actual positive interior. No boundary C2 assertion. -/
theorem ground_radial_ode {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    deriv (deriv (fun t : ℝ => potential params u (t • theta.1))) r +
      ((params.N : ℝ) - 1) / r * deriv (fun t : ℝ => potential params u (t • theta.1)) r +
      |w.radial r| ^ params.p = 0 := by
  rw [(ground_potential_hasDerivAt_deriv_interior hu hN ha w theta hr hi).deriv]
  ring

end TfcTf000.NewtonInterior
end S04

section S05
/-!
# Actual normalized boundary flux of the original Riesz extension

F044 / TF006, CS duality and Cabre--Sire Proposition 3.9/Remark 3.11.
The actual convolution derivative precedes the kernel normalization.
The genuine dual Poisson trace then gives the original density flux at
every point. Its mass-one bound also pays the actual near-boundary
height-gradient estimate. No fractional inversion theorem is assumed.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem dualPoisson_source_row_integrable {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => poissonKernel N (1 - s) (x - z) y * rho z) (lebesgue N) := by
  have hI := (rieszExtension_hasDerivAt_height (by linarith : 0 < 2 * s) hN hrho x hy).1
  apply (hI.const_mul (-extensionConstant s * y ^ (1 - 2 * s))).congr
  apply Eventually.of_forall
  intro z
  change (-extensionConstant s * y ^ (1 - 2 * s)) *
    (extendedRieszHeightDerivative N (2 * s) (x - z) y * rho z) =
      poissonKernel N (1 - s) (x - z) y * rho z
  rw [← mul_assoc, extendedRieszKernel_normalized_dual hs hs1 hN (x - z) hy]

/-- Literal derivative of U, rather than a postulated extension flux. -/
theorem rieszExtension_normalized_flux_eq_poisson {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    -extensionConstant s * y ^ (1 - 2 * s) *
        deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y =
      poissonExtension (1 - s) rho x y := by
  rw [rieszExtension_deriv_height (by linarith : 0 < 2 * s) hN hrho x hy,
    poissonExtension_eq_source_row N (1 - s) rho x y]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change (-extensionConstant s * y ^ (1 - 2 * s)) *
    (extendedRieszHeightDerivative N (2 * s) (x - z) y * rho z) =
      poissonKernel N (1 - s) (x - z) y * rho z
  rw [← mul_assoc, extendedRieszKernel_normalized_dual hs hs1 hN (x - z) hy]

theorem rieszExtension_tendsto_normalized_flux {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hcont : Continuous rho)
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) :
    Tendsto (fun y : ℝ => -extensionConstant s * y ^ (1 - 2 * s) *
      deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y)
      (𝓝[>] 0) (𝓝 (rho x)) := by
  have h := poissonExtension_tendsto_trace N (sub_pos.mpr hs1) hcont hC x
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (rieszExtension_normalized_flux_eq_poisson hs hs1 hN hrho x (mem_Ioi.mp hy)).symm

theorem rieszExtension_deriv_height_bound {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hcont : Continuous rho)
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y‖ ≤
      (C / extensionConstant s) * y ^ (2 * s - 1) := by
  have hd : 0 < extensionConstant s := extensionConstant_pos hs hs1
  have hp : 0 < y ^ (1 - 2 * s) := Real.rpow_pos_of_pos hy _
  have h := poissonExtension_bound N (sub_pos.mpr hs1) hcont hC x hy
  rw [← rieszExtension_normalized_flux_eq_poisson hs hs1 hN hrho x hy] at h
  simp only [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hd, abs_of_pos hp] at h
  have hquot : ‖deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y‖ ≤
      C / (extensionConstant s * y ^ (1 - 2 * s)) := by
    apply (le_div_iff₀ (mul_pos hd hp)).2
    simpa only [Real.norm_eq_abs, mul_comm] using h
  have hinv : (y ^ (1 - 2 * s))⁻¹ = y ^ (2 * s - 1) := by
    rw [← Real.rpow_neg hy.le]
    congr 1
    ring
  calc
    _ ≤ C / (extensionConstant s * y ^ (1 - 2 * s)) := hquot
    _ = _ := by
      rw [div_mul_eq_div_div,
        div_eq_mul_inv (C / extensionConstant s) (y ^ (1 - 2 * s)), hinv]

/-- Every original ground satisfies the genuine normalized conormal limit. -/
theorem ground_rieszExtension_tendsto_normalized_flux {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (x : Space params.N) :
    Tendsto (fun y : ℝ => -extensionConstant (fractionalOrder params.alpha) * y ^ (1 - params.alpha) *
      deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y)
      (𝓝[>] 0) (𝓝 (plasmaDensity (params := params) w x)) := by
  obtain ⟨C, hCpos, hC⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hs := hp.order_pos_lt_one
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  have h := rieszExtension_tendsto_normalized_flux hs.1 hs.2 hp.dimension_gt_twice_order
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_continuous w hu hp.p_eq_two) hC x
  simpa only [hAlpha] using h

/-- Actual uniform-in-space near-boundary height-gradient control. -/
theorem ground_rieszExtension_height_gradient_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N, ∀ y : ℝ, 0 < y →
      ‖deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ≤
        C * y ^ (params.alpha - 1) := by
  obtain ⟨K, hK, hb⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hs := hp.order_pos_lt_one
  have hd := extensionConstant_pos hs.1 hs.2
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  refine ⟨K / extensionConstant (fractionalOrder params.alpha), div_nonneg hK hd.le, ?_⟩
  intro x y hy
  have h := rieszExtension_deriv_height_bound hs.1 hs.2 hp.dimension_gt_twice_order
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_continuous w hu hp.p_eq_two) hb x hy
  simpa only [hAlpha] using h

end TfcTf000.P2Fractional
end S05
