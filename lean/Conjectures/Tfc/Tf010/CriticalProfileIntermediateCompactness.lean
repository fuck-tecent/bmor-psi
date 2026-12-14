import Conjectures.Tfc.Tf004.SolutionRegularityYoung
import Conjectures.Tfc.Tf010.CriticalProfilePowerConvergence
import Conjectures.Tfc.Tf010.CriticalProfileRadialCompactness
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Whole-space intermediate-power radial compactness in the original direct method

F042 / TF029, original Section 1, (1.3). The actual L2 radial envelope at
zero and Lm radial envelope at infinity give integrable domination at EVERY
m < r < 2, including all m < 1. Genuine spatial AE Helly convergence then
pays the whole-space power error. The same strict subsequence works for
every such exponent. Unit limiting moments, optimality, generic Schwarz
existence and original ground existence are NOT supplied or concluded.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- Actual finite-power interpolation, without assuming a Banach exponent. -/
theorem memLp_between_finite_powers {N : ℕ} {a b r : ℝ}
    (ha : 0 < a) (har : a ≤ r) (hrb : r ≤ b) {f : Profile N}
    (hfa : MemLp f (ENNReal.ofReal a) (lebesgue N))
    (hfb : MemLp f (ENNReal.ofReal b) (lebesgue N)) :
    MemLp f (ENNReal.ofReal r) (lebesgue N) := by
  have hr : 0 < r := ha.trans_le har
  have hi := SolutionRegularity.absPow_integrable_between hfa.aestronglyMeasurable ha har hrb
    (finite_power_integrable ha hfa)
    (finite_power_integrable (hr.trans_le hrb) hfb)
  apply (integrable_norm_rpow_iff hfa.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).mp
  change Integrable (fun x : Space N => |f x| ^ r) (lebesgue N) at hi
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using hi

/-- Literal r-th power of the original radial moment envelope. -/
theorem radialEnvelope_rpow {N : ℕ} {a r R : ℝ} (hR : 0 < R) :
    radialEnvelope N a R ^ r =
      AlphaZero.unitVolume N ^ (-(r / a)) * R ^ (-(N : ℝ) * (r / a)) := by
  have hb : 0 < R ^ N * AlphaZero.unitVolume N :=
    mul_pos (pow_pos hR _) (AlphaZero.unitVolume_pos N)
  calc
    _ = (1 / (R ^ N * AlphaZero.unitVolume N)) ^ (r / a) := by
      unfold radialEnvelope
      rw [← Real.rpow_mul (one_div_pos.mpr hb).le]
      congr 1
      ring
    _ = (R ^ N * AlphaZero.unitVolume N) ^ (-(r / a)) := by
      rw [one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
    _ = (R ^ N) ^ (-(r / a)) * AlphaZero.unitVolume N ^ (-(r / a)) :=
      Real.mul_rpow (pow_nonneg hR.le _) (AlphaZero.unitVolume_pos N).le
    _ = _ := by
      rw [← Real.rpow_natCast R N, ← Real.rpow_mul hR.le]
      have he : (N : ℝ) * (-(r / a)) = -(N : ℝ) * (r / a) := by ring
      rw [he]
      exact mul_comm _ _

/-- Near radial powers are integrable at their actual strict exponent. -/
theorem corePower_integrable {N : ℕ} (hN : 1 ≤ N) {e : ℝ}
    (he : -(N : ℝ) < e) :
    Integrable ((Metric.ball (0 : Space N) 2).indicator
      (fun x => ‖x‖ ^ e)) (lebesgue N) := by
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by
    simpa only [finrank_euclideanSpace_fin] using hN
  have hsing : -e < (Module.finrank ℝ (Space N) : ℝ) := by
    simpa only [finrank_euclideanSpace_fin] using (neg_lt.mpr he)
  have hdecay : ∀ᵐ x ∂(lebesgue N).restrict (Metric.ball (0 : Space N) 2),
      ‖‖x‖ ^ e‖ ≤ 1 * ‖x‖ ^ (-(-e)) := by
    exact Eventually.of_forall fun x => by
      rw [neg_neg, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) e)]
  have hi : IntegrableOn (fun x : Space N => ‖x‖ ^ e)
      (Metric.ball (0 : Space N) 2) (lebesgue N) :=
    integrableOn_ball_of_norm_le_rpow hdim hsing hdecay
      (measurable_norm.pow_const e).aestronglyMeasurable
  exact hi.integrable_indicator measurableSet_ball

/-- The inner envelope is genuinely integrable for every r < 2. -/
theorem coreEnvelopePower_integrable {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr2 : r < 2) :
    Integrable ((Metric.ball (0 : Space N) 2).indicator
      (fun x => radialEnvelope N 2 ‖x‖ ^ r)) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have he : -(N : ℝ) < -(N : ℝ) * (r / 2) := by nlinarith
  have hi := (corePower_integrable hN he).const_mul
    (AlphaZero.unitVolume N ^ (-(r / 2)))
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  apply hi.congr
  filter_upwards [hne] with x hxne
  by_cases hx : x ∈ Metric.ball (0 : Space N) 2
  · simp only [indicator_of_mem hx]
    exact (radialEnvelope_rpow (norm_pos_iff.mpr hxne)).symm
  · simp only [indicator_of_notMem hx, mul_zero]

/-- The outer envelope is genuinely integrable for every m < r, with m>0. -/
theorem exteriorEnvelopePower_integrable {N : ℕ} (hN : 1 ≤ N)
    {m r : ℝ} (hm : 0 < m) (hmr : m < r) :
    Integrable ((exteriorSet N 1).indicator
      (fun x => radialEnvelope N m ‖x‖ ^ r)) (lebesgue N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hfrac : (1 : ℝ) < r / m := (lt_div_iff₀ hm).2 (by simpa only [one_mul] using hmr)
  have he : -(N : ℝ) * (r / m) < -(N : ℝ) := by nlinarith
  have hi := (exteriorPower_integrable hN (by norm_num : (0 : ℝ) < 1) he).const_mul
    (AlphaZero.unitVolume N ^ (-(r / m)))
  apply hi.congr
  filter_upwards with x
  by_cases hx : x ∈ exteriorSet N 1
  · have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hx
    simpa only [exteriorPower, indicator_of_mem hx] using (radialEnvelope_rpow hxpos).symm
  · simp only [exteriorPower, indicator_of_notMem hx, mul_zero]

/-- Actual spatial AE convergence and paid original moment envelopes give
whole-space strong power convergence, without recovering either endpoint. -/
theorem radial_intermediate_power_tendsto {N : ℕ} {m r : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hmr : m < r) (hr2 : r < 2)
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N m (f n)) (hradial : ∀ n, CenteredRadial (f n))
    (hrho_nonnegative : NonnegativeAE rho)
    (hrho_m : MemLp rho (ENNReal.ofReal m) (lebesgue N)) (hAm : localLq m rho ≤ 1)
    (hrho_two : MemLp rho 2 (lebesgue N)) (hAtwo : massL2 rho ≤ 1)
    (hrho_radial : CenteredRadial rho)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (rho x))) :
    Tendsto (fun n => localLq r (f n - rho)) atTop (𝓝 (0 : ℝ)) := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hr : 0 < r := hm.trans hmr
  let A : Profile N := (Metric.ball (0 : Space N) 2).indicator
    (fun x => radialEnvelope N 2 ‖x‖ ^ r)
  let B : Profile N := (exteriorSet N 1).indicator
    (fun x => radialEnvelope N m ‖x‖ ^ r)
  let bound : Profile N := fun x => 2 * (A x + B x)
  let F : ℕ → Profile N := fun n => absPow r (f n - rho)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |f n x - rho x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (((hclass n).memLp_two.aestronglyMeasurable.sub hrho_two.aestronglyMeasurable).norm.aemeasurable.pow_const r).aestronglyMeasurable
  have hI : Integrable bound (lebesgue N) := by
    exact (((coreEnvelopePower_integrable hN hr2).add
      (exteriorEnvelopePower_integrable hN hm hmr)).const_mul 2).congr
        (Eventually.of_forall fun x => rfl)
  have henn (a : ℝ) (x : Space N) : 0 ≤ radialEnvelope N a ‖x‖ :=
    Real.rpow_nonneg (div_nonneg zero_le_one
      (mul_nonneg (pow_nonneg (norm_nonneg x) _) (AlphaZero.unitVolume_pos N).le)) _
  have hAnn (x : Space N) : 0 ≤ A x := by
    by_cases hx : x ∈ Metric.ball (0 : Space N) 2
    · simp only [A, indicator_of_mem hx]
      exact Real.rpow_nonneg (henn 2 x) r
    · simp only [A, indicator_of_notMem hx, le_refl]
  have hBnn (x : Space N) : 0 ≤ B x := by
    by_cases hx : x ∈ exteriorSet N 1
    · simp only [B, indicator_of_mem hx]
      exact Real.rpow_nonneg (henn m x) r
    · simp only [B, indicator_of_notMem hx, le_refl]
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have henvm (n : ℕ) := centered_radial_ae_envelope hN hm (hclass n).memLp_m
    (hclass n).moment_m.le (hradial n)
  have henv2 (n : ℕ) : ∀ᵐ x ∂lebesgue N, x ≠ 0 →
      ‖f n x‖ ≤ radialEnvelope N 2 ‖x‖ := by
    have hmem : MemLp (f n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
      simpa only [ENNReal.ofReal_ofNat] using (hclass n).memLp_two
    have hmoment : localLq 2 (f n) ≤ 1 := by
      simpa only [localLq, absPow, Real.rpow_two, massL2] using (hclass n).moment_two.le
    exact centered_radial_ae_envelope hN (by norm_num) hmem hmoment (hradial n)
  have hrho_envm := centered_radial_ae_envelope hN hm hrho_m hAm hrho_radial
  have hrho_env2 : ∀ᵐ x ∂lebesgue N, x ≠ 0 → ‖rho x‖ ≤ radialEnvelope N 2 ‖x‖ := by
    have hmem : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
      simpa only [ENNReal.ofReal_ofNat] using hrho_two
    have hmoment : localLq 2 rho ≤ 1 := by
      simpa only [localLq, absPow, Real.rpow_two, massL2] using hAtwo
    exact centered_radial_ae_envelope hN (by norm_num) hmem hmoment hrho_radial
  have hbound (n : ℕ) : ∀ᵐ x ∂lebesgue N, ‖F n x‖ ≤ bound x := by
    filter_upwards [hne, (hclass n).nonnegative, hrho_nonnegative,
      henvm n, henv2 n, hrho_envm, hrho_env2] with x hxne hfnn hrhonn hfm hf2 hgm hg2
    have hFnorm : ‖F n x‖ = |f n x - rho x| ^ r := by
      change ‖(|f n x - rho x| ^ r : ℝ)‖ = |f n x - rho x| ^ r
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [hFnorm]
    have hdiff := nonnegative_power_difference_le hr.le hfnn hrhonn
    by_cases hx : x ∈ Metric.ball (0 : Space N) 2
    · have hfp : f n x ^ r ≤ radialEnvelope N 2 ‖x‖ ^ r := by
        apply Real.rpow_le_rpow hfnn _ hr.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hfnn] using hf2 hxne
      have hgp : rho x ^ r ≤ radialEnvelope N 2 ‖x‖ ^ r := by
        apply Real.rpow_le_rpow hrhonn _ hr.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hrhonn] using hg2 hxne
      have hAval : A x = radialEnvelope N 2 ‖x‖ ^ r := indicator_of_mem hx _
      change |f n x - rho x| ^ r ≤ 2 * (A x + B x)
      rw [hAval]
      linarith [hBnn x]
    · have hnorm : 2 ≤ ‖x‖ := by
        exact le_of_not_gt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
      have hxe : x ∈ exteriorSet N 1 := by change 1 < ‖x‖; linarith
      have hfp : f n x ^ r ≤ radialEnvelope N m ‖x‖ ^ r := by
        apply Real.rpow_le_rpow hfnn _ hr.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hfnn] using hfm hxne
      have hgp : rho x ^ r ≤ radialEnvelope N m ‖x‖ ^ r := by
        apply Real.rpow_le_rpow hrhonn _ hr.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hrhonn] using hgm hxne
      have hBval : B x = radialEnvelope N m ‖x‖ ^ r := indicator_of_mem hxe _
      change |f n x - rho x| ^ r ≤ 2 * (A x + B x)
      rw [hBval]
      linarith [hAnn x]
  have hpowcont : Continuous (fun v : ℝ => |v| ^ r) :=
    continuous_abs.rpow_const (fun _ => Or.inr hr.le)
  have hlim : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hpoint] with x hx
    have hz : Tendsto (fun n => f n x - rho x) atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using hx.sub_const (rho x)
    simpa only [F, absPow, Pi.sub_apply, Function.comp_def, abs_zero, Real.zero_rpow hr.ne'] using
      (hpowcont.tendsto (0 : ℝ)).comp hz
  have hi := tendsto_integral_of_dominated_convergence bound hF hI hbound hlim
  simpa only [localLq, F, integral_zero] using hi

/-- One actual Helly subsequence converges strongly at EVERY m<r<2.
No unit limiting moments, maximizing-limit premise or existence oracle. -/
theorem centered_density_sequence_intermediate_subsequence {N : ℕ} {m : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hm2 : m < 2)
    {f : ℕ → Profile N} (hclass : ∀ n, DensityClass N m (f n))
    (hradial : ∀ n, CenteredRadial (f n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto (fun n => f (sigma n) x) atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal m) (lebesgue N) ∧ localLq m rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho ≤ 1 ∧
      ∀ r : ℝ, m < r → r < 2 →
        MemLp rho (ENNReal.ofReal r) (lebesgue N) ∧
        Tendsto (fun n => localLq r (f (sigma n) - rho)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => eLpNorm (f (sigma n) - rho) (ENNReal.ofReal r) (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hAtwo⟩ :=
    centered_density_sequence_ae_subsequence hN hm hclass hradial
  refine ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hAtwo, ?_⟩
  intro r hmr hr2
  have hr : 0 < r := hm.trans hmr
  have hrho2 : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hrho_two
  have hmem := memLp_between_finite_powers hm hmr.le hr2.le hrho_m hrho2
  have hmemf (n : ℕ) : MemLp (f (sigma n)) (ENNReal.ofReal r) (lebesgue N) := by
    have hf2 : MemLp (f (sigma n)) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
      simpa only [ENNReal.ofReal_ofNat] using (hclass (sigma n)).memLp_two
    exact memLp_between_finite_powers hm hmr.le hr2.le (hclass (sigma n)).memLp_m hf2
  have hlimit := radial_intermediate_power_tendsto hN hm hmr hr2
    (fun n => hclass (sigma n)) (fun n => hradial (sigma n))
    hrho_nonnegative hrho_m hAm hrho_two hAtwo hrho_radial hpoint
  refine ⟨hmem, hlimit, ?_⟩
  exact eLpNorm_tendsto_zero_of_power_error hr
    (Eventually.of_forall fun n => (hmemf n).sub hmem) hlimit

end TfcTf000.CriticalProfile
