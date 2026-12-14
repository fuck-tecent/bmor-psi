import Conjectures.Tfc.Tf003.EndpointKernel
import Conjectures.Tfc.Tf028.CriticalLogDefinitions
import Conjectures.Tfc.Tf028.CriticalProfilePowerConvergence
import Conjectures.Tfc.Tf028.NearNewtonInteraction
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual near logarithmic kernels and their Riesz difference quotients

F045 / TF028, original proof Sections 2--3. The estimates apply to the
entire Euclidean space. They impose no support or height assumption on
any original ground state or limiting competitor. A fixed power majorant
is reused from the already proved generic EndpointKernel.scalar_deviation,
not from its separate unit-ball profile consumer.

The punctured near kernel has value zero at the origin. Its comparison
with the literal Riesz pair uses a paid null diagonal in later modules.
Here the logarithmic near kernel is genuinely in every finite positive
Lp, and its literal difference quotients converge strongly in Lp. The
actual far quotients are nonnegative and converge pointwise to the far
logarithmic kernel; no prelimit log moment or far domination is asserted.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- The actual punctured near Riesz difference quotient. -/
def nearDifferenceKernel (N : ℕ) (epsilon : ℝ) : Profile N :=
  ((Metric.ball (0 : Space N) 1) \ {0}).indicator
    (fun z => (‖z‖ ^ (-epsilon) - 1) / epsilon)

/-- The literal nonnegative far difference quotient. -/
def farDifferenceKernel (N : ℕ) (epsilon : ℝ) : Profile N :=
  ((Metric.ball (0 : Space N) 1)ᶜ).indicator
    (fun z => (1 - ‖z‖ ^ (-epsilon)) / epsilon)

theorem nearDifferenceKernel_measurable (N : ℕ) (epsilon : ℝ) :
    Measurable (nearDifferenceKernel N epsilon) :=
  (((measurable_norm.pow measurable_const).sub measurable_const).div measurable_const).indicator
    (measurableSet_ball.diff (measurableSet_singleton (0 : Space N)))

theorem farDifferenceKernel_measurable (N : ℕ) (epsilon : ℝ) :
    Measurable (farDifferenceKernel N epsilon) :=
  ((measurable_const.sub (measurable_norm.pow measurable_const)).div measurable_const).indicator
    measurableSet_ball.compl

theorem nearDifferenceKernel_nonneg (N : ℕ) {epsilon : ℝ}
    (he : 0 < epsilon) (z : Space N) : 0 ≤ nearDifferenceKernel N epsilon z := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1) \ {0}
  · have hz0 : z ≠ 0 := by simpa only [mem_singleton_iff] using hz.2
    have hz1 : ‖z‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz.1
    have hp : 1 ≤ ‖z‖ ^ (-epsilon) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hz0) hz1.le
        (by linarith)
    simp only [nearDifferenceKernel, indicator_of_mem hz]
    exact div_nonneg (sub_nonneg.mpr hp) he.le
  · simp only [nearDifferenceKernel, indicator_of_notMem hz, le_refl]

theorem farDifferenceKernel_nonneg (N : ℕ) {epsilon : ℝ}
    (he : 0 < epsilon) (z : Space N) : 0 ≤ farDifferenceKernel N epsilon z := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hz1 : 1 ≤ ‖z‖ := by
      have hn : ¬ ‖z‖ < 1 := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right] using hz
      exact le_of_not_gt hn
    have hp : ‖z‖ ^ (-epsilon) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hz1 (show -epsilon ≤ 0 by linarith)
    simp only [farDifferenceKernel, indicator_of_mem hz]
    exact div_nonneg (sub_nonneg.mpr hp) he.le
  · simp only [farDifferenceKernel, indicator_of_notMem hz, le_refl]

/-- A true derivative gives the actual difference-quotient limit. -/
theorem rpow_difference_quotient_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun epsilon : ℝ => (r ^ (-epsilon) - 1) / epsilon)
      (𝓝[>] 0) (𝓝 (-Real.log r)) := by
  have h : HasDerivAt (fun epsilon : ℝ => r ^ (-epsilon)) (-Real.log r) 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).neg).const_rpow hr
    simpa only [Pi.neg_apply, id_eq, neg_zero, Real.rpow_zero, mul_neg_one, mul_one] using hd
  have hs := h.tendsto_slope_zero_right
  simp only [zero_add, neg_zero, Real.rpow_zero, smul_eq_mul] at hs
  exact hs.congr' (Eventually.of_forall fun epsilon => by
    simp only [div_eq_mul_inv]
    ring)

/-- The point value at zero is fixed, rather than used as a singularity assumption. -/
theorem nearDifferenceKernel_tendsto (N : ℕ) (z : Space N) :
    Tendsto (fun epsilon : ℝ => nearDifferenceKernel N epsilon z)
      (𝓝[>] 0) (𝓝 (nearLogKernel N z)) := by
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1
  · by_cases hz0 : z = 0
    · subst z
      have hdiff : (0 : Space N) ∉ (Metric.ball (0 : Space N) 1) \ {0} := by simp
      simpa only [nearDifferenceKernel, indicator_of_notMem hdiff, nearLogKernel_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
    · have hdiff : z ∈ (Metric.ball (0 : Space N) 1) \ {0} :=
        ⟨hz, by simpa only [mem_singleton_iff] using hz0⟩
      simpa only [nearDifferenceKernel, indicator_of_mem hdiff,
        nearLogKernel, indicator_of_mem hz] using
          rpow_difference_quotient_tendsto (norm_pos_iff.mpr hz0)
  · have hdiff : z ∉ (Metric.ball (0 : Space N) 1) \ {0} := fun hx => hz hx.1
    simpa only [nearDifferenceKernel, indicator_of_notMem hdiff,
      nearLogKernel, indicator_of_notMem hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))

/-- All far points have a genuine logarithmic limit, including radius one. -/
theorem farDifferenceKernel_tendsto (N : ℕ) (z : Space N) :
    Tendsto (fun epsilon : ℝ => farDifferenceKernel N epsilon z)
      (𝓝[>] 0) (𝓝 (farLogKernel N z)) := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hz1 : 1 ≤ ‖z‖ := by
      have hn : ¬ ‖z‖ < 1 := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right] using hz
      exact le_of_not_gt hn
    have h := (rpow_difference_quotient_tendsto (lt_of_lt_of_le zero_lt_one hz1)).neg
    have hfar : Tendsto (fun epsilon : ℝ => (1 - ‖z‖ ^ (-epsilon)) / epsilon)
        (𝓝[>] 0) (𝓝 (Real.log ‖z‖)) := by
      simp only [neg_neg] at h
      exact h.congr' (Eventually.of_forall fun epsilon => by ring)
    simpa only [farDifferenceKernel, farLogKernel, indicator_of_mem hz] using hfar
  · simpa only [farDifferenceKernel, farLogKernel, indicator_of_notMem hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))

/-- The fixed all-space majorant is independent of epsilon and of every profile. -/
theorem nearDifferenceKernel_norm_le (N : ℕ) {epsilon d : ℝ}
    (he : 0 < epsilon) (hd : 0 < d) (hed : epsilon ≤ d) (z : Space N) :
    ‖nearDifferenceKernel N epsilon z‖ ≤ d⁻¹ * EndpointKernel.majorant N d z := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1) \ {0}
  · have hz0 : z ≠ 0 := by simpa only [mem_singleton_iff] using hz.2
    have hz1 : ‖z‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz.1
    have hB2 : z ∈ Metric.ball (0 : Space N) 2 := by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith
    have hs := EndpointKernel.scalar_deviation (norm_pos_iff.mpr hz0)
      (by linarith : ‖z‖ ≤ 2) hd he.le hed
    have hdiv : |‖z‖ ^ (-epsilon) - 1| / epsilon ≤
        (‖z‖ ^ (-d) + 2 ^ d) / d := by
      apply (div_le_iff₀ he).2
      calc
        _ ≤ (epsilon / d) * (‖z‖ ^ (-d) + 2 ^ d) := hs
        _ = _ := by ring
    simp only [nearDifferenceKernel, indicator_of_mem hz, Real.norm_eq_abs,
      abs_div, abs_of_pos he]
    calc
      _ ≤ (‖z‖ ^ (-d) + 2 ^ d) / d := hdiv
      _ = d⁻¹ * EndpointKernel.majorant N d z := by
        simp only [EndpointKernel.majorant, indicator_of_mem hB2, div_eq_mul_inv]
        ring
  · simp only [nearDifferenceKernel, indicator_of_notMem hz, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hd.le) (EndpointKernel.majorant_nonneg N d z)

/-- The logarithmic bound is obtained from the actual scalar limit. -/
theorem nearLogKernel_norm_le (N : ℕ) {d : ℝ} (hd : 0 < d) (z : Space N) :
    ‖nearLogKernel N z‖ ≤ d⁻¹ * EndpointKernel.majorant N d z := by
  apply le_of_tendsto (nearDifferenceKernel_tendsto N z).norm
  have hpos : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, 0 < epsilon := self_mem_nhdsWithin
  have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, epsilon < d :=
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hsmall] with epsilon he hed
  exact nearDifferenceKernel_norm_le N he hd hed.le z

/-- Actual finite membership for each positive prelimit difference kernel. -/
theorem nearDifferenceKernel_memLp {N : ℕ} (hN : 1 ≤ N) {epsilon d t : ℝ}
    (he : 0 < epsilon) (hd : 0 < d) (hed : epsilon ≤ d)
    (ht : 0 < t) (hdt : d * t < (N : ℝ)) :
    MemLp (nearDifferenceKernel N epsilon) (ENNReal.ofReal t) (lebesgue N) := by
  have hG := (EndpointKernel.majorant_memLp hN ht hdt).const_mul d⁻¹
  exact hG.mono' (nearDifferenceKernel_measurable N epsilon).aestronglyMeasurable
    (Eventually.of_forall (nearDifferenceKernel_norm_le N he hd hed))

/-- No radiality, density bound or support premise is needed for the near log kernel. -/
theorem nearLogKernel_memLp_of_majorant {N : ℕ} (hN : 1 ≤ N) {d t : ℝ}
    (hd : 0 < d) (ht : 0 < t) (hdt : d * t < (N : ℝ)) :
    MemLp (nearLogKernel N) (ENNReal.ofReal t) (lebesgue N) := by
  have hG := (EndpointKernel.majorant_memLp hN ht hdt).const_mul d⁻¹
  exact hG.mono' (nearLogKernel_measurable N).aestronglyMeasurable
    (Eventually.of_forall (nearLogKernel_norm_le N hd))

/-- Every positive finite Lebesgue power is available, including below one. -/
theorem nearLogKernel_memLp {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    MemLp (nearLogKernel N) (ENNReal.ofReal t) (lebesgue N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  let d : ℝ := (N : ℝ) / (2 * t)
  have hd : 0 < d := div_pos hn (mul_pos (by norm_num) ht)
  have hdt : d * t = (N : ℝ) / 2 := by
    dsimp [d]
    field_simp [ht.ne'] <;> ring
  apply nearLogKernel_memLp_of_majorant hN hd ht
  rw [hdt]
  linarith

/-- The actual source near difference quotients converge strongly in every L^t.
The common integrable majorant and genuine pointwise limit are proved above. -/
theorem nearDifferenceKernel_eLpNorm_tendsto_zero {N : ℕ} (hN : 1 ≤ N)
    {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (hdt : d * t < (N : ℝ)) :
    Tendsto (fun epsilon : ℝ => eLpNorm
      (nearDifferenceKernel N epsilon - nearLogKernel N)
      (ENNReal.ofReal t) (lebesgue N)) (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) := by
  let U : Profile N := fun z => (2 / d) * EndpointKernel.majorant N d z
  have hU : MemLp U (ENNReal.ofReal t) (lebesgue N) :=
    (EndpointKernel.majorant_memLp hN ht hdt).const_mul (2 / d)
  have hUi : Integrable (fun z : Space N => ‖U z‖ ^ t) (lebesgue N) := by
    simpa only [ENNReal.toReal_ofReal ht.le] using
      hU.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  have hpos : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, 0 < epsilon := self_mem_nhdsWithin
  have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, epsilon < d :=
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
  have hmeas : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (fun z : Space N => ‖nearDifferenceKernel N epsilon z - nearLogKernel N z‖ ^ t)
      (lebesgue N) := by
    apply Eventually.of_forall
    intro epsilon
    exact (((nearDifferenceKernel_measurable N epsilon).sub
      (nearLogKernel_measurable N)).norm.pow measurable_const).aestronglyMeasurable
  have hbound : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, ∀ᵐ z ∂lebesgue N,
      ‖‖nearDifferenceKernel N epsilon z - nearLogKernel N z‖ ^ t‖ ≤ ‖U z‖ ^ t := by
    filter_upwards [hpos, hsmall] with epsilon he hed
    apply Eventually.of_forall
    intro z
    have hUnn : 0 ≤ U z :=
      mul_nonneg (div_nonneg (by norm_num) hd.le) (EndpointKernel.majorant_nonneg N d z)
    have hnorm : ‖nearDifferenceKernel N epsilon z - nearLogKernel N z‖ ≤ ‖U z‖ := by
      have hUabs : ‖U z‖ = U z := by
        rw [Real.norm_eq_abs, abs_of_nonneg hUnn]
      rw [hUabs]
      calc
        _ ≤ ‖nearDifferenceKernel N epsilon z‖ + ‖nearLogKernel N z‖ := norm_sub_le _ _
        _ ≤ d⁻¹ * EndpointKernel.majorant N d z + d⁻¹ * EndpointKernel.majorant N d z := by
          exact add_le_add (nearDifferenceKernel_norm_le N he hd hed.le z)
            (nearLogKernel_norm_le N hd z)
        _ = U z := by simp only [U, div_eq_mul_inv]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm ht.le
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun epsilon : ℝ => ‖nearDifferenceKernel N epsilon z - nearLogKernel N z‖ ^ t)
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro z
    have hdiff : Tendsto
        (fun epsilon : ℝ => nearDifferenceKernel N epsilon z - nearLogKernel N z)
        (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using (nearDifferenceKernel_tendsto N z).sub_const (nearLogKernel N z)
    have hnorm : Tendsto
        (fun epsilon : ℝ => ‖nearDifferenceKernel N epsilon z - nearLogKernel N z‖)
        (𝓝[>] 0) (𝓝 (0 : ℝ)) := by simpa only [norm_zero] using hdiff.norm
    exact hnorm.rpow_const_nhds_zero ht
  have hI : Tendsto (fun epsilon : ℝ => ∫ z,
      ‖nearDifferenceKernel N epsilon z - nearLogKernel N z‖ ^ t ∂lebesgue N)
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun z : Space N => ‖U z‖ ^ t) hmeas hbound hUi hpoint
  have hpower : Tendsto
      (fun epsilon : ℝ => localLq t (nearDifferenceKernel N epsilon - nearLogKernel N))
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [localLq, absPow, Pi.sub_apply, Real.norm_eq_abs] using hI
  have hmem : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, MemLp
      (nearDifferenceKernel N epsilon - nearLogKernel N)
      (ENNReal.ofReal t) (lebesgue N) := by
    filter_upwards [hpos, hsmall] with epsilon he hed
    exact (nearDifferenceKernel_memLp hN he hd hed.le ht hdt).sub
      (nearLogKernel_memLp_of_majorant hN hd ht hdt)
  exact CriticalProfile.eLpNorm_tendsto_zero_of_power_error ht hmem hpower

end TfcTf000.CriticalLog
end
end


section

/-!
# Actual near form on the entire L1/Lbeta limiting class

F045 / TF028, original Sections 2--3. The density exponent is every beta>1,
including beta<2. Whole-space finite-power interpolation is reused from
SolutionRegularityYoung. The balanced exponents r=2beta/(beta+1) and
beta'=beta/(beta-1) feed the paid mixed Young integral criterion. No
L2-density, support, height, radiality or finite-far premise is introduced.

The row estimate uses the already proved actual convolution-row criterion
and the literal Holder bound with the unit beta moment. The resulting
near-energy bound is independent of the choice of full-class density.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- The actual conjugate exponent; beta is always fixed, rather than uniform to one. -/
def dualExponent (beta : ℝ) : ℝ := beta / (beta - 1)

def pairExponent (beta : ℝ) : ℝ := 2 * beta / (beta + 1)

theorem dualExponent_gt_one {beta : ℝ} (hb : 1 < beta) :
    1 < dualExponent beta := by
  dsimp only [dualExponent]
  apply (lt_div_iff₀ (sub_pos.mpr hb)).2
  linarith

theorem dualExponent_conjugate {beta : ℝ} (hb : 1 < beta) :
    1 / dualExponent beta + 1 / beta = 1 := by
  have hb0 : 0 < beta := zero_lt_one.trans hb
  dsimp only [dualExponent]
  field_simp [hb0.ne', (sub_pos.mpr hb).ne'] <;> ring

theorem pairExponent_data {beta : ℝ} (hb : 1 < beta) :
    1 < pairExponent beta ∧ pairExponent beta < 2 ∧
      pairExponent beta ≤ beta ∧
      2 / pairExponent beta + 1 / dualExponent beta = 2 := by
  have hb0 : 0 < beta := zero_lt_one.trans hb
  have hbp : 0 < beta + 1 := by linarith
  have hr1 : 1 < pairExponent beta := by
    dsimp only [pairExponent]
    apply (lt_div_iff₀ hbp).2
    linarith
  have hr2 : pairExponent beta < 2 := by
    dsimp only [pairExponent]
    apply (div_lt_iff₀ hbp).2
    linarith
  have hrb : pairExponent beta ≤ beta := by
    dsimp only [pairExponent]
    apply (div_le_iff₀ hbp).2
    have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ beta + 1 by linarith) hb0.le
    nlinarith only [h]
  refine ⟨hr1, hr2, hrb, ?_⟩
  dsimp only [pairExponent, dualExponent]
  field_simp [hb0.ne', hbp.ne', (sub_pos.mpr hb).ne'] <;> ring

/-- Paid whole-space interpolation, with no finite ambient-measure assumption. -/
theorem memLp_between_one_beta {N : ℕ} {f : Profile N} {beta r : ℝ}
    (hf1 : MemLp f 1 (lebesgue N))
    (hfb : MemLp f (ENNReal.ofReal beta) (lebesgue N))
    (hr1 : 1 ≤ r) (hrb : r ≤ beta) :
    MemLp f (ENNReal.ofReal r) (lebesgue N) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hb0 : 0 < beta := hr0.trans_le hrb
  have hi1 : Integrable (absPow (N := N) 1 f) (lebesgue N) := by
    change Integrable (fun x : Space N => |f x| ^ (1 : ℝ)) (lebesgue N)
    simpa only [Real.rpow_one, Real.norm_eq_abs] using
      (memLp_one_iff_integrable.mp hf1).norm
  have hib : Integrable (absPow (N := N) beta f) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hb0 hfb
  have hir := SolutionRegularity.absPow_integrable_between hf1.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 1) hr1 hrb hi1 hib
  apply (integrable_norm_rpow_iff hf1.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top).1
  change Integrable (fun x : Space N => |f x| ^ r) (lebesgue N) at hir
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using hir

/-- The generic signed mixed pair is finite on actual L1/Lbeta inputs. -/
theorem pair_integrable_of_one_beta {N : ℕ} {beta : ℝ} (hb : 1 < beta)
    {K f g : Profile N}
    (hf1 : MemLp f 1 (lebesgue N))
    (hfb : MemLp f (ENNReal.ofReal beta) (lebesgue N))
    (hg1 : MemLp g 1 (lebesgue N))
    (hgb : MemLp g (ENNReal.ofReal beta) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal (dualExponent beta)) (lebesgue N)) :
    Integrable (AlphaZero.pairIntegrand K f g) ((lebesgue N).prod (lebesgue N)) := by
  obtain ⟨hr1, hr2, hrb, hbalance⟩ := pairExponent_data hb
  exact (NearNewtonYoung.mixed_pair_data (zero_lt_one.trans hr1)
    (dualExponent_gt_one hb) hbalance
    (memLp_between_one_beta hf1 hfb hr1.le hrb)
    (memLp_between_one_beta hg1 hgb hr1.le hrb) hK).1

/-- Genuine absolute near-form integrability for EVERY limiting competitor. -/
theorem near_pair_integrable {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {f g : Profile N}
    (hf1 : MemLp f 1 (lebesgue N))
    (hfb : MemLp f (ENNReal.ofReal beta) (lebesgue N))
    (hg1 : MemLp g 1 (lebesgue N))
    (hgb : MemLp g (ENNReal.ofReal beta) (lebesgue N)) :
    Integrable (AlphaZero.pairIntegrand (nearLogKernel N) f g)
      ((lebesgue N).prod (lebesgue N)) :=
  pair_integrable_of_one_beta hb hf1 hfb hg1 hgb
    (nearLogKernel_memLp hN (zero_lt_one.trans (dualExponent_gt_one hb)))

theorem DensityClass.near_pair_integrable {N : ℕ} (hN : 1 ≤ N) {beta : ℝ}
    (hb : 1 < beta) {rho : Profile N} (hrho : DensityClass N beta rho) :
    Integrable (AlphaZero.pairIntegrand (nearLogKernel N) rho rho)
      ((lebesgue N).prod (lebesgue N)) :=
  TfcTf000.CriticalLog.near_pair_integrable hN hb
    hrho.memLp_one hrho.memLp_beta hrho.memLp_one hrho.memLp_beta

/-- Actual kernel norm used by every row, with no unknown profile-dependent constant. -/
def kernelRowConstant {N : ℕ} (beta : ℝ) (K : Profile N) : ℝ :=
  (∫ x, ‖K x‖ ^ dualExponent beta ∂lebesgue N) ^ (1 / dualExponent beta)

theorem kernelRowConstant_nonneg {N : ℕ} (beta : ℝ) (K : Profile N) :
    0 ≤ kernelRowConstant beta K :=
  Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _

/-- The finite unit beta moment gives a literal all-space absolute row bound. -/
theorem kernel_rows_unit_beta {N : ℕ} {beta : ℝ} (hb : 1 < beta)
    {K rho : Profile N}
    (hK : MemLp K (ENNReal.ofReal (dualExponent beta)) (lebesgue N))
    (hrho : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hB : localLq beta rho = 1) :
    ∀ x : Space N, Integrable (fun y => K (x - y) * rho y) (lebesgue N) ∧
      (∫ y, ‖K (x - y) * rho y‖ ∂lebesgue N) ≤ kernelRowConstant beta K := by
  have ht := dualExponent_gt_one hb
  have hconj := dualExponent_conjugate hb
  have hh : (dualExponent beta).HolderConjugate beta :=
    Real.holderConjugate_iff.mpr ⟨ht, by simpa only [one_div] using hconj⟩
  obtain ⟨C, hC, hrows⟩ := SolutionRegularity.convolution_rows_bounded ht hb hconj hK hrho
  intro x
  refine ⟨(hrows x).1, ?_⟩
  have hmp := Measure.measurePreserving_sub_left (lebesgue N) x
  have hKx : MemLp (fun y => K (x - y))
      (ENNReal.ofReal (dualExponent beta)) (lebesgue N) := hK.comp_measurePreserving hmp
  have h := integral_mul_norm_le_Lp_mul_Lq hh hKx hrho
  have htranslation : (∫ y, ‖K (x - y)‖ ^ dualExponent beta ∂lebesgue N) =
      ∫ y, ‖K y‖ ^ dualExponent beta ∂lebesgue N :=
    integral_sub_left_eq_self (fun y => ‖K y‖ ^ dualExponent beta) (lebesgue N) x
  have hmoment : (∫ y, ‖rho y‖ ^ beta ∂lebesgue N) = 1 := by
    simpa only [Real.norm_eq_abs, localLq, absPow] using hB
  rw [htranslation, hmoment, Real.one_rpow, mul_one] at h
  simpa only [norm_mul, kernelRowConstant] using h

/-- A unit nonnegative mass is also an actual unit absolute mass. -/
theorem DensityClass.norm_mass_eq_one {N : ℕ} {beta : ℝ} {rho : Profile N}
    (hrho : DensityClass N beta rho) : (∫ x, ‖rho x‖ ∂lebesgue N) = 1 := by
  calc
    _ = ∫ x, rho x ∂lebesgue N := by
      apply integral_congr_ae
      filter_upwards [hrho.nonnegative] with x hx
      have hxnn : 0 ≤ rho x := hx
      exact (Real.norm_eq_abs (rho x)).trans (abs_of_nonneg hxnn)
    _ = 1 := hrho.mass

/-- The actual pair and all rows are finite on the entire original limiting class. -/
theorem DensityClass.near_rows_data {N : ℕ} (hN : 1 ≤ N) {beta : ℝ}
    (hb : 1 < beta) {rho : Profile N} (hrho : DensityClass N beta rho) :
    ∀ x : Space N,
      Integrable (fun y => nearLogKernel N (x - y) * rho y) (lebesgue N) ∧
      |∫ y, nearLogKernel N (x - y) * rho y ∂lebesgue N| ≤
        kernelRowConstant beta (nearLogKernel N) := by
  have rows := kernel_rows_unit_beta hb
    (nearLogKernel_memLp hN (zero_lt_one.trans (dualExponent_gt_one hb)))
    hrho.memLp_beta hrho.beta_moment
  intro x
  refine ⟨(rows x).1, ?_⟩
  have hnorm : |∫ y, nearLogKernel N (x - y) * rho y ∂lebesgue N| ≤
      ∫ y, ‖nearLogKernel N (x - y) * rho y‖ ∂lebesgue N := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun y => nearLogKernel N (x - y) * rho y)
  exact hnorm.trans (rows x).2

/-- The full-class near energy has a fixed finite upper bound before compactness. -/
theorem DensityClass.nearEnergy_abs_le {N : ℕ} (hN : 1 ≤ N) {beta : ℝ}
    (hb : 1 < beta) {rho : Profile N} (hrho : DensityClass N beta rho) :
    |nearEnergy rho| ≤ kernelRowConstant beta (nearLogKernel N) := by
  have hi := hrho.near_pair_integrable hN hb
  have rows := kernel_rows_unit_beta hb
    (nearLogKernel_memLp hN (zero_lt_one.trans (dualExponent_gt_one hb)))
    hrho.memLp_beta hrho.beta_moment
  have heq : (∫ z, ‖AlphaZero.pairIntegrand (nearLogKernel N) rho rho z‖
      ∂((lebesgue N).prod (lebesgue N))) =
      ∫ x, ‖rho x‖ * (∫ y, ‖nearLogKernel N (x - y) * rho y‖ ∂lebesgue N) ∂lebesgue N := by
    rw [integral_prod _ hi.norm]
    simp only [AlphaZero.pairIntegrand, norm_mul, mul_assoc]
    simp_rw [integral_const_mul]
  have hbound : (∫ x, ‖rho x‖ * (∫ y, ‖nearLogKernel N (x - y) * rho y‖ ∂lebesgue N)
      ∂lebesgue N) ≤ kernelRowConstant beta (nearLogKernel N) := by
    have h := integral_mono_of_nonneg
      (Eventually.of_forall fun x => mul_nonneg (norm_nonneg (rho x))
        (integral_nonneg fun y => norm_nonneg (nearLogKernel N (x-y) * rho y)))
      ((memLp_one_iff_integrable.mp hrho.memLp_one).norm.mul_const
        (kernelRowConstant beta (nearLogKernel N)))
      (Eventually.of_forall fun x =>
        mul_le_mul_of_nonneg_left (rows x).2 (norm_nonneg (rho x)))
    rw [integral_mul_const, hrho.norm_mass_eq_one, one_mul] at h
    exact h
  calc
    _ ≤ ∫ z, ‖AlphaZero.pairIntegrand (nearLogKernel N) rho rho z‖
        ∂((lebesgue N).prod (lebesgue N)) := by
      simpa only [nearEnergy, AlphaZero.pairEnergy, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (AlphaZero.pairIntegrand (nearLogKernel N) rho rho)
    _ = _ := heq
    _ ≤ _ := hbound

/-- Nonnegativity is paid on the actual product measure, with no pointwise class restriction. -/
theorem DensityClass.nearEnergy_nonneg {N : ℕ} {beta : ℝ} {rho : Profile N}
    (hrho : DensityClass N beta rho) : 0 ≤ nearEnergy rho := by
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  apply integral_nonneg_of_ae
  filter_upwards [hfst, hsnd] with z hz1 hz2
  have hz1' : 0 ≤ rho z.1 := hz1
  have hz2' : 0 ≤ rho z.2 := hz2
  exact mul_nonneg (mul_nonneg hz1' (nearLogKernel_nonneg N (z.1-z.2))) hz2'

end TfcTf000.CriticalLog
end
end
