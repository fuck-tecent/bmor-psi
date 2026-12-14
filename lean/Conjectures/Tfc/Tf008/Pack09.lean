import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Conjectures.Tfc.Tf000.UniversalIntegrability
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Conjectures.Tfc.Tf008.Pack03
import Conjectures.Tfc.Tf008.Pack07

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# The actual interior ball finite-part convolution

F040, original (6.2)-(6.3). The truncated singular row is proved integrable
by its literal cutoff and finite ball support. The existing actual polar
pullback and Fubini give the angular-first integral; the scalar radial row
is the proved integral of 1/r between the cutoff and the actual ray distance.
Opposite rays, including the actual S^0 measure, then give the source's
explicit logarithmic finite part. No representation or convergence oracle
is used. The interior indicator trial and its pairing/restoration remain
separate consumers of this formula.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

open TfcTf000.NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def cutoffBallIntegrand (N : ℕ) (R delta : ℝ) (x : Space N) : Profile N :=
  {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R}.indicator
    (fun z => ‖z‖ ^ (-(N : ℝ)))

def cutoffBallIntegral (N : ℕ) (R delta : ℝ) (x : Space N) : ℝ :=
  ∫ z, cutoffBallIntegrand N R delta x z ∂lebesgue N

def ballFinitePart (N : ℕ) (R delta : ℝ) (x : Space N) : ℝ :=
  firstCoefficient N * TfcTf000.ballIndicator N R x +
    (cutoffBallIntegral N R delta x - sphereCoefficient N * Real.log (1 / delta) *
      TfcTf000.ballIndicator N R x) / sphereCoefficient N

theorem cutoffBallIntegrand_measurable (N : ℕ) (R delta : ℝ) (x : Space N) :
    Measurable (cutoffBallIntegrand N R delta x) := by
  have hS : MeasurableSet {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt (measurable_const.sub measurable_id).norm measurable_const)
  exact (measurable_norm.pow_const _).indicator hS

/-- The cutoff is positive and the literal translated ball has finite support;
these facts pay whole-row integrability before the polar change of variables. -/
theorem cutoffBallIntegrand_integrable {N : ℕ} {R delta : ℝ} (hd : 0 < delta)
    (x : Space N) : Integrable (cutoffBallIntegrand N R delta x) (lebesgue N) := by
  let C : ℝ := delta ^ (-(N : ℝ))
  let L : ℝ := ‖x‖ + R + 1
  have hC : 0 ≤ C := Real.rpow_nonneg hd.le _
  have hmajor : Integrable (fun z => C * TfcTf000.ballIndicator N L z) (lebesgue N) :=
    (memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 L)).const_mul C
  apply hmajor.mono' (cutoffBallIntegrand_measurable N R delta x).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  by_cases hz : delta < ‖z‖ ∧ ‖x - z‖ < R
  · have htriangle : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      calc
        _ = ‖x - (x - z)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hzL : z ∈ Metric.ball (0 : Space N) L := by
      simp only [Metric.mem_ball, dist_zero_right]
      dsimp only [L]
      linarith
    have hpower : ‖z‖ ^ (-(N : ℝ)) ≤ C :=
      Real.rpow_le_rpow_of_nonpos hd hz.1.le (neg_nonpos.mpr (Nat.cast_nonneg N))
    have hS : z ∈ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hz
    have hc : cutoffBallIntegrand N R delta x z = ‖z‖ ^ (-(N : ℝ)) :=
      indicator_of_mem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
    rw [hc, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
      TfcTf000.ballIndicator, indicator_of_mem hzL, mul_one]
    exact hpower
  · have hb : 0 ≤ TfcTf000.ballIndicator N L z := by
      by_cases hzb : z ∈ Metric.ball (0 : Space N) L
      · simp only [TfcTf000.ballIndicator, indicator_of_mem hzb, zero_le_one]
      · simp only [TfcTf000.ballIndicator, indicator_of_notMem hzb, le_refl]
    have hS : z ∉ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hz
    have hc : cutoffBallIntegrand N R delta x z = 0 :=
      indicator_of_notMem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
    rw [hc, norm_zero]
    exact mul_nonneg hC hb

/-- Binding to the literal source cutoff convolution, including the unchanged
open cutoff and actual translated ball indicator. -/
theorem cutoffBallIntegral_eq_literal (N : ℕ) (R delta : ℝ) (x : Space N) :
    cutoffBallIntegral N R delta x =
      ∫ z in {z : Space N | delta < ‖z‖},
        ‖z‖ ^ (-(N : ℝ)) * TfcTf000.ballIndicator N R (x - z) ∂lebesgue N := by
  rw [cutoffBallIntegral, ← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  by_cases hd : delta < ‖z‖ <;> by_cases hb : ‖x - z‖ < R <;>
    simp [cutoffBallIntegral, cutoffBallIntegrand, TfcTf000.ballIndicator,
      Metric.mem_ball, dist_zero_right, hd, hb]

private theorem integral_radial_weight (n : ℕ) (g : ℝ → ℝ) :
    (∫ s : Ioi (0 : ℝ), g s ∂Measure.volumeIoiPow n) =
      ∫ s in Ioi (0 : ℝ), s ^ n * g s := by
  unfold Measure.volumeIoiPow
  change (∫ s : Ioi (0 : ℝ), g s
      ∂(volume.comap Subtype.val).withDensity
        (fun s => (Real.toNNReal (s.1 ^ n) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const n).real_toNNReal]
  calc
    (∫ s : Ioi (0 : ℝ), Real.toNNReal (s.1 ^ n) • g s
        ∂volume.comap Subtype.val) =
        ∫ s : Ioi (0 : ℝ), s.1 ^ n * g s ∂volume.comap Subtype.val := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun s => by
        change Real.toNNReal (s.1 ^ n) • g s.1 = s.1 ^ n * g s.1
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg s.2.out.le n), smul_eq_mul])
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun s => s ^ n * g s)

/-- The paid polar pullback is integrated in the angular-first order needed
for the actual nonradial translated cutoff row. -/
theorem integral_eq_angular_polar {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    (∫ z, f z ∂lebesgue N) =
      ∫ theta : UnitSphere N,
        (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * f (r • theta.1)) ∂angularMeasure N := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hprod := polar_integrable hN hf
  calc
    (∫ z, f z ∂lebesgue N) =
        ∫ z : ({(0 : Space N)}ᶜ : Set (Space N)), f z
          ∂(lebesgue N).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = ∫ z, polarIntegrand N f z
          ∂(angularMeasure N).prod (Measure.volumeIoiPow (N - 1)) := by
      have h := (lebesgue N).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd (Space N)).measurableEmbedding (polarIntegrand N f)
      simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply,
        angularMeasure, finrank_euclideanSpace_fin] using h
    _ = ∫ theta : UnitSphere N, (∫ r : Ioi (0 : ℝ),
          f (r.1 • theta.1) ∂Measure.volumeIoiPow (N - 1)) ∂angularMeasure N := by
      simpa only [polarIntegrand_apply] using integral_prod (polarIntegrand N f) hprod
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun theta =>
        integral_radial_weight (N - 1) (fun r => f (r • theta.1))

theorem cutoffBall_radial_row {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) (theta : UnitSphere N) :
    (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * cutoffBallIntegrand N R delta x (r • theta.1)) =
      Real.log (backwardRayDistance R x theta) - Real.log delta := by
  let d := backwardRayDistance R x theta
  have hdpos : 0 < d := backwardRayDistance_pos hR hx theta
  have hdd : delta < d := backwardRayDistance_gt_clearance hR hx theta hd.le hdx
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Ioo delta d).indicator (fun r : ℝ => r⁻¹) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change r ^ (N - 1) * cutoffBallIntegrand N R delta x (r • theta.1) =
        (Ioo delta d).indicator (fun r : ℝ => r⁻¹) r
      have hrpos : 0 < r := hr
      have hn := norm_positive_smul_sphere theta hrpos
      have hball := norm_sub_smul_lt_radius_iff hR hx theta hrpos.le
      by_cases hcut : r ∈ Ioo delta d
      · have hδ : delta < ‖r • theta.1‖ := by rw [hn]; exact hcut.1
        have hB : ‖x - r • theta.1‖ < R := hball.mpr hcut.2
        have hS : r • theta.1 ∈ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := ⟨hδ, hB⟩
        have hc : cutoffBallIntegrand N R delta x (r • theta.1) =
            ‖r • theta.1‖ ^ (-(N : ℝ)) :=
          indicator_of_mem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
        rw [hc, hn, indicator_of_mem hcut]
        rw [← Real.rpow_natCast, Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add hrpos]
        convert Real.rpow_neg_one r using 1 <;> ring
      · have hnot : ¬(delta < ‖r • theta.1‖ ∧ ‖x - r • theta.1‖ < R) := by
          intro h
          apply hcut
          exact ⟨by simpa only [hn] using h.1, hball.mp h.2⟩
        have hS : r • theta.1 ∉ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hnot
        have hc : cutoffBallIntegrand N R delta x (r • theta.1) = 0 :=
          indicator_of_notMem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
        simp only [hc, indicator_of_notMem hcut, mul_zero]
    _ = ∫ r in Ioo delta d, r⁻¹ := by
      rw [setIntegral_indicator measurableSet_Ioo]
      have hsub : Ioo delta d ⊆ Ioi (0 : ℝ) := fun r hr => hd.trans hr.1
      rw [inter_eq_right.mpr hsub]
    _ = Real.log (d / delta) := by
      have h := integral_inv_of_pos hd hdpos
      rw [intervalIntegral.integral_of_le hdd.le, integral_Ioc_eq_integral_Ioo] at h
      exact h
    _ = _ := Real.log_div hdpos.ne' hd.ne'

/-- Exact actual cutoff row, obtained only after its whole-space integrability,
the actual polar map and radial log integral have been paid. -/
theorem cutoffBallIntegral_exact {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) :
    cutoffBallIntegral N R delta x =
      sphereCoefficient N * (Real.log (R ^ 2 - ‖x‖ ^ 2) / 2 - Real.log delta) := by
  rw [cutoffBallIntegral, integral_eq_angular_polar hN (cutoffBallIntegrand_integrable hd x)]
  calc
    _ = ∫ theta : UnitSphere N,
        (Real.log (backwardRayDistance R x theta) - Real.log delta) ∂angularMeasure N :=
      integral_congr_ae (Eventually.of_forall (cutoffBall_radial_row hN hR hd hx hdx))
    _ = _ := by
      rw [integral_sub (backwardRayLog_integrable hR hx) (integrable_const _),
        integral_const, smul_eq_mul, backwardRayLog_average hN hR hx,
        angularMeasure_mass_allN hN]
      ring

/-- The source's actual finite-part convolution has the explicit all-N
interior log value, already constant for every sufficiently small cutoff. -/
theorem ballFinitePart_interior {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) :
    ballFinitePart N R delta x = firstCoefficient N + Real.log (R ^ 2 - ‖x‖ ^ 2) / 2 := by
  have hB : x ∈ Metric.ball (0 : Space N) R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  simp only [ballFinitePart, TfcTf000.ballIndicator, indicator_of_mem hB, mul_one,
    cutoffBallIntegral_exact hN hR hd hx hdx, one_div, Real.log_inv]
  field_simp [(sphereCoefficient_pos hN).ne']
  <;> ring

end TfcTf000.AlphaZero
end S01

section S02
/-!
# Actual uniform near/far upper bound at alpha zero

F040, source Sections 3--4 and the root-approved within-source strict-branch
adaptation. Every final consumer is an original full-real own-P ground,
normalized by the actual source gauge. The far constant is the integral of
ONE fixed kernel, independent of alpha and the state. In 1<p<2 its Lt moment
is proved finite. In p>=2 the actual density L1 bound is used, including the
critical m=2/p<1 range. No HLS constant limit, interaction limit, compactness,
correlation bound or target shape is supplied as a premise.
-/

open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000.AlphaZero

def rawFarKernel (N : ℕ) (a : ℝ) : Profile N :=
  fun x => (rieszConstant N a)⁻¹ * rieszFarKernel N a x

def farExponent (p : ℝ) : ℝ := 1 / (2 - p)

def alphaZeroWindow (N : ℕ) (p : ℝ) : ℝ := (N : ℝ) * min 1 (p - 1) / 2

def farCost (N : ℕ) (p a : ℝ) : ℝ :=
  if p < 2 then (∫ x, |rawFarKernel N a x| ^ farExponent p ∂lebesgue N) ^
    (1 / farExponent p) else 4

theorem alphaZeroWindow_pos {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    0 < alphaZeroWindow N p := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  exact half_pos (mul_pos hn (lt_min zero_lt_one (sub_pos.mpr hp)))

theorem alphaZeroWindow_lt_N {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    alphaZeroWindow N p < (N : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hle := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (p - 1)) hn.le
  unfold alphaZeroWindow
  nlinarith

theorem alphaZeroWindow_lt_critical {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    alphaZeroWindow N p < (N : ℝ) * (p - 1) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hpos := mul_pos hn (sub_pos.mpr hp)
  have hle := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (p - 1)) hn.le
  unfold alphaZeroWindow
  nlinarith

private theorem farKernel_norm_le_coefficient {N : ℕ} {a : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (x : Space N) :
    |rieszFarKernel N a x| ≤ rieszConstant N a := by
  by_cases hx : x ∈ Metric.ball (0 : Space N) 1
  · have hxc : x ∉ (Metric.ball (0 : Space N) 1)ᶜ := not_not.mpr hx
    simpa only [rieszFarKernel, indicator_of_notMem hxc, abs_zero]
      using (rieszConstant_pos ha haN).le
  · have hn : 1 ≤ ‖x‖ := by
      have hnot : ¬ ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      exact le_of_not_gt hnot
    have hpow := Real.rpow_le_rpow_of_exponent_le hn (sub_nonpos.mpr haN.le)
    rw [Real.rpow_zero] at hpow
    have hxc : x ∈ (Metric.ball (0 : Space N) 1)ᶜ := hx
    rw [rieszFarKernel, indicator_of_mem hxc, ← Real.norm_eq_abs, norm_rieszKernel ha haN]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (rieszConstant_pos ha haN).le

theorem farKernel_le_fixed_raw {N : ℕ} {alpha a : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (halpha : 0 < alpha)
    (halphaa : alpha ≤ a) (x : Space N) :
    |rieszFarKernel N alpha x| ≤ rieszConstant N alpha * |rawFarKernel N a x| := by
  have halphaN : alpha < (N : ℝ) := halphaa.trans_lt haN
  have hc := rieszConstant_pos ha haN
  by_cases hx : x ∈ Metric.ball (0 : Space N) 1
  · have hxc : x ∉ (Metric.ball (0 : Space N) 1)ᶜ := not_not.mpr hx
    simp only [rieszFarKernel, indicator_of_notMem hxc, rawFarKernel, mul_zero, abs_zero, le_refl]
  · have hn : 1 ≤ ‖x‖ := by
      have hnot : ¬ ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      exact le_of_not_gt hnot
    have hxc : x ∈ (Metric.ball (0 : Space N) 1)ᶜ := hx
    have hraw : |rawFarKernel N a x| = ‖x‖ ^ (a - (N : ℝ)) := by
      rw [rawFarKernel, abs_mul, abs_of_pos (inv_pos.mpr hc), rieszFarKernel, indicator_of_mem hxc,
        ← Real.norm_eq_abs, norm_rieszKernel ha haN]
      field_simp [hc.ne']
    rw [hraw, rieszFarKernel, indicator_of_mem hxc, ← Real.norm_eq_abs,
      norm_rieszKernel halpha halphaN]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (sub_le_sub_right halphaa _))
      (rieszConstant_pos halpha halphaN).le

theorem rawFarKernel_memLp {N : ℕ} (hN : 1 ≤ N) {a t : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (ht : 0 < t)
    (hfar : (N : ℝ) < ((N : ℝ) - a) * t) :
    MemLp (rawFarKernel N a) (ENNReal.ofReal t) (lebesgue N) :=
  (rieszFarKernel_memLp hN ha haN ht hfar).const_mul _

private theorem small_p_far_exponents {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    0 < 2 / p ∧ 1 < farExponent p ∧ 2 / (2 / p) + 1 / farExponent p = 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd : 0 < 2 - p := sub_pos.mpr hp2
  refine ⟨div_pos two_pos hp0, ?_, ?_⟩
  · unfold farExponent
    rw [lt_div_iff₀ hd]
    linarith
  · unfold farExponent
    field_simp [hp0.ne', hd.ne'] <;> ring

private theorem small_p_far_condition {N : ℕ} {p a : ℝ} (hp2 : p < 2)
    (ha : a < (N : ℝ) * (p - 1)) :
    (N : ℝ) < ((N : ℝ) - a) * farExponent p := by
  unfold farExponent
  rw [mul_one_div, lt_div_iff₀ (sub_pos.mpr hp2)]
  nlinarith

/-- Actual fixed-kernel quantitative bound in the ordinary Young range. -/
theorem normalized_far_bound_of_p_lt_two {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w)
    (hp2 : params.p < 2) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 w = 1) {a : ℝ} (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : params.alpha ≤ a) :
    |pairEnergy (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w)| ≤
      rieszConstant params.N params.alpha *
        (∫ x, |rawFarKernel params.N a x| ^ farExponent params.p ∂lebesgue params.N) ^
          (1 / farExponent params.p) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  obtain ⟨hr, ht, hbalance⟩ := small_p_far_exponents hp.p_gt_one hp2
  have heq : params.p * (2 / params.p) = 2 := by field_simp [hp.p_pos.ne']
  have hlo : 2 ≤ params.p * (2 / params.p) := heq.ge
  have hhi : params.p * (2 / params.p) ≤ params.q := by
    rw [heq]
    exact hp.q_gt_two.le
  have hrho := hw.density_memLp hp hr hlo hhi
  have hnorm : (∫ x, |absPow params.p w x| ^ (2 / params.p) ∂lebesgue params.N) = 1 := by
    change localLq (2 / params.p) (absPow params.p w) = 1
    rw [density_m_moment hp.p_pos, hA]
  have ht0 : 0 < farExponent params.p := zero_lt_one.trans ht
  have hraw := rawFarKernel_memLp hp.1 ha haN ht0 (small_p_far_condition hp2 hac)
  have hfar := rieszFarKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N ht0
    (small_p_far_condition hp2 (halpha.trans_lt hac))
  have hi : Integrable (pairIntegrand (rieszFarKernel params.N params.alpha)
      (absPow params.p w) (absPow params.p w))
      ((lebesgue params.N).prod (lebesgue params.N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hfar
  have hj : Integrable (pairIntegrand (rawFarKernel params.N a)
      (absPow params.p w) (absPow params.p w))
      ((lebesgue params.N).prod (lebesgue params.N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hraw
  have hc := rieszConstant_pos hp.alpha_pos hp.alpha_lt_N
  have hbound := pair_norm_integral_bound_unit_moment hr ht hbalance hrho hraw hnorm
  calc
    _ ≤ ∫ z, ‖pairIntegrand (rieszFarKernel params.N params.alpha)
        (absPow params.p w) (absPow params.p w) z‖
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using norm_integral_le_integral_norm
        (pairIntegrand (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w))
    _ ≤ ∫ z, rieszConstant params.N params.alpha *
        ‖pairIntegrand (rawFarKernel params.N a) (absPow params.p w) (absPow params.p w) z‖
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_mono_ae hi.norm (hj.norm.const_mul _)
      exact Filter.Eventually.of_forall fun z => by
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]
        calc
          _ ≤ |absPow params.p w z.1| *
              (rieszConstant params.N params.alpha * |rawFarKernel params.N a (z.1 - z.2)|) *
                |absPow params.p w z.2| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (farKernel_le_fixed_raw ha haN hp.alpha_pos halpha _) (abs_nonneg _))
              (abs_nonneg _)
          _ = _ := by ring
    _ = rieszConstant params.N params.alpha *
        (∫ z, ‖pairIntegrand (rawFarKernel params.N a) (absPow params.p w) (absPow params.p w) z‖
          ∂((lebesgue params.N).prod (lebesgue params.N))) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hc.le

/-- Actual m<=1 range, including p=2: L1 times a bounded far kernel. -/
theorem normalized_far_bound_of_two_le_p {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hp2 : 2 ≤ params.p)
    (hq : 2 * params.p ≤ params.q) (hA : massL2 w = 1) (hB : localLq params.q w = 1) :
    |pairEnergy (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w)| ≤
      4 * rieszConstant params.N params.alpha := by
  obtain ⟨hrho, hI⟩ := normalized_density_L1_of_two_le_p hp hw hp2 hq hA hB
  have hc := rieszConstant_pos hp.alpha_pos hp.alpha_lt_N
  have h := pairEnergy_abs_bound_L1_bounded hrho
    (rieszFarKernel_measurable params.N params.alpha) hc.le
    (farKernel_norm_le_coefficient hp.alpha_pos hp.alpha_lt_N)
  have hIn : 0 ≤ ∫ x, |absPow params.p w x| ∂lebesgue params.N :=
    integral_nonneg (fun _ => abs_nonneg _)
  have hs : (∫ x, |absPow params.p w x| ∂lebesgue params.N) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    nlinarith
  calc
    _ ≤ rieszConstant params.N params.alpha *
        (∫ x, |absPow params.p w x| ∂lebesgue params.N) ^ 2 := h
    _ ≤ rieszConstant params.N params.alpha * (2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hs hc.le
    _ = _ := by ring

theorem normalized_far_bound {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 w = 1) (hB : localLq params.q w = 1) {a : ℝ}
    (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : params.alpha ≤ a) :
    |pairEnergy (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w)| ≤
      rieszConstant params.N params.alpha * farCost params.N params.p a := by
  by_cases hp2 : params.p < 2
  · simpa only [farCost, if_pos hp2] using
      normalized_far_bound_of_p_lt_two hp hw hp2 hq hA ha haN hac halpha
  · simpa only [farCost, if_neg hp2, mul_comm] using
      normalized_far_bound_of_two_le_p hp hw (le_of_not_gt hp2) hq hA hB

/-- Genuine original integral is bound to the literal two-point pair integral. -/
theorem interaction_eq_pairEnergy {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) :
    interaction params w = pairEnergy (rieszKernel params.N params.alpha)
      (absPow params.p w) (absPow params.p w) := by
  simpa only [pairEnergy, pairIntegrand, mul_assoc] using hw.interaction_eq_coulomb hp

/-- All normalized profiles in the original domain satisfy the actual bound;
the near integral, far product and full Fubini equality are all paid. -/
theorem normalized_interaction_upper {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 w = 1) (hB : localLq params.q w = 1) {a : ℝ}
    (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : params.alpha ≤ a) :
    interaction params w ≤ kernelMassFactor params.N params.alpha * massL2 (absPow params.p w) +
      rieszConstant params.N params.alpha * farCost params.N params.p a := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  let rho := absPow params.p w
  have hrho := density_memLp_two hp hw hq
  have hnear : Integrable (pairIntegrand (rieszNearKernel params.N params.alpha) rho rho)
      ((lebesgue params.N).prod (lebesgue params.N)) :=
    pairIntegrable_L2_L1 hrho (rieszNear_integrable hp.1 hp.alpha_pos hp.alpha_lt_N)
  have hfull : Integrable (pairIntegrand (rieszKernel params.N params.alpha) rho rho)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    exact (hw.coulomb_integrable hp).congr (Filter.Eventually.of_forall fun z => by
      change absPow params.p w z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p w z.2) =
          absPow params.p w z.1 * rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p w z.2
      ring)
  have hfar : Integrable (pairIntegrand (rieszFarKernel params.N params.alpha) rho rho)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    apply (hfull.sub hnear).congr
    exact Filter.Eventually.of_forall fun z => by
      simp only [pairIntegrand, Pi.sub_apply]
      have hs := congrFun (rieszKernel_eq_near_add_far params.N params.alpha) (z.1 - z.2)
      rw [hs]
      ring
  have hsplit : pairEnergy (rieszKernel params.N params.alpha) rho rho =
      pairEnergy (rieszNearKernel params.N params.alpha) rho rho +
        pairEnergy (rieszFarKernel params.N params.alpha) rho rho := by
    unfold pairEnergy
    rw [← integral_add hnear hfar]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      simp only [pairIntegrand]
      rw [congrFun (rieszKernel_eq_near_add_far params.N params.alpha) (z.1 - z.2)]
      ring
  have hn := rieszNear_pairEnergy_bound hp.1 hp.alpha_pos hp.alpha_lt_N hrho
  have hf := normalized_far_bound hp hw hq hA hB ha haN hac halpha
  rw [interaction_eq_pairEnergy hp hw, hsplit]
  have hnl := le_abs_self (pairEnergy (rieszNearKernel params.N params.alpha) rho rho)
  have hfl := le_abs_self (pairEnergy (rieszFarKernel params.N params.alpha) rho rho)
  dsimp only [rho] at hnl hfl
  nlinarith [hn, hf]

/-- The inputs hA/hB above are now supplied by EVERY actual original ground,
with one fixed alpha window depending only on the original N,p. -/
theorem ground_normalized_interaction_upper {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : 2 * params.p ≤ params.q)
    (halpha : params.alpha ≤ alphaZeroWindow params.N params.p) :
    interaction params (normalizedProfile params u) ≤
      kernelMassFactor params.N params.alpha * massL2 (absPow params.p (normalizedProfile params u)) +
        rieszConstant params.N params.alpha *
          farCost params.N params.p (alphaZeroWindow params.N params.p) := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  exact normalized_interaction_upper hp (normalizedProfile_admissible hp had hnz) hq
    (normalizedProfile_massL2 hp had hnz) (normalizedProfile_localLq hp had hnz)
    (alphaZeroWindow_pos hp.1 hp.p_gt_one) (alphaZeroWindow_lt_N hp.1 hp.p_gt_one)
    (alphaZeroWindow_lt_critical hp.1 hp.p_gt_one) halpha

end TfcTf000.AlphaZero
end S02

section S03
/-!
# Actual strict scalar deficit coercivity

F040, shape-proof Section 2, with the fixed interior exponent s=2p in the
admitted near/far adaptation. All 2<s<q are treated. The quotient after
factoring v^2 is continuous even at v=0, strictly positive away from v=1
by the proved strict weighted AM-GM theorem, and has a positive actual
large-v limit. Compactness here is only the elementary compact real
interval in this scalar lemma; no ground-family compactness is assumed.
The resulting uniform coercivity is a theorem, not a supplied error input.
-/

open Set Filter
open scoped Topology

namespace TfcTf000.AlphaZero

def reducedDeficit (q s v : ℝ) : ℝ :=
  interpolationWeight q s + (1 - interpolationWeight q s) * v ^ (q - 2) - v ^ (s - 2)

def reducedRatio (q s v : ℝ) : ℝ := reducedDeficit q s v / (1 + v ^ (q - 2))

theorem interpolationWeight_pos {q s : ℝ} (hq : 2 < q) (hsq : s < q) :
    0 < interpolationWeight q s := div_pos (sub_pos.mpr hsq) (sub_pos.mpr hq)

theorem interpolationWeight_lt_one {q s : ℝ} (hq : 2 < q) (hs : 2 < s) :
    interpolationWeight q s < 1 := by
  unfold interpolationWeight
  rw [div_lt_one (sub_pos.mpr hq)]
  linarith

theorem reduced_exponent_balance {q s : ℝ} (hq : 2 < q) :
    (q - 2) * (1 - interpolationWeight q s) = s - 2 := by
  unfold interpolationWeight
  field_simp [(sub_pos.mpr hq).ne'] <;> ring

/-- Includes v=0, which becomes strictly positive after factoring v^2. -/
theorem reducedDeficit_pos {q s v : ℝ} (hs : 2 < s) (hsq : s < q)
    (hv : 0 ≤ v) (hv1 : v ≠ 1) : 0 < reducedDeficit q s v := by
  have hq : 2 < q := hs.trans hsq
  have ht := interpolationWeight_pos hq hsq
  have htc : 0 < 1 - interpolationWeight q s := sub_pos.mpr (interpolationWeight_lt_one hq hs)
  have hne : (1 : ℝ) ≠ v ^ (q - 2) := by
    intro heq
    have hbase : (1 : ℝ) ^ (q - 2) = v ^ (q - 2) := by simpa only [Real.one_rpow] using heq
    exact hv1 ((Real.rpow_left_inj zero_le_one hv (sub_pos.mpr hq).ne').mp hbase).symm
  have hgm := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos ht htc zero_le_one
    (Real.rpow_nonneg hv (q - 2)) (by ring : interpolationWeight q s +
      (1 - interpolationWeight q s) = 1)).2 hne
  rw [Real.one_rpow, one_mul, mul_one, ← Real.rpow_mul hv, reduced_exponent_balance hq] at hgm
  exact sub_pos.mpr hgm

theorem reducedRatio_pos {q s v : ℝ} (hs : 2 < s) (hsq : s < q)
    (hv : 0 ≤ v) (hv1 : v ≠ 1) : 0 < reducedRatio q s v :=
  div_pos (reducedDeficit_pos hs hsq hv hv1)
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv (q - 2)))

theorem scalarDeficit_eq_reduced {q s v : ℝ} (hs : 2 < s) (hsq : s < q) (hv : 0 ≤ v) :
    scalarDeficit q s v = v ^ 2 * reducedDeficit q s v := by
  have hq : 2 < q := hs.trans hsq
  have hqpow : v ^ 2 * v ^ (q - 2) = v ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hv (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr hq).le]
    congr 1
    ring
  have hspow : v ^ 2 * v ^ (s - 2) = v ^ s := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hv (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr hs).le]
    congr 1
    ring
  unfold scalarDeficit reducedDeficit
  calc
    _ = interpolationWeight q s * v ^ 2 +
        (1 - interpolationWeight q s) * (v ^ 2 * v ^ (q - 2)) - v ^ 2 * v ^ (s - 2) := by
      rw [hqpow, hspow]
    _ = _ := by ring

theorem reducedRatio_continuousOn {q s : ℝ} (hs : 2 < s) (hsq : s < q) :
    ContinuousOn (reducedRatio q s) (Ici (0 : ℝ)) := by
  have hqpow : Continuous (fun v : ℝ => v ^ (q - 2)) :=
    Real.continuous_rpow_const (sub_pos.mpr (hs.trans hsq)).le
  have hspow : Continuous (fun v : ℝ => v ^ (s - 2)) :=
    Real.continuous_rpow_const (sub_pos.mpr hs).le
  have hnum : Continuous (reducedDeficit q s) :=
    (continuous_const.add (continuous_const.mul hqpow)).sub hspow
  have hden : Continuous (fun v : ℝ => 1 + v ^ (q - 2)) := continuous_const.add hqpow
  exact hnum.continuousOn.div hden.continuousOn (fun v hv =>
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv (q - 2))).ne')

/-- The positive large-amplitude limit is actually proved. -/
theorem reducedRatio_tendsto_atTop {q s : ℝ} (hs : 2 < s) (hsq : s < q) :
    Tendsto (reducedRatio q s) atTop (𝓝 (1 - interpolationWeight q s)) := by
  have hq : 2 < q := hs.trans hsq
  have hqneg : Tendsto (fun v : ℝ => v ^ (2 - q)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hq)
  have hsneg : Tendsto (fun v : ℝ => v ^ (s - q)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hsq)
  have hnum := ((hqneg.const_mul (interpolationWeight q s)).add_const
    (1 - interpolationWeight q s)).sub hsneg
  have hden := hqneg.add_const 1
  have hlim : Tendsto (fun v : ℝ =>
      (interpolationWeight q s * v ^ (2 - q) + (1 - interpolationWeight q s) - v ^ (s - q)) /
        (v ^ (2 - q) + 1)) atTop (𝓝 (1 - interpolationWeight q s)) := by
    simpa only [Pi.div_def, mul_zero, zero_add, sub_zero, div_one] using hnum.div hden (by norm_num : (0 : ℝ) + 1 ≠ 0)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  have hinv : v ^ (2 - q) = (v ^ (q - 2))⁻¹ := by
    rw [← Real.rpow_neg hv.le]
    congr 1
    ring
  have hdiv : v ^ (s - q) = v ^ (s - 2) / v ^ (q - 2) := by
    rw [← Real.rpow_sub hv]
    congr 1
    ring
  unfold reducedRatio reducedDeficit
  rw [hinv, hdiv]
  have hpownz := (Real.rpow_pos_of_pos hv (q - 2)).ne'
  have hsum := (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv.le (q - 2))).ne'
  field_simp [hpownz, hsum]

/-- Uniform original scalar coercivity away from amplitude one. The zero
amplitude is included because both original weights vanish there. -/
theorem scalarDeficit_coercive_away_one {q s delta : ℝ} (hs : 2 < s) (hsq : s < q)
    (hdelta : 0 < delta) :
    ∃ c > 0, ∀ v : ℝ, 0 ≤ v → delta ≤ |v - 1| →
      c * (v ^ 2 + v ^ q) ≤ scalarDeficit q s v := by
  have hq : 2 < q := hs.trans hsq
  have htc : 0 < 1 - interpolationWeight q s := sub_pos.mpr (interpolationWeight_lt_one hq hs)
  have htail : ∀ᶠ v : ℝ in atTop, (1 - interpolationWeight q s) / 2 < reducedRatio q s v :=
    (reducedRatio_tendsto_atTop hs hsq).eventually (eventually_gt_nhds (half_lt_self htc))
  obtain ⟨M, hM⟩ := eventually_atTop.mp htail
  let S : Set ℝ := Icc 0 M ∩ {v | delta ≤ |v - 1|}
  have hclosed : IsClosed {v : ℝ | delta ≤ |v - 1|} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hcompact : IsCompact S := isCompact_Icc.inter_right hclosed
  have hcontinuous : ContinuousOn (reducedRatio q s) S :=
    (reducedRatio_continuousOn hs hsq).mono (fun v hv => hv.1.1)
  have hpositive : ∀ v ∈ S, 0 < reducedRatio q s v := by
    intro v hv
    apply reducedRatio_pos hs hsq hv.1.1
    intro hv1
    have hbad : delta ≤ |v - 1| := hv.2
    rw [hv1, sub_self, abs_zero] at hbad
    exact (not_le_of_gt hdelta) hbad
  obtain ⟨c0, hc0, hc0bound⟩ := hcompact.exists_forall_le' hcontinuous hpositive
  refine ⟨min c0 ((1 - interpolationWeight q s) / 2), lt_min hc0 (half_pos htc), ?_⟩
  intro v hv hvdelta
  have hratio : min c0 ((1 - interpolationWeight q s) / 2) ≤ reducedRatio q s v := by
    by_cases hvM : v ≤ M
    · exact (min_le_left _ _).trans (hc0bound v ⟨⟨hv, hvM⟩, hvdelta⟩)
    · exact (min_le_right _ _).trans (hM v (le_of_not_ge hvM)).le
  have hden : 0 < 1 + v ^ (q - 2) :=
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv (q - 2)))
  have hred := (le_div_iff₀ hden).mp hratio
  have hmul := mul_le_mul_of_nonneg_left hred (sq_nonneg v)
  have hqpow : v ^ 2 * v ^ (q - 2) = v ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hv (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr hq).le]
    congr 1
    ring
  rw [scalarDeficit_eq_reduced hs hsq hv]
  calc
    _ = v ^ 2 * (min c0 ((1 - interpolationWeight q s) / 2) * (1 + v ^ (q - 2))) := by
      rw [← hqpow]
      ring
    _ ≤ _ := hmul

end TfcTf000.AlphaZero
end S03

section S04
/-!
# Compactness of the original weighted radial Gamma convolution

F043 / TF008, weighted-map Section 4. The source smoothing proof applies
to any common density envelope d>N and strict output weight sigma+alpha<N.
The signed Nemytskii derivative already supplies such an input exponent.
All local equicontinuity and uniform weighted tails are derived from the
actual kernel. A finite Ascoli discretization yields total boundedness in
the literal weighted supremum norm. No compactness premise is inserted.
-/


open MeasureTheory Set Filter Metric
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.NearNewtonRieszCompact

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonRieszDecay TfcTf000.NearNewtonRieszMap
open TfcTf000.PotentialRegularity TfcTf000.SmallSetInteraction

private theorem unit_envelope {N : ℕ} {d : ℝ} (H : WeightedRadial N d) (hH : ‖H‖ ≤ 1) :
    ∀ y, ‖physical d H y‖ ≤ decay d y := by
  intro y
  have hb := physical_abs_le_rpow d H y
  rw [← Real.norm_eq_abs, ← decay] at hb
  exact hb.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hH (decay_pos d y).le)

private theorem clipped_difference_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha d delta : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hd : (N : ℝ) < d) (hdelta : 0 < delta) (x x0 : Space N) :
    Integrable (fun y => ‖clippedKernel N alpha delta (x - y) -
      clippedKernel N alpha delta (x0 - y)‖ * decay d y) (lebesgue N) := by
  have hL := decay_integrable hN hd
  apply ((clippedPotential_row_integrable ha haN hdelta hL x).sub
    (clippedPotential_row_integrable ha haN hdelta hL x0)).norm.congr
  exact Eventually.of_forall (fun y => by
    change ‖clippedKernel N alpha delta (x - y) * decay d y -
      clippedKernel N alpha delta (x0 - y) * decay d y‖ = _
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (decay_pos d y).le])

/-- The fixed envelope gives a common clipped-kernel difference modulus,
without a continuity modulus or regularity assumption on varying inputs. -/
private theorem clipped_difference_continuous {N : ℕ} (hN : 1 ≤ N)
    {alpha d delta : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hd : (N : ℝ) < d) (hdelta : 0 < delta) (x0 : Space N) :
    Continuous (fun x : Space N => ∫ y, ‖clippedKernel N alpha delta (x - y) -
      clippedKernel N alpha delta (x0 - y)‖ * decay d y ∂lebesgue N) := by
  have hK := clippedKernel_continuous (N := N) (alpha := alpha) hdelta
  apply continuous_of_dominated
  · intro x
    exact (((hK.comp (continuous_const.sub continuous_id)).sub
      (hK.comp (continuous_const.sub continuous_id))).norm.mul
      (decay_continuous d)).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall (fun y => by
      rw [norm_mul, norm_norm, Real.norm_of_nonneg (decay_pos d y).le]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
        (clippedKernel_norm_le ha haN hdelta (x - y))
        (clippedKernel_norm_le ha haN hdelta (x0 - y)))) (decay_pos d y).le)
  · exact (decay_integrable hN hd).const_mul
      (rieszConstant N alpha * delta ^ (alpha - (N : ℝ)) +
        rieszConstant N alpha * delta ^ (alpha - (N : ℝ)))
  · exact Eventually.of_forall (fun y =>
      ((hK.comp (continuous_id.sub continuous_const)).sub continuous_const).norm.mul_const
        (decay d y))

private theorem potential_unit_equicontinuity {N : ℕ} (hN : 1 ≤ N)
    {alpha d : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (x0 : Space N) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ x : Space N, dist x x0 < eta →
      ∀ H : WeightedRadial N d, ‖H‖ ≤ 1 →
        dist (densityPotential N alpha (physical d H) x)
          (densityPotential N alpha (physical d H) x0) < epsilon := by
  have hecont : ContinuousAt (fun delta : ℝ => delta ^ alpha * kernelMassOne N alpha) 0 :=
    ((Real.continuous_rpow_const ha.le).mul_const (kernelMassOne N alpha)).continuousAt
  obtain ⟨t, ht, hsmall⟩ := Metric.continuousAt_iff.mp hecont
    (epsilon / 3) (by linarith)
  let delta : ℝ := min (1 / 4) (t / 2)
  have hdelta : 0 < delta := lt_min (by norm_num) (half_pos ht)
  have hdelta1 : delta ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have herr : delta ^ alpha * kernelMassOne N alpha < epsilon / 3 := by
    have hdt : dist delta (0 : ℝ) < t := by
      rw [dist_zero_right, Real.norm_of_nonneg hdelta.le]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hnonneg := mul_nonneg (Real.rpow_nonneg hdelta.le alpha) (kernelMassOne_nonneg ha haN)
    simpa only [Real.zero_rpow ha.ne', zero_mul, dist_zero_right,
      Real.norm_of_nonneg hnonneg] using hsmall hdt
  let D : Profile N := fun x => ∫ y, ‖clippedKernel N alpha delta (x - y) -
    clippedKernel N alpha delta (x0 - y)‖ * decay d y ∂lebesgue N
  have hD : Continuous D := clipped_difference_continuous hN ha haN hd hdelta x0
  have hD0 : D x0 = 0 := by simp only [D, sub_self, norm_zero, zero_mul, integral_zero]
  have hDnonneg : ∀ x, 0 ≤ D x := fun x =>
    integral_nonneg (fun y => mul_nonneg (norm_nonneg _) (decay_pos d y).le)
  obtain ⟨eta, heta, hmod⟩ := Metric.continuousAt_iff.mp (hD.continuousAt (x := x0))
    (epsilon / 3) (by linarith)
  refine ⟨eta, heta, fun x hx H hH => ?_⟩
  have henv := unit_envelope H hH
  have hL : Integrable (physical d H) (lebesgue N) :=
    density_integrable (M := 1) hN hd (physical_continuous d H).aestronglyMeasurable
      (by simpa only [one_mul] using henv)
  have hd0 : 0 < d := (show (0 : ℝ) ≤ N by positivity).trans_lt hd
  have hglobal : ∀ y, ‖physical d H y‖ ≤ 1 := fun y =>
    (henv y).trans (decay_le_one hd0.le y)
  have hclip : ∀ z : Space N,
      dist (densityPotential N alpha (physical d H) z)
        (clippedPotential N alpha delta (physical d H) z) ≤ delta ^ alpha * kernelMassOne N alpha := by
    intro z
    have hb : ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball z 1 → ‖physical d H y‖ ≤ (1 : ℝ) :=
      Eventually.of_forall (fun y _ => hglobal y)
    simpa only [dist_eq_norm, one_mul] using
      (densityPotential_clipped_error hN ha haN hL zero_lt_one zero_le_one hb
        hdelta hdelta1 (x := z) (by simp)).2
  have hmid : dist (clippedPotential N alpha delta (physical d H) x)
      (clippedPotential N alpha delta (physical d H) x0) ≤ D x := by
    rw [dist_eq_norm]
    have hid : clippedPotential N alpha delta (physical d H) x -
        clippedPotential N alpha delta (physical d H) x0 =
      ∫ y, (clippedKernel N alpha delta (x - y) - clippedKernel N alpha delta (x0 - y)) *
        physical d H y ∂lebesgue N := by
      simp only [clippedPotential]
      rw [← integral_sub (clippedPotential_row_integrable ha haN hdelta hL x)
        (clippedPotential_row_integrable ha haN hdelta hL x0)]
      apply integral_congr_ae
      exact Eventually.of_forall (fun _ => (sub_mul _ _ _).symm)
    rw [hid]
    exact norm_integral_le_of_norm_le (clipped_difference_integrable hN ha haN hd hdelta x x0)
      (Eventually.of_forall (fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (henv y) (norm_nonneg _)))
  have hDx : D x < epsilon / 3 := by
    simpa only [hD0, dist_zero_right, Real.norm_of_nonneg (hDnonneg x)] using hmod hx
  calc
    _ ≤ dist (densityPotential N alpha (physical d H) x)
        (clippedPotential N alpha delta (physical d H) x) +
      dist (clippedPotential N alpha delta (physical d H) x)
        (densityPotential N alpha (physical d H) x0) := dist_triangle _ _ _
    _ ≤ dist (densityPotential N alpha (physical d H) x)
        (clippedPotential N alpha delta (physical d H) x) +
      (dist (clippedPotential N alpha delta (physical d H) x)
        (clippedPotential N alpha delta (physical d H) x0) +
      dist (clippedPotential N alpha delta (physical d H) x0)
        (densityPotential N alpha (physical d H) x0)) := add_le_add le_rfl (dist_triangle _ _ _)
    _ < epsilon / 3 + (epsilon / 3 + epsilon / 3) := add_lt_add
      ((hclip x).trans_lt herr) (add_lt_add (hmid.trans_lt hDx)
        (by simpa only [dist_comm] using (hclip x0).trans_lt herr))
    _ = epsilon := by ring

private theorem potential_unit_bound {N : ℕ} (hN : 1 ≤ N) {alpha d : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (H : WeightedRadial N d) (hH : ‖H‖ ≤ 1) (x : Space N) :
    |densityPotential N alpha (physical d H) x| ≤ decayConstant N alpha d := by
  have hb := (densityPotential_decay hN ha haN hd zero_le_one
    (physical_continuous d H).aestronglyMeasurable
    (by simpa only [one_mul] using unit_envelope H hH) x).2
  rw [one_mul, Real.norm_eq_abs] at hb
  have hpow : (1 + ‖x‖) ^ (alpha - (N : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x])
      (sub_nonpos.mpr haN.le)
  have hm := mul_le_mul_of_nonneg_left hpow (decayConstant_nonneg (d := d) ha haN)
  exact hb.trans (by simpa only [mul_one] using hm)

private theorem coordinate_unit_equicontinuity {N : ℕ} (hN : 1 ≤ N)
    {alpha d sigma : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (x0 : Space N) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ H : WeightedRadial N d, ‖H‖ ≤ 1 → ∀ x : Space N,
      dist x x0 < eta → dist ((rieszMap hN ha haN hd hσ H : Space N →ᵇ ℝ) x)
        ((rieszMap hN ha haN hd hσ H : Space N →ᵇ ℝ) x0) < epsilon := by
  let C : ℝ := decayConstant N alpha d
  let w : ℝ := weight sigma x0
  have hC : 0 ≤ C := decayConstant_nonneg ha haN
  have hw : 0 ≤ w := (weight_pos sigma x0).le
  obtain ⟨eta1, heta1, hpot⟩ := potential_unit_equicontinuity hN ha haN hd x0
    (epsilon := (epsilon / 2) / (w + 1)) (by positivity)
  obtain ⟨eta2, heta2, hweight⟩ := Metric.continuousAt_iff.mp
    ((weight_continuous sigma).continuousAt (x := x0))
    ((epsilon / 2) / (C + 1)) (by positivity)
  refine ⟨min eta1 eta2, lt_min heta1 heta2, fun H hH x hx => ?_⟩
  have hp := hpot x (hx.trans_le (min_le_left _ _)) H hH
  have hwx := hweight (hx.trans_le (min_le_right _ _))
  rw [dist_eq_norm, Real.norm_eq_abs] at hp hwx
  have hpc : |densityPotential N alpha (physical d H) x| ≤ C := potential_unit_bound hN ha haN hd H hH x
  have hwprod : |weight sigma x - w| * C < epsilon / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hwx
    nlinarith [abs_nonneg (weight sigma x - w)]
  have hpprod : w * |densityPotential N alpha (physical d H) x -
      densityPotential N alpha (physical d H) x0| < epsilon / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < w + 1)).mp hp
    nlinarith [abs_nonneg (densityPotential N alpha (physical d H) x -
      densityPotential N alpha (physical d H) x0)]
  change dist ((rieszMap hN ha haN hd hσ H : Space N →ᵇ ℝ) x)
    ((rieszMap hN ha haN hd hσ H : Space N →ᵇ ℝ) x0) < epsilon
  rw [dist_eq_norm, Real.norm_eq_abs, ← weight_mul_physical sigma _ x,
    ← weight_mul_physical sigma _ x0, physical_rieszMap]
  calc
    _ ≤ |weight sigma x - w| * |densityPotential N alpha (physical d H) x| +
        w * |densityPotential N alpha (physical d H) x - densityPotential N alpha (physical d H) x0| := by
      have h := abs_add_le ((weight sigma x - w) * densityPotential N alpha (physical d H) x)
        (w * (densityPotential N alpha (physical d H) x - densityPotential N alpha (physical d H) x0))
      rw [show (weight sigma x - w) * densityPotential N alpha (physical d H) x +
        w * (densityPotential N alpha (physical d H) x - densityPotential N alpha (physical d H) x0) =
        weight sigma x * densityPotential N alpha (physical d H) x -
          w * densityPotential N alpha (physical d H) x0 by ring] at h
      simpa only [abs_mul, abs_of_nonneg hw] using h
    _ ≤ |weight sigma x - w| * C +
        w * |densityPotential N alpha (physical d H) x - densityPotential N alpha (physical d H) x0| := add_le_add (mul_le_mul_of_nonneg_left hpc (abs_nonneg _)) le_rfl
    _ < epsilon / 2 + epsilon / 2 := add_lt_add hwprod hpprod
    _ = epsilon := add_halves epsilon

/-- Finite Ascoli discretization plus the common tail, in the exact global
uniform norm. This private topology step does not replace the analytic inputs. -/
private theorem totallyBounded_of_local_and_tail {N : ℕ} {A : Set (Space N →ᵇ ℝ)}
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ f ∈ A, ‖f‖ ≤ M)
    (hequi : ∀ x0 : Space N, ∀ epsilon > 0, ∃ eta > 0,
      ∀ f ∈ A, ∀ x : Space N, dist x x0 < eta → dist (f x) (f x0) < epsilon)
    (htail : ∀ epsilon > 0, ∃ R > 0, ∀ f ∈ A, ∀ x : Space N,
      R < ‖x‖ → |f x| ≤ epsilon) : TotallyBounded A := by
  classical
  apply Metric.totallyBounded_of_finite_discretization
  intro epsilon hepsilon
  let small : ℝ := epsilon / 8
  have hsmall : 0 < small := by dsimp only [small]; positivity
  obtain ⟨R, hR, htailR⟩ := htail small hsmall
  let K : Set (Space N) := Metric.closedBall 0 R
  choose eta heta hosc using (fun x0 : Space N => hequi x0 small hsmall)
  let U : Space N → Set (Space N) := fun x => Metric.ball x (eta x)
  obtain ⟨points, hpK, hpfin, hpcover⟩ := (isCompact_closedBall (0 : Space N) R).elim_finite_subcover_image
    (b := K) (c := U) (fun _ _ => isOpen_ball)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (heta x)⟩)
  obtain ⟨grid, hgrid, hgfin, hgcover⟩ := finite_cover_balls_of_compact
    (isCompact_Icc : IsCompact (Icc (-M) M)) hsmall
  rcases hpfin.nonempty_fintype with ⟨_⟩
  rcases hgfin.nonempty_fintype with ⟨_⟩
  choose Q hQ using (fun y : Icc (-M) M => show ∃ z ∈ grid, dist (y : ℝ) z < small by
    simpa only [mem_iUnion, mem_ball, exists_prop] using hgcover y.property)
  have hrange : ∀ f : A, ∀ x : Space N, (f : Space N →ᵇ ℝ) x ∈ Icc (-M) M := by
    intro f x
    apply abs_le.mp
    have hf : |(f : Space N →ᵇ ℝ) x| ≤ ‖(f : Space N →ᵇ ℝ)‖ := by
      simpa only [Real.norm_eq_abs] using (f : Space N →ᵇ ℝ).norm_coe_le_norm x
    exact hf.trans (hb f f.property)
  let F : A → points → grid := fun f x =>
    ⟨Q ⟨(f : Space N →ᵇ ℝ) x, hrange f x⟩, (hQ ⟨(f : Space N →ᵇ ℝ) x, hrange f x⟩).1⟩
  have hF : ∀ f : A, ∀ x : points, dist ((f : Space N →ᵇ ℝ) x) (F f x : ℝ) < small :=
    fun f x => (hQ ⟨(f : Space N →ᵇ ℝ) x, hrange f x⟩).2
  refine ⟨points → grid, by infer_instance, F, fun f g hfg => ?_⟩
  apply lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hepsilon).le).mpr ?_)
    (by linarith : epsilon / 2 < epsilon)
  intro x
  by_cases hx : x ∈ K
  · obtain ⟨x', hxp, hxx'⟩ := mem_iUnion₂.mp (hpcover hx)
    let xp : points := ⟨x', hxp⟩
    have heq : (F f xp : ℝ) = (F g xp : ℝ) := congrArg (fun v : points → grid => (v xp : ℝ)) hfg
    have hpoint : dist ((f : Space N →ᵇ ℝ) x') ((g : Space N →ᵇ ℝ) x') < small + small := by
      calc
        _ ≤ dist ((f : Space N →ᵇ ℝ) x') (F f xp : ℝ) +
          dist ((g : Space N →ᵇ ℝ) x') (F f xp : ℝ) := dist_triangle_right _ _ _
        _ = dist ((f : Space N →ᵇ ℝ) x') (F f xp : ℝ) +
          dist ((g : Space N →ᵇ ℝ) x') (F g xp : ℝ) := by rw [heq]
        _ < _ := add_lt_add (hF f xp) (hF g xp)
    have hnear : dist ((f : Space N →ᵇ ℝ) x) ((g : Space N →ᵇ ℝ) x) <
        small + small + (small + small) := by
      exact (dist_triangle4_right _ _ _ _).trans_lt (add_lt_add
        (add_lt_add (hosc x' f f.property x (Metric.mem_ball.mp hxx'))
          (hosc x' g g.property x (Metric.mem_ball.mp hxx'))) hpoint)
    have heqsmall : small + small + (small + small) = epsilon / 2 := by dsimp only [small]; ring
    rw [heqsmall] at hnear
    exact hnear.le
  · have hxR : R < ‖x‖ := by
      have h : ¬ ‖x‖ ≤ R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
      exact lt_of_not_ge h
    calc
      _ ≤ ‖(f : Space N →ᵇ ℝ) x‖ + ‖(g : Space N →ᵇ ℝ) x‖ := by
        rw [dist_eq_norm]
        exact norm_sub_le _ _
      _ ≤ small + small := by
        simpa only [Real.norm_eq_abs] using add_le_add
          (htailR f f.property x hxR) (htailR g g.property x hxR)
      _ ≤ epsilon / 2 := by dsimp only [small]; linarith

/-- The actual Gamma convolution is compact between the literal weighted
radial Banach spaces whenever the original output weight has strict slack. -/
theorem rieszMap_isCompactOperator {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha < (N : ℝ)) :
    IsCompactOperator (rieszMap hN ha haN hd hσ.le) := by
  let Rmap : WeightedRadial N d →L[ℝ] WeightedRadial N sigma :=
    rieszMap hN ha haN hd hσ.le
  let S : Set (WeightedRadial N d) := Metric.closedBall 0 1
  let emb : WeightedRadial N sigma → Space N →ᵇ ℝ := fun V => (V : Space N →ᵇ ℝ)
  let A : Set (Space N →ᵇ ℝ) := (emb ∘ Rmap) '' S
  let C : ℝ := decayConstant N alpha d
  have hC : 0 ≤ C := decayConstant_nonneg ha haN
  have hSnorm : ∀ H ∈ S, ‖H‖ ≤ 1 := by
    intro H hH
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hH
  have hbounded : ∀ f ∈ A, ‖f‖ ≤ C := by
    rintro f ⟨H, hH, rfl⟩
    change ‖Rmap H‖ ≤ C
    calc
      _ ≤ ‖Rmap‖ * ‖H‖ := Rmap.le_opNorm H
      _ ≤ C * ‖H‖ := mul_le_mul_of_nonneg_right (rieszMap_norm_le hN ha haN hd hσ.le) (norm_nonneg H)
      _ ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hSnorm H hH) hC
  have hlocal : ∀ x0 : Space N, ∀ epsilon > 0, ∃ eta > 0,
      ∀ f ∈ A, ∀ x : Space N, dist x x0 < eta → dist (f x) (f x0) < epsilon := by
    intro x0 epsilon hepsilon
    obtain ⟨eta, heta, hmod⟩ := coordinate_unit_equicontinuity hN ha haN hd hσ.le x0 hepsilon
    refine ⟨eta, heta, ?_⟩
    rintro f ⟨H, hH, rfl⟩ x hx
    exact hmod H (hSnorm H hH) x hx
  have htail : ∀ epsilon > 0, ∃ B > 0, ∀ f ∈ A, ∀ x : Space N,
      B < ‖x‖ → |f x| ≤ epsilon := by
    intro epsilon hepsilon
    have hpower : Tendsto (fun r : ℝ => r ^ (sigma + alpha - (N : ℝ))) atTop (𝓝 0) := by
      simpa only [show -((N : ℝ) - sigma - alpha) = sigma + alpha - (N : ℝ) by ring] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < (N : ℝ) - sigma - alpha))
    have hshift : Tendsto (fun r : ℝ => 1 + r) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have hlimit : Tendsto (fun r : ℝ => C * (1 + r) ^ (sigma + alpha - (N : ℝ))) atTop (𝓝 0) :=
      by simpa only [Function.comp_def, mul_zero] using (hpower.comp hshift).const_mul C
    obtain ⟨B0, hB0⟩ := eventually_atTop.mp (hlimit.eventually (eventually_lt_nhds hepsilon))
    let B : ℝ := max B0 0 + 1
    have hB : 0 < B := by dsimp only [B]; linarith [le_max_right B0 0]
    have hBsmall : C * (1 + B) ^ (sigma + alpha - (N : ℝ)) < epsilon :=
      hB0 B (by dsimp only [B]; linarith [le_max_left B0 0])
    refine ⟨B, hB, ?_⟩
    rintro f ⟨H, hH, rfl⟩ x hx
    change |(Rmap H : Space N →ᵇ ℝ) x| ≤ epsilon
    rw [← weight_mul_abs_physical sigma (Rmap H) x]
    change weight sigma x * |physical sigma (rieszMap hN ha haN hd hσ.le H) x| ≤ epsilon
    rw [physical_rieszMap]
    have hdH := (densityPotential_decay hN ha haN hd zero_le_one
      (physical_continuous d H).aestronglyMeasurable
      (by simpa only [one_mul] using unit_envelope H (hSnorm H hH)) x).2
    rw [one_mul, Real.norm_eq_abs] at hdH
    calc
      _ ≤ weight sigma x * (C * (1 + ‖x‖) ^ (alpha - (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hdH (weight_pos sigma x).le
      _ = C * (1 + ‖x‖) ^ (sigma + alpha - (N : ℝ)) := by
        unfold weight
        rw [mul_left_comm, ← Real.rpow_add (by positivity : 0 < (1 : ℝ) + ‖x‖)]
        congr 2 <;> ring
      _ ≤ C * (1 + B) ^ (sigma + alpha - (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith)
          (by linarith) (by linarith)) hC
      _ ≤ epsilon := hBsmall.le
  have htbA : TotallyBounded A := totallyBounded_of_local_and_tail hC hbounded hlocal htail
  have hi : IsUniformInducing emb := (Isometry.of_dist_eq (f := emb) (fun _ _ => rfl)).isUniformInducing
  have htb : TotallyBounded (Rmap '' S) := (totallyBounded_image_iff hi).mp (by
    simpa only [A, image_image, Function.comp_def] using htbA)
  change IsCompactOperator (Rmap : WeightedRadial N d → WeightedRadial N sigma)
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (Rmap : WeightedRadial N d →ₗ[ℝ] WeightedRadial N sigma) zero_lt_one).mpr
  exact htb.closure.isCompact_of_isClosed isClosed_closure

end TfcTf000.NearNewtonRieszCompact
end S04
