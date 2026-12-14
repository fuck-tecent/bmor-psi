import Conjectures.Tfc.Tf153.Tf000Group3
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/- Adapted from TF-022-05, TBBnozomi (0ff01d8b9), Apache-2.0.
   Module paths and outer namespace adjusted for TF-153. -/

/- Adapted for TF-022-05 from lmhy006, TF-022-02 (7181827ae), Apache-2.0.
   Only the module paths and enclosing namespace have been changed. -/
/- From goldbach-proofs, Tf001 by kamyururi (aeacc06e1), Apache-2.0.
   Local adaptation for TF-022-02 groups the cited files in a separate namespace. -/
namespace TF153Prior
-- Conjectures.Tfc.Tf001.SmallSetInteraction
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# The measurable small-set estimate in the original shell proof, S2

Claim TfcTf000-F015. The original Gamma-Riesz kernel is retained. No geometry or
regularity of the measurable set is assumed. Support and density bounds are
almost-everywhere statements. The final bound has the original exponent
1 + alpha / N and yields an actual little-o statement for shrinking sets.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology

namespace TfcTf000.SmallSetInteraction

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddLeftInvariant := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsNegInvariant := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def kernelCutoff (N : ℕ) (alpha r : ℝ) : Profile N :=
  (Metric.ball 0 r).indicator (rieszKernel N alpha)

def kernelMassOne (N : ℕ) (alpha : ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : Space N) 1, rieszKernel N alpha z ∂lebesgue N

/-- A finite constant depending only on the fixed original dimension and alpha. -/
def smallSetConstant (N : ℕ) (alpha : ℝ) : ℝ :=
  kernelMassOne N alpha + rieszConstant N alpha

def densityPotential (N : ℕ) (alpha : ℝ) (h : Profile N) (x : Space N) : ℝ :=
  ∫ y, rieszKernel N alpha (x - y) * h y ∂lebesgue N

/-- The literal density self-pairing D_alpha(h,h), without a 1/(2p) factor. -/
def densitySelfInteraction (N : ℕ) (alpha : ℝ) (h : Profile N) : ℝ :=
  ∫ x, densityPotential N alpha h x * h x ∂lebesgue N

theorem kernelCutoff_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (r : ℝ) :
    Integrable (kernelCutoff N alpha r) (lebesgue N) :=
  (rieszKernel_integrableOn_ball hN ha haN r).integrable_indicator measurableSet_ball

theorem kernelCutoff_nonneg {N : ℕ} {alpha r : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (x : Space N) : 0 ≤ kernelCutoff N alpha r x := by
  by_cases hx : x ∈ Metric.ball (0 : Space N) r
  · simpa only [kernelCutoff, indicator_of_mem hx] using rieszKernel_nonneg ha haN x
  · simp only [kernelCutoff, indicator_of_notMem hx, le_refl]

theorem kernelMassOne_nonneg {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) : 0 ≤ kernelMassOne N alpha :=
  integral_nonneg (fun x => rieszKernel_nonneg ha haN x)

theorem smallSetConstant_pos {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) : 0 < smallSetConstant N alpha := by
  exact add_pos_of_nonneg_of_pos (kernelMassOne_nonneg ha haN) (rieszConstant_pos ha haN)

/-- Actual Haar-volume scaling, with the literal Gamma coefficient. -/
theorem kernel_ball_integral_scale {N : ℕ} {alpha r : ℝ} (hr : 0 < r) :
    (∫ z in Metric.ball (0 : Space N) r, rieszKernel N alpha z ∂lebesgue N) =
      r ^ alpha * kernelMassOne N alpha := by
  have hball : r • Metric.ball (0 : Space N) 1 = Metric.ball (0 : Space N) r := by
    simpa only [Real.norm_eq_abs, abs_of_pos hr] using
      (smul_unitBall (E := Space N) hr.ne')
  have hcv :
      (∫ z in Metric.ball (0 : Space N) 1, rieszKernel N alpha (r • z) ∂lebesgue N) =
        (r ^ N)⁻¹ *
          (∫ z in Metric.ball (0 : Space N) r, rieszKernel N alpha z ∂lebesgue N) := by
    simpa [Space, hball, smul_eq_mul] using
      (Measure.setIntegral_comp_smul_of_pos (lebesgue N) (rieszKernel N alpha)
      (Metric.ball (0 : Space N) 1) hr)
  have hh :
      r ^ (alpha - (N : ℝ)) * kernelMassOne N alpha = (r ^ N)⁻¹ *
        (∫ z in Metric.ball (0 : Space N) r, rieszKernel N alpha z ∂lebesgue N) := by
    rw [← hcv]
    simp_rw [rieszKernel_smul alpha hr]
    rw [integral_const_mul]
    rfl
  calc
    (∫ z in Metric.ball (0 : Space N) r, rieszKernel N alpha z ∂lebesgue N) =
        r ^ N * (r ^ (alpha - (N : ℝ)) * kernelMassOne N alpha) := by
      rw [hh]
      simp only [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    _ = r ^ alpha * kernelMassOne N alpha := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 2
      ring

private theorem kernel_far_le {N : ℕ} {alpha r : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hr : 0 < r) {z : Space N} (hz : r ≤ ‖z‖) :
    rieszKernel N alpha z ≤ rieszConstant N alpha * r ^ (alpha - (N : ℝ)) := by
  rw [rieszKernel_eq_norm_rpow haN]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr hz (sub_nonpos.mpr haN.le))
    (rieszConstant_pos ha haN).le

/-- Uniform pointwise row estimate before optimizing the splitting radius. -/
theorem kernel_set_row_split {N : ℕ} (hN : 1 ≤ N) {alpha r : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hr : 0 < r)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (x : Space N) :
    Integrable (S.indicator (fun y => rieszKernel N alpha (x - y))) (lebesgue N) ∧
      (∫ y in S, rieszKernel N alpha (x - y) ∂lebesgue N) ≤
        kernelMassOne N alpha * r ^ alpha +
          rieszConstant N alpha * (lebesgue N).real S * r ^ (alpha - (N : ℝ)) := by
  let near : Profile N := fun y => kernelCutoff N alpha r (x - y)
  let far : Profile N := S.indicator (fun _ =>
    rieszConstant N alpha * r ^ (alpha - (N : ℝ)))
  let f : Profile N := S.indicator (fun y => rieszKernel N alpha (x - y))
  have hn : Integrable near (lebesgue N) := (kernelCutoff_integrable hN ha haN r).comp_sub_left x
  have hf : Integrable far (lebesgue N) := by
    have hc : IntegrableOn (fun _ : Space N =>
        rieszConstant N alpha * r ^ (alpha - (N : ℝ))) S (lebesgue N) :=
      integrableOn_const hSf
    exact hc.integrable_indicator hS
  have hg : Integrable (fun y => near y + far y) (lebesgue N) := hn.add hf
  have hmajor : ∀ y, f y ≤ near y + far y := by
    intro y
    by_cases hy : y ∈ S
    · by_cases hz : x - y ∈ Metric.ball (0 : Space N) r
      · simp only [f, near, far, kernelCutoff, indicator_of_mem hy, indicator_of_mem hz]
        exact le_add_of_nonneg_right
          (mul_nonneg (rieszConstant_pos ha haN).le (Real.rpow_nonneg hr.le _))
      · have hz' : r ≤ ‖x - y‖ := by
          have : ¬ ‖x - y‖ < r := by
            simpa only [Metric.mem_ball, dist_zero_right] using hz
          exact le_of_not_gt this
        simp only [f, near, far, kernelCutoff, indicator_of_mem hy,
          indicator_of_notMem hz, zero_add]
        exact kernel_far_le ha haN hr hz'
    · simp only [f, far, indicator_of_notMem hy, add_zero]
      exact kernelCutoff_nonneg ha haN (x - y)
  have hnonneg (y : Space N) : 0 ≤ f y := by
    by_cases hy : y ∈ S
    · simpa only [f, indicator_of_mem hy] using rieszKernel_nonneg ha haN (x - y)
    · simp only [f, indicator_of_notMem hy, le_refl]
  have hmeas : AEStronglyMeasurable f (lebesgue N) := by
    have hkrow : Measurable (fun y : Space N => rieszKernel N alpha (x - y)) :=
      (rieszKernel_measurable N alpha).comp
        ((measurable_const : Measurable (fun _ : Space N => x)).sub measurable_id)
    have hT : Measurable f := hkrow.indicator hS
    exact hT.aestronglyMeasurable
  have hi : Integrable f (lebesgue N) := hg.mono' hmeas
    (Eventually.of_forall (fun y => by rw [Real.norm_of_nonneg (hnonneg y)]; exact hmajor y))
  refine ⟨hi, ?_⟩
  have hnval : (∫ y, near y ∂lebesgue N) = r ^ alpha * kernelMassOne N alpha := by
    calc
      _ = ∫ z, kernelCutoff N alpha r z ∂lebesgue N :=
        integral_sub_left_eq_self (kernelCutoff N alpha r) (lebesgue N) x
      _ = ∫ z in Metric.ball (0 : Space N) r, rieszKernel N alpha z ∂lebesgue N :=
        integral_indicator measurableSet_ball
      _ = _ := kernel_ball_integral_scale hr
  have hfval : (∫ y, far y ∂lebesgue N) = (lebesgue N).real S *
      (rieszConstant N alpha * r ^ (alpha - (N : ℝ))) := by
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul]
  calc
    (∫ y in S, rieszKernel N alpha (x - y) ∂lebesgue N) = ∫ y, f y ∂lebesgue N :=
      (integral_indicator hS).symm
    _ ≤ ∫ y, near y + far y ∂lebesgue N :=
      integral_mono hi hg hmajor
    _ = _ := by rw [integral_add hn hf, hnval, hfval]; ring

/-- The exact source exponent alpha/N, uniform in x and the shape of S. -/
theorem kernel_set_row_bound {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hm : 0 < (lebesgue N).real S) (x : Space N) :
    Integrable (S.indicator (fun y => rieszKernel N alpha (x - y))) (lebesgue N) ∧
      (∫ y in S, rieszKernel N alpha (x - y) ∂lebesgue N) ≤
        smallSetConstant N alpha * ((lebesgue N).real S) ^ (alpha / (N : ℝ)) := by
  let m : ℝ := (lebesgue N).real S
  let r : ℝ := m ^ (1 / (N : ℝ))
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hr : 0 < r := Real.rpow_pos_of_pos hm _
  obtain ⟨hi, hb⟩ := kernel_set_row_split hN ha haN hr hS hSf x
  have hpow : r ^ alpha = m ^ (alpha / (N : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_mul hm.le]
    congr 1
    ring
  have hpow' : m * r ^ (alpha - (N : ℝ)) = m ^ (alpha / (N : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_mul hm.le]
    conv_lhs => lhs; rw [← Real.rpow_one m]
    rw [← Real.rpow_add hm]
    congr 1
    field_simp [hNr.ne'] <;> ring
  refine ⟨hi, hb.trans_eq ?_⟩
  calc
    kernelMassOne N alpha * r ^ alpha +
        rieszConstant N alpha * (lebesgue N).real S * r ^ (alpha - (N : ℝ)) =
      kernelMassOne N alpha * m ^ (alpha / (N : ℝ)) +
        rieszConstant N alpha * (m * r ^ (alpha - (N : ℝ))) := by rw [hpow]; ring
    _ = smallSetConstant N alpha * m ^ (alpha / (N : ℝ)) := by
      rw [hpow']
      simp only [smallSetConstant]
      ring

theorem densityPotential_aestronglyMeasurable {N : ℕ} {alpha : ℝ} {h : Profile N}
    (hh : AEStronglyMeasurable h (lebesgue N)) :
    AEStronglyMeasurable (densityPotential N alpha h) (lebesgue N) := by
  change AEStronglyMeasurable
    (fun x => ∫ y, rieszKernel N alpha (x - y) * h y ∂lebesgue N) (lebesgue N)
  have hjoint : AEStronglyMeasurable
      (fun z : Space N × Space N => rieszKernel N alpha (z.1 - z.2) * h z.2)
      ((lebesgue N).prod (lebesgue N)) :=
    ((rieszKernel_measurable N alpha).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hh.comp_snd
  exact hjoint.integral_prod_right'

/-- Signed a.e.-bounded densities supported on a measurable finite set have
genuinely integrable rows, with the optimized uniform potential bound. -/
theorem densityPotential_row_bound {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hm : 0 < (lebesgue N).real S) {h : Profile N}
    (hh : AEStronglyMeasurable h (lebesgue N))
    (hsupp : ∀ᵐ y ∂lebesgue N, y ∉ S → h y = 0)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᵐ y ∂lebesgue N, ‖h y‖ ≤ K) (x : Space N) :
    Integrable (fun y => rieszKernel N alpha (x - y) * h y) (lebesgue N) ∧
      ‖densityPotential N alpha h x‖ ≤
        K * smallSetConstant N alpha * ((lebesgue N).real S) ^ (alpha / (N : ℝ)) := by
  obtain ⟨hi, hrow⟩ := kernel_set_row_bound hN ha haN hS hSf hm x
  let g : Profile N := fun y => K * S.indicator (fun z => rieszKernel N alpha (x - z)) y
  have hg : Integrable g (lebesgue N) := hi.const_mul K
  have hmajor : ∀ᵐ y ∂lebesgue N,
      ‖rieszKernel N alpha (x - y) * h y‖ ≤ g y := by
    filter_upwards [hsupp, hb] with y hsy hby
    by_cases hy : y ∈ S
    · simp only [g, indicator_of_mem hy, norm_mul,
        Real.norm_of_nonneg (rieszKernel_nonneg ha haN (x - y))]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hby (rieszKernel_nonneg ha haN (x - y))
    · simp only [g, indicator_of_notMem hy, hsy hy, mul_zero, norm_zero, le_refl]
  have hkrow : Measurable (fun y : Space N => rieszKernel N alpha (x - y)) :=
    (rieszKernel_measurable N alpha).comp
      ((measurable_const : Measurable (fun _ : Space N => x)).sub measurable_id)
  have hmeas : AEStronglyMeasurable (fun y => rieszKernel N alpha (x - y) * h y)
      (lebesgue N) := hkrow.aestronglyMeasurable.mul hh
  refine ⟨hg.mono' hmeas hmajor, ?_⟩
  calc
    ‖densityPotential N alpha h x‖ ≤ ∫ y, g y ∂lebesgue N :=
      norm_integral_le_of_norm_le hg hmajor
    _ = K * (∫ y in S, rieszKernel N alpha (x - y) ∂lebesgue N) := by
      rw [integral_const_mul, integral_indicator hS]
    _ ≤ K * (smallSetConstant N alpha *
        ((lebesgue N).real S) ^ (alpha / (N : ℝ))) := mul_le_mul_of_nonneg_left hrow hK
    _ = _ := by ring

/-- The actual S2 self-interaction rate, for signed densities and arbitrary
measurable positive finite-volume sets. The outer integral is integrable. -/
theorem densitySelfInteraction_bound {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hm : 0 < (lebesgue N).real S) {h : Profile N}
    (hh : AEStronglyMeasurable h (lebesgue N))
    (hsupp : ∀ᵐ x ∂lebesgue N, x ∉ S → h x = 0)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᵐ x ∂lebesgue N, ‖h x‖ ≤ K) :
    Integrable (fun x => densityPotential N alpha h x * h x) (lebesgue N) ∧
      |densitySelfInteraction N alpha h| ≤ smallSetConstant N alpha * K ^ 2 *
        ((lebesgue N).real S) ^ (1 + alpha / (N : ℝ)) := by
  let m : ℝ := (lebesgue N).real S
  let a : ℝ := alpha / (N : ℝ)
  let Q : ℝ := K ^ 2 * smallSetConstant N alpha * m ^ a
  let g : Profile N := S.indicator (fun _ => Q)
  have hg : Integrable g (lebesgue N) := by
    have hc : IntegrableOn (fun _ : Space N => Q) S (lebesgue N) :=
      integrableOn_const hSf
    exact hc.integrable_indicator hS
  have hmajor : ∀ᵐ x ∂lebesgue N,
      ‖densityPotential N alpha h x * h x‖ ≤ g x := by
    filter_upwards [hsupp, hb] with x hsx hbx
    by_cases hx : x ∈ S
    · rw [norm_mul]
      simp only [g, indicator_of_mem hx]
      calc
        ‖densityPotential N alpha h x‖ * ‖h x‖ ≤
            ‖densityPotential N alpha h x‖ * K :=
          mul_le_mul_of_nonneg_left hbx (norm_nonneg _)
        _ ≤ (K * smallSetConstant N alpha * m ^ a) * K :=
          mul_le_mul_of_nonneg_right
            (densityPotential_row_bound hN ha haN hS hSf hm hh hsupp hK hb x).2 hK
        _ = Q := by dsimp [Q]; ring
    · simp only [g, indicator_of_notMem hx, hsx hx, mul_zero, norm_zero, le_refl]
  have hi := hg.mono' ((densityPotential_aestronglyMeasurable hh).mul hh) hmajor
  refine ⟨hi, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    ‖densitySelfInteraction N alpha h‖ ≤ ∫ x, g x ∂lebesgue N :=
      norm_integral_le_of_norm_le hg hmajor
    _ = m * Q := by rw [integral_indicator hS, setIntegral_const, smul_eq_mul]
    _ = smallSetConstant N alpha * K ^ 2 * m ^ (1 + a) := by
      rw [Real.rpow_add hm, Real.rpow_one]
      dsimp [Q]
      ring

/-- A fixed positive excess exponent gives an actual little-o statement for
any family of positive set volumes tending to zero. -/
private theorem power_isLittleO_volume {ι : Type*} {l : Filter ι} {m : ι → ℝ}
    (hm : ∀ᶠ i in l, 0 < m i) (hm0 : Tendsto m l (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    (fun i => (m i) ^ (1 + a)) =o[l] m := by
  apply Asymptotics.isLittleO_of_tendsto'
    (hm.mono (fun i hi hz => (hi.ne' hz).elim))
  have hlim : Tendsto (fun i => (m i) ^ a) l (𝓝 0) := by
    have hc := (Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp hm0
    simpa only [Function.comp_def, Real.zero_rpow ha.ne'] using hc
  apply hlim.congr'
  filter_upwards [hm] with i hi
  rw [Real.rpow_add hi, Real.rpow_one]
  field_simp [hi.ne']

/-- Actual S2 consumer: uniformly bounded densities on arbitrary shrinking
measurable sets have D_alpha(h,h) = o(volume S), at each fixed alpha > 0. -/
theorem densitySelfInteraction_isLittleO {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {S : ι → Set (Space N)} {h : ι → Profile N} {K : ℝ} (hK : 0 ≤ K)
    (hdata : ∀ᶠ i in l, MeasurableSet (S i) ∧ lebesgue N (S i) ≠ ∞ ∧
      0 < (lebesgue N).real (S i) ∧ AEStronglyMeasurable (h i) (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, x ∉ S i → h i x = 0) ∧
      (∀ᵐ x ∂lebesgue N, ‖h i x‖ ≤ K))
    (hm0 : Tendsto (fun i => (lebesgue N).real (S i)) l (𝓝 0)) :
    (fun i => densitySelfInteraction N alpha (h i)) =o[l]
      (fun i => (lebesgue N).real (S i)) := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hp : (fun i => ((lebesgue N).real (S i)) ^ (1 + alpha / (N : ℝ))) =o[l]
      (fun i => (lebesgue N).real (S i)) :=
    power_isLittleO_volume (hdata.mono (fun i hi => hi.2.2.1)) hm0 (div_pos ha hNr)
  apply Asymptotics.IsBigO.trans_isLittleO (g := fun i =>
    ((lebesgue N).real (S i)) ^ (1 + alpha / (N : ℝ))) ?_ hp
  apply Asymptotics.IsBigO.of_bound (smallSetConstant N alpha * K ^ 2)
  filter_upwards [hdata] with i hi
  rcases hi with ⟨hSi, hSfi, hmi, hhi, hsuppi, hbi⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hmi.le _)]
  exact (densitySelfInteraction_bound hN ha haN hSi hSfi hmi hhi hsuppi hK hbi).2

end TfcTf000.SmallSetInteraction
end
end

-- Conjectures.Tfc.Tf001.PotentialRegularity
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Local continuity and decay of the literal Gamma-Riesz potential

Claim TfcTf000-F020, the potential-regularity input of the original shell proof S0.
The density is integrable on the whole original Euclidean space. Continuity
requires an a.e. bound only in a neighborhood of the point in question. Decay
requires essential bounds outside large balls tending to zero. Neither theorem
requires boundedness at the origin, a globally bounded density, or compact support.
The original zero-origin kernel is retained; the comparison with a clipped
kernel is made off a null singleton, rather than pointwise at its origin.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.PotentialRegularity

open TfcTf000.SmallSetInteraction

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddLeftInvariant := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsNegInvariant := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- A bounded continuous approximation; no change is made to the source kernel. -/
def clippedKernel (N : ℕ) (alpha δ : ℝ) : Profile N :=
  fun z => rieszConstant N alpha * (max δ ‖z‖) ^ (alpha - (N : ℝ))

def clippedPotential (N : ℕ) (alpha δ : ℝ) (rho : Profile N) : Profile N :=
  fun x => ∫ y, clippedKernel N alpha δ (x - y) * rho y ∂lebesgue N

theorem clippedKernel_continuous {N : ℕ} {alpha δ : ℝ} (hδ : 0 < δ) :
    Continuous (clippedKernel N alpha δ) := by
  apply Continuous.const_mul
  exact (continuous_const.max continuous_norm).rpow_const
    (fun z => Or.inl (ne_of_gt (hδ.trans_le (le_max_left δ ‖z‖))))

theorem clippedKernel_nonneg {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) (z : Space N) :
    0 ≤ clippedKernel N alpha δ z :=
  mul_nonneg (rieszConstant_pos ha haN).le
    (Real.rpow_nonneg (hδ.le.trans (le_max_left δ ‖z‖)) _)

theorem clippedKernel_norm_le {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) (z : Space N) :
    ‖clippedKernel N alpha δ z‖ ≤ rieszConstant N alpha * δ ^ (alpha - (N : ℝ)) := by
  rw [Real.norm_of_nonneg (clippedKernel_nonneg ha haN hδ z)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hδ (le_max_left δ ‖z‖) (sub_nonpos.mpr haN.le))
    (rieszConstant_pos ha haN).le

private theorem clipped_row_measurable {N : ℕ} {alpha δ : ℝ} (hδ : 0 < δ)
    (x : Space N) : Measurable (fun y : Space N => clippedKernel N alpha δ (x - y)) :=
  (clippedKernel_continuous hδ).measurable.comp
    ((measurable_const : Measurable (fun _ : Space N => x)).sub measurable_id)

private theorem clipped_row_norm_le {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) (rho : Profile N) (x y : Space N) :
    ‖clippedKernel N alpha δ (x - y) * rho y‖ ≤
      (rieszConstant N alpha * δ ^ (alpha - (N : ℝ))) * ‖rho y‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (clippedKernel_norm_le ha haN hδ (x - y))
    (norm_nonneg _)

theorem clippedPotential_row_integrable {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) :
    Integrable (fun y => clippedKernel N alpha δ (x - y) * rho y) (lebesgue N) :=
  (hrho.norm.const_mul (rieszConstant N alpha * δ ^ (alpha - (N : ℝ)))).mono'
    ((clipped_row_measurable hδ x).aestronglyMeasurable.mul hrho.aestronglyMeasurable)
    (Eventually.of_forall (clipped_row_norm_le ha haN hδ rho x))

theorem clippedPotential_continuous {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) :
    Continuous (clippedPotential N alpha δ rho) := by
  apply continuous_of_dominated
    (fun x => (clipped_row_measurable hδ x).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable)
    (fun x => Eventually.of_forall (clipped_row_norm_le ha haN hδ rho x))
    (hrho.norm.const_mul (rieszConstant N alpha * δ ^ (alpha - (N : ℝ))))
  exact Eventually.of_forall (fun y =>
    ((clippedKernel_continuous hδ).comp (continuous_id.sub continuous_const)).mul_const
      (rho y))

/-- The clipped-kernel error is supported on the radius-delta ball. The origin
is excluded here because the actual source kernel has value zero there. -/
theorem kernel_clipped_difference_le {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) {z : Space N} (hz : z ≠ 0) :
    ‖rieszKernel N alpha z - clippedKernel N alpha δ z‖ ≤ kernelCutoff N alpha δ z := by
  by_cases hn : ‖z‖ < δ
  · have hzball : z ∈ Metric.ball (0 : Space N) δ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hn
    have hpow : δ ^ (alpha - (N : ℝ)) ≤ ‖z‖ ^ (alpha - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) hn.le (sub_nonpos.mpr haN.le)
    have hc : rieszConstant N alpha * δ ^ (alpha - (N : ℝ)) ≤
        rieszConstant N alpha * ‖z‖ ^ (alpha - (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (rieszConstant_pos ha haN).le
    simp only [kernelCutoff, indicator_of_mem hzball,
      rieszKernel_eq_of_ne_zero N alpha hz, clippedKernel, max_eq_left hn.le]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hc)]
    exact sub_le_self _ (mul_nonneg (rieszConstant_pos ha haN).le
      (Real.rpow_nonneg hδ.le _))
  · have hδn : δ ≤ ‖z‖ := le_of_not_gt hn
    have hzball : z ∉ Metric.ball (0 : Space N) δ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hn
    simp only [kernelCutoff, indicator_of_notMem hzball,
      rieszKernel_eq_of_ne_zero N alpha hz, clippedKernel, max_eq_right hδn,
      sub_self, norm_zero, le_refl]

private theorem ae_sub_ne_zero {N : ℕ} (hN : 1 ≤ N) (x : Space N) :
    ∀ᵐ y ∂lebesgue N, x - y ≠ 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hy : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
  exact hy.mono (fun y hxy => sub_ne_zero.mpr hxy.symm)

/-- A local a.e. density bound gives genuine row integrability and a uniform
approximation error K * delta^alpha * A on the smaller neighborhood. -/
theorem densityPotential_clipped_error {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {x0 : Space N} {R K δ : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K)
    (hlocal : ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x0 R → ‖rho y‖ ≤ K)
    (hδ : 0 < δ) (hδR : δ ≤ R / 2) {x : Space N} (hx : dist x x0 < R / 2) :
    Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) ∧
      ‖densityPotential N alpha rho x - clippedPotential N alpha δ rho x‖ ≤
        K * δ ^ alpha * kernelMassOne N alpha := by
  let g : Profile N := fun y => K * kernelCutoff N alpha δ (x - y)
  have hg : Integrable g (lebesgue N) :=
    ((kernelCutoff_integrable hN ha haN δ).comp_sub_left x).const_mul K
  have hmajor : ∀ᵐ y ∂lebesgue N,
      ‖(rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y‖ ≤ g y := by
    filter_upwards [hlocal, ae_sub_ne_zero hN x] with y hy hxy
    have hdiff := kernel_clipped_difference_le ha haN hδ hxy
    have hb : ‖(rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y‖ ≤
        kernelCutoff N alpha δ (x - y) * ‖rho y‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
    by_cases hn : x - y ∈ Metric.ball (0 : Space N) δ
    · have hn' : ‖x - y‖ < δ := by
        simpa only [Metric.mem_ball, dist_zero_right] using hn
      have hyball : y ∈ Metric.ball x0 R := by
        apply Metric.mem_ball.2
        calc
          dist y x0 ≤ dist y x + dist x x0 := dist_triangle _ _ _
          _ = ‖x - y‖ + dist x x0 := by rw [dist_comm y x, dist_eq_norm]
          _ < δ + R / 2 := add_lt_add hn' hx
          _ ≤ R := by linarith
      calc
        _ ≤ kernelCutoff N alpha δ (x - y) * ‖rho y‖ := hb
        _ ≤ kernelCutoff N alpha δ (x - y) * K :=
          mul_le_mul_of_nonneg_left (hy hyball) (kernelCutoff_nonneg ha haN (x - y))
        _ = g y := mul_comm _ _
    · simpa only [g, kernelCutoff, indicator_of_notMem hn, mul_zero, zero_mul] using hb
  have hkrow : Measurable (fun y : Space N => rieszKernel N alpha (x - y)) :=
    (rieszKernel_measurable N alpha).comp
      ((measurable_const : Measurable (fun _ : Space N => x)).sub measurable_id)
  have hd : Integrable
      (fun y => (rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y)
      (lebesgue N) := hg.mono'
    ((hkrow.sub (clipped_row_measurable hδ x)).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable) hmajor
  have hc := clippedPotential_row_integrable ha haN hδ hrho x
  have hraw : Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) :=
    (hd.add hc).congr (Eventually.of_forall (fun y => by
      change (rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y +
        clippedKernel N alpha δ (x - y) * rho y = rieszKernel N alpha (x - y) * rho y
      ring))
  refine ⟨hraw, ?_⟩
  have hid : densityPotential N alpha rho x =
      (∫ y, (rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y
        ∂lebesgue N) + clippedPotential N alpha δ rho x := by
    calc
      _ = ∫ y, (rieszKernel N alpha (x - y) - clippedKernel N alpha δ (x - y)) * rho y +
          clippedKernel N alpha δ (x - y) * rho y ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall (fun y => by ring))
      _ = _ := integral_add hd hc
  rw [hid, add_sub_cancel_right]
  calc
    _ ≤ ∫ y, g y ∂lebesgue N := norm_integral_le_of_norm_le hg hmajor
    _ = K * δ ^ alpha * kernelMassOne N alpha := by
      rw [integral_const_mul,
        integral_sub_left_eq_self (kernelCutoff N alpha δ) (lebesgue N) x]
      rw [kernelCutoff, integral_indicator measurableSet_ball, kernel_ball_integral_scale hδ]
      ring

/-- Finiteness at an individual point uses only a local a.e. density bound. -/
theorem densityPotential_row_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {x0 : Space N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x0 R → ‖rho y‖ ≤ K) :
    Integrable (fun y => rieszKernel N alpha (x0 - y) * rho y) (lebesgue N) := by
  obtain ⟨R, hR, K, hK, hb⟩ := hlocal
  exact (densityPotential_clipped_error hN ha haN hrho hR hK hb
    (δ := R / 2) (by linarith) le_rfl (by simpa using (half_pos hR))).1

/-- Genuine continuity of the literal potential; the density may be unbounded
elsewhere, including at the origin. -/
theorem densityPotential_continuousAt {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {x0 : Space N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x0 R → ‖rho y‖ ≤ K) :
    ContinuousAt (densityPotential N alpha rho) x0 := by
  obtain ⟨R, hR, K, hK, hb⟩ := hlocal
  apply Metric.continuousAt_iff.2
  intro ε hε
  have hecont : ContinuousAt (fun δ : ℝ => K * δ ^ alpha * kernelMassOne N alpha) 0 :=
    (((Real.continuous_rpow_const ha.le).const_mul K).mul_const
      (kernelMassOne N alpha)).continuousAt
  obtain ⟨d, hd, hed⟩ := Metric.continuousAt_iff.1 hecont (ε / 3) (by linarith)
  let δ : ℝ := min (R / 4) (d / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδR : δ ≤ R / 2 := (min_le_left _ _).trans (by linarith)
  have hδd : δ < d := (min_le_right _ _).trans_lt (by linarith)
  have he_nonneg : 0 ≤ K * δ ^ alpha * kernelMassOne N alpha :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hδ.le _)) (kernelMassOne_nonneg ha haN)
  have he : K * δ ^ alpha * kernelMassOne N alpha < ε / 3 := by
    have hdist : dist δ (0 : ℝ) < d := by
      rw [dist_zero_right, Real.norm_of_nonneg hδ.le]
      exact hδd
    simpa only [Real.zero_rpow ha.ne', mul_zero, zero_mul, dist_zero_right,
      Real.norm_of_nonneg he_nonneg] using hed hdist
  obtain ⟨b, hbp, hbc⟩ := Metric.continuousAt_iff.1
    (clippedPotential_continuous ha haN hδ hrho).continuousAt (ε / 3) (by linarith)
  refine ⟨min (R / 2) b, lt_min (half_pos hR) hbp, ?_⟩
  intro x hx
  have hxR : dist x x0 < R / 2 := hx.trans_le (min_le_left _ _)
  have hxb : dist x x0 < b := hx.trans_le (min_le_right _ _)
  have hxerror := (densityPotential_clipped_error hN ha haN hrho hR hK hb hδ hδR hxR).2
  have h0error := (densityPotential_clipped_error hN ha haN hrho hR hK hb hδ hδR
    (x := x0) (by simpa using half_pos hR)).2
  have hxerror' : dist (densityPotential N alpha rho x) (clippedPotential N alpha δ rho x) ≤
      K * δ ^ alpha * kernelMassOne N alpha := by simpa only [dist_eq_norm] using hxerror
  have h0error' : dist (clippedPotential N alpha δ rho x0) (densityPotential N alpha rho x0) ≤
      K * δ ^ alpha * kernelMassOne N alpha := by
    rw [dist_comm]
    simpa only [dist_eq_norm] using h0error
  have hmiddle := hbc hxb
  calc
    _ ≤ dist (densityPotential N alpha rho x) (clippedPotential N alpha δ rho x) +
        dist (clippedPotential N alpha δ rho x) (densityPotential N alpha rho x0) :=
      dist_triangle _ _ _
    _ ≤ dist (densityPotential N alpha rho x) (clippedPotential N alpha δ rho x) +
        (dist (clippedPotential N alpha δ rho x) (clippedPotential N alpha δ rho x0) +
          dist (clippedPotential N alpha δ rho x0) (densityPotential N alpha rho x0)) := by
      exact add_le_add le_rfl (dist_triangle _ _ _)
    _ ≤ K * δ ^ alpha * kernelMassOne N alpha +
        (dist (clippedPotential N alpha δ rho x) (clippedPotential N alpha δ rho x0) +
          K * δ ^ alpha * kernelMassOne N alpha) := by
      exact add_le_add hxerror' (add_le_add le_rfl h0error')
    _ < ε := by linarith

private theorem clippedKernel_row_tendsto_zero {N : ℕ} {alpha δ : ℝ}
    (haN : alpha < (N : ℝ)) (y : Space N) :
    Tendsto (fun x : Space N => clippedKernel N alpha δ (x - y))
      (cocompact (Space N)) (𝓝 0) := by
  have hnorm : Tendsto (fun x : Space N => ‖x - y‖) (cocompact (Space N)) atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_norm_cocompact_atTop (E := Space N)).eventually_ge_atTop
      (b + ‖y‖)] with x hx
    have hn := norm_sub_norm_le x y
    linarith
  have hmax : Tendsto (fun x : Space N => max δ ‖x - y‖) (cocompact (Space N)) atTop :=
    tendsto_atTop_mono (fun x => le_max_right δ ‖x - y‖) hnorm
  have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr haN)).comp hmax
  have hexp : -((N : ℝ) - alpha) = alpha - (N : ℝ) := by ring
  simpa only [Function.comp_def, hexp, zero_mul, mul_zero, clippedKernel] using
    hpow.const_mul (rieszConstant N alpha)

/-- The clipped potential decays for every L1 density. -/
theorem clippedPotential_tendsto_zero {N : ℕ} {alpha δ : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hδ : 0 < δ) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) :
    Tendsto (clippedPotential N alpha δ rho) (cocompact (Space N)) (𝓝 0) := by
  letI : (cocompact (Space N)).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := lebesgue N) (l := cocompact (Space N))
    (F := fun x y => clippedKernel N alpha δ (x - y) * rho y)
    (f := fun _ => (0 : ℝ))
    (fun y => (rieszConstant N alpha * δ ^ (alpha - (N : ℝ))) * ‖rho y‖)
    (Eventually.of_forall (fun x => (clipped_row_measurable hδ x).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable))
    (Eventually.of_forall (fun x => Eventually.of_forall (clipped_row_norm_le ha haN hδ rho x)))
    (hrho.norm.const_mul (rieszConstant N alpha * δ ^ (alpha - (N : ℝ))))
    (Eventually.of_forall (fun y => by
      simpa only [zero_mul] using (clippedKernel_row_tendsto_zero haN y).mul_const (rho y)))
  change Tendsto (fun x => ∫ y, clippedKernel N alpha δ (x - y) * rho y ∂lebesgue N)
    (cocompact (Space N)) (𝓝 0)
  simpa only [integral_zero] using hlim

/-- The original source decay criterion, with no bound required near the
origin: essential tail bounds tending to zero plus whole-space L1. -/
theorem densityPotential_tendsto_zero {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N))
    (htail : ∀ ε > 0, ∃ R > 0, ∀ᵐ y ∂lebesgue N, R ≤ ‖y‖ → ‖rho y‖ ≤ ε) :
    Tendsto (densityPotential N alpha rho) (cocompact (Space N)) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let A : ℝ := kernelMassOne N alpha
  have hA : 0 ≤ A := kernelMassOne_nonneg ha haN
  let η : ℝ := ε / (2 * (A + 1))
  have hden : 0 < 2 * (A + 1) := by linarith
  have hη : 0 < η := div_pos hε hden
  have hηeq : η * (A + 1) = ε / 2 := by
    dsimp [η]
    field_simp [ne_of_gt (by linarith : 0 < A + 1)] <;> ring
  have hηA : η * A < ε / 2 := by nlinarith
  obtain ⟨R, hR, hb⟩ := htail η hη
  have hclip : ∀ᶠ x in cocompact (Space N), ‖clippedPotential N alpha 1 rho x‖ < ε / 2 := by
    simpa only [dist_zero_right] using Metric.tendsto_nhds.1
      (clippedPotential_tendsto_zero ha haN (by norm_num : (0 : ℝ) < 1) hrho)
      (ε / 2) (half_pos hε)
  filter_upwards [hclip, (tendsto_norm_cocompact_atTop (E := Space N)).eventually_ge_atTop
    (R + 2)] with x hcx hx
  have hlocal : ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x 2 → ‖rho y‖ ≤ η := by
    filter_upwards [hb] with y hy
    intro hxy
    apply hy
    have hdist : ‖x - y‖ < 2 := by
      simpa only [Metric.mem_ball, dist_comm y x, dist_eq_norm] using hxy
    have hn := norm_sub_norm_le x y
    linarith
  have he := (densityPotential_clipped_error hN ha haN hrho
    (x0 := x) (R := 2) (K := η) (δ := 1) (by norm_num) hη.le hlocal
    (by norm_num) (by norm_num) (x := x) (by simp)).2
  have he' : ‖densityPotential N alpha rho x - clippedPotential N alpha 1 rho x‖ ≤ η * A := by
    simpa only [Real.one_rpow, mul_one, A] using he
  rw [dist_zero_right]
  calc
    ‖densityPotential N alpha rho x‖ =
        ‖(densityPotential N alpha rho x - clippedPotential N alpha 1 rho x) +
          clippedPotential N alpha 1 rho x‖ := by rw [sub_add_cancel]
    _ ≤ ‖densityPotential N alpha rho x - clippedPotential N alpha 1 rho x‖ +
        ‖clippedPotential N alpha 1 rho x‖ := norm_add_le _ _
    _ < ε := by linarith

end TfcTf000.PotentialRegularity
end
end

-- Conjectures.Tfc.Tf001.ShellAverages
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Actual ball shells and averages in the original shell argument

Claim TfcTf000-F022, translating S3--S4 of the original shell-boundary-law source.
The sets and measures are literal Euclidean balls and Lebesgue measure. The
normalized integral limits are consequences of pointwise/a.e. uniform traces;
they are never hypotheses of the trace interface. Existence of the physical
radial trace, and regularity of the physical Riesz potential, are separate
source obligations.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.ShellAverages

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- The literal shell removed from the ball of radius `R`. -/
def innerShell (N : ℕ) (R eps : ℝ) : Set (Space N) :=
  Metric.ball 0 R \ Metric.ball 0 (R - eps)

/-- The literal shell inserted outside the ball of radius `R`. -/
def outerShell (N : ℕ) (R eps : ℝ) : Set (Space N) :=
  Metric.ball 0 (R + eps) \ Metric.ball 0 R

def innerVolume (N : ℕ) (R eps : ℝ) : ℝ :=
  (lebesgue N).real (innerShell N R eps)

def outerVolume (N : ℕ) (R eps : ℝ) : ℝ :=
  (lebesgue N).real (outerShell N R eps)

def shellAverage {N : ℕ} (S : Set (Space N)) (f : Profile N) : ℝ :=
  (∫ x in S, f x ∂lebesgue N) / (lebesgue N).real S

@[simp] theorem mem_innerShell {N : ℕ} {R eps : ℝ} {x : Space N} :
    x ∈ innerShell N R eps ↔ ‖x‖ < R ∧ R - eps ≤ ‖x‖ := by
  simp [innerShell, Metric.mem_ball, dist_zero_right, not_lt]

@[simp] theorem mem_outerShell {N : ℕ} {R eps : ℝ} {x : Space N} :
    x ∈ outerShell N R eps ↔ ‖x‖ < R + eps ∧ R ≤ ‖x‖ := by
  simp [outerShell, Metric.mem_ball, dist_zero_right, not_lt]

theorem innerShell_measurable (N : ℕ) (R eps : ℝ) :
    MeasurableSet (innerShell N R eps) :=
  measurableSet_ball.diff measurableSet_ball

theorem outerShell_measurable (N : ℕ) (R eps : ℝ) :
    MeasurableSet (outerShell N R eps) :=
  measurableSet_ball.diff measurableSet_ball

theorem innerStrip_isOpen (N : ℕ) (R delta : ℝ) :
    IsOpen (innerStrip N R delta) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem innerShell_volume_finite (N : ℕ) (R eps : ℝ) :
    lebesgue N (innerShell N R eps) < ∞ :=
  lt_of_le_of_lt (measure_mono diff_subset) measure_ball_lt_top

theorem outerShell_volume_finite (N : ℕ) (R eps : ℝ) :
    lebesgue N (outerShell N R eps) < ∞ :=
  lt_of_le_of_lt (measure_mono diff_subset) measure_ball_lt_top

private theorem ball_real (N : ℕ) {r : ℝ} (hr : 0 < r) :
    (lebesgue N).real (Metric.ball (0 : Space N) r) =
      r ^ N * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hr
  change (lebesgue N (Metric.ball 0 r)).toReal =
    r ^ N * (lebesgue N (Metric.ball 0 1)).toReal
  simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using congrArg ENNReal.toReal h

private theorem unitBall_real_pos (N : ℕ) :
    0 < (lebesgue N).real (Metric.ball (0 : Space N) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem innerVolume_eq {N : ℕ} {R eps : ℝ} (hR : 0 < R)
    (heps : 0 < eps) (hepsR : eps < R) :
    innerVolume N R eps =
      (R ^ N - (R - eps) ^ N) * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  unfold innerVolume innerShell
  rw [measureReal_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball
    measure_ball_lt_top.ne, ball_real N hR, ball_real N (r := R - eps) (by linarith)]
  ring

theorem outerVolume_eq {N : ℕ} {R eps : ℝ} (hR : 0 < R) (heps : 0 < eps) :
    outerVolume N R eps =
      ((R + eps) ^ N - R ^ N) * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  unfold outerVolume outerShell
  rw [measureReal_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball
    measure_ball_lt_top.ne, ball_real N (by linarith), ball_real N hR]
  ring

theorem innerVolume_pos {N : ℕ} (hN : 1 ≤ N) {R eps : ℝ} (hR : 0 < R)
    (heps : 0 < eps) (hepsR : eps < R) : 0 < innerVolume N R eps := by
  rw [innerVolume_eq hR heps hepsR]
  exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by linarith)
    (by omega : N ≠ 0))) (unitBall_real_pos N)

theorem outerVolume_pos {N : ℕ} (hN : 1 ≤ N) {R eps : ℝ} (hR : 0 < R)
    (heps : 0 < eps) : 0 < outerVolume N R eps := by
  rw [outerVolume_eq hR heps]
  exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) hR.le
    (by omega : N ≠ 0))) (unitBall_real_pos N)

theorem innerShell_volume_pos {N : ℕ} (hN : 1 ≤ N) {R eps : ℝ} (hR : 0 < R)
    (heps : 0 < eps) (hepsR : eps < R) : 0 < lebesgue N (innerShell N R eps) := by
  exact ((measureReal_ne_zero_iff (innerShell_volume_finite N R eps).ne).mp
    (innerVolume_pos hN hR heps hepsR).ne').bot_lt

theorem outerShell_volume_pos {N : ℕ} (hN : 1 ≤ N) {R eps : ℝ} (hR : 0 < R)
    (heps : 0 < eps) : 0 < lebesgue N (outerShell N R eps) := by
  exact ((measureReal_ne_zero_iff (outerShell_volume_finite N R eps).ne).mp
    (outerVolume_pos hN hR heps).ne').bot_lt

theorem innerVolume_tendsto_zero {N : ℕ} {R : ℝ} (hR : 0 < R) :
    Tendsto (innerVolume N R) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun eps : ℝ => eps) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.2 nhdsWithin_le_nhds
  have h : Tendsto
      (fun eps : ℝ => (R ^ N - (R - eps) ^ N) *
        (lebesgue N).real (Metric.ball (0 : Space N) 1)) (𝓝[>] 0)
      (𝓝 ((R ^ N - (R - 0) ^ N) * (lebesgue N).real (Metric.ball (0 : Space N) 1))) :=
    (tendsto_const_nhds.sub ((tendsto_const_nhds.sub he).pow N)).mul_const
      ((lebesgue N).real (Metric.ball (0 : Space N) 1))
  have h' : Tendsto
      (fun eps : ℝ => (R ^ N - (R - eps) ^ N) *
        (lebesgue N).real (Metric.ball (0 : Space N) 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h
  apply h'.congr'
  filter_upwards [Ioo_mem_nhdsGT hR] with eps heps
  exact (innerVolume_eq hR heps.1 heps.2).symm

theorem outerVolume_tendsto_zero {N : ℕ} {R : ℝ} (hR : 0 < R) :
    Tendsto (outerVolume N R) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun eps : ℝ => eps) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.2 nhdsWithin_le_nhds
  have h : Tendsto
      (fun eps : ℝ => ((R + eps) ^ N - R ^ N) *
        (lebesgue N).real (Metric.ball (0 : Space N) 1)) (𝓝[>] 0)
      (𝓝 (((R + 0) ^ N - R ^ N) * (lebesgue N).real (Metric.ball (0 : Space N) 1))) :=
    (((tendsto_const_nhds.add he).pow N).sub tendsto_const_nhds).mul_const
      ((lebesgue N).real (Metric.ball (0 : Space N) 1))
  have h' : Tendsto
      (fun eps : ℝ => ((R + eps) ^ N - R ^ N) *
        (lebesgue N).real (Metric.ball (0 : Space N) 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (outerVolume_eq hR heps).symm

/-- Every boundary neighborhood meets an open inner annulus in positive volume.
The point is obtained by a small radial contraction of the specified boundary
point; no radial representative or equation hypothesis enters this geometry. -/
theorem ball_inter_innerStrip_nonempty {N : ℕ} {R delta eta : ℝ} {x : Space N}
    (hR : 0 < R) (hx : ‖x‖ = R) (hdelta : 0 < delta) (hdeltaR : delta < R)
    (heta : 0 < eta) : (Metric.ball x eta ∩ innerStrip N R delta).Nonempty := by
  let s : ℝ := min delta eta / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsd : s < delta := by
    have := min_le_left delta eta
    dsimp [s]
    linarith
  have hse : s < eta := by
    have := min_le_right delta eta
    dsimp [s]
    linarith
  have hsR : s < R := hsd.trans hdeltaR
  have ha : 0 < 1 - s / R := by
    apply sub_pos.mpr
    exact (div_lt_one hR).mpr hsR
  let y : Space N := (1 - s / R) • x
  have hnorm : ‖y‖ = R - s := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hx]
    field_simp [hR.ne'] <;> ring
  have hdist : dist y x = s := by
    rw [dist_eq_norm]
    have hsub : y - x = (-s / R) • x := by
      dsimp [y]
      calc
        (1 - s / R) • x - x = ((1 - s / R) - 1) • x := by
          simpa only [one_smul] using (sub_smul (1 - s / R) 1 x).symm
        _ = (-s / R) • x := by congr 1; ring
    have hcoef : -s / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
    rw [hsub, norm_smul, Real.norm_eq_abs, hx, abs_of_nonpos hcoef]
    field_simp [hR.ne'] <;> ring
  refine ⟨y, ?_, ?_⟩
  · exact Metric.mem_ball.mpr (by simpa only [hdist] using hse)
  · change R - delta < ‖y‖ ∧ ‖y‖ < R
    rw [hnorm]
    constructor <;> linarith

theorem ball_inter_innerStrip_volume_pos {N : ℕ} {R delta eta : ℝ} {x : Space N}
    (hR : 0 < R) (hx : ‖x‖ = R) (hdelta : 0 < delta) (hdeltaR : delta < R)
    (heta : 0 < eta) : 0 < lebesgue N (Metric.ball x eta ∩ innerStrip N R delta) :=
  (Metric.isOpen_ball.inter (innerStrip_isOpen N R delta)).measure_pos (lebesgue N)
    (ball_inter_innerStrip_nonempty hR hx hdelta hdeltaR heta)

theorem ball_inter_innerStrip_volume_finite (N : ℕ) (R delta eta : ℝ) (x : Space N) :
    lebesgue N (Metric.ball x eta ∩ innerStrip N R delta) < ∞ :=
  lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top

theorem exists_mem_ball_inter_innerStrip_of_ae {N : ℕ} {R delta eta : ℝ}
    {x : Space N} (hR : 0 < R) (hx : ‖x‖ = R) (hdelta : 0 < delta)
    (hdeltaR : delta < R) (heta : 0 < eta) {P : Space N → Prop}
    (hP : ∀ᵐ y ∂lebesgue N, P y) :
    ∃ y, y ∈ Metric.ball x eta ∩ innerStrip N R delta ∧ P y :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (ball_inter_innerStrip_volume_pos hR hx hdelta hdeltaR heta).ne'
    (ae_restrict_of_ae hP)

/-- A genuine uniform pointwise/a.e. shell trace. This definition contains no
integrals, volume quotients, energy, or Pohozaev conclusions. -/
def UniformShellTrace {N : ℕ} (S : ℝ → Set (Space N)) (f : Profile N) (a : ℝ) : Prop :=
  ∀ eta > 0, ∃ delta > 0, ∀ eps, 0 < eps → eps < delta →
    ∀ᵐ x ∂lebesgue N, x ∈ S eps → |f x - a| ≤ eta

theorem UniformShellTrace.eventually_bounded {N : ℕ} {S : ℝ → Set (Space N)}
    {f : Profile N} {a : ℝ} (h : UniformShellTrace S f a) :
    ∃ delta > 0, ∀ eps, 0 < eps → eps < delta →
      ∀ᵐ x ∂lebesgue N, x ∈ S eps → ‖f x‖ ≤ 1 + |a| := by
  obtain ⟨delta, hd, hdelta⟩ := h 1 zero_lt_one
  refine ⟨delta, hd, fun eps he hed => ?_⟩
  filter_upwards [hdelta eps he hed] with x hx
  intro hxs
  rw [Real.norm_eq_abs]
  have htri : |f x| ≤ |f x - a| + |a| := by
    simpa only [sub_add_cancel] using abs_add_le (f x - a) a
  exact htri.trans (add_le_add (hx hxs) le_rfl)

theorem uniform_innerTrace_of_radial {N : ℕ} {R a : ℝ} {f : Profile N}
    {U : ℝ → ℝ} (hrep : f =ᵐ[lebesgue N] fun x => U ‖x‖)
    (htrace : Tendsto U (𝓝[<] R) (𝓝 a)) :
    UniformShellTrace (innerShell N R) f a := by
  intro eta heta
  obtain ⟨delta, hd, hdelta⟩ := Metric.tendsto_nhdsWithin_nhds.mp htrace eta heta
  refine ⟨delta, hd, fun eps he hed => ?_⟩
  filter_upwards [hrep] with x hx
  intro hxs
  obtain ⟨hxr, hxl⟩ := mem_innerShell.mp hxs
  have hdist : dist ‖x‖ R < delta := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  have h := (hdelta hxr hdist).le
  rw [Real.dist_eq] at h
  rw [hx]
  exact h

theorem uniform_outerTrace_of_radial {N : ℕ} {R a : ℝ} (hR : 0 < R)
    {f : Profile N} {U : ℝ → ℝ} (hrep : f =ᵐ[lebesgue N] fun x => U ‖x‖)
    (htrace : Tendsto U (𝓝[>] R) (𝓝 a)) :
    UniformShellTrace (outerShell N R) f a := by
  intro eta heta
  obtain ⟨delta, hd, hdelta⟩ := Metric.tendsto_nhdsWithin_nhds.mp htrace eta heta
  have hnot : ∀ᵐ x ∂lebesgue N, x ∉ Metric.sphere (0 : Space N) R := by
    apply (ae_iff.mpr ?_)
    simpa only [not_not, Set.setOf_mem_eq] using
      Measure.addHaar_sphere_of_ne_zero (lebesgue N) (0 : Space N) hR.ne'
  refine ⟨delta, hd, fun eps he hed => ?_⟩
  filter_upwards [hrep, hnot] with x hx hxn
  intro hxs
  obtain ⟨hxu, hxl⟩ := mem_outerShell.mp hxs
  have hneq : ‖x‖ ≠ R := by simpa only [Metric.mem_sphere, dist_zero_right] using hxn
  have hxr : R < ‖x‖ := lt_of_le_of_ne hxl (Ne.symm hneq)
  have hdist : dist ‖x‖ R < delta := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  have h := (hdelta hxr hdist).le
  rw [Real.dist_eq] at h
  rw [hx]
  exact h

/-- Compactness of the sphere upgrades continuity at each of its points and a
common sphere value to one uniform annular neighborhood. This does not require
the function to be radial, or continuous at the origin. -/
theorem boundary_uniform_neighborhood {N : ℕ} {R a : ℝ} (hR : 0 < R)
    {f : Profile N} (hcont : ∀ x, ‖x‖ = R → ContinuousAt f x)
    (hvalue : ∀ x, ‖x‖ = R → f x = a) :
    ∀ eta > 0, ∃ delta > 0, ∀ x, |‖x‖ - R| < delta → |f x - a| < eta := by
  intro eta heta
  have hu := (isCompact_sphere (0 : Space N) R).uniformContinuousAt_of_continuousAt f
    (fun x hx => hcont x (by simpa only [Metric.mem_sphere, dist_zero_right] using hx))
    (Metric.dist_mem_uniformity heta)
  obtain ⟨d, hd, hdu⟩ := Metric.mem_uniformity_dist.mp hu
  refine ⟨min d (R / 2), lt_min hd (by linarith), ?_⟩
  intro x hx
  have hxR : |‖x‖ - R| < R / 2 := hx.trans_le (min_le_right _ _)
  have hxn : 0 < ‖x‖ := by
    have := (abs_lt.mp hxR).1
    linarith
  let y : Space N := (R / ‖x‖) • x
  have hyn : ‖y‖ = R := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hxn)]
    field_simp [hxn.ne']
  have hsub : y - x = (R / ‖x‖ - 1) • x := by
    dsimp [y]
    rw [sub_smul, one_smul]
  have hdist : dist y x = |‖x‖ - R| := by
    calc
      dist y x = |(R / ‖x‖ - 1) * ‖x‖| := by
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hxn]
      _ = |R - ‖x‖| := by congr 1; field_simp [hxn.ne'] <;> ring
      _ = |‖x‖ - R| := abs_sub_comm _ _
  have hclose : dist (f y) (f x) < eta :=
    hdu (a := y) (b := x) (by rw [hdist]; exact hx.trans_le (min_le_left _ _))
      (by simpa only [Metric.mem_sphere, dist_zero_right] using hyn)
  rw [hvalue y hyn, dist_comm, Real.dist_eq] at hclose
  exact hclose

theorem uniform_innerTrace_of_boundary_continuous {N : ℕ} {R a : ℝ} (hR : 0 < R)
    {f : Profile N} (hcont : ∀ x, ‖x‖ = R → ContinuousAt f x)
    (hvalue : ∀ x, ‖x‖ = R → f x = a) :
    UniformShellTrace (innerShell N R) f a := by
  intro eta heta
  obtain ⟨delta, hd, hdelta⟩ := boundary_uniform_neighborhood hR hcont hvalue eta heta
  refine ⟨delta, hd, fun eps he hed => Eventually.of_forall fun x hxs => ?_⟩
  obtain ⟨hxr, hxl⟩ := mem_innerShell.mp hxs
  apply (hdelta x ?_).le
  rw [abs_of_neg (by linarith : ‖x‖ - R < 0)]
  linarith

theorem uniform_outerTrace_of_boundary_continuous {N : ℕ} {R a : ℝ} (hR : 0 < R)
    {f : Profile N} (hcont : ∀ x, ‖x‖ = R → ContinuousAt f x)
    (hvalue : ∀ x, ‖x‖ = R → f x = a) :
    UniformShellTrace (outerShell N R) f a := by
  intro eta heta
  obtain ⟨delta, hd, hdelta⟩ := boundary_uniform_neighborhood hR hcont hvalue eta heta
  refine ⟨delta, hd, fun eps he hed => Eventually.of_forall fun x hxs => ?_⟩
  obtain ⟨hxu, hxl⟩ := mem_outerShell.mp hxs
  apply (hdelta x ?_).le
  rw [abs_of_nonneg (by linarith : 0 ≤ ‖x‖ - R)]
  linarith

theorem integrableOn_of_ae_bounded {N : ℕ} {S : Set (Space N)}
    (hS : MeasurableSet S) (hfinite : lebesgue N S < ∞) {f : Profile N}
    (hf : AEStronglyMeasurable f (lebesgue N)) {K : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, x ∈ S → ‖f x‖ ≤ K) :
    IntegrableOn f S (lebesgue N) :=
  IntegrableOn.of_bound hfinite hf.restrict K ((ae_restrict_iff' hS).mpr hbound)

theorem UniformShellTrace.eventually_integrableOn {N : ℕ}
    {S : ℝ → Set (Space N)} {f : Profile N} {a : ℝ}
    (h : UniformShellTrace S f a) (hf : AEStronglyMeasurable f (lebesgue N))
    (hS : ∀ eps, MeasurableSet (S eps)) (hfinite : ∀ eps, lebesgue N (S eps) < ∞) :
    ∃ delta > 0, ∀ eps, 0 < eps → eps < delta → IntegrableOn f (S eps) (lebesgue N) := by
  obtain ⟨delta, hd, hdelta⟩ := h.eventually_bounded
  exact ⟨delta, hd, fun eps he hed =>
    integrableOn_of_ae_bounded (hS eps) (hfinite eps) hf (hdelta eps he hed)⟩

theorem shellAverage_error_le {N : ℕ} {S : Set (Space N)} (hS : MeasurableSet S)
    (hfinite : lebesgue N S < ∞) (hpos : 0 < (lebesgue N).real S)
    {f : Profile N} (hf : AEStronglyMeasurable f (lebesgue N)) {a eta : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, x ∈ S → |f x - a| ≤ eta) :
    |shellAverage S f - a| ≤ eta := by
  have hboundf : ∀ᵐ x ∂lebesgue N, x ∈ S → ‖f x‖ ≤ eta + |a| := by
    filter_upwards [hbound] with x hx
    intro hxs
    rw [Real.norm_eq_abs]
    have htri : |f x| ≤ |f x - a| + |a| := by
      simpa only [sub_add_cancel] using abs_add_le (f x - a) a
    exact htri.trans (add_le_add (hx hxs) le_rfl)
  have hfi := integrableOn_of_ae_bounded hS hfinite hf hboundf
  have hci : IntegrableOn (fun _ : Space N => a) S (lebesgue N) :=
    integrableOn_const hfinite.ne
  have hb : ‖∫ x in S, f x - a ∂lebesgue N‖ ≤ eta * (lebesgue N).real S :=
    norm_setIntegral_le_of_norm_le_const_ae' hfinite (by
      simpa only [Real.norm_eq_abs] using hbound)
  rw [integral_sub hfi hci, setIntegral_const, smul_eq_mul, Real.norm_eq_abs] at hb
  have heq : shellAverage S f - a =
      ((∫ x in S, f x ∂lebesgue N) - (lebesgue N).real S * a) /
        (lebesgue N).real S := by
    unfold shellAverage
    field_simp [hpos.ne'] <;> ring
  rw [heq, abs_div, abs_of_pos hpos]
  exact (div_le_iff₀ hpos).mpr hb

/-- The sole limit hypothesis here is the pointwise/a.e. trace. The actual
finite positive volumes are separate geometric inputs to this general lemma. -/
theorem UniformShellTrace.average_tendsto {N : ℕ} {S : ℝ → Set (Space N)}
    {f : Profile N} {a : ℝ} (h : UniformShellTrace S f a)
    (hf : AEStronglyMeasurable f (lebesgue N))
    (hS : ∀ eps, MeasurableSet (S eps)) (hfinite : ∀ eps, lebesgue N (S eps) < ∞)
    (hpositive : ∃ d > 0, ∀ eps, 0 < eps → eps < d → 0 < (lebesgue N).real (S eps)) :
    Tendsto (fun eps => shellAverage (S eps) f) (𝓝[>] 0) (𝓝 a) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro eta heta
  obtain ⟨delta, hd, hdelta⟩ := h (eta / 2) (by linarith)
  obtain ⟨d, hdp, hpd⟩ := hpositive
  refine ⟨min delta d, lt_min hd hdp, ?_⟩
  intro eps heps hdist
  have he : 0 < eps := heps
  have hemin : eps < min delta d := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos he] using hdist
  have hle := shellAverage_error_le (hS eps) (hfinite eps)
    (hpd eps he (hemin.trans_le (min_le_right _ _))) hf
    (hdelta eps he (hemin.trans_le (min_le_left _ _)))
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hle (by linarith)

theorem inner_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f : Profile N} {a : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (h : UniformShellTrace (innerShell N R) f a) :
    Tendsto (fun eps => shellAverage (innerShell N R eps) f) (𝓝[>] 0) (𝓝 a) :=
  h.average_tendsto hf (innerShell_measurable N R) (innerShell_volume_finite N R)
    ⟨R, hR, fun _ he heR => innerVolume_pos hN hR he heR⟩

theorem outer_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f : Profile N} {a : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (h : UniformShellTrace (outerShell N R) f a) :
    Tendsto (fun eps => shellAverage (outerShell N R eps) f) (𝓝[>] 0) (𝓝 a) :=
  h.average_tendsto hf (outerShell_measurable N R) (outerShell_volume_finite N R)
    ⟨1, zero_lt_one, fun _ he _ => outerVolume_pos hN hR he⟩

theorem UniformShellTrace.comp {N : ℕ} {S : ℝ → Set (Space N)}
    {f : Profile N} {a : ℝ} (h : UniformShellTrace S f a) {g : ℝ → ℝ}
    (hg : ContinuousAt g a) : UniformShellTrace S (fun x => g (f x)) (g a) := by
  intro eta heta
  obtain ⟨d, hd, hgd⟩ := Metric.continuousAt_iff.mp hg eta heta
  obtain ⟨delta, hdelta, hfdelta⟩ := h (d / 2) (by linarith)
  refine ⟨delta, hdelta, fun eps he hed => ?_⟩
  filter_upwards [hfdelta eps he hed] with x hx
  intro hxs
  have hdist : dist (f x) a < d := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hx hxs) (by linarith)
  simpa only [Real.dist_eq] using (hgd hdist).le

theorem UniformShellTrace.comp₂ {N : ℕ} {S : ℝ → Set (Space N)}
    {f g : Profile N} {a b : ℝ} (hf : UniformShellTrace S f a)
    (hg : UniformShellTrace S g b) {F : ℝ × ℝ → ℝ} (hF : ContinuousAt F (a, b)) :
    UniformShellTrace S (fun x => F (f x, g x)) (F (a, b)) := by
  intro eta heta
  obtain ⟨d, hd, hFd⟩ := Metric.continuousAt_iff.mp hF eta heta
  obtain ⟨deltaF, hdF, hdf⟩ := hf (d / 2) (by linarith)
  obtain ⟨deltaG, hdG, hdg⟩ := hg (d / 2) (by linarith)
  refine ⟨min deltaF deltaG, lt_min hdF hdG, fun eps he hed => ?_⟩
  filter_upwards [hdf eps he (hed.trans_le (min_le_left _ _)),
    hdg eps he (hed.trans_le (min_le_right _ _))] with x hxf hxg
  intro hxs
  have hdist : dist (f x, g x) (a, b) < d := by
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨lt_of_le_of_lt (hxf hxs) (by linarith),
      lt_of_le_of_lt (hxg hxs) (by linarith)⟩
  simpa only [Real.dist_eq] using (hFd hdist).le

theorem UniformShellTrace.mul {N : ℕ} {S : ℝ → Set (Space N)}
    {f g : Profile N} {a b : ℝ} (hf : UniformShellTrace S f a)
    (hg : UniformShellTrace S g b) :
    UniformShellTrace S (fun x => f x * g x) (a * b) := by
  have hF : ContinuousAt (fun z : ℝ × ℝ => z.1 * z.2) (a, b) :=
    ((continuous_fst : Continuous fun z : ℝ × ℝ => z.1).mul
      (continuous_snd : Continuous fun z : ℝ × ℝ => z.2)).continuousAt
  exact UniformShellTrace.comp₂ (N := N) (S := S) (f := f) (g := g)
    (a := a) (b := b) (F := fun z : ℝ × ℝ => z.1 * z.2) hf hg hF

theorem UniformShellTrace.absPow {N : ℕ} {S : ℝ → Set (Space N)}
    {f : Profile N} {a : ℝ} (h : UniformShellTrace S f a) (r : ℝ)
    (ha : a ≠ 0 ∨ 0 ≤ r) : UniformShellTrace S (absPow r f) (|a| ^ r) := by
  change UniformShellTrace S (fun x => |f x| ^ r) (|a| ^ r)
  exact h.comp (g := fun x : ℝ => |x| ^ r)
    (continuous_abs.continuousAt.rpow_const (ha.imp_left (fun h => abs_ne_zero.mpr h)))

theorem absPow_aestronglyMeasurable {N : ℕ} {f : Profile N}
    (hf : AEStronglyMeasurable f (lebesgue N)) (r : ℝ) :
    AEStronglyMeasurable (absPow r f) (lebesgue N) := by
  change AEStronglyMeasurable (fun x => |f x| ^ r) (lebesgue N)
  simpa only [Real.norm_eq_abs] using
    (hf.norm.aemeasurable.pow_const r).aestronglyMeasurable

theorem inner_absPow_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f : Profile N} {a : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (h : UniformShellTrace (innerShell N R) f a) (r : ℝ) (ha : a ≠ 0 ∨ 0 ≤ r) :
    Tendsto (fun eps => shellAverage (innerShell N R eps) (absPow r f))
      (𝓝[>] 0) (𝓝 (|a| ^ r)) :=
  inner_average_tendsto hN hR (absPow_aestronglyMeasurable hf r) (h.absPow r ha)

theorem outer_absPow_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f : Profile N} {a : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (h : UniformShellTrace (outerShell N R) f a) (r : ℝ) (ha : a ≠ 0 ∨ 0 ≤ r) :
    Tendsto (fun eps => shellAverage (outerShell N R eps) (absPow r f))
      (𝓝[>] 0) (𝓝 (|a| ^ r)) :=
  outer_average_tendsto hN hR (absPow_aestronglyMeasurable hf r) (h.absPow r ha)

theorem inner_product_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f g : Profile N} {a b : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (hg : AEStronglyMeasurable g (lebesgue N))
    (hft : UniformShellTrace (innerShell N R) f a)
    (hgt : UniformShellTrace (innerShell N R) g b) :
    Tendsto (fun eps => shellAverage (innerShell N R eps) (fun x => f x * g x))
      (𝓝[>] 0) (𝓝 (a * b)) :=
  inner_average_tendsto hN hR (hf.mul hg) (hft.mul hgt)

theorem outer_product_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f g : Profile N} {a b : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (hg : AEStronglyMeasurable g (lebesgue N))
    (hft : UniformShellTrace (outerShell N R) f a)
    (hgt : UniformShellTrace (outerShell N R) g b) :
    Tendsto (fun eps => shellAverage (outerShell N R eps) (fun x => f x * g x))
      (𝓝[>] 0) (𝓝 (a * b)) :=
  outer_average_tendsto hN hR (hf.mul hg) (hft.mul hgt)

end TfcTf000.ShellAverages
end
end

-- Conjectures.Tfc.Tf001.GroundBoundary
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Actual support and traces for weak radial original solutions

Claim TfcTf000-F023. This consumer retains the frozen weak positive-radius radial
foundation. The original profile may be unbounded at the origin. It proves
finite positive support, positive finite inner trace, the actual core boundary
equation at every sphere point, and uniform inner/outer potential traces.

The only solution data are the original IsSolution and an a.e. weak radial
representative. No support, boundedness, integral cost jet, or boundary trace
is assumed. The witness-existence/source normalization question is separate.

The root coordinator contributed the positive-branch lower bound and the
positive-exponent divided-equation limit route. Both authors remain recorded.
-/

noncomputable section


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.RadialBoundary

open TfcTf000.BoundaryScalar TfcTf000.ShellAverages

/-- Genuine pointwise row integrability at every nonzero point. -/
theorem WeakRadialWitness.potential_row_integrable {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : AdmissibleFunction params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : x ≠ 0) :
    Integrable (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
      (lebesgue params.N) :=
  PotentialRegularity.densityPotential_row_integrable hp.1 hp.alpha_pos hp.alpha_lt_N
    (density_integrable hp hu hp2) (w.density_locally_bounded hp.p_pos.le hx)

/-- Canonical potential continuity away from zero, with no global density bound. -/
theorem WeakRadialWitness.potential_continuousAt {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : AdmissibleFunction params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : x ≠ 0) :
    ContinuousAt (potential params u) x := by
  change ContinuousAt
    (SmallSetInteraction.densityPotential params.N params.alpha (absPow params.p u)) x
  exact PotentialRegularity.densityPotential_continuousAt hp.1 hp.alpha_pos hp.alpha_lt_N
    (density_integrable hp hu hp2) (w.density_locally_bounded hp.p_pos.le hx)

/-- The actual generic density decay theorem consumes the proved radial tail. -/
theorem WeakRadialWitness.potential_tendsto_zero {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : AdmissibleFunction params u) (hp2 : 2 < params.p) :
    Tendsto (potential params u) (cocompact (Space params.N)) (𝓝 0) := by
  have hrho := density_integrable hp hu hp2
  change Tendsto
    (SmallSetInteraction.densityPotential params.N params.alpha (absPow params.p u))
    (cocompact (Space params.N)) (𝓝 0)
  exact PotentialRegularity.densityPotential_tendsto_zero hp.1 hp.alpha_pos hp.alpha_lt_N
    hrho (w.density_tail_small hp.1 hp.p_pos.le hrho)

theorem WeakRadialWitness.exists_positive_radius {N : ℕ} (hN : 1 ≤ N)
    {u : Profile N} (w : WeakRadialWitness u) (hu : NonzeroAE u) :
    ∃ r > 0, 0 < w.radial r := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  by_contra h
  push Not at h
  have hz : ∀ r > 0, w.radial r = 0 := by
    intro r hr
    exact le_antisymm (h r hr) (w.nonnegative r hr)
  apply hu
  filter_upwards [w.ae_eq, hne] with x hx hxne
  change u x = 0
  rw [hx, hz ‖x‖ (norm_pos_iff.mpr hxne)]

/-- A radius beyond which the weak radial profile vanishes follows from actual
decay and the positive scalar branch, using equation-valid annular points. -/
theorem WeakRadialWitness.exists_outer_zero {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    ∃ A > 0, ∀ r > A, w.radial r = 0 := by
  have hdecay := w.potential_tendsto_zero hp hu.1 hp2
  have hsmall : ∀ᶠ x in cocompact (Space params.N), potential params u x < 1 :=
    hdecay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨B, hB⟩ :=
    Metric.closedBall_compl_subset_of_mem_cocompact hsmall (0 : Space params.N)
  let A : ℝ := max B 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨A, hA, ?_⟩
  intro r hr
  have hrpos : 0 < r := hA.trans hr
  by_contra hzero
  have hpositive : 0 < w.radial r :=
    lt_of_le_of_ne (w.nonnegative r hrpos) (fun h => hzero h.symm)
  let delta : ℝ := (r - A) / 2
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hdeltaR : delta < r := by dsimp [delta]; linarith
  have hP : ∀ᵐ x ∂lebesgue params.N,
      u x = w.radial ‖x‖ ∧
        u x + u x ^ (params.q - 1) = potential params u x * u x ^ (params.p - 1) :=
    w.ae_eq.and hu.2.2.2
  obtain ⟨x, hxstrip, hxP⟩ :=
    ShellAverages.exists_mem_innerStrip_of_ae hp.1 hrpos hdelta hdeltaR hP
  have hxlow : r - delta < ‖x‖ := hxstrip.1
  have hxhigh : ‖x‖ < r := hxstrip.2
  have hxA : A < ‖x‖ := by dsimp [delta] at hxlow; linarith
  have hxpos : 0 < ‖x‖ := hA.trans hxA
  have hup : 0 < u x := by
    rw [hxP.1]
    exact hpositive.trans_le (w.antitone hxpos hrpos hxhigh.le)
  have hxout : x ∈ (Metric.closedBall (0 : Space params.N) B)ᶜ := by
    have : B < ‖x‖ := (le_max_left B 1).trans_lt hxA
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using this
  have hVlt : potential params u x < 1 := hB hxout
  have hVeq := boundaryNonlinearity_of_equation hup hxP.2
  have hVge : 1 ≤ potential params u x := by
    rw [hVeq]
    exact one_le_boundaryNonlinearity hp2 hp.q_gt_p hup
  linarith

def WeakRadialWitness.positivityRadii {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) : Set ℝ :=
  {r | 0 < r ∧ 0 < w.radial r}

/-- A genuine finite radius is a supremum only after nonemptiness and an actual
upper bound are proved below. -/
def WeakRadialWitness.supportRadius {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) : ℝ :=
  sSup w.positivityRadii

theorem WeakRadialWitness.positivityRadii_nonempty {N : ℕ} (hN : 1 ≤ N)
    {u : Profile N} (w : WeakRadialWitness u) (hu : NonzeroAE u) :
    w.positivityRadii.Nonempty := by
  obtain ⟨r, hr, hpositive⟩ := w.exists_positive_radius hN hu
  exact ⟨r, hr, hpositive⟩

theorem WeakRadialWitness.positivityRadii_bddAbove {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    BddAbove w.positivityRadii := by
  obtain ⟨A, hA, hzero⟩ := w.exists_outer_zero hp hu hp2
  refine ⟨A, ?_⟩
  intro r hr
  by_contra h
  have hrA : A < r := lt_of_not_ge h
  have := hzero r hrA
  exact hr.2.ne' this

theorem WeakRadialWitness.supportRadius_pos {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    0 < w.supportRadius := by
  obtain ⟨r, hr, hpositive⟩ := w.exists_positive_radius hp.1 hu.2.2.1
  have hle : r ≤ w.supportRadius :=
    le_csSup (w.positivityRadii_bddAbove hp hu hp2) ⟨hr, hpositive⟩
  exact hr.trans_le hle

theorem WeakRadialWitness.radial_positive_inside {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p)
    {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) :
    0 < w.radial r := by
  obtain ⟨s, hs, hrs⟩ :=
    exists_lt_of_lt_csSup (w.positivityRadii_nonempty hp.1 hu.2.2.1) hrR
  exact hs.2.trans_le (w.antitone hr hs.1 hrs.le)

theorem WeakRadialWitness.radial_zero_outside {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p)
    {r : ℝ} (hRr : w.supportRadius < r) :
    w.radial r = 0 := by
  have hr : 0 < r := (w.supportRadius_pos hp hu hp2).trans hRr
  by_contra hzero
  have hpositive : 0 < w.radial r :=
    lt_of_le_of_ne (w.nonnegative r hr) (fun h => hzero h.symm)
  have hle : r ≤ w.supportRadius :=
    le_csSup (w.positivityRadii_bddAbove hp hu hp2) ⟨hr, hpositive⟩
  exact (not_le_of_gt hRr) hle

theorem WeakRadialWitness.ae_zero_outside_ball {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    ∀ᵐ x ∂lebesgue params.N, w.supportRadius ≤ ‖x‖ → u x = 0 := by
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hR := w.supportRadius_pos hp hu hp2
  have hnull : lebesgue params.N
      (Metric.sphere (0 : Space params.N) w.supportRadius) = 0 :=
    Measure.addHaar_sphere_of_ne_zero (lebesgue params.N) 0 hR.ne'
  have hne : ∀ᵐ x ∂lebesgue params.N, x ∉
      Metric.sphere (0 : Space params.N) w.supportRadius :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [w.ae_eq, hne] with x hx hxne hxR
  have hxneq : ‖x‖ ≠ w.supportRadius := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hxne
  rw [hx]
  exact w.radial_zero_outside hp hu hp2 (lt_of_le_of_ne hxR hxneq.symm)


private theorem rpow_sub_two_mul {a s : ℝ} (hs : 0 < s) :
    s ^ (a - 2) * s = s ^ (a - 1) := by
  calc
    s ^ (a - 2) * s = s ^ (a - 2) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = s ^ ((a - 2) + 1) := (Real.rpow_add hs _ _).symm
    _ = s ^ (a - 1) := by congr 1; ring

/-- Division of the actual positive core equation uses only positive scalars. -/
theorem divided_equation_of_positive {p q s V : ℝ} (hs : 0 < s)
    (heq : s + s ^ (q - 1) = V * s ^ (p - 1)) :
    1 + s ^ (q - 2) = V * s ^ (p - 2) := by
  apply mul_right_cancel₀ hs.ne'
  calc
    (1 + s ^ (q - 2)) * s = s + s ^ (q - 1) := by
      rw [add_mul, one_mul, rpow_sub_two_mul hs]
    _ = V * s ^ (p - 1) := heq
    _ = (V * s ^ (p - 2)) * s := by
      rw [mul_assoc, rpow_sub_two_mul hs]

/-- A positive sequence satisfying the original equation cannot have zero trace
when p>2 and q>p. Passing to the divided equation avoids negative powers at zero. -/
theorem positive_boundary_trace_of_sequence {p q lam V : ℝ}
    (hp2 : 2 < p) (hpq : p < q) (hlam : 0 ≤ lam)
    {s W : ℕ → ℝ} (hspos : ∀ n, 0 < s n)
    (hs : Tendsto s atTop (𝓝 lam)) (hW : Tendsto W atTop (𝓝 V))
    (heq : ∀ n, s n + s n ^ (q - 1) = W n * s n ^ (p - 1)) :
    0 < lam ∧ V = boundaryNonlinearity p q lam := by
  have hq2 : 0 < q - 2 := by linarith
  have hp2' : 0 < p - 2 := by linarith
  have hleft : Tendsto (fun n => 1 + s n ^ (q - 2))
      atTop (𝓝 (1 + lam ^ (q - 2))) :=
    tendsto_const_nhds.add (hs.rpow_const (Or.inr hq2.le))
  have hright : Tendsto (fun n => W n * s n ^ (p - 2))
      atTop (𝓝 (V * lam ^ (p - 2))) :=
    hW.mul (hs.rpow_const (Or.inr hp2'.le))
  have hsame : Tendsto (fun n => 1 + s n ^ (q - 2))
      atTop (𝓝 (V * lam ^ (p - 2))) :=
    Filter.Tendsto.congr'
      (Eventually.of_forall fun n => (divided_equation_of_positive (hspos n) (heq n)).symm)
      hright
  have hlim : 1 + lam ^ (q - 2) = V * lam ^ (p - 2) :=
    tendsto_nhds_unique hleft hsame
  have hlampos : 0 < lam := by
    by_contra h
    have hzero : lam = 0 := le_antisymm (le_of_not_gt h) hlam
    rw [hzero, Real.zero_rpow hq2.ne', Real.zero_rpow hp2'.ne'] at hlim
    norm_num at hlim
  refine ⟨hlampos, boundaryNonlinearity_of_equation hlampos ?_⟩
  calc
    lam + lam ^ (q - 1) = (1 + lam ^ (q - 2)) * lam := by
      rw [add_mul, one_mul, rpow_sub_two_mul hlampos]
    _ = (V * lam ^ (p - 2)) * lam := congrArg (fun t : ℝ => t * lam) hlim
    _ = V * lam ^ (p - 1) := by rw [mul_assoc, rpow_sub_two_mul hlampos]

/-- At every positive-radius boundary point, equation-valid interior points
approach the point and the genuine scalar inner limit. The potential has the
same value on the entire sphere, without assuming its radial symmetry. -/
theorem WeakRadialWitness.boundary_trace_at_point {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ = w.supportRadius) :
    0 < w.innerTrace w.supportRadius ∧
      potential params u x =
        boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius) := by
  classical
  have hR := w.supportRadius_pos hp hu hp2
  have hhalf : 0 < w.supportRadius / 2 := half_pos hR
  have hhalfR : w.supportRadius / 2 < w.supportRadius := half_lt_self hR
  have hP : ∀ᵐ y ∂lebesgue params.N,
      u y = w.radial ‖y‖ ∧
        u y + u y ^ (params.q - 1) = potential params u y * u y ^ (params.p - 1) :=
    w.ae_eq.and hu.2.2.2
  have hex : ∀ n : ℕ, ∃ y,
      y ∈ Metric.ball x (1 / ((n : ℝ) + 1)) ∩
        innerStrip params.N w.supportRadius (w.supportRadius / 2) ∧
      (u y = w.radial ‖y‖ ∧
        u y + u y ^ (params.q - 1) = potential params u y * u y ^ (params.p - 1)) := by
    intro n
    exact exists_mem_ball_inter_innerStrip_of_ae hR hx hhalf hhalfR
      (by positivity) hP
  choose y hy hyP using hex
  have hdist : Tendsto (fun n => dist (y n) x) atTop (𝓝 0) :=
    squeeze_zero (fun n => dist_nonneg)
      (fun n => (Metric.mem_ball.mp (hy n).1).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hyT : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr hdist
  have hnormT : Tendsto (fun n => ‖y n‖) atTop (𝓝 w.supportRadius) := by
    simpa only [hx] using hyT.norm
  have hnormL : Tendsto (fun n => ‖y n‖) atTop (𝓝[<] w.supportRadius) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hnormT, Eventually.of_forall fun n => (hy n).2.2⟩
  have hradT : Tendsto (fun n => w.radial ‖y n‖) atTop
      (𝓝 (w.innerTrace w.supportRadius)) :=
    (w.tendsto_innerTrace hR).comp hnormL
  have huT : Tendsto (fun n => u (y n)) atTop (𝓝 (w.innerTrace w.supportRadius)) :=
    Filter.Tendsto.congr' (Eventually.of_forall fun n => (hyP n).1.symm) hradT
  have hxne : x ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hx
    linarith
  have hVT : Tendsto (fun n => potential params u (y n)) atTop (𝓝 (potential params u x)) :=
    (w.potential_continuousAt hp hu.1 hp2 hxne).tendsto.comp hyT
  have hupos : ∀ n, 0 < u (y n) := by
    intro n
    rw [(hyP n).1]
    have hnlow : w.supportRadius - w.supportRadius / 2 < ‖y n‖ := (hy n).2.1
    have hnpos : 0 < ‖y n‖ := by linarith
    exact w.radial_positive_inside hp hu hp2 hnpos (hy n).2.2
  exact positive_boundary_trace_of_sequence hp2 hp.q_gt_p
    (w.innerTrace_nonnegative hR) hupos huT hVT (fun n => (hyP n).2)

/-- The original nonzero weak radial solution has a strictly positive finite
inner trace at its actual finite positive support radius. -/
theorem WeakRadialWitness.support_innerTrace_pos {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    0 < w.innerTrace w.supportRadius := by
  letI : Nonempty (Fin params.N) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
  obtain ⟨x, hx⟩ := exists_norm_eq (Space params.N) (w.supportRadius_pos hp hu hp2).le
  exact (w.boundary_trace_at_point hp hu hp2 hx).1

theorem WeakRadialWitness.potential_eq_on_support_sphere {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    ∀ x, ‖x‖ = w.supportRadius →
      potential params u x =
        boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius) :=
  fun _ hx => (w.boundary_trace_at_point hp hu hp2 hx).2

/-- Genuine a.e. profile trace, derived from the proved one-sided radial limit. -/
theorem WeakRadialWitness.uniform_inner_profile_trace {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    UniformShellTrace (innerShell params.N w.supportRadius) u
      (w.innerTrace w.supportRadius) :=
  uniform_innerTrace_of_radial w.ae_eq
    (w.tendsto_innerTrace (w.supportRadius_pos hp hu hp2))

theorem WeakRadialWitness.uniform_inner_potential_trace {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    UniformShellTrace (innerShell params.N w.supportRadius) (potential params u)
      (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius)) := by
  apply uniform_innerTrace_of_boundary_continuous (w.supportRadius_pos hp hu hp2)
  · intro x hx
    apply w.potential_continuousAt hp hu.1 hp2
    intro hzero
    rw [hzero, norm_zero] at hx
    linarith [w.supportRadius_pos hp hu hp2]
  · exact w.potential_eq_on_support_sphere hp hu hp2

/-- This is the actual uniform outer potential trace required by the outer
insertion consumer; continuity at only one sphere point would not suffice. -/
theorem WeakRadialWitness.uniform_outer_potential_trace {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    UniformShellTrace (outerShell params.N w.supportRadius) (potential params u)
      (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius)) := by
  apply uniform_outerTrace_of_boundary_continuous (w.supportRadius_pos hp hu hp2)
  · intro x hx
    apply w.potential_continuousAt hp hu.1 hp2
    intro hzero
    rw [hzero, norm_zero] at hx
    linarith [w.supportRadius_pos hp hu hp2]
  · exact w.potential_eq_on_support_sphere hp hu hp2

/-- Complete S0 data for the original weak radial solution. Every support and
trace assertion is a proved conclusion, not an added ground-state hypothesis. -/
theorem WeakRadialWitness.original_boundary_data {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    0 < w.supportRadius ∧
    0 < w.innerTrace w.supportRadius ∧
    (∀ᵐ x ∂lebesgue params.N,
      x ∉ Metric.ball (0 : Space params.N) w.supportRadius → u x = 0) ∧
    UniformShellTrace (innerShell params.N w.supportRadius) u
      (w.innerTrace w.supportRadius) ∧
    UniformShellTrace (innerShell params.N w.supportRadius) (potential params u)
      (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius)) ∧
    UniformShellTrace (outerShell params.N w.supportRadius) (potential params u)
      (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius)) := by
  refine ⟨w.supportRadius_pos hp hu hp2, w.support_innerTrace_pos hp hu hp2, ?_,
    w.uniform_inner_profile_trace hp hu hp2, w.uniform_inner_potential_trace hp hu hp2,
    w.uniform_outer_potential_trace hp hu hp2⟩
  filter_upwards [w.ae_zero_outside_ball hp hu hp2] with x hx hxout
  apply hx
  simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxout

end TfcTf000.RadialBoundary
end
end

-- Conjectures.Tfc.Tf001.RestorationDerivatives
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

noncomputable section

namespace TfcTf000.Restoration

theorem originalRestoredEnergy_hasDerivAt_C (C D : ℝ) :
    HasDerivAt (fun x => originalRestoredEnergy x D)
      ((729 / 64 : ℝ) * C ^ 3 / D ^ 3) C := by
  have h := (((hasDerivAt_id C).pow 4).const_mul (729 / 256 : ℝ)).div_const (D ^ 3)
  refine h.congr_deriv ?_
  norm_num
  ring

theorem originalRestoredEnergy_hasDerivAt_D {C D : ℝ} (hD : D ≠ 0) :
    HasDerivAt (fun x => originalRestoredEnergy C x)
      (-(2187 / 256 : ℝ) * C ^ 4 / D ^ 4) D := by
  have h := (hasDerivAt_const D ((729 / 256 : ℝ) * C ^ 4)).div
    ((hasDerivAt_id D).pow 3) (pow_ne_zero _ hD)
  refine h.congr_deriv ?_
  norm_num
  (try field_simp [hD]) <;> ring

theorem originalRestoredEnergy_hasDerivAt_C_at_constraint {C D : ℝ}
    (hC : 0 < C) (hP : originalPohozaev C D = 0) :
    HasDerivAt (fun x => originalRestoredEnergy x D) 1 C := by
  have hDC : D = 9 * C / 4 := by unfold originalPohozaev at hP; linarith
  refine (originalRestoredEnergy_hasDerivAt_C C D).congr_deriv ?_
  rw [hDC]
  field_simp [ne_of_gt hC] <;> ring

theorem originalRestoredEnergy_hasDerivAt_D_at_constraint {C D : ℝ}
    (hC : 0 < C) (hP : originalPohozaev C D = 0) :
    HasDerivAt (fun x => originalRestoredEnergy C x) (-1 / 3) D := by
  have hDC : D = 9 * C / 4 := by unfold originalPohozaev at hP; linarith
  have hD : D ≠ 0 := by rw [hDC]; positivity
  refine (originalRestoredEnergy_hasDerivAt_D hD).congr_deriv ?_
  rw [hDC]
  field_simp [ne_of_gt hC] <;> ring

/-- The complete first derivative retains the actual source cross term `J`. -/
theorem originalRestoredEnergy_variation_hasDerivAt
    {C D : ℝ → ℝ} {x c J : ℝ}
    (hC : 0 < C x) (hD : 0 < D x)
    (hc : HasDerivAt C c x) (hd : HasDerivAt D (2 * J) x) :
    HasDerivAt (fun t => originalRestoredEnergy (C t) (D t))
      (originalRestoredEnergy (C x) (D x) * (4 * c / C x - 6 * J / D x)) x := by
  have h := ((hc.pow 4).const_mul (729 / 256 : ℝ)).div
    (hd.pow 3) (pow_ne_zero _ (ne_of_gt hD))
  refine h.congr_deriv ?_
  norm_num [originalRestoredEnergy]
  (try field_simp [ne_of_gt hC, ne_of_gt hD]) <;> ring

/-- Derivative of the exact first-derivative expression; scalar jets are explicit. -/
theorem originalRestoredEnergy_gradient_variation_hasDerivAt
    {C D A B : ℝ → ℝ} {x c J e T : ℝ}
    (hC : 0 < C x) (hD : 0 < D x)
    (hc : HasDerivAt C c x) (hd : HasDerivAt D (2 * J) x)
    (ha : HasDerivAt A e x) (hb : HasDerivAt B T x)
    (hAx : A x = c) (hBx : B x = J) :
    HasDerivAt
      (fun t => originalRestoredEnergy (C t) (D t) *
        (4 * A t / C t - 6 * B t / D t))
      (originalRestoredEnergy (C x) (D x) *
        (4 * e / C x - 6 * T / D x + 12 * (c / C x - 2 * J / D x) ^ 2)) x := by
  have hw := originalRestoredEnergy_variation_hasDerivAt hC hD hc hd
  have hleft := (ha.const_mul (4 : ℝ)).div hc (ne_of_gt hC)
  have hright := (hb.const_mul (6 : ℝ)).div hd (ne_of_gt hD)
  refine (hw.mul (hleft.sub hright)).congr_deriv ?_
  norm_num [hAx, hBx, originalRestoredEnergy]
  (try field_simp [ne_of_gt hC, ne_of_gt hD]) <;> ring

theorem restoringRatio_eq_one_at_constraint {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p) (hD : 0 < D)
    (hP : scalarPohozaev N alpha p C D = 0) :
    restoringRatio N alpha p C D = 1 := by
  unfold restoringRatio
  apply (div_eq_iff (mul_ne_zero (ne_of_gt (add_pos hN ha)) (ne_of_gt hD))).2
  unfold scalarPohozaev at hP
  field_simp [ne_of_gt hp] at hP
  nlinarith only [hP]

theorem restoredEnergy_hasDerivAt_C_at_constraint {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D)
    (hP : scalarPohozaev N alpha p C D = 0) :
    HasDerivAt (fun x => restoredEnergy N alpha p x D) 1 C := by
  have hr : HasDerivAt (fun x => restoringRatio N alpha p x D)
      (2 * p * N / ((N + alpha) * D)) C := by
    have hfun : (fun x : ℝ => restoringRatio N alpha p x D) =
        (fun x : ℝ => (2 * p * N / ((N + alpha) * D)) * x) := by
      funext x
      unfold restoringRatio
      ring
    rw [hfun]
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id C).const_mul (2 * p * N / ((N + alpha) * D))
  have hr1 := restoringRatio_eq_one_at_constraint hN ha hp hD hP
  have hratioDerivative : 2 * p * N / ((N + alpha) * D) = 1 / C := by
    unfold restoringRatio at hr1
    field_simp [ne_of_gt (add_pos hN ha), ne_of_gt hD, ne_of_gt hC] at hr1 ⊢
    nlinarith only [hr1]
  have hpow := hr.rpow_const (p := N / alpha)
    (Or.inl (ne_of_gt (restoringRatio_pos hN ha hp hC hD)))
  have hj := ((hasDerivAt_id C).const_mul (alpha / (N + alpha))).mul hpow
  refine hj.congr_deriv ?_
  simp only [id_eq, mul_one, hr1, hratioDerivative, Real.one_rpow]
  field_simp [ne_of_gt (add_pos hN ha), ne_of_gt ha, ne_of_gt hC] <;> ring

theorem restoredEnergy_hasDerivAt_D_at_constraint {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D)
    (hP : scalarPohozaev N alpha p C D = 0) :
    HasDerivAt (fun x => restoredEnergy N alpha p C x) (-1 / (2 * p)) D := by
  have hr1 := restoringRatio_eq_one_at_constraint hN ha hp hD hP
  have hbalance : 2 * p * N * C = (N + alpha) * D := by
    have hr1' : 2 * p * N * C / ((N + alpha) * D) = 1 := hr1
    simpa only [one_mul] using
      (div_eq_iff (mul_ne_zero (ne_of_gt (add_pos hN ha)) (ne_of_gt hD))).1 hr1'
  have hr : HasDerivAt (fun x => restoringRatio N alpha p C x) (-1 / D) D := by
    have h := (hasDerivAt_const D (2 * p * N * C)).div
      ((hasDerivAt_id D).const_mul (N + alpha))
      (mul_ne_zero (ne_of_gt (add_pos hN ha)) (ne_of_gt hD))
    refine h.congr_deriv ?_
    simp only [id_eq, zero_mul, mul_one]
    rw [hbalance]
    field_simp [ne_of_gt (add_pos hN ha), ne_of_gt hD] <;> ring
  have hpow := hr.rpow_const (p := N / alpha)
    (Or.inl (ne_of_gt (restoringRatio_pos hN ha hp hC hD)))
  have hquot : N * C / ((N + alpha) * D) = 1 / (2 * p) := by
    field_simp [ne_of_gt hp, ne_of_gt (add_pos hN ha), ne_of_gt hD]
    nlinarith only [hbalance]
  refine (hpow.const_mul (alpha / (N + alpha) * C)).congr_deriv ?_
  simp only [hr1, Real.one_rpow, mul_one]
  calc
    alpha / (N + alpha) * C * (-1 / D * (N / alpha)) =
        -(N * C / ((N + alpha) * D)) := by
      field_simp [ne_of_gt (add_pos hN ha), ne_of_gt ha, ne_of_gt hD] <;> ring
    _ = -1 / (2 * p) := by rw [hquot]; ring

end TfcTf000.Restoration
end
end

-- Conjectures.Tfc.Tf001.GeneralRestorationVariation
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# General-parameter first variation of the restored energy

TfcTf000-F016-general-restoration-variation translates shell-boundary-law.md
S1d and the normalized first-order consequence of S1e. The scalar cost is
the frozen original `restoredEnergy N alpha p C D`, with arbitrary positive
original parameters; no special tuple or rescaled local cost is substituted.

The derivative theorem differentiates the actual scalar path. The limit
theorem accepts explicit normalized jets of genuine scalar cost paths and a
vanishing nonzero normalization scale. It does not assert physical shell jets,
ground-state minimality, a quadratic remainder estimate, or J-STRICT.
-/

noncomputable section

namespace TfcTf000.Restoration

open Filter
open scoped Topology

private theorem restoringRatio_as_quotient (N alpha p C D : ℝ) :
    restoringRatio N alpha p C D = (2 * p * N / (N + alpha)) * C / D := by
  unfold restoringRatio
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem constraint_interaction_formula {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p) (hD : 0 < D)
    (hP : scalarPohozaev N alpha p C D = 0) :
    D = 2 * p * N * C / (N + alpha) := by
  have hr := restoringRatio_eq_one_at_constraint hN ha hp hD hP
  unfold restoringRatio at hr
  have hbalance := (div_eq_iff
    (mul_ne_zero (ne_of_gt (add_pos hN ha)) (ne_of_gt hD))).1 hr
  apply (eq_div_iff (ne_of_gt (add_pos hN ha))).2
  nlinarith only [hbalance]

/-- The exact coefficient at the original positive own-P fixed point. -/
private theorem constraint_first_variation_coefficient {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) (hP : scalarPohozaev N alpha p C D = 0)
    (c d : ℝ) :
    alpha / (N + alpha) * c +
      (alpha / (N + alpha) * C) * (N / alpha) *
        (((2 * p * N / (N + alpha)) * c - d) / D) = c - d / (2 * p) := by
  rw [constraint_interaction_formula hN ha hp hD hP]
  field_simp [ne_of_gt hN, ne_of_gt ha, ne_of_gt hp, ne_of_gt hC,
    ne_of_gt (add_pos hN ha)] <;> ring

/-- Actual derivative of the original restored-energy path at a positive own-P point. -/
theorem restoredEnergy_variation_hasDerivAt_at_constraint
    {N alpha p : ℝ} {C D : ℝ → ℝ} {x c d : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C x) (hD : 0 < D x)
    (hP : scalarPohozaev N alpha p (C x) (D x) = 0)
    (hc : HasDerivAt C c x) (hd : HasDerivAt D d x) :
    HasDerivAt (fun t => restoredEnergy N alpha p (C t) (D t))
      (c - d / (2 * p)) x := by
  let k : ℝ := 2 * p * N / (N + alpha)
  have hratio_one := restoringRatio_eq_one_at_constraint hN ha hp hD hP
  have hbalance : k * C x = D x := by
    have h := hratio_one
    rw [restoringRatio_as_quotient] at h
    simpa only [k, one_mul] using (div_eq_iff (ne_of_gt hD)).1 h
  have hratio : HasDerivAt (fun t => restoringRatio N alpha p (C t) (D t))
      ((k * c - d) / D x) x := by
    have hfun : (fun t => restoringRatio N alpha p (C t) (D t)) =
        (fun t => k * C t / D t) := by
      funext t
      exact restoringRatio_as_quotient N alpha p (C t) (D t)
    rw [hfun]
    refine ((hc.const_mul k).div hd (ne_of_gt hD)).congr_deriv ?_
    rw [hbalance]
    field_simp [ne_of_gt hD] <;> ring
  have hpow := hratio.rpow_const (p := N / alpha)
    (Or.inl (ne_of_gt (restoringRatio_pos hN ha hp hC hD)))
  have hJ := (hc.const_mul (alpha / (N + alpha))).mul hpow
  refine hJ.congr_deriv ?_
  simp only [hratio_one, Real.one_rpow, mul_one]
  calc
    alpha / (N + alpha) * c + alpha / (N + alpha) * C x *
        ((k * c - d) / D x * (N / alpha)) =
        alpha / (N + alpha) * c + (alpha / (N + alpha) * C x) *
          (N / alpha) * ((k * c - d) / D x) := by ring
    _ = c - d / (2 * p) :=
      constraint_first_variation_coefficient hN ha hp hC hD hP c d

/-- The literal derivative, not an auxiliary expression with the same proposed name. -/
theorem restoredEnergy_variation_deriv_at_constraint
    {N alpha p : ℝ} {C D : ℝ → ℝ} {x c d : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C x) (hD : 0 < D x)
    (hP : scalarPohozaev N alpha p (C x) (D x) = 0)
    (hc : HasDerivAt C c x) (hd : HasDerivAt D d x) :
    deriv (fun t => restoredEnergy N alpha p (C t) (D t)) x = c - d / (2 * p) :=
  (restoredEnergy_variation_hasDerivAt_at_constraint hN ha hp hC hD hP hc hd).deriv

private theorem tendsto_cost_of_normalized_jet {ι : Type*} {L : Filter ι}
    {F m : ι → ℝ} {F0 d : ℝ}
    (hm : Tendsto m L (𝓝 0)) (hmne : ∀ᶠ i in L, m i ≠ 0)
    (hjet : Tendsto (fun i => (F i - F0) / m i) L (𝓝 d)) :
    Tendsto F L (𝓝 F0) := by
  have hmul : Tendsto (fun i => ((F i - F0) / m i) * m i) L (𝓝 0) := by
    simpa only [mul_zero] using hjet.mul hm
  have heq : (fun i => ((F i - F0) / m i) * m i) =ᶠ[L] fun i => F i - F0 := by
    filter_upwards [hmne] with i hi
    exact div_mul_cancel₀ _ hi
  have hdiff := (tendsto_congr' heq).1 hmul
  have hcost : Tendsto (fun i => (F i - F0) + F0) L (𝓝 (0 + F0)) :=
    hdiff.add tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hcost

private theorem updated_slope_mul_delta (f : ℝ → ℝ) (a d b : ℝ) :
    Function.update (fun y => (f y - f a) / (y - a)) a d b * (b - a) =
      f b - f a := by
  by_cases h : b = a
  · simp [h]
  · rw [Function.update_of_ne h]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

/--
Normalized first variation of genuine scalar cost paths. Neither a two-sided
shell derivative nor differentiability of these paths is assumed. The jets
and scale convergence are explicit analytic premises.
-/
theorem restoredEnergy_normalized_first_variation
    {ι : Type*} {L : Filter ι} {C D m : ι → ℝ} {N alpha p C0 D0 c d : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C0) (hD : 0 < D0)
    (hP : scalarPohozaev N alpha p C0 D0 = 0)
    (hm : Tendsto m L (𝓝 0)) (hmne : ∀ᶠ i in L, m i ≠ 0)
    (hCjet : Tendsto (fun i => (C i - C0) / m i) L (𝓝 c))
    (hDjet : Tendsto (fun i => (D i - D0) / m i) L (𝓝 d)) :
    Tendsto (fun i =>
      (restoredEnergy N alpha p (C i) (D i) - restoredEnergy N alpha p C0 D0) / m i)
      L (𝓝 (c - d / (2 * p))) := by
  classical
  let a : ℝ := alpha / (N + alpha)
  let beta : ℝ := N / alpha
  let k : ℝ := 2 * p * N / (N + alpha)
  let R : ι → ℝ := fun i => restoringRatio N alpha p (C i) (D i)
  have hRform (i : ι) : R i = k * C i / D i :=
    restoringRatio_as_quotient N alpha p (C i) (D i)
  have hbase : k * C0 / D0 = 1 := by
    simpa only [restoringRatio_as_quotient, k] using
      restoringRatio_eq_one_at_constraint hN ha hp hD hP
  have hbalance : k * C0 = D0 := by
    simpa only [one_mul] using (div_eq_iff (ne_of_gt hD)).1 hbase
  have hCt := tendsto_cost_of_normalized_jet hm hmne hCjet
  have hDt := tendsto_cost_of_normalized_jet hm hmne hDjet
  have hRt : Tendsto R L (𝓝 1) := by
    have h := (hCt.const_mul k).div hDt (ne_of_gt hD)
    rw [hbase] at h
    exact Tendsto.congr (fun i => (hRform i).symm) h
  have hDne : ∀ᶠ i in L, D i ≠ 0 :=
    hDt.eventually (eventually_ne_nhds (ne_of_gt hD))
  have hratioJet : Tendsto (fun i => (R i - 1) / m i) L (𝓝 ((k * c - d) / D0)) := by
    have h := ((hCjet.const_mul k).sub hDjet).div hDt (ne_of_gt hD)
    have heq : (fun i => (k * ((C i - C0) / m i) - (D i - D0) / m i) / D i) =ᶠ[L]
        fun i => (R i - 1) / m i := by
      filter_upwards [hmne, hDne] with i hmi hDi
      rw [hRform, ← hbalance]
      field_simp [hmi, hDi] <;> ring
    exact (tendsto_congr' heq).1 h
  have hpowDerivative : HasDerivAt (fun y : ℝ => y ^ beta) beta 1 := by
    simpa only [Real.one_rpow, mul_one] using
      Real.hasDerivAt_rpow_const (x := 1) (p := beta) (Or.inl one_ne_zero)
  have hpowLimit : Tendsto (fun i => (R i) ^ beta) L (𝓝 1) := by
    simpa only [Real.one_rpow, Function.comp_def] using hpowDerivative.continuousAt.tendsto.comp hRt
  let S : ℝ → ℝ := Function.update (fun y => (y ^ beta - 1) / (y - 1)) 1 beta
  have hSlopeContinuous : ContinuousAt S 1 := by
    simpa only [S, Real.one_rpow] using hpowDerivative.continuousAt_div
  have hSlopeLimit : Tendsto (fun i => S (R i)) L (𝓝 beta) := by
    simpa only [S, Function.update_self, Function.comp_def] using hSlopeContinuous.tendsto.comp hRt
  have hSlopeFactor (i : ι) : S (R i) * (R i - 1) = (R i) ^ beta - 1 := by
    simpa only [S, Real.one_rpow] using
      updated_slope_mul_delta (fun y => y ^ beta) 1 beta (R i)
  have hJbase : restoredEnergy N alpha p C0 D0 = a * C0 := by
    unfold restoredEnergy
    rw [restoringRatio_eq_one_at_constraint hN ha hp hD hP, Real.one_rpow, mul_one]
  have hJpath (i : ι) : restoredEnergy N alpha p (C i) (D i) = a * C i * (R i) ^ beta := rfl
  have hlimit := ((hCjet.const_mul a).mul hpowLimit).add
    ((hSlopeLimit.const_mul (a * C0)).mul hratioJet)
  have hcoefficient : a * c * 1 + (a * C0) * beta * ((k * c - d) / D0) =
      c - d / (2 * p) := by
    simpa only [a, beta, k, mul_one] using
      constraint_first_variation_coefficient hN ha hp hC hD hP c d
  rw [hcoefficient] at hlimit
  refine Tendsto.congr (fun i => ?_) hlimit
  calc
    a * ((C i - C0) / m i) * (R i) ^ beta +
        (a * C0 * S (R i)) * ((R i - 1) / m i) =
        a * ((C i - C0) / m i) * (R i) ^ beta +
          a * C0 * (S (R i) * (R i - 1)) / m i := by ring
    _ = a * ((C i - C0) / m i) * (R i) ^ beta +
          a * C0 * ((R i) ^ beta - 1) / m i := by rw [hSlopeFactor]
    _ = (a * C i * (R i) ^ beta - a * C0) / m i := by ring
    _ = (restoredEnergy N alpha p (C i) (D i) - restoredEnergy N alpha p C0 D0) / m i := by
      rw [hJpath, hJbase]

end TfcTf000.Restoration
end
end

-- Conjectures.Tfc.Tf001.BoundaryVariation
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Ground minimality and the two normalized shell variations

F024 translates the source S1c/S3c/S4b consumers. The families below are actual
original L2/Lq profiles, compared after their exact spatial restoration against
the original full-real own-P ground state. Normalized local/interaction cost
limits are explicit hypotheses: their shell-specific proofs belong to F020-F023.
No boundary existence, original shell jet, or complete J-STRICT is asserted here.
-/

noncomputable section

open Filter
open scoped Topology

namespace TfcTf000

/-- A genuine original competitor family has a nonnegative limiting restored
first variation. No stationarity or equation is required of the competitors. -/
theorem IsGroundState.normalized_first_variation_nonnegative
    {params : Parameters} {u : Profile params.N} (hu : IsGroundState params u)
    {ι : Type*} {L : Filter ι} [NeBot L]
    {w : ι → Profile params.N} {m : ι → ℝ} {c d : ℝ}
    (hw : ∀ᶠ i in L, AdmissibleFunction params (w i) ∧ NonzeroAE (w i))
    (hmpos : ∀ᶠ i in L, 0 < m i) (hm : Tendsto m L (𝓝 0))
    (hC : Tendsto (fun i => (localEnergy params (w i) - localEnergy params u) / m i)
      L (𝓝 c))
    (hD : Tendsto (fun i => (interaction params (w i) - interaction params u) / m i)
      L (𝓝 d)) :
    0 ≤ c - d / (2 * params.p) := by
  have hp := hu.isAdmissible
  have hP : Restoration.scalarPohozaev (params.N : ℝ) params.alpha params.p
      (localEnergy params u) (interaction params u) = 0 := by
    simpa only [Restoration.scalarPohozaev, pohozaev_eq_localEnergy] using
      hu.isPohozaevCompetitor.2.2
  have hDpos := hu.isPohozaevCompetitor.interaction_pos hp
  have hJbase : Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
      (localEnergy params u) (interaction params u) = energy params u := by
    rw [Restoration.restoredEnergy,
      Restoration.restoringRatio_eq_one_at_constraint hp.N_pos_real hp.alpha_pos
        hp.p_pos hDpos hP, Real.one_rpow, mul_one,
      hu.isPohozaevCompetitor.energy_eq_local hp]
  have hlimit := Restoration.restoredEnergy_normalized_first_variation
    hp.N_pos_real hp.alpha_pos hp.p_pos hu.localEnergy_pos hDpos hP
    hm (hmpos.mono fun _ hi => hi.ne') hC hD
  rw [hJbase] at hlimit
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
  filter_upwards [hw, hmpos] with i hwi hmi
  exact div_nonneg (sub_nonneg.mpr (hu.le_restored_energy hwi.1 hwi.2)) hmi.le

/-- The scalar boundary conclusion consumed by the actual original ground and
two admissible profile families, with every as-yet-unpaid shell jet explicit. -/
theorem IsGroundState.boundary_law_of_original_family_cost_limits
    {params : Parameters} {u : Profile params.N} (hu : IsGroundState params u)
    (hp2 : 2 < params.p) {lam V : ℝ} (hlam : 0 < lam)
    (hV : V = BoundaryScalar.boundaryNonlinearity params.p params.q lam)
    {ι : Type*} {L : Filter ι} [NeBot L]
    {wminus wplus : ι → Profile params.N} {mminus mplus : ι → ℝ}
    (hwminus : ∀ᶠ i in L, AdmissibleFunction params (wminus i) ∧ NonzeroAE (wminus i))
    (hwplus : ∀ᶠ i in L, AdmissibleFunction params (wplus i) ∧ NonzeroAE (wplus i))
    (hmminuspos : ∀ᶠ i in L, 0 < mminus i)
    (hmpluspos : ∀ᶠ i in L, 0 < mplus i)
    (hmminus : Tendsto mminus L (𝓝 0)) (hmplus : Tendsto mplus L (𝓝 0))
    (hCminus : Tendsto
      (fun i => (localEnergy params (wminus i) - localEnergy params u) / mminus i)
      L (𝓝 (-BoundaryScalar.localCost params.q lam)))
    (hCplus : Tendsto
      (fun i => (localEnergy params (wplus i) - localEnergy params u) / mplus i)
      L (𝓝 (BoundaryScalar.localCost params.q lam)))
    (hDminus : Tendsto
      (fun i => (interaction params (wminus i) - interaction params u) / mminus i)
      L (𝓝 (-2 * V * lam ^ params.p)))
    (hDplus : Tendsto
      (fun i => (interaction params (wplus i) - interaction params u) / mplus i)
      L (𝓝 (2 * V * lam ^ params.p))) :
    lam ^ (params.q - 2) = params.q * (params.p - 2) / (2 * (params.q - params.p)) ∧
    lam = BoundaryScalar.jumpValue params.p params.q ∧
    lam = (params.q / 2) ^ (1 / (params.q - 2)) *
      BoundaryScalar.lambdaStar params.p params.q ∧
    BoundaryScalar.lambdaStar params.p params.q < lam ∧
    0 < deriv (BoundaryScalar.boundaryNonlinearity params.p params.q) lam := by
  have hinner := hu.normalized_first_variation_nonnegative
    hwminus hmminuspos hmminus hCminus hDminus
  have houter := hu.normalized_first_variation_nonnegative
    hwplus hmpluspos hmplus hCplus hDplus
  have hminus : -BoundaryScalar.localCost params.q lam -
      (-2 * V * lam ^ params.p) / (2 * params.p) =
      -BoundaryScalar.localCost params.q lam + V * lam ^ params.p / params.p := by
    field_simp [hu.isAdmissible.p_pos.ne']
    ring
  have hplus : BoundaryScalar.localCost params.q lam -
      (2 * V * lam ^ params.p) / (2 * params.p) =
      BoundaryScalar.localCost params.q lam - V * lam ^ params.p / params.p := by
    field_simp [hu.isAdmissible.p_pos.ne']
  rw [hminus] at hinner
  rw [hplus] at houter
  exact BoundaryScalar.boundary_scalar_chain hp2 hu.isAdmissible.q_gt_p
    hlam hV hinner houter

end TfcTf000
end
end

end TF153Prior
