import Conjectures.Tfc.Tf000
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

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
