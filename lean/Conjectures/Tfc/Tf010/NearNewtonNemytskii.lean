import Conjectures.Tfc.Tf010.NearNewtonSpace
import Conjectures.Tfc.Tf010.NewtonKernelCoefficient
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.UniformSpace.HeineCantor

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# The original signed positive-part scalar reaction is C1

F043 / TF008, weighted-map Sections 1 and 3. The inverse branch's unused
classical defaults at negative levels are deliberately not interpreted as
F. The source's actual extension is zero there. The positive reaction and
both endpoint limits are reused from frozen original consumers; derivative
zero, continuity across zero and the continuous endpoint factor are proved.
No positivity-open-cone assumption or Nemytskii C1 oracle is introduced.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NearNewtonScalar

open TfcTf000.NewtonReaction TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelCoefficient

private def positiveExtension (f : ℝ → ℝ) (L : ℝ) (t : ℝ) : ℝ :=
  if 0 < t then f t else L

private theorem continuous_positiveExtension {f : ℝ → ℝ} {L : ℝ}
    (hc : ContinuousOn f (Ioi (0 : ℝ)))
    (hzero : Tendsto f (𝓝[>] 0) (𝓝 L)) : Continuous (positiveExtension f L) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => L) t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    simp only [positiveExtension, if_neg (not_lt.mpr hs.le)]
  · apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · change Tendsto (positiveExtension f L) (𝓝[<] 0) (𝓝 (positiveExtension f L 0))
      simp only [positiveExtension, lt_self_iff_false, if_false]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [positiveExtension, if_neg (not_lt.mpr (mem_Iio.mp hs).le)]
    · change Tendsto (positiveExtension f L) (𝓝[>] 0) (𝓝 (positiveExtension f L 0))
      simp only [positiveExtension, lt_self_iff_false, if_false]
      apply hzero.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [positiveExtension, if_pos (mem_Ioi.mp hs)]
  · apply ((hc t ht).continuousAt (isOpen_Ioi.mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    simp only [positiveExtension, if_pos hs]

/-- The exact source F: actual inverse density for positive arguments and
zero for all nonpositive arguments. -/
def signedReaction (params : Parameters) : ℝ → ℝ :=
  positiveExtension (sourceReaction params) 0

/-- The actual all-real derivative candidate, including its value at zero. -/
def signedReactionDerivative (params : Parameters) : ℝ → ℝ :=
  positiveExtension (deriv (sourceReaction params)) 0

/-- The continuous endpoint factor A with A(0)=k; negative arguments have
the same harmless constant value and are killed by the positive part. -/
def derivativeFactor (params : Parameters) : ℝ → ℝ :=
  positiveExtension (fun t => deriv (sourceReaction params) t /
    t ^ (sourceDensityExponent params - 1)) (sourceDensityExponent params)

@[simp] theorem signedReaction_of_nonpos (params : Parameters) {t : ℝ} (ht : t ≤ 0) :
    signedReaction params t = 0 := by
  simp only [signedReaction, positiveExtension, if_neg (not_lt.mpr ht)]

@[simp] theorem signedReaction_of_pos (params : Parameters) {t : ℝ} (ht : 0 < t) :
    signedReaction params t = sourceReaction params t := by
  simp only [signedReaction, positiveExtension, if_pos ht]

@[simp] theorem signedReactionDerivative_of_nonpos (params : Parameters)
    {t : ℝ} (ht : t ≤ 0) : signedReactionDerivative params t = 0 := by
  simp only [signedReactionDerivative, positiveExtension, if_neg (not_lt.mpr ht)]

@[simp] theorem signedReactionDerivative_of_pos (params : Parameters)
    {t : ℝ} (ht : 0 < t) :
    signedReactionDerivative params t = deriv (sourceReaction params) t := by
  simp only [signedReactionDerivative, positiveExtension, if_pos ht]

/-- The source exponent is genuinely above one in every original low-p
admissible regime, so the extension has derivative zero at the endpoint. -/
theorem densityExponent_gt_one {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : 1 < sourceDensityExponent params := by
  unfold sourceDensityExponent
  apply (lt_div_iff₀ (sub_pos.mpr hp2)).mpr
  linarith [hp.p_gt_one]

private theorem reaction_slope_tendsto_zero {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourceReaction params t / t) (𝓝[>] 0) (𝓝 0) := by
  have hk : 0 < sourceDensityExponent params - 1 := sub_pos.mpr (densityExponent_gt_one hp hp2)
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow := hid.rpow_const_nhds_zero hk
  have h := (sourceReaction_scaled_tendsto_zero hp hp2).mul hpow
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have he : t ^ sourceDensityExponent params = t ^ (sourceDensityExponent params - 1) * t := by
    calc
      _ = t ^ ((sourceDensityExponent params - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add ht0, Real.rpow_one]
  rw [he]
  field_simp [ht0.ne', (Real.rpow_pos_of_pos ht0 (sourceDensityExponent params - 1)).ne'] <;> ring

/-- This endpoint derivative is obtained from the actual two one-sided slopes. -/
theorem signedReaction_hasDerivAt_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : HasDerivAt (signedReaction params) 0 0 := by
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] 0) (𝓝 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field, signedReaction_of_nonpos params (mem_Iio.mp ht).le,
      signedReaction_of_nonpos params le_rfl, sub_self, zero_div]
  · apply (reaction_slope_tendsto_zero hp hp2).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field, signedReaction_of_pos params (mem_Ioi.mp ht),
      signedReaction_of_nonpos params le_rfl, sub_zero]

/-- The stated derivative is proved at every real input, including zero. -/
theorem signedReaction_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) :
    HasDerivAt (signedReaction params) (signedReactionDerivative params t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedReactionDerivative_of_nonpos params ht.le]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    exact signedReaction_of_nonpos params hs.le
  · simpa only [signedReactionDerivative_of_nonpos params le_rfl] using
      signedReaction_hasDerivAt_zero hp hp2
  · rw [signedReactionDerivative_of_pos params ht]
    have hlevel : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
    apply ((sourceReaction_contDiffAt hp hlevel).differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact signedReaction_of_pos params hs

private theorem source_derivative_continuousOn {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    ContinuousOn (deriv (sourceReaction params)) (Ioi (0 : ℝ)) := by
  intro t ht
  have hlevel : sourceLevel params < t := by
    simpa only [sourceLevel, if_pos hp2] using (mem_Ioi.mp ht)
  exact ((sourceReaction_contDiffAt hp hlevel).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt

private theorem source_derivative_tendsto_zero {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (deriv (sourceReaction params)) (𝓝[>] 0) (𝓝 0) := by
  have hk : 0 < sourceDensityExponent params - 1 := sub_pos.mpr (densityExponent_gt_one hp hp2)
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (sourceReaction_deriv_scaled_tendsto_zero hp hp2).mul (hid.rpow_const_nhds_zero hk)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne'

/-- Continuity in the derivative includes the negative half-line and zero. -/
theorem signedReactionDerivative_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Continuous (signedReactionDerivative params) :=
  continuous_positiveExtension (source_derivative_continuousOn hp hp2)
    (source_derivative_tendsto_zero hp hp2)

/-- The source signed extension is globally C1; positivity is not an open
cone in a later weighted space and is not a premise here. -/
theorem signedReaction_contDiff_one {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : ContDiff ℝ 1 (signedReaction params) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (signedReaction_hasDerivAt hp hp2 t).differentiableAt, ?_⟩
  have heq : deriv (signedReaction params) = signedReactionDerivative params := by
    funext t
    exact (signedReaction_hasDerivAt hp hp2 t).deriv
  rw [heq]
  exact signedReactionDerivative_continuous hp hp2

/-- This is the literal continuous A factor used in the weighted Nemytskii
proof, with its value at zero paid by the existing exact inverse limit. -/
theorem derivativeFactor_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Continuous (derivativeFactor params) := by
  apply continuous_positiveExtension _ (sourceReaction_deriv_scaled_tendsto_zero hp hp2)
  exact (source_derivative_continuousOn hp hp2).div
    (continuousOn_id.rpow_const (fun t ht => Or.inl (mem_Ioi.mp ht).ne'))
    (fun t ht => (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne')

@[simp] theorem derivativeFactor_zero (params : Parameters) :
    derivativeFactor params 0 = sourceDensityExponent params := by
  simp only [derivativeFactor, positiveExtension, lt_self_iff_false, if_false]

/-- Exact factorization at every signed argument, including the positive-part
zero where the exponent is strictly positive. -/
theorem signedReactionDerivative_eq_factor {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) :
    signedReactionDerivative params t = (max t 0) ^ (sourceDensityExponent params - 1) *
      derivativeFactor params (max t 0) := by
  have hk : 0 < sourceDensityExponent params - 1 := sub_pos.mpr (densityExponent_gt_one hp hp2)
  by_cases ht : 0 < t
  · rw [max_eq_left ht.le]
    simp only [signedReactionDerivative, derivativeFactor, positiveExtension, if_pos ht]
    rw [mul_comm (t ^ (sourceDensityExponent params - 1)),
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']
  · rw [signedReactionDerivative_of_nonpos params (not_lt.mp ht), max_eq_right (not_lt.mp ht)]
    rw [Real.zero_rpow hk.ne', zero_mul]

/-- The actual signed extension is nonnegative, and strictly positive exactly
on the positive half-line in the original low-p regime. -/
theorem signedReaction_pos_iff {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) : 0 < signedReaction params t ↔ 0 < t := by
  constructor
  · intro h
    by_contra ht
    rw [signedReaction_of_nonpos params (not_lt.mp ht)] at h
    exact lt_irrefl 0 h
  · intro ht
    rw [signedReaction_of_pos params ht]
    exact sourceReaction_pos hp (by simpa only [sourceLevel, if_pos hp2] using ht)

theorem signedReaction_nonneg {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) : 0 ≤ signedReaction params t := by
  by_cases ht : 0 < t
  · exact ((signedReaction_pos_iff hp hp2 t).mpr ht).le
  · rw [signedReaction_of_nonpos params (not_lt.mp ht)]

end TfcTf000.NearNewtonScalar
end
end


section

/-!
# The actual signed weighted Nemytskii map

F043 / TF008, weighted-map Section 3. The scalar reaction is the paid
positive-part extension. Weighted coordinates turn its derivative into a
continuous function on a compact rectangle. The resulting uniform modulus
and the scalar mean-value theorem prove the genuine Banach-space remainder,
not an assumed C1 Nemytskii theorem. All physical output and derivative
identities retain the original reaction and weights. No Riesz estimate,
compact derivative, inverse or ground-state capture is inferred here.
-/

noncomputable section

open Set Filter
open scoped Topology Classical BoundedContinuousFunction

namespace TfcTf000.NearNewtonNemytskii

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonScalar TfcTf000.NewtonReaction
open TfcTf000.NewtonSourceAsymptotics

/-- Normalized scalar derivative in weighted coordinates. The endpoint
factor is continuous even at s=0, although physical weights have s>0. -/
def coefficient (params : Parameters) (s t : ℝ) : ℝ :=
  (max t 0) ^ (sourceDensityExponent params - 1) *
    derivativeFactor params (s * max t 0)

/-- The exact coordinate reaction for a positive inverse weight. -/
def normalizedScalar (params : Parameters) (s t : ℝ) : ℝ :=
  s ^ (-sourceDensityExponent params) * signedReaction params (s * t)

theorem coefficient_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Continuous (fun z : ℝ × ℝ => coefficient params z.1 z.2) := by
  have hm : Continuous (fun z : ℝ × ℝ => max z.2 0) := continuous_snd.max continuous_const
  exact (hm.rpow_const (fun _ => Or.inr (sub_pos.mpr (densityExponent_gt_one hp hp2)).le)).mul
    ((derivativeFactor_continuous hp hp2).comp (continuous_fst.mul hm))

theorem coefficient_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    coefficient params s t = s ^ (-sourceDensityExponent params) *
      signedReactionDerivative params (s * t) * s := by
  have hmax : max (s * t) 0 = s * max t 0 := by
    simpa only [mul_zero] using (mul_max_of_nonneg t (0 : ℝ) hs.le).symm
  have hpow : s ^ (-sourceDensityExponent params) *
      s ^ (sourceDensityExponent params - 1) * s = 1 := by
    calc
      _ = s ^ ((-sourceDensityExponent params) +
          (sourceDensityExponent params - 1) + 1) := by
        rw [Real.rpow_add hs, Real.rpow_add hs, Real.rpow_one]
      _ = 1 := by convert Real.rpow_zero s using 1 <;> congr 1 <;> ring
  symm
  rw [signedReactionDerivative_eq_factor hp hp2, hmax,
    Real.mul_rpow hs.le (le_max_right t 0)]
  unfold coefficient
  calc
    _ = (s ^ (-sourceDensityExponent params) * s ^ (sourceDensityExponent params - 1) * s) *
        ((max t 0) ^ (sourceDensityExponent params - 1) *
          derivativeFactor params (s * max t 0)) := by ring
    _ = _ := by rw [hpow, one_mul]

theorem normalizedScalar_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (normalizedScalar params s) (coefficient params s t) t := by
  rw [coefficient_eq hp hp2 hs]
  have h := ((signedReaction_hasDerivAt hp hp2 (s * t)).comp t
    ((hasDerivAt_id t).const_mul s)).const_mul (s ^ (-sourceDensityExponent params))
  have h' := h.congr_of_eventuallyEq (f₁ := normalizedScalar params s)
    (Eventually.of_forall (fun y => rfl))
  simpa only [mul_assoc, mul_one] using h'

@[simp] theorem normalizedScalar_zero (params : Parameters) (s : ℝ) :
    normalizedScalar params s 0 = 0 := by
  simp only [normalizedScalar, mul_zero, signedReaction_of_nonpos params le_rfl]

private theorem coefficient_bound {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-M) M,
      |coefficient params s t| ≤ C := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (coefficient_continuous hp hp2).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs t ht => ?_⟩
  have hb : |coefficient params s t| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC (s, t) ⟨hs, ht⟩
  exact hb.trans (le_max_left _ _)

/-- A genuine uniform modulus, including the zero inverse-weight endpoint.
This is what prevents a pointwise derivative from masking the weighted gap. -/
theorem coefficient_uniform {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (M : ℝ) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-M) M, ∀ w ∈ Icc (-M) M,
        |w - v| < delta → |coefficient params s w - coefficient params s v| < epsilon := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  have hu := hc.uniformContinuousOn_of_continuous
    (coefficient_continuous hp hp2).continuousOn
  obtain ⟨delta, hd, hdelta⟩ := Metric.uniformContinuousOn_iff.mp hu epsilon he
  refine ⟨delta, hd, fun s hs v hv w hw hvw => ?_⟩
  have hdist : dist (s, w) (s, v) < delta := by
    simpa only [dist_prod_same_left, Real.dist_eq] using hvw
  have hbound := hdelta (s, w) ⟨hs, hw⟩ (s, v) ⟨hs, hv⟩ hdist
  simpa only [Real.dist_eq] using hbound

private theorem normalizedScalar_bound {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {M C s t : ℝ} (hM : 0 ≤ M)
    (hs : s ∈ Icc (0 : ℝ) 1) (hs0 : 0 < s) (ht : t ∈ Icc (-M) M)
    (hC : ∀ v ∈ Icc (-M) M, |coefficient params s v| ≤ C) :
    |normalizedScalar params s t| ≤ C * |t| := by
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
  have h := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (normalizedScalar_hasDerivAt hp hp2 hs0 v).hasDerivWithinAt)
    (fun v hv => by simpa only [Real.norm_eq_abs] using hC v hv) h0 ht
  simpa only [normalizedScalar_zero, sub_zero, Real.norm_eq_abs] using h

/-- Inverse physical weight. For sigma>=0 it stays in the compact interval
[0,1], and remains strictly positive at every finite spatial point. -/
def inverseWeight {N : ℕ} (sigma : ℝ) (x : Space N) : ℝ := (weight sigma x)⁻¹

theorem inverseWeight_pos {N : ℕ} (sigma : ℝ) (x : Space N) :
    0 < inverseWeight sigma x := inv_pos.mpr (weight_pos sigma x)

theorem inverseWeight_mem {N : ℕ} {sigma : ℝ} (hs : 0 ≤ sigma) (x : Space N) :
    inverseWeight sigma x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(inverseWeight_pos sigma x).le, ?_⟩
  have hw : 1 ≤ weight sigma x := Real.one_le_rpow (by simp) hs
  exact inv_le_one_of_one_le₀ hw

theorem inverseWeight_continuous {N : ℕ} (sigma : ℝ) :
    Continuous (inverseWeight (N := N) sigma) :=
  (weight_continuous sigma).inv₀ (fun x => (weight_pos sigma x).ne')

private theorem coordinate_mem {N : ℕ} {sigma M : ℝ} (V : WeightedRadial N sigma)
    (hV : ‖V‖ ≤ M) (x : Space N) : (V : Space N →ᵇ ℝ) x ∈ Icc (-M) M := by
  have hb : |(V : Space N →ᵇ ℝ) x| ≤ ‖V‖ := by
    change |(V : Space N →ᵇ ℝ) x| ≤ ‖(V : Space N →ᵇ ℝ)‖
    simpa only [Real.norm_eq_abs] using (V : Space N →ᵇ ℝ).norm_coe_le_norm x
  exact abs_le.mp (hb.trans hV)

private def normalizedProfile {N : ℕ} (params : Parameters) (sigma : ℝ)
    (V : WeightedRadial N sigma) (x : Space N) : ℝ :=
  normalizedScalar params (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x)

private theorem normalizedProfile_continuous {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) (sigma : ℝ)
    (V : WeightedRadial params.N sigma) : Continuous (normalizedProfile params sigma V) := by
  exact ((inverseWeight_continuous sigma).rpow_const
    (fun x => Or.inl (inverseWeight_pos sigma x).ne')).mul
    ((signedReaction_contDiff_one hp hp2).continuous.comp
      ((inverseWeight_continuous sigma).mul (V : Space params.N →ᵇ ℝ).continuous))

private theorem normalizedProfile_bounded {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {sigma : ℝ} (hs : 0 ≤ sigma)
    (V : WeightedRadial params.N sigma) : ∃ C : ℝ, ∀ x, ‖normalizedProfile params sigma V x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := coefficient_bound hp hp2 ‖V‖
  refine ⟨C * ‖V‖, fun x => ?_⟩
  have h := normalizedScalar_bound hp hp2 (norm_nonneg V) (inverseWeight_mem hs x)
    (inverseWeight_pos sigma x) (coordinate_mem V le_rfl x) (hC _ (inverseWeight_mem hs x))
  have hb : ‖normalizedProfile params sigma V x‖ ≤ C * |(V : Space params.N →ᵇ ℝ) x| := by
    simpa only [normalizedProfile, Real.norm_eq_abs] using h
  have hc : |(V : Space params.N →ᵇ ℝ) x| ≤ ‖V‖ := by
    change |(V : Space params.N →ᵇ ℝ) x| ≤ ‖(V : Space params.N →ᵇ ℝ)‖
    simpa only [Real.norm_eq_abs] using (V : Space params.N →ᵇ ℝ).norm_coe_le_norm x
  exact hb.trans (mul_le_mul_of_nonneg_left hc hC0)

/-- The actual Nemytskii map X_sigma -> X_(k*sigma), with every output
boundedness/continuity/radiality obligation proved in its constructor. -/
def nemytskii (params : Parameters) (hp : params.IsAdmissible) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 ≤ sigma) (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N (sourceDensityExponent params * sigma) :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (normalizedProfile params sigma V)
    (normalizedProfile_continuous hp hp2 sigma V)
    (normalizedProfile_bounded hp hp2 hs V).choose
    (normalizedProfile_bounded hp hp2 hs V).choose_spec, by
      intro x y hxy
      change normalizedScalar params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) =
        normalizedScalar params (inverseWeight sigma y) ((V : Space params.N →ᵇ ℝ) y)
      simp only [inverseWeight, weight, hxy, V.property x y hxy]⟩

private theorem inverseWeight_power {N : ℕ} (sigma k : ℝ) (x : Space N) :
    inverseWeight sigma x ^ (-k) = weight (k * sigma) x := by
  unfold inverseWeight weight
  rw [Real.inv_rpow (Real.rpow_nonneg (by positivity) sigma) (-k),
    Real.rpow_neg (Real.rpow_nonneg (by positivity : 0 ≤ (1 : ℝ) + ‖x‖) sigma),
    inv_inv, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- The coordinate realization decodes to the literal signed source density. -/
theorem physical_nemytskii {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma)
    (V : WeightedRadial params.N sigma) (x : Space params.N) :
    physical (sourceDensityExponent params * sigma) (nemytskii params hp hp2 sigma hs V) x =
      signedReaction params (physical sigma V x) := by
  change normalizedScalar params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) /
    weight (sourceDensityExponent params * sigma) x = _
  rw [normalizedScalar, inverseWeight_power, mul_div_cancel_left₀ _
    (weight_pos (sourceDensityExponent params * sigma) x).ne']
  congr 1
  simp only [physical, inverseWeight, div_eq_mul_inv, mul_comm]

/-- Pointwise multiplication in the closed radial coordinate subspace. -/
private def radialMulLinear {N : ℕ} (b : WeightedRadial N 0) :
    WeightedRadial N 0 →ₗ[ℝ] WeightedRadial N 0 where
  toFun Z := ⟨(b : Space N →ᵇ ℝ) * (Z : Space N →ᵇ ℝ), by
    intro x y hxy
    change (b : Space N →ᵇ ℝ) x * (Z : Space N →ᵇ ℝ) x =
      (b : Space N →ᵇ ℝ) y * (Z : Space N →ᵇ ℝ) y
    rw [b.property x y hxy, Z.property x y hxy]⟩
  map_add' Z W := by apply Subtype.ext; ext x; simp [mul_add]
  map_smul' c Z := by apply Subtype.ext; ext x; simp [mul_assoc, mul_comm, mul_left_comm]

private theorem radialMulLinear_bound {N : ℕ} (b Z : WeightedRadial N 0) :
    ‖radialMulLinear b Z‖ ≤ ‖b‖ * ‖Z‖ := by
  exact norm_mul_le (b : Space N →ᵇ ℝ) (Z : Space N →ᵇ ℝ)

/-- The derivative multiplier is genuinely a bounded real linear operator. -/
def radialMul {N : ℕ} (b : WeightedRadial N 0) :
    WeightedRadial N 0 →L[ℝ] WeightedRadial N 0 :=
  (radialMulLinear b).mkContinuous ‖b‖ (radialMulLinear_bound b)

theorem radialMul_norm_le {N : ℕ} (b : WeightedRadial N 0) : ‖radialMul b‖ ≤ ‖b‖ :=
  (radialMulLinear b).mkContinuous_norm_le (norm_nonneg b) (radialMulLinear_bound b)

@[simp] theorem radialMul_apply {N : ℕ} (b Z : WeightedRadial N 0) (x : Space N) :
    (radialMul b Z : Space N →ᵇ ℝ) x = (b : Space N →ᵇ ℝ) x * (Z : Space N →ᵇ ℝ) x := rfl

theorem radialMul_sub {N : ℕ} (b c : WeightedRadial N 0) :
    radialMul b - radialMul c = radialMul (b - c) := by
  apply ContinuousLinearMap.ext
  intro Z
  apply Subtype.ext
  ext x
  change (b : Space N →ᵇ ℝ) x * (Z : Space N →ᵇ ℝ) x -
    (c : Space N →ᵇ ℝ) x * (Z : Space N →ᵇ ℝ) x =
    ((b : Space N →ᵇ ℝ) x - (c : Space N →ᵇ ℝ) x) * (Z : Space N →ᵇ ℝ) x
  ring

private def coefficientProfile {N : ℕ} (params : Parameters) (sigma : ℝ)
    (V : WeightedRadial N sigma) (x : Space N) : ℝ :=
  coefficient params (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x)

private theorem coefficientProfile_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (V : WeightedRadial params.N sigma) :
    Continuous (coefficientProfile params sigma V) :=
  (coefficient_continuous hp hp2).comp
    ((inverseWeight_continuous sigma).prodMk (V : Space params.N →ᵇ ℝ).continuous)

private theorem coefficientProfile_bounded {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {sigma : ℝ} (hs : 0 ≤ sigma)
    (V : WeightedRadial params.N sigma) : ∃ C : ℝ, ∀ x, ‖coefficientProfile params sigma V x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := coefficient_bound hp hp2 ‖V‖
  refine ⟨C, fun x => ?_⟩
  have hb := hC _ (inverseWeight_mem hs x) _ (coordinate_mem V le_rfl x)
  simpa only [coefficientProfile, Real.norm_eq_abs] using hb

/-- The exact normalized derivative coefficient, with its finite norm proved. -/
def derivativeMultiplier (params : Parameters) (hp : params.IsAdmissible) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 ≤ sigma) (V : WeightedRadial params.N sigma) : WeightedRadial params.N 0 :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (coefficientProfile params sigma V)
    (coefficientProfile_continuous hp hp2 sigma V)
    (coefficientProfile_bounded hp hp2 hs V).choose
    (coefficientProfile_bounded hp hp2 hs V).choose_spec, by
      intro x y hxy
      change coefficient params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) =
        coefficient params (inverseWeight sigma y) ((V : Space params.N →ᵇ ℝ) y)
      simp only [inverseWeight, weight, hxy, V.property x y hxy]⟩

/-- The literal source derivative Z -> F'(V)Z, stored in weighted coordinates. -/
def derivativeMap (params : Parameters) (hp : params.IsAdmissible) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 ≤ sigma) (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N sigma →L[ℝ]
      WeightedRadial params.N (sourceDensityExponent params * sigma) :=
  radialMul (derivativeMultiplier params hp hp2 sigma hs V)

theorem physical_derivativeMap {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma)
    (V Z : WeightedRadial params.N sigma) (x : Space params.N) :
    physical (sourceDensityExponent params * sigma) (derivativeMap params hp hp2 sigma hs V Z) x =
      signedReactionDerivative params (physical sigma V x) * physical sigma Z x := by
  change (coefficient params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) *
    (Z : Space params.N →ᵇ ℝ) x) / weight (sourceDensityExponent params * sigma) x = _
  rw [coefficient_eq hp hp2 (inverseWeight_pos sigma x), inverseWeight_power]
  dsimp only [physical, inverseWeight]
  rw [show (weight sigma x)⁻¹ * (V : Space params.N →ᵇ ℝ) x =
    (V : Space params.N →ᵇ ℝ) x / weight sigma x by rw [div_eq_mul_inv, mul_comm]]
  field_simp [(weight_pos (sourceDensityExponent params * sigma) x).ne',
    (weight_pos sigma x).ne'] <;> ring

private theorem between_bounds {v w t M : ℝ} (hv : v ∈ Icc (-M) M)
    (hw : w ∈ Icc (-M) M) (ht : t ∈ uIcc v w) :
    t ∈ Icc (-M) M ∧ |t - v| ≤ |w - v| := by
  refine ⟨uIcc_subset_Icc hv hw ht, ?_⟩
  rcases mem_uIcc.mp ht with ht | ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.1),
      abs_of_nonneg (sub_nonneg.mpr (ht.1.trans ht.2))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr ht.2),
      abs_of_nonpos (sub_nonpos.mpr (ht.1.trans ht.2))]
    linarith

private theorem normalizedScalar_remainder {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {s v w epsilon : ℝ} (hs : 0 < s)
    (hmod : ∀ t ∈ uIcc v w, |coefficient params s t - coefficient params s v| ≤ epsilon) :
    |normalizedScalar params s w - normalizedScalar params s v -
      coefficient params s v * (w - v)| ≤ epsilon * |w - v| := by
  let f : ℝ → ℝ := fun t => normalizedScalar params s t - normalizedScalar params s v -
    coefficient params s v * (t - v)
  have hd : ∀ t ∈ uIcc v w, HasDerivWithinAt f
      (coefficient params s t - coefficient params s v) (uIcc v w) t := by
    intro t ht
    have h := ((normalizedScalar_hasDerivAt hp hp2 hs t).sub_const
      (normalizedScalar params s v)).sub
      (((hasDerivAt_id t).sub_const v).const_mul (coefficient params s v))
    have h' := h.congr_of_eventuallyEq (f₁ := f)
      (Eventually.of_forall (fun y => rfl))
    simpa only [mul_one] using h'.hasDerivWithinAt
  have h := (convex_uIcc v w).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by simpa only [Real.norm_eq_abs] using hmod t ht) left_mem_uIcc right_mem_uIcc
  simpa only [f, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] using h

/-- Uniform Banach-space first-order remainder on each norm-bounded set. -/
theorem nemytskii_uniform_remainder {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma) (M : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ V W : WeightedRadial params.N sigma,
      ‖V‖ ≤ M → ‖W‖ ≤ M → ‖W - V‖ < delta →
      ‖nemytskii params hp hp2 sigma hs W - nemytskii params hp hp2 sigma hs V -
        derivativeMap params hp hp2 sigma hs V (W - V)‖ ≤ epsilon * ‖W - V‖ := by
  obtain ⟨delta, hd, hdelta⟩ := coefficient_uniform hp hp2 M he
  refine ⟨delta, hd, fun V W hV hW hWV => ?_⟩
  change ‖((nemytskii params hp hp2 sigma hs W : Space params.N →ᵇ ℝ) -
    (nemytskii params hp hp2 sigma hs V : Space params.N →ᵇ ℝ) -
    (derivativeMap params hp hp2 sigma hs V (W - V) : Space params.N →ᵇ ℝ))‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (mul_nonneg he.le (norm_nonneg _))).mpr
  intro x
  have hcoord : |(W : Space params.N →ᵇ ℝ) x - (V : Space params.N →ᵇ ℝ) x| ≤ ‖W - V‖ := by
    change |(W : Space params.N →ᵇ ℝ) x - (V : Space params.N →ᵇ ℝ) x| ≤
      ‖(W : Space params.N →ᵇ ℝ) - (V : Space params.N →ᵇ ℝ)‖
    simpa only [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply] using
      (W - V : Space params.N →ᵇ ℝ).norm_coe_le_norm x
  have hrem := normalizedScalar_remainder hp hp2 (inverseWeight_pos sigma x) (v := (V : Space params.N →ᵇ ℝ) x)
    (w := (W : Space params.N →ᵇ ℝ) x) (epsilon := epsilon) (fun t ht => by
      have hbetween := between_bounds (coordinate_mem V hV x) (coordinate_mem W hW x) ht
      exact (hdelta _ (inverseWeight_mem hs x) _ (coordinate_mem V hV x) t hbetween.1
        (hbetween.2.trans_lt (hcoord.trans_lt hWV))).le)
  change |normalizedScalar params (inverseWeight sigma x) ((W : Space params.N →ᵇ ℝ) x) -
    normalizedScalar params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) -
    coefficient params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) *
      ((W : Space params.N →ᵇ ℝ) x - (V : Space params.N →ᵇ ℝ) x)| ≤ _
  exact hrem.trans (mul_le_mul_of_nonneg_left hcoord he.le)

/-- Actual Frechet differentiability, obtained from the uniform remainder. -/
theorem nemytskii_hasFDerivAt {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma)
    (V : WeightedRadial params.N sigma) :
    HasFDerivAt (nemytskii params hp hp2 sigma hs)
      (derivativeMap params hp hp2 sigma hs V) V := by
  apply hasFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro epsilon he
  obtain ⟨delta, hd, hdelta⟩ := nemytskii_uniform_remainder hp hp2 sigma hs (‖V‖ + 1) he
  filter_upwards [Metric.ball_mem_nhds V (lt_min hd zero_lt_one)] with W hW
  have hWV : ‖W - V‖ < min delta 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hW
  have hWM : ‖W‖ ≤ ‖V‖ + 1 := by
    have h : ‖W‖ ≤ ‖W - V‖ + ‖V‖ := by
      calc
        ‖W‖ = ‖(W - V) + V‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hWV.trans_le (min_le_right delta 1)]
  exact hdelta V W (by linarith) hWM (hWV.trans_le (min_le_left delta 1))

/-- Operator-norm continuity of the literal weighted derivative. -/
theorem derivativeMap_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma) :
    Continuous (derivativeMap params hp hp2 sigma hs) := by
  apply continuous_iff_continuousAt.mpr
  intro V
  apply Metric.tendsto_nhds.mpr
  intro epsilon he
  obtain ⟨delta, hd, hdelta⟩ := coefficient_uniform hp hp2 (‖V‖ + 1) (half_pos he)
  filter_upwards [Metric.ball_mem_nhds V (lt_min hd zero_lt_one)] with W hW
  have hWV : ‖W - V‖ < min delta 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hW
  have hWM : ‖W‖ ≤ ‖V‖ + 1 := by
    have h : ‖W‖ ≤ ‖W - V‖ + ‖V‖ := by
      calc
        ‖W‖ = ‖(W - V) + V‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hWV.trans_le (min_le_right delta 1)]
  have hcoeff : ‖derivativeMultiplier params hp hp2 sigma hs W -
      derivativeMultiplier params hp hp2 sigma hs V‖ ≤ epsilon / 2 := by
    change ‖((derivativeMultiplier params hp hp2 sigma hs W : Space params.N →ᵇ ℝ) -
      (derivativeMultiplier params hp hp2 sigma hs V : Space params.N →ᵇ ℝ))‖ ≤ _
    apply (BoundedContinuousFunction.norm_le (half_pos he).le).mpr
    intro x
    have hcoord : |(W : Space params.N →ᵇ ℝ) x - (V : Space params.N →ᵇ ℝ) x| ≤ ‖W - V‖ := by
      change |(W : Space params.N →ᵇ ℝ) x - (V : Space params.N →ᵇ ℝ) x| ≤
        ‖(W : Space params.N →ᵇ ℝ) - (V : Space params.N →ᵇ ℝ)‖
      simpa only [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply] using
        (W - V : Space params.N →ᵇ ℝ).norm_coe_le_norm x
    change |coefficient params (inverseWeight sigma x) ((W : Space params.N →ᵇ ℝ) x) -
      coefficient params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x)| ≤ epsilon / 2
    exact (hdelta _ (inverseWeight_mem hs x) _ (coordinate_mem V (by linarith) x)
      _ (coordinate_mem W hWM x) (hcoord.trans_lt (hWV.trans_le (min_le_left delta 1)))).le
  rw [dist_eq_norm]
  change ‖radialMul (derivativeMultiplier params hp hp2 sigma hs W) -
    radialMul (derivativeMultiplier params hp hp2 sigma hs V)‖ < epsilon
  rw [radialMul_sub]
  exact (radialMul_norm_le _).trans_lt (hcoeff.trans_lt (by linarith))

/-- The exact signed Nemytskii map is C1 in the real weighted Banach space. -/
theorem nemytskii_contDiff_one {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma) :
    ContDiff ℝ 1 (nemytskii params hp hp2 sigma hs) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨derivativeMap params hp hp2 sigma hs,
    derivativeMap_continuous hp hp2 sigma hs, nemytskii_hasFDerivAt hp hp2 sigma hs⟩

end TfcTf000.NearNewtonNemytskii
end
end
