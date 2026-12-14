import Conjectures.Tfc.Tf044.Prior45Radial
import Conjectures.Tfc.Tf044.Prior45BaseScalar

-- Adapted from Goldbach Proofs Tf045.BaseCore (Apache-2.0).
section Prior45BaseCore
section PartChartSource
/- Extracted from Goldbach Proofs Tf008.Pack29 (Apache-2.0), ported from the TFC reference
   243c7a8980cd5688cb28803d8a461ec88d290945. Only the scalar and fixed-parameter
   mapping results relevant to TF014 have been retained. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
section S03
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


open Set Filter
open scoped Topology Classical BoundedContinuousFunction

namespace TfcTf000.Sub45NearNewtonNemytskii

open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar TfcTf000.Sub45NewtonReaction
open TfcTf000.Sub45NewtonSourceAsymptotics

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
      _ = 1 := by convert Real.rpow_zero s using 1; congr 1; ring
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

theorem normalizedScalar_zero (params : Parameters) (s : ℝ) :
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
    (_hs : s ∈ Icc (0 : ℝ) 1) (hs0 : 0 < s) (ht : t ∈ Icc (-M) M)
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
  map_smul' c Z := by apply Subtype.ext; ext x; simp [mul_left_comm]

private theorem radialMulLinear_bound {N : ℕ} (b Z : WeightedRadial N 0) :
    ‖radialMulLinear b Z‖ ≤ ‖b‖ * ‖Z‖ := by
  exact norm_mul_le (b : Space N →ᵇ ℝ) (Z : Space N →ᵇ ℝ)

/-- The derivative multiplier is genuinely a bounded real linear operator. -/
def radialMul {N : ℕ} (b : WeightedRadial N 0) :
    WeightedRadial N 0 →L[ℝ] WeightedRadial N 0 :=
  (radialMulLinear b).mkContinuous ‖b‖ (radialMulLinear_bound b)

theorem radialMul_norm_le {N : ℕ} (b : WeightedRadial N 0) : ‖radialMul b‖ ≤ ‖b‖ :=
  (radialMulLinear b).mkContinuous_norm_le (norm_nonneg b) (radialMulLinear_bound b)

theorem radialMul_apply {N : ℕ} (b Z : WeightedRadial N 0) (x : Space N) :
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
    (weight_pos sigma x).ne']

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
    simpa only [Real.norm_eq_abs, sub_apply] using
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
      simpa only [Real.norm_eq_abs, sub_apply] using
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

end TfcTf000.Sub45NearNewtonNemytskii
end S03
end
end PartChartSource

section PartChartNL
/- Extracted from Goldbach Proofs Tf008.Pack32 and Pack41 (Apache-2.0), ported from the TFC reference
   243c7a8980cd5688cb28803d8a461ec88d290945. Only the scalar and fixed-parameter
   mapping results relevant to TF014 have been retained. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace TfcTf000.Sub45NearNewtonNonlinearMap

open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar TfcTf000.Sub45NearNewtonNemytskii
open TfcTf000.Sub45NearNewtonRieszMap
open TfcTf000.Sub45NewtonSourceAsymptotics TfcTf000.SmallSetInteraction

variable {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2)
variable (sigma : ℝ) (hs : 0 ≤ sigma)

section FixedAlpha

variable {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (params.N : ℝ))
variable (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
variable (hσ : sigma + alpha ≤ (params.N : ℝ))

/-- Original signed T_alpha(V)=I_alpha*F(V) in the unchanged weighted space. -/
def nonlinearMap (V : WeightedRadial params.N sigma) : WeightedRadial params.N sigma :=
  rieszMap (sigma := sigma) hp.1 ha haN hd hσ (nemytskii params hp hp2 sigma hs V)

/-- The actual real bounded derivative candidate; no differentiability premise. -/
def nonlinearDerivative (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
  (rieszMap (sigma := sigma) hp.1 ha haN hd hσ).comp
    (derivativeMap params hp hp2 sigma hs V)

theorem physical_nonlinearMap (V : WeightedRadial params.N sigma) :
    physical sigma (nonlinearMap hp hp2 sigma hs ha haN hd hσ V) =
      densityPotential params.N alpha (fun x => signedReaction params (physical sigma V x)) := by
  unfold nonlinearMap
  rw [physical_rieszMap]
  congr 1
  funext x
  exact physical_nemytskii hp hp2 sigma hs V x

theorem physical_nonlinearDerivative (V Z : WeightedRadial params.N sigma) :
    physical sigma (nonlinearDerivative hp hp2 sigma hs ha haN hd hσ V Z) =
      densityPotential params.N alpha
        (fun x => signedReactionDerivative params (physical sigma V x) * physical sigma Z x) := by
  change physical sigma (rieszMap (sigma := sigma) hp.1 ha haN hd hσ
    (derivativeMap params hp hp2 sigma hs V Z)) = _
  rw [physical_rieszMap]
  congr 1
  funext x
  exact physical_derivativeMap hp hp2 sigma hs V Z x

theorem nonlinearMap_hasFDerivAt (V : WeightedRadial params.N sigma) :
    HasFDerivAt (nonlinearMap hp hp2 sigma hs ha haN hd hσ)
      (nonlinearDerivative hp hp2 sigma hs ha haN hd hσ V) V := by
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := (nemytskii_hasFDerivAt hp hp2 sigma hs V).isLittleOTVS
  have hmap := (rieszMap (sigma := sigma) hp.1 ha haN hd hσ).isBigOTVS_comp
    (f := fun W : WeightedRadial params.N sigma =>
      nemytskii params hp hp2 sigma hs W - nemytskii params hp hp2 sigma hs V -
        derivativeMap params hp hp2 sigma hs V (W - V)) (l := 𝓝 V)
  exact (hmap.trans_isLittleOTVS hrem).congr_left (fun W => by
    simp only [Function.comp_def, nonlinearMap, nonlinearDerivative,
      ContinuousLinearMap.comp_apply, map_sub])

/-- C1 holds on all real inputs, including zero and negative physical levels. -/
theorem nonlinearMap_contDiff_one :
    ContDiff ℝ 1 (nonlinearMap hp hp2 sigma hs ha haN hd hσ) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨nonlinearDerivative hp hp2 sigma hs ha haN hd hσ, ?_,
    nonlinearMap_hasFDerivAt hp hp2 sigma hs ha haN hd hσ⟩
  change Continuous (fun V : WeightedRadial params.N sigma =>
    (rieszMap (sigma := sigma) hp.1 ha haN hd hσ).comp
      (derivativeMap params hp hp2 sigma hs V))
  exact continuous_const.clm_comp (derivativeMap_continuous hp hp2 sigma hs)

end FixedAlpha
end TfcTf000.Sub45NearNewtonNonlinearMap
namespace TfcTf000.Sub45NearNewtonLinearization

open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar TfcTf000.Sub45NearNewtonNemytskii
open TfcTf000.Sub45NearNewtonNonlinearMap TfcTf000.Sub45NearNewtonRieszMap TfcTf000.Sub45NearNewtonRieszCompact
open TfcTf000.Sub45NewtonSourceAsymptotics

/-- The actual compact Gamma operator and the actual bounded Nemytskii
 derivative pay compactness for every real weighted input V. -/
theorem nonlinearDerivative_isCompactOperator
    {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 ≤ sigma) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (params.N : ℝ))
    (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
    (hσ : sigma + alpha < (params.N : ℝ)) (V : WeightedRadial params.N sigma) :
    IsCompactOperator (nonlinearDerivative hp hp2 sigma hs ha haN hd hσ.le V) := by
  change IsCompactOperator ((rieszMap (sigma := sigma) hp.1 ha haN hd hσ.le) ∘
    (derivativeMap params hp hp2 sigma hs V))
  exact (rieszMap_isCompactOperator hp.1 ha haN hd hσ).comp_clm
    (derivativeMap params hp hp2 sigma hs V)

end TfcTf000.Sub45NearNewtonLinearization
end
end PartChartNL

section PartClass
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar
variable {N : ℕ} {α p q σ : ℝ}

structure Domain (N : ℕ) (α p q : ℝ) : Prop where
  adm : Parameters.IsAdmissible ⟨N,α,p,q⟩
  low : α < min 2 (N:ℝ)
  hp : p < 2
  hq : q ≤ 2*p

def Fixed (N : ℕ) (α p q : ℝ) (V : Profile N) : Prop :=
  ∀ x, V x = ∫ y, rieszKernel N α (x-y) * signedReaction ⟨N,α,p,q⟩ (V y)

def Regular (N : ℕ) (α p q : ℝ) (V : Profile N) : Prop :=
  ∃ u v : ℝ → ℝ, Slide015.Full ⟨N,α,p,q⟩ u v ∧ ∀ x, V x = v ‖x‖

def Good (N : ℕ) (α p q : ℝ) (V : Profile N) : Prop :=
  ∃ (u v : ℝ → ℝ) (T : N11.Op N), Slide015.Full ⟨N,α,p,q⟩ u v ∧
    (∀ x, V x = v ‖x‖) ∧ N11.Acts α (N11.wt p q u) T ∧ N11.Neg T

def source (N : ℕ) (α p q : ℝ) (V : Profile N) (x : Space N) :=
  signedReaction ⟨N,α,p,q⟩ (V x)

def coeff (N : ℕ) (α p q : ℝ) (V : Profile N) (x : Space N) :=
  signedReactionDerivative ⟨N,α,p,q⟩ (V x)

theorem Good.regular {V : Profile N} (g : Good N α p q V) : Regular N α p q V := by
  obtain ⟨u,v,_,h,hv,_⟩ := g
  exact ⟨u,v,h,hv⟩
end TF45Base
end
end PartClass

section PartCompact
noncomputable section
open MeasureTheory TfcTf000 Filter Set Real
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonRieszMap TfcTf000.Sub45NearNewtonRieszCompact
open scoped Topology
namespace TF45Base
variable {N : ℕ} {α σ : ℝ}

private theorem densityCoord {d C : ℝ} (hC : 0<C) (ρ : Profile N)
    (hc : Continuous ρ) (hr : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y) (hp : ∀ x, 0 ≤ ρ x)
    (hb : ∀ x, ρ x ≤ C*(1+‖x‖)^(-d)) :
    ∃ W : WeightedRadial N d, physical d W = ρ ∧ ‖W‖ ≤ C := by
  have hh (x) : weight d x * |ρ x| ≤ C := by
    rw [abs_of_nonneg (hp x),mul_comm]
    have hx := hb x
    rw [rpow_neg (by positivity : 0≤1+‖x‖), ← div_eq_mul_inv] at hx
    exact (le_div_iff₀ (weight_pos d x)).mp hx
  obtain ⟨W,hw⟩ := (exists_physical_iff d ρ).mpr ⟨hc,hr,C,hC.le,hh⟩
  refine ⟨W,hw,(norm_le_iff_weighted d W hC.le).mpr ?_⟩
  rw [hw]
  exact hh

theorem singlePotential (hN : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hs : σ+α < N) {d C : ℝ} (hd : (N:ℝ)<d) (hC : 0<C) (ρ : Profile N)
    (hc : Continuous ρ) (hr : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y) (hp : ∀ x, 0 ≤ ρ x)
    (hb : ∀ x, ρ x ≤ C*(1+‖x‖)^(-d)) :
    ∃ V : WeightedRadial N σ, ∀ x, physical σ V x = ∫ y,rieszKernel N α (x-y)*ρ y := by
  obtain ⟨W,hw,_⟩ := densityCoord hC ρ hc hr hp hb
  refine ⟨rieszMap hN ha han hd hs.le W,?_⟩
  rw [physical_rieszMap,hw]
  exact fun _ => rfl

theorem compactPotential (hN : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hs : σ+α < N) (ρ : ℕ → Profile N)
    (hc : ∀ i, Continuous (ρ i)) (hr : ∀ i x y, ‖x‖ = ‖y‖ → ρ i x = ρ i y)
    (hp : ∀ i x, 0 ≤ ρ i x)
    (hb : ∃ d C : ℝ, (N:ℝ)<d ∧ 0<C ∧ ∀ᶠ i in atTop, ∀ x, ρ i x ≤ C*(1+‖x‖)^(-d)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (V : WeightedRadial N σ) (U : ℕ → WeightedRadial N σ),
    (∀ j x, physical σ (U j) x = ∫ y, rieszKernel N α (x-y)*ρ (φ j) y) ∧
      Tendsto U atTop (𝓝 V) := by
  obtain ⟨d,C,hd,hC,hb'⟩ := hb
  obtain ⟨k,hk,he⟩ := extraction_of_frequently_atTop hb'.frequently
  choose W hw hnorm using fun j => densityCoord hC _ (hc (k j)) (hr _) (hp _) (he j)
  let L := rieszMap hN ha han hd hs.le
  obtain ⟨S,hS,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f:=L.toLinearMap) (rieszMap_isCompactOperator hN ha han hd hs) C
  obtain ⟨V,_,φ,hφ,hlim⟩ := hS.tendsto_subseq (x:=fun i => L (W i))
    (fun i => hsub ⟨W i,by simpa using hnorm i,rfl⟩)
  refine ⟨k ∘ φ,hk.comp hφ,V,fun i => L (W (φ i)),?_,hlim⟩
  intro j x
  unfold L
  rw [physical_rieszMap,hw]
  rfl

theorem compactExisting (hN : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hs : σ+α < N) (ρ : ℕ → Profile N)
    (hc : ∀ i, Continuous (ρ i)) (hr : ∀ i x y, ‖x‖ = ‖y‖ → ρ i x = ρ i y)
    (hp : ∀ i x, 0 ≤ ρ i x)
    (hb : ∃ d C : ℝ, (N:ℝ)<d ∧ 0<C ∧ ∀ᶠ i in atTop, ∀ x, ρ i x ≤ C*(1+‖x‖)^(-d))
    (U : ℕ → WeightedRadial N σ)
    (he : ∀ j x, physical σ (U j) x = ∫ y, rieszKernel N α (x-y)*ρ j y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : WeightedRadial N σ, Tendsto (U ∘ φ) atTop (𝓝 V) := by
  obtain ⟨φ,hφ,V,W,hw,ht⟩ := compactPotential hN ha han hs ρ hc hr hp hb
  have hh : U ∘ φ = W := by
    funext i
    exact physical_injective σ (funext fun x => (he (φ i) x).trans (hw i x).symm)
  exact ⟨φ,hφ,V,hh.symm ▸ ht⟩
end TF45Base
end
end PartCompact

section PartLaw
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar
variable {N : ℕ} {α p q σ : ℝ}

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.Sub45NewtonReaction TfcTf000.Sub45NewtonPrimitive
open TfcTf000.Sub45NewtonSourceAsymptotics
variable {u v : ℝ → ℝ} {V : Profile N}

theorem level (d : Domain N α p q) : sourceLevel ⟨N,α,p,q⟩ = 0 := by
  simp only [sourceLevel,ite_eq_left d.hp]

theorem amp_eq (d : Domain N α p q) (h : Slide015.Full ⟨N,α,p,q⟩ u v)
    (hv : ∀ x, V x = v ‖x‖) (x : Space N) :
    sourceAmplitude ⟨N,α,p,q⟩ (V x) = u ‖x‖ := by
  rw [hv]
  have hsl := (level d).trans_lt (h.vpos _ (norm_nonneg x))
  have ha := sourceAmplitude_branch_properties d.adm hsl
  exact (boundary_strictMonoOn_le_two d.hp.le d.adm.q_gt_p).injOn ha.1.le
    (h.pos _ (norm_nonneg x)).le (ha.2.1.trans (h.law _ (norm_nonneg x)))

theorem source_eq (d : Domain N α p q) (h : Slide015.Full ⟨N,α,p,q⟩ u v)
    (hv : ∀ x, V x = v ‖x‖) (x : Space N) :
    source N α p q V x = (u ‖x‖)^p := by
  unfold source
  rw [signedReaction_of_pos _ (show 0 < V x by rw [hv]; exact h.vpos _ (norm_nonneg x)),
    sourceReaction_eq_amplitude_power,amp_eq d h hv x]

theorem coeff_eq (d : Domain N α p q) (h : Slide015.Full ⟨N,α,p,q⟩ u v)
    (hv : ∀ x, V x = v ‖x‖) (x : Space N) :
    coeff N α p q V x = N11.wt p q u ‖x‖ := by
  have hvp : 0 < V x := by rw [hv]; exact h.vpos _ (norm_nonneg x)
  have hu := h.pos _ (norm_nonneg x)
  unfold coeff N11.wt
  rw [signedReactionDerivative_of_pos _ hvp,
    (sourceReaction_hasDerivAt d.adm ((level d).trans_lt hvp)).deriv,amp_eq d h hv x,
    (hasDerivAt_boundaryNonlinearity hu).deriv]
  dsimp only
  rw [neg_sub,← div_div, div_eq_mul_inv _ ((u ‖x‖)^(1-p)), ← Real.rpow_neg hu.le, mul_assoc,
    ← Real.rpow_add hu,show p-1 + -(1-p) = 2*p-2 by ring]

theorem Regular.fixed (d : Domain N α p q) (h : Regular N α p q V) : Fixed N α p q V := by
  obtain ⟨u,v,hu,hv⟩ := h
  intro x
  change V x = ∫ y, rieszKernel N α (x-y)*source N α p q V y
  simp_rw [source_eq d hu hv]
  exact (hv x).trans (hu.potential x)
end TF45Base
end
end PartLaw

section PartDensity
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar
variable {N : ℕ} {α p q σ : ℝ}

variable {V : Profile N}

theorem Domain.exp (d : Domain N α p q) :
    1 < 2/p ∧ 2/p < q/p ∧ q/p ≤ 2 := by
  have hp : 0 < p := zero_lt_one.trans d.adm.p_gt_one
  have hN : 0 < (N:ℝ) := by exact_mod_cast d.adm.1
  have ha : 0 < α := d.adm.2.1
  have h : (N:ℝ)+α < p*N := (div_lt_iff₀ hN).mp d.adm.2.2.2.1
  exact ⟨(one_lt_div hp).mpr d.hp,div_lt_div_of_pos_right (lt_trans
    ((lt_div_iff₀ (add_pos hN ha)).mpr (by linarith : 2*(N+α) < 2*(N:ℝ)*p))
    d.adm.2.2.2.2) hp,(div_le_iff₀ hp).mpr d.hq⟩

theorem Domain.critical (d : Domain N α p q) :
    2/p < 2*(N:ℝ)/(N+α) ∧ 2*(N:ℝ)/(N+α) < q/p := by
  have hp : 0 < p := zero_lt_one.trans d.adm.p_gt_one
  have hN : 0 < (N:ℝ) := by exact_mod_cast d.adm.1
  have ha : 0 < α := d.adm.2.1
  have h : (N:ℝ)+α < p*N := (div_lt_iff₀ hN).mp d.adm.2.2.2.1
  refine ⟨(div_lt_div_iff₀ hp (add_pos hN ha)).mpr (by linarith),?_⟩
  rw [lt_div_iff₀ hp,div_mul_eq_mul_div]
  exact d.adm.2.2.2.2

structure Density (N : ℕ) (α p q : ℝ) (V ρ : Profile N) : Prop where
  pos : ∀ x, 0 < ρ x
  anti : ∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x
  cont : Continuous ρ
  mass : Integrable ρ volume
  row : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*ρ y) volume
  eqn : ∀ x, V x = ∫ y, rieszKernel N α (x-y)*ρ y
  law : ∀ x, V x = ρ x^(2/p-1)+ρ x^(q/p-1)

theorem Regular.density (d : Domain N α p q) (h : Regular N α p q V) :
    Density N α p q V (source N α p q V) := by
  obtain ⟨u,v,hu,hv⟩ := h
  have hp : 0 < p := zero_lt_one.trans d.adm.p_gt_one
  have he := source_eq d hu hv
  constructor
  · intro x
    rw [he]
    exact Real.rpow_pos_of_pos (hu.pos _ (norm_nonneg x)) _
  · intro x y hxy
    rw [he,he]
    exact Real.rpow_le_rpow (hu.pos _ (norm_nonneg y)).le
      (hu.anti.antitoneOn (norm_nonneg x) (norm_nonneg y) hxy) hp.le
  · have hc : Continuous V := by
      rw [funext hv]
      exact hu.cts.comp_continuous continuous_norm (fun x => norm_nonneg x)
    exact (signedReaction_contDiff_one d.adm d.hp).continuous.comp hc
  · simp_rw [funext he]
    exact hu.L1
  · intro x
    simp_rw [he]
    exact hu.row x
  · intro x
    simp_rw [he]
    exact (hv x).trans (hu.potential x)
  · intro x
    have hx := hu.pos _ (norm_nonneg x)
    rw [hv,hu.law _ (norm_nonneg x),he,← Real.rpow_mul hx.le,← Real.rpow_mul hx.le,
      mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',mul_one]

theorem Density.moment {ρ : Profile N} (h : Density N α p q V ρ) {t : ℝ} (ht : 1<t) :
    Integrable (fun x => ρ x^t) volume := by
  refine (h.mass.mul_const (ρ 0^(t-1))).mono'
    (h.cont.rpow_const (fun x => Or.inl (h.pos x).ne')).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h.pos x).le _)]
  calc
    _ = ρ x * ρ x^(t-1) := by rw [mul_comm,← Real.rpow_add_one (h.pos x).ne',sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (h.pos x).le (h.anti 0 x (by simp)) (sub_pos.mpr ht).le) (h.pos x).le
end TF45Base
end
end PartDensity
end Prior45BaseCore
