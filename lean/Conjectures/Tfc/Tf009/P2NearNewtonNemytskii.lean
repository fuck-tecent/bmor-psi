import Conjectures.Tfc.Tf009.NearNewtonNemytskii
import Conjectures.Tfc.Tf009.P2NearNewtonScalar
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UniformSpace.HeineCantor

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual compact-threshold scalar coordinates at zero inverse weight

F046 / TF009, kernel-map Sections3-4. The exact physical positive-part
threshold is retained at all real levels. Its derivative vanishes on a
whole neighborhood when s*t<=1, so zero inverse weight is regular for
EVERY output exponent b. No low-p inverse or k*sigma>N is substituted.
-/

noncomputable section
open Set Filter
open scoped Topology Classical BoundedContinuousFunction

namespace TfcTf000.P2NearNewtonThresholdCoordinates

open TfcTf000.P2NearNewtonScalar TfcTf000.P2Fractional

/-- Only the zero inverse-weight endpoint is compactified. -/
def coefficient (q b s t : ℝ) : ℝ :=
  if 0 < s then s ^ (-b) * thresholdDerivative q (s*t) * s else 0

/-- Literal weighted coordinate threshold for every actual inverse weight. -/
def normalizedScalar (q b s t : ℝ) : ℝ :=
  if 0 < s then s ^ (-b) * threshold q (s*t) else 0

theorem coefficient_eq (q b t : ℝ) {s : ℝ} (hs : 0 < s) :
    coefficient q b s t = s ^ (-b) * thresholdDerivative q (s*t) * s := by
  simp only [coefficient, if_pos hs]

/-- Genuine joint continuity at s=0 follows from actual threshold vanishing,
not from an unjustified negative-power endpoint value. -/
theorem coefficient_continuous {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) (b : ℝ) :
    Continuous (fun z : ℝ × ℝ => coefficient q b z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hs : 0 < z.1
  · have hg : ContinuousAt (fun y : ℝ × ℝ =>
        y.1 ^ (-b) * thresholdDerivative q (y.1*y.2) * y.1) z :=
      ((continuousAt_fst.rpow_const (Or.inl hs.ne')).mul
        ((thresholdDerivative_continuous hq hqUpper).continuousAt.comp
          (continuousAt_fst.mul continuousAt_snd))).mul continuousAt_fst
    apply hg.congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto z).eventually (Ioi_mem_nhds hs)] with y hy
    simp only [coefficient, if_pos hy]
  · rcases lt_or_eq_of_le (le_of_not_gt hs) with hneg | hzero
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) z).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto z).eventually (Iio_mem_nhds hneg)] with y hy
      simp only [coefficient, if_neg (not_lt.mpr hy.le)]
    · have hprod : z.1*z.2 < (1 : ℝ) := by simp only [hzero, zero_mul]; norm_num
      have hnear := ((continuous_fst.mul continuous_snd).tendsto z).eventually (Iio_mem_nhds hprod)
      apply (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) z).congr_of_eventuallyEq
      filter_upwards [hnear] with y hy
      change coefficient q b y.1 y.2 = (0 : ℝ)
      have hthreshold : thresholdDerivative q (y.1*y.2) = 0 :=
        thresholdDerivative_of_le_one hq hqUpper hy.le
      rw [coefficient, hthreshold, mul_zero, zero_mul, ite_self]

/-- The actual scalar derivative, reconstructed in the original real
module/topology from its genuine composed remainder. -/
theorem normalizedScalar_hasDerivAt {q : ℝ} (hq : 2 < q) (hqUpper : q < 4)
    (b : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (normalizedScalar q b s) (coefficient q b s t) t := by
  have hd := ((threshold_hasDerivAt hq hqUpper (s*t)).comp t
    ((hasDerivAt_id t).const_mul s)).const_mul (s ^ (-b))
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := hd.hasFDerivAt.isLittleOTVS
  exact hrem.congr_left fun a => by
    simp only [normalizedScalar, coefficient, if_pos hs, Function.comp_def, id_eq,
      mul_one, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc]

@[simp] theorem normalizedScalar_zero {q : ℝ} (hq : 2 < q) (b s : ℝ) :
    normalizedScalar q b s 0 = 0 := by
  have hz : threshold q 0 = 0 := threshold_of_le_one hq (by norm_num)
  simp only [normalizedScalar, mul_zero, hz, mul_zero, ite_self]

/-- True compact-rectangle bound, before every scalar pair. -/
theorem coefficient_bound {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) (b M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-M) M,
      |coefficient q b s t| ≤ C := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (coefficient_continuous hq hqUpper b).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs t ht => ?_⟩
  have hb : |coefficient q b s t| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC (s,t) ⟨hs,ht⟩
  exact hb.trans (le_max_left _ _)

/-- Genuine common modulus used in the Banach-space derivative remainder. -/
theorem coefficient_uniform {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) (b M : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-M) M, ∀ w ∈ Icc (-M) M,
        |w-v| < delta → |coefficient q b s w-coefficient q b s v| < epsilon := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  have hu := hc.uniformContinuousOn_of_continuous (coefficient_continuous hq hqUpper b).continuousOn
  obtain ⟨delta, hd, hdelta⟩ := Metric.uniformContinuousOn_iff.mp hu epsilon he
  refine ⟨delta, hd, fun s hs v hv w hw hvw => ?_⟩
  have hdist : dist (s,w) (s,v) < delta := by
    simpa only [dist_prod_same_left, Real.dist_eq] using hvw
  have hbound := hdelta (s,w) ⟨hs,hw⟩ (s,v) ⟨hs,hv⟩ hdist
  simpa only [Real.dist_eq] using hbound

end TfcTf000.P2NearNewtonThresholdCoordinates
end
end


section

/-!
# The literal real weighted compact-threshold C1 map

F046 / TF009, kernel-map Sections3-4. The physical source is the exact
positive-part threshold at every real level. Actual threshold vanishing
pays every output weight on a bounded input norm ball, without k*sigma>N.
The inherited complete weighted radial space and generic bounded radial
multiplication are reused; no compact derivative, inverse, anchor or
all-ground capture is assumed or concluded in this supporting module.
-/

noncomputable section
open Set Filter
open scoped Topology Classical BoundedContinuousFunction

namespace TfcTf000.P2NearNewtonNemytskii

open TfcTf000.NearNewtonSpace TfcTf000.P2NearNewtonScalar TfcTf000.P2NearNewtonThresholdCoordinates
open TfcTf000.NearNewtonNemytskii
  (inverseWeight inverseWeight_pos inverseWeight_mem inverseWeight_continuous
    radialMul radialMul_norm_le radialMul_apply radialMul_sub)

private theorem coordinate_mem {N : ℕ} {sigma M : ℝ} (V : WeightedRadial N sigma)
    (hV : ‖V‖ ≤ M) (x : Space N) : (V : Space N →ᵇ ℝ) x ∈ Icc (-M) M := by
  have hb : |(V : Space N →ᵇ ℝ) x| ≤ ‖V‖ := by
    change |(V : Space N →ᵇ ℝ) x| ≤ ‖(V : Space N →ᵇ ℝ)‖
    simpa only [Real.norm_eq_abs] using (V : Space N →ᵇ ℝ).norm_coe_le_norm x
  exact abs_le.mp (hb.trans hV)

private theorem normalizedScalar_bound {q : ℝ} (hq : 2 < q) (hqUpper : q < 4)
    (b : ℝ) {M C s t : ℝ} (hM : 0 ≤ M) (hs : 0 < s) (ht : t ∈ Icc (-M) M)
    (hC : ∀ v ∈ Icc (-M) M, |coefficient q b s v| ≤ C) :
    |normalizedScalar q b s t| ≤ C * |t| := by
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
  have h := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (normalizedScalar_hasDerivAt hq hqUpper b hs v).hasDerivWithinAt)
    (fun v hv => by simpa only [Real.norm_eq_abs] using hC v hv) h0 ht
  simpa only [normalizedScalar_zero hq, sub_zero, Real.norm_eq_abs] using h

private def normalizedProfile {N : ℕ} (q sigma d : ℝ)
    (V : WeightedRadial N sigma) (x : Space N) : ℝ :=
  normalizedScalar q (d/sigma) (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x)

private theorem normalizedProfile_continuous {N : ℕ} {q : ℝ}
    (hq : 2 < q) (hqUpper : q < 4) (sigma d : ℝ)
    (V : WeightedRadial N sigma) : Continuous (normalizedProfile q sigma d V) := by
  have heq : normalizedProfile q sigma d V = fun x : Space N =>
      inverseWeight sigma x ^ (-(d/sigma)) *
        threshold q (inverseWeight sigma x * (V : Space N →ᵇ ℝ) x) := by
    funext x
    simp only [normalizedProfile, normalizedScalar, if_pos (inverseWeight_pos sigma x)]
  rw [heq]
  exact ((inverseWeight_continuous sigma).rpow_const
    (fun x => Or.inl (inverseWeight_pos sigma x).ne')).mul
    ((threshold_contDiff_one hq hqUpper).continuous.comp
      ((inverseWeight_continuous sigma).mul (V : Space N →ᵇ ℝ).continuous))

private theorem normalizedProfile_bounded {N : ℕ} {q : ℝ}
    (hq : 2 < q) (hqUpper : q < 4) {sigma : ℝ} (hs : 0 < sigma) (d : ℝ)
    (V : WeightedRadial N sigma) : ∃ C : ℝ, ∀ x, ‖normalizedProfile q sigma d V x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := coefficient_bound hq hqUpper (d/sigma) ‖V‖
  refine ⟨C * ‖V‖, fun x => ?_⟩
  have h := normalizedScalar_bound hq hqUpper (d/sigma) (norm_nonneg V)
    (inverseWeight_pos sigma x) (coordinate_mem V le_rfl x)
    (hC _ (inverseWeight_mem hs.le x))
  have hb : ‖normalizedProfile q sigma d V x‖ ≤ C * |(V : Space N →ᵇ ℝ) x| := by
    simpa only [normalizedProfile, Real.norm_eq_abs] using h
  have hc : |(V : Space N →ᵇ ℝ) x| ≤ ‖V‖ := by
    change |(V : Space N →ᵇ ℝ) x| ≤ ‖(V : Space N →ᵇ ℝ)‖
    simpa only [Real.norm_eq_abs] using (V : Space N →ᵇ ℝ).norm_coe_le_norm x
  exact hb.trans (mul_le_mul_of_nonneg_left hc hC0)

/-- Every real weighted trial has a genuine finite continuous radial threshold
output for any real d. The constructor pays its complete output class. -/
def thresholdMap {N : ℕ} {q : ℝ} (hq : 2 < q) (hqUpper : q < 4)
    (sigma : ℝ) (hs : 0 < sigma) (d : ℝ) (V : WeightedRadial N sigma) : WeightedRadial N d :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (normalizedProfile q sigma d V)
    (normalizedProfile_continuous hq hqUpper sigma d V)
    (normalizedProfile_bounded hq hqUpper hs d V).choose
    (normalizedProfile_bounded hq hqUpper hs d V).choose_spec, by
      intro x y hxy
      change normalizedScalar q (d/sigma) (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x) =
        normalizedScalar q (d/sigma) (inverseWeight sigma y) ((V : Space N →ᵇ ℝ) y)
      simp only [inverseWeight, weight, hxy, V.property x y hxy]⟩

private theorem inverseWeight_power {N : ℕ} {sigma : ℝ} (hs : 0 < sigma)
    (d : ℝ) (x : Space N) : inverseWeight sigma x ^ (-(d/sigma)) = weight d x := by
  unfold inverseWeight weight
  rw [Real.inv_rpow (Real.rpow_nonneg (by positivity) sigma) (-(d/sigma)),
    Real.rpow_neg (Real.rpow_nonneg (by positivity : 0 ≤ (1 : ℝ) + ‖x‖) sigma),
    inv_inv, ← Real.rpow_mul (by positivity)]
  congr 1
  field_simp [hs.ne']

/-- Decode to the original physical threshold, including zero/negative levels. -/
theorem physical_thresholdMap {N : ℕ} {q : ℝ} (hq : 2 < q) (hqUpper : q < 4)
    (sigma : ℝ) (hs : 0 < sigma) (d : ℝ) (V : WeightedRadial N sigma) (x : Space N) :
    physical d (thresholdMap hq hqUpper sigma hs d V) x = threshold q (physical sigma V x) := by
  change normalizedScalar q (d/sigma) (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x) /
    weight d x = _
  rw [normalizedScalar, if_pos (inverseWeight_pos sigma x), inverseWeight_power hs,
    mul_div_cancel_left₀ _ (weight_pos d x).ne']
  congr 1
  simp only [physical, inverseWeight, div_eq_mul_inv, mul_comm]

private def coefficientProfile {N : ℕ} (q sigma d : ℝ)
    (V : WeightedRadial N sigma) (x : Space N) : ℝ :=
  coefficient q (d/sigma) (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x)

private theorem coefficientProfile_continuous {N : ℕ} {q : ℝ}
    (hq : 2 < q) (hqUpper : q < 4) (sigma d : ℝ) (V : WeightedRadial N sigma) :
    Continuous (coefficientProfile q sigma d V) :=
  (coefficient_continuous hq hqUpper (d/sigma)).comp
    ((inverseWeight_continuous sigma).prodMk (V : Space N →ᵇ ℝ).continuous)

private theorem coefficientProfile_bounded {N : ℕ} {q : ℝ}
    (hq : 2 < q) (hqUpper : q < 4) {sigma : ℝ} (hs : 0 < sigma) (d : ℝ)
    (V : WeightedRadial N sigma) : ∃ C : ℝ, ∀ x, ‖coefficientProfile q sigma d V x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := coefficient_bound hq hqUpper (d/sigma) ‖V‖
  refine ⟨C, fun x => ?_⟩
  have hb := hC _ (inverseWeight_mem hs.le x) _ (coordinate_mem V le_rfl x)
  simpa only [coefficientProfile, Real.norm_eq_abs] using hb

private def derivativeMultiplier {N : ℕ} {q : ℝ} (hq : 2 < q) (hqUpper : q < 4)
    (sigma : ℝ) (hs : 0 < sigma) (d : ℝ) (V : WeightedRadial N sigma) : WeightedRadial N 0 :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (coefficientProfile q sigma d V)
    (coefficientProfile_continuous hq hqUpper sigma d V)
    (coefficientProfile_bounded hq hqUpper hs d V).choose
    (coefficientProfile_bounded hq hqUpper hs d V).choose_spec, by
      intro x y hxy
      change coefficient q (d/sigma) (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x) =
        coefficient q (d/sigma) (inverseWeight sigma y) ((V : Space N →ᵇ ℝ) y)
      simp only [inverseWeight, weight, hxy, V.property x y hxy]⟩

/-- The derivative is the inherited bounded real radial multiplication operator. -/
def thresholdDerivativeMap {N : ℕ} {q : ℝ} (hq : 2 < q) (hqUpper : q < 4)
    (sigma : ℝ) (hs : 0 < sigma) (d : ℝ) (V : WeightedRadial N sigma) :
    WeightedRadial N sigma →L[ℝ] WeightedRadial N d :=
  radialMul (derivativeMultiplier hq hqUpper sigma hs d V)

/-- The exact signed physical derivative, with the original threshold coefficient. -/
theorem physical_thresholdDerivativeMap {N : ℕ} {q : ℝ} (hq : 2 < q) (hqUpper : q < 4)
    (sigma : ℝ) (hs : 0 < sigma) (d : ℝ) (V Z : WeightedRadial N sigma) (x : Space N) :
    physical d (thresholdDerivativeMap hq hqUpper sigma hs d V Z) x =
      thresholdDerivative q (physical sigma V x)*physical sigma Z x := by
  change (coefficient q (d/sigma) (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x) *
    (Z : Space N →ᵇ ℝ) x) / weight d x = _
  rw [coefficient_eq q (d/sigma) _ (inverseWeight_pos sigma x), inverseWeight_power hs]
  dsimp only [physical, inverseWeight]
  rw [show (weight sigma x)⁻¹ * (V : Space N →ᵇ ℝ) x =
    (V : Space N →ᵇ ℝ) x / weight sigma x by rw [div_eq_mul_inv, mul_comm]]
  field_simp [(weight_pos d x).ne', (weight_pos sigma x).ne'] <;> ring

/-- A genuine common exterior radius precedes every signed trial in the norm ball. -/
theorem threshold_zero_exterior_uniform {N : ℕ} {q : ℝ}
    (hq : 2 < q) (hqUpper : q < 4) {sigma : ℝ} (hs : 0 < sigma) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ V : WeightedRadial N sigma, ‖V‖ ≤ M →
      ∀ x : Space N, R ≤ ‖x‖ →
        threshold q (physical sigma V x) = 0 ∧ thresholdDerivative q (physical sigma V x) = 0 := by
  have ht : Tendsto (fun r : ℝ => r ^ sigma) atTop atTop := tendsto_rpow_atTop hs
  obtain ⟨r0, hr0⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop M))
  refine ⟨max r0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun V hV x hx => ?_⟩
  have hp : M ≤ ‖x‖ ^ sigma := hr0 ‖x‖ ((le_max_left _ _).trans hx)
  have hw : M ≤ weight sigma x := hp.trans
    (Real.rpow_le_rpow (norm_nonneg x) (by linarith) hs.le)
  have hvabs : |physical sigma V x| ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (weight_pos sigma x)).mp
    simpa only [mul_one] using (weighted_abs_le_norm sigma V x).trans (hV.trans hw)
  have hv : physical sigma V x ≤ 1 := (le_abs_self _).trans hvabs
  exact ⟨threshold_of_le_one hq hv, thresholdDerivative_of_le_one hq hqUpper hv⟩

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

private theorem normalizedScalar_remainder {q : ℝ} (hq : 2 < q) (hqUpper : q < 4)
    (b : ℝ) {s v w epsilon : ℝ} (hs : 0 < s)
    (hmod : ∀ t ∈ uIcc v w, |coefficient q b s t - coefficient q b s v| ≤ epsilon) :
    |normalizedScalar q b s w - normalizedScalar q b s v -
      coefficient q b s v * (w - v)| ≤ epsilon * |w - v| := by
  let f : ℝ → ℝ := fun t => normalizedScalar q b s t - normalizedScalar q b s v -
    coefficient q b s v * (t - v)
  have hd : ∀ t ∈ uIcc v w, HasDerivWithinAt f
      (coefficient q b s t - coefficient q b s v) (uIcc v w) t := by
    intro t ht
    have h := ((normalizedScalar_hasDerivAt hq hqUpper b hs t).sub_const
      (normalizedScalar q b s v)).sub
      (((hasDerivAt_id t).sub_const v).const_mul (coefficient q b s v))
    have h' := h.congr_of_eventuallyEq (f₁ := f)
      (Eventually.of_forall (fun y => rfl))
    simpa only [mul_one] using h'.hasDerivWithinAt
  have h := (convex_uIcc v w).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by simpa only [Real.norm_eq_abs] using hmod t ht) left_mem_uIcc right_mem_uIcc
  simpa only [f, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] using h

/-- Uniform weighted first-order remainder, with the modulus before every trial pair. -/
theorem thresholdMap_uniform_remainder {N : ℕ} {q : ℝ}
    (hq : 2 < q) (hqUpper : q < 4) (sigma : ℝ) (hs : 0 < sigma) (d M : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ V W : WeightedRadial N sigma,
      ‖V‖ ≤ M → ‖W‖ ≤ M → ‖W-V‖ < delta →
        ‖thresholdMap hq hqUpper sigma hs d W-thresholdMap hq hqUpper sigma hs d V-
          thresholdDerivativeMap hq hqUpper sigma hs d V (W-V)‖ ≤ epsilon*‖W-V‖ := by
  obtain ⟨delta, hd, hdelta⟩ := coefficient_uniform hq hqUpper (d/sigma) M he
  refine ⟨delta, hd, fun V W hV hW hWV => ?_⟩
  change ‖((thresholdMap hq hqUpper sigma hs d W : Space N →ᵇ ℝ) -
    (thresholdMap hq hqUpper sigma hs d V : Space N →ᵇ ℝ) -
    (thresholdDerivativeMap hq hqUpper sigma hs d V (W - V) : Space N →ᵇ ℝ))‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (mul_nonneg he.le (norm_nonneg _))).mpr
  intro x
  have hcoord : |(W : Space N →ᵇ ℝ) x - (V : Space N →ᵇ ℝ) x| ≤ ‖W - V‖ := by
    change |(W : Space N →ᵇ ℝ) x - (V : Space N →ᵇ ℝ) x| ≤
      ‖(W : Space N →ᵇ ℝ) - (V : Space N →ᵇ ℝ)‖
    simpa only [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply] using
      (W - V : Space N →ᵇ ℝ).norm_coe_le_norm x
  have hrem := normalizedScalar_remainder hq hqUpper (d/sigma) (inverseWeight_pos sigma x)
    (v := (V : Space N →ᵇ ℝ) x) (w := (W : Space N →ᵇ ℝ) x) (epsilon := epsilon) (fun t ht => by
      have hbetween := between_bounds (coordinate_mem V hV x) (coordinate_mem W hW x) ht
      exact (hdelta _ (inverseWeight_mem hs.le x) _ (coordinate_mem V hV x) t hbetween.1
        (hbetween.2.trans_lt (hcoord.trans_lt hWV))).le)
  change |normalizedScalar q (d/sigma) (inverseWeight sigma x) ((W : Space N →ᵇ ℝ) x) -
    normalizedScalar q (d/sigma) (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x) -
    coefficient q (d/sigma) (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x) *
      ((W : Space N →ᵇ ℝ) x - (V : Space N →ᵇ ℝ) x)| ≤ _
  exact hrem.trans (mul_le_mul_of_nonneg_left hcoord he.le)

/-- Actual Frechet differentiability in the inherited real weighted space. -/
theorem thresholdMap_hasFDerivAt {N : ℕ} {q : ℝ}
    (hq : 2 < q) (hqUpper : q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)
    (V : WeightedRadial N sigma) :
    HasFDerivAt (thresholdMap hq hqUpper sigma hs d)
      (thresholdDerivativeMap hq hqUpper sigma hs d V) V := by
  apply hasFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro epsilon he
  obtain ⟨delta, hd, hdelta⟩ := thresholdMap_uniform_remainder hq hqUpper sigma hs d (‖V‖ + 1) he
  filter_upwards [Metric.ball_mem_nhds V (lt_min hd zero_lt_one)] with W hW
  have hWV : ‖W - V‖ < min delta 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hW
  have hWM : ‖W‖ ≤ ‖V‖ + 1 := by
    have h : ‖W‖ ≤ ‖W - V‖ + ‖V‖ := by
      calc
        ‖W‖ = ‖(W - V) + V‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hWV.trans_le (min_le_right delta 1)]
  exact hdelta V W (by linarith) hWM (hWV.trans_le (min_le_left delta 1))

/-- Continuity of the actual derivative in bounded-operator norm. -/
theorem thresholdDerivativeMap_continuous {N : ℕ} {q : ℝ}
    (hq : 2 < q) (hqUpper : q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ) :
    Continuous (thresholdDerivativeMap (N := N) hq hqUpper sigma hs d) := by
  apply continuous_iff_continuousAt.mpr
  intro V
  apply Metric.tendsto_nhds.mpr
  intro epsilon he
  obtain ⟨delta, hd, hdelta⟩ := coefficient_uniform hq hqUpper (d/sigma) (‖V‖ + 1) (half_pos he)
  filter_upwards [Metric.ball_mem_nhds V (lt_min hd zero_lt_one)] with W hW
  have hWV : ‖W - V‖ < min delta 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hW
  have hWM : ‖W‖ ≤ ‖V‖ + 1 := by
    have h : ‖W‖ ≤ ‖W - V‖ + ‖V‖ := by
      calc
        ‖W‖ = ‖(W - V) + V‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hWV.trans_le (min_le_right delta 1)]
  have hcoeff : ‖derivativeMultiplier hq hqUpper sigma hs d W -
      derivativeMultiplier hq hqUpper sigma hs d V‖ ≤ epsilon / 2 := by
    change ‖((derivativeMultiplier hq hqUpper sigma hs d W : Space N →ᵇ ℝ) -
      (derivativeMultiplier hq hqUpper sigma hs d V : Space N →ᵇ ℝ))‖ ≤ _
    apply (BoundedContinuousFunction.norm_le (half_pos he).le).mpr
    intro x
    have hcoord : |(W : Space N →ᵇ ℝ) x - (V : Space N →ᵇ ℝ) x| ≤ ‖W - V‖ := by
      change |(W : Space N →ᵇ ℝ) x - (V : Space N →ᵇ ℝ) x| ≤
        ‖(W : Space N →ᵇ ℝ) - (V : Space N →ᵇ ℝ)‖
      simpa only [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply] using
        (W - V : Space N →ᵇ ℝ).norm_coe_le_norm x
    change |coefficient q (d/sigma) (inverseWeight sigma x) ((W : Space N →ᵇ ℝ) x) -
      coefficient q (d/sigma) (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x)| ≤ epsilon / 2
    exact (hdelta _ (inverseWeight_mem hs.le x) _ (coordinate_mem V (by linarith) x)
      _ (coordinate_mem W hWM x) (hcoord.trans_lt (hWV.trans_le (min_le_left delta 1)))).le
  rw [dist_eq_norm]
  change ‖radialMul (derivativeMultiplier hq hqUpper sigma hs d W) -
    radialMul (derivativeMultiplier hq hqUpper sigma hs d V)‖ < epsilon
  rw [radialMul_sub]
  exact (radialMul_norm_le _).trans_lt (hcoeff.trans_lt (by linarith))

/-- C1 on the full real weighted space, hence on the original real open ball. -/
theorem thresholdMap_contDiff_one {N : ℕ} {q : ℝ}
    (hq : 2 < q) (hqUpper : q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ) :
    ContDiff ℝ 1 (thresholdMap (N := N) hq hqUpper sigma hs d) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨thresholdDerivativeMap hq hqUpper sigma hs d,
    thresholdDerivativeMap_continuous hq hqUpper sigma hs d,
    thresholdMap_hasFDerivAt hq hqUpper sigma hs d⟩

end TfcTf000.P2NearNewtonNemytskii
end
end
