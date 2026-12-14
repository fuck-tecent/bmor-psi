import Conjectures.Tfc.Tf010.NearNewtonNemytskii
import Conjectures.Tfc.Tf010.NearNewtonNonlinearMap
import Conjectures.Tfc.Tf010.NearNewtonRieszMap
import Conjectures.Tfc.Tf010.P2NearNewtonScalar
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UniformSpace.HeineCantor

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Compactness of the original weighted radial Gamma convolution

F043 / TF008, weighted-map Section 4. The source smoothing proof applies
to any common density envelope d>N and strict output weight sigma+alpha<N.
The signed Nemytskii derivative already supplies such an input exponent.
All local equicontinuity and uniform weighted tails are derived from the
actual kernel. A finite Ascoli discretization yields total boundedness in
the literal weighted supremum norm. No compactness premise is inserted.
-/

noncomputable section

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
        w * |densityPotential N alpha (physical d H) x - densityPotential N alpha (physical d H) x0| := by
      exact add_le_add (mul_le_mul_of_nonneg_left hpc (abs_nonneg _)) le_rfl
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
end
end


section

/-!
# The actual compact-threshold Gamma map and its real derivative

F046 / TF009, kernel-map Sections3-4. This composes the literal signed
positive-part threshold with the original Gamma convolution. A separate
output density weight d>N is paid by the threshold map, independently of
sigma. Only alpha varies in the interval family. No compactness, inverse,
anchor or all-ground entry premise is inserted.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.P2NearNewtonNonlinearMap

open TfcTf000.NearNewtonSpace TfcTf000.P2NearNewtonScalar TfcTf000.P2NearNewtonNemytskii
open TfcTf000.NearNewtonRieszMap TfcTf000.NearNewtonRieszCompact TfcTf000.SmallSetInteraction
open TfcTf000.NearNewtonNonlinearMap (parameterRieszMap parameterRieszMap_continuous)

variable {N : ℕ} {q : ℝ} (hN : 1 ≤ N) (hq : 2 < q) (hqUpper : q < 4)
variable (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)

section FixedAlpha

variable {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
variable (hd : (N : ℝ) < d) (hσ : sigma + alpha ≤ (N : ℝ))

/-- Literal T_alpha(V)=I_alpha*F(V), for every signed real weighted trial. -/
def nonlinearMap (V : WeightedRadial N sigma) : WeightedRadial N sigma :=
  rieszMap (sigma := sigma) hN ha haN hd hσ (thresholdMap hq hqUpper sigma hs d V)

/-- The actual bounded real derivative, with the fixed physical threshold. -/
def nonlinearDerivative (V : WeightedRadial N sigma) :
    WeightedRadial N sigma →L[ℝ] WeightedRadial N sigma :=
  (rieszMap (sigma := sigma) hN ha haN hd hσ).comp
    (thresholdDerivativeMap hq hqUpper sigma hs d V)

theorem physical_nonlinearMap (V : WeightedRadial N sigma) :
    physical sigma (nonlinearMap hN hq hqUpper sigma hs d ha haN hd hσ V) =
      densityPotential N alpha (fun x => threshold q (physical sigma V x)) := by
  unfold nonlinearMap
  rw [physical_rieszMap]
  congr 1
  funext x
  exact physical_thresholdMap hq hqUpper sigma hs d V x

theorem physical_nonlinearDerivative (V Z : WeightedRadial N sigma) :
    physical sigma (nonlinearDerivative hN hq hqUpper sigma hs d ha haN hd hσ V Z) =
      densityPotential N alpha
        (fun x => thresholdDerivative q (physical sigma V x)*physical sigma Z x) := by
  change physical sigma (rieszMap (sigma := sigma) hN ha haN hd hσ
    (thresholdDerivativeMap hq hqUpper sigma hs d V Z)) = _
  rw [physical_rieszMap]
  congr 1
  funext x
  exact physical_thresholdDerivativeMap hq hqUpper sigma hs d V Z x

theorem nonlinearMap_hasFDerivAt (V : WeightedRadial N sigma) :
    HasFDerivAt (nonlinearMap hN hq hqUpper sigma hs d ha haN hd hσ)
      (nonlinearDerivative hN hq hqUpper sigma hs d ha haN hd hσ V) V := by
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := (thresholdMap_hasFDerivAt hq hqUpper sigma hs d V).isLittleOTVS
  have hmap := (rieszMap (sigma := sigma) hN ha haN hd hσ).isBigOTVS_comp
    (f := fun W : WeightedRadial N sigma =>
      thresholdMap hq hqUpper sigma hs d W - thresholdMap hq hqUpper sigma hs d V -
        thresholdDerivativeMap hq hqUpper sigma hs d V (W - V)) (l := 𝓝 V)
  exact (hmap.trans_isLittleOTVS hrem).congr_left (fun W => by
    simp only [Function.comp_def, nonlinearMap, nonlinearDerivative,
      ContinuousLinearMap.comp_apply, map_sub])

/-- C1 in the inherited real Banach norm, including every moving-threshold case. -/
theorem nonlinearMap_contDiff_one :
    ContDiff ℝ 1 (nonlinearMap hN hq hqUpper sigma hs d ha haN hd hσ) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨nonlinearDerivative hN hq hqUpper sigma hs d ha haN hd hσ, ?_,
    nonlinearMap_hasFDerivAt hN hq hqUpper sigma hs d ha haN hd hσ⟩
  change Continuous (fun V : WeightedRadial N sigma =>
    (rieszMap (sigma := sigma) hN ha haN hd hσ).comp
      (thresholdDerivativeMap hq hqUpper sigma hs d V))
  exact continuous_const.clm_comp (thresholdDerivativeMap_continuous hq hqUpper sigma hs d)

end FixedAlpha

/-- Genuine compactness follows from compact Gamma convolution composition. -/
theorem nonlinearDerivative_isCompactOperator {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha < (N : ℝ)) (V : WeightedRadial N sigma) :
    IsCompactOperator (nonlinearDerivative hN hq hqUpper sigma hs d ha haN hd hσ.le V) := by
  change IsCompactOperator ((rieszMap (sigma := sigma) hN ha haN hd hσ.le) ∘
    (thresholdDerivativeMap hq hqUpper sigma hs d V))
  exact (rieszMap_isCompactOperator hN ha haN hd hσ).comp_clm
    (thresholdDerivativeMap hq hqUpper sigma hs d V)

section ParameterWindow

variable {a c e b : ℝ} (ha : 0 < a) (hac : a < c) (heb : e < b)
variable (hbN : b < (N : ℝ)) (hd : (N : ℝ) < d) (hσ : sigma + b ≤ (N : ℝ))

/-- The interval family retains the same threshold and both weights. -/
def parameterNonlinearMap (alpha : Icc c e) (V : WeightedRadial N sigma) :
    WeightedRadial N sigma :=
  parameterRieszMap (sigma := sigma) hN ha hac heb hbN hd hσ alpha
    (thresholdMap hq hqUpper sigma hs d V)

def parameterNonlinearDerivative (alpha : Icc c e) (V : WeightedRadial N sigma) :
    WeightedRadial N sigma →L[ℝ] WeightedRadial N sigma :=
  (parameterRieszMap (sigma := sigma) hN ha hac heb hbN hd hσ alpha).comp
    (thresholdDerivativeMap hq hqUpper sigma hs d V)

theorem parameterNonlinearMap_joint_continuous (hce : c ≤ e) :
    Continuous (fun z : Icc c e × WeightedRadial N sigma =>
      parameterNonlinearMap hN hq hqUpper sigma hs d ha hac heb hbN hd hσ z.1 z.2) := by
  change Continuous (fun z : Icc c e × WeightedRadial N sigma =>
    parameterRieszMap (sigma := sigma) hN ha hac heb hbN hd hσ z.1
      (thresholdMap hq hqUpper sigma hs d z.2))
  exact ((parameterRieszMap_continuous hN ha hac hce heb hbN hd hσ).comp continuous_fst).clm_apply
    ((thresholdMap_contDiff_one hq hqUpper sigma hs d).continuous.comp continuous_snd)

theorem parameterNonlinearDerivative_joint_continuous (hce : c ≤ e) :
    Continuous (fun z : Icc c e × WeightedRadial N sigma =>
      parameterNonlinearDerivative hN hq hqUpper sigma hs d ha hac heb hbN hd hσ z.1 z.2) := by
  change Continuous (fun z : Icc c e × WeightedRadial N sigma =>
    (parameterRieszMap (sigma := sigma) hN ha hac heb hbN hd hσ z.1).comp
      (thresholdDerivativeMap hq hqUpper sigma hs d z.2))
  exact ((parameterRieszMap_continuous hN ha hac hce heb hbN hd hσ).comp continuous_fst).clm_comp
    ((thresholdDerivativeMap_continuous hq hqUpper sigma hs d).comp continuous_snd)

theorem parameterNonlinearMap_hasFDerivAt (alpha : Icc c e) (V : WeightedRadial N sigma) :
    HasFDerivAt (parameterNonlinearMap hN hq hqUpper sigma hs d ha hac heb hbN hd hσ alpha)
      (parameterNonlinearDerivative hN hq hqUpper sigma hs d ha hac heb hbN hd hσ alpha V) V := by
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := (thresholdMap_hasFDerivAt hq hqUpper sigma hs d V).isLittleOTVS
  have hmap := (parameterRieszMap (sigma := sigma) hN ha hac heb hbN hd hσ alpha).isBigOTVS_comp
    (f := fun W : WeightedRadial N sigma =>
      thresholdMap hq hqUpper sigma hs d W - thresholdMap hq hqUpper sigma hs d V -
        thresholdDerivativeMap hq hqUpper sigma hs d V (W - V)) (l := 𝓝 V)
  exact (hmap.trans_isLittleOTVS hrem).congr_left (fun W => by
    simp only [Function.comp_def, parameterNonlinearMap, parameterNonlinearDerivative,
      ContinuousLinearMap.comp_apply, map_sub])

end ParameterWindow

end TfcTf000.P2NearNewtonNonlinearMap
end
end
end
