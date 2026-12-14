import Conjectures.Erdos.P1017.CornerBase
import Conjectures.Erdos.P1017.Part046
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- MultipartiteCollisionEnvelope
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1017.MultipartiteModelValue
open MultipartiteComponentRealization CappedModel
local instance collisionLabelMeasurable : MeasurableSpace Label := ⊤
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem objective_le_split_add_missing_tail (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Label) (hq : Measurable q) (ha : 0 < anchor (μ := μ) q)
    (hmax : ∀ i, mass (μ := μ) q (.inl (some i)) ≤ anchor (μ := μ) q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = .inr () then 1 else 0) :
    objective W ≤ Benchmark.splitValue (anchor (μ := μ) q) +
      (1 - 2 * density W - (anchor (μ := μ) q) ^ 2) / 2 := by
  let a := anchor (μ := μ) q
  let T := dust (μ := μ) q + ∑' i, heads (μ := μ) q i
  let Q := ∑' i, (heads (μ := μ) q i) ^ 2
  have hnorm : 1 + T = 1 / a := by
    simpa only [T, add_assoc] using normalized_mass q hq ha
  have hmult : a * (1 + T) = 1 := by rw [hnorm, mul_one_div, div_self ha.ne']
  have hdensity : density W = a ^ 2 * (T + (T ^ 2 - Q) / 2) :=
    density_eq_own_profile W q hq ha hmax hsupport
  have hsquare : a ^ 2 * (1 + T) ^ 2 = 1 := by rw [← mul_pow, hmult]; norm_num
  have htail : a ^ 2 * Q = 1 - 2 * density W - a ^ 2 := by nlinarith
  have hcollision := MultipartiteCountableDual.value_le_split_add_square
    (heads (μ := μ) q) (heads_cube q ha hmax) (heads_summable q hq)
    (dust (μ := μ) q) (dust_nonneg q ha.le)
  have hM : 1 + (∑' i, heads (μ := μ) q i) + dust (μ := μ) q = 1 / a := by
    dsimp only [T] at hnorm
    linarith
  rw [hM] at hcollision
  have hscaled := mul_le_mul_of_nonneg_left hcollision (sq_nonneg a)
  have hvalue := objective_le_own_value W hW q hq ha hmax hsupport
  have hnormalize : a ^ 2 * ((1 / a) ^ 2 * Benchmark.splitValue (1 / (1 / a)) + Q / 2) =
      Benchmark.splitValue a + (a ^ 2 * Q) / 2 := by
    rw [one_div_one_div]
    have ha' : a ≠ 0 := ha.ne'
    field_simp
  change a ^ 2 * MultipartiteCountableDual.value (heads (μ := μ) q) (dust (μ := μ) q) ≤
    a ^ 2 * ((1 / a) ^ 2 * Benchmark.splitValue (1 / (1 / a)) + Q / 2) at hscaled
  rw [hnormalize, htail] at hscaled
  exact hvalue.trans hscaled
end Erdos1017.MultipartiteModelValue
namespace Erdos1017.MultipartiteClassMasses
open CappedModel MultipartiteComponentRealization
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
local instance collisionOptionMeasurable : MeasurableSpace (Option ι) := ⊤
local instance collisionLabelMeasurable : MeasurableSpace Label := ⊤
local instance collisionDecidableEq : DecidableEq ι := Classical.decEq ι
theorem objective_le_split_add_tail (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (i : ι) (hpos : 0 < classMass μ q i) (hmax : ∀ j, classMass μ q j ≤ classMass μ q i) :
    objective W ≤ Benchmark.splitValue (classMass μ q i) +
      (1 - 2 * density W - (classMass μ q i) ^ 2) / 2 := by
  obtain ⟨q', hq', hanchor, _, ha, hmax', hrel, _⟩ :=
    MultipartiteClassCoding.exists_anchored_coding q hq i hpos hmax
  have hs : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q' p.1 ≠ q' p.2 ∨ q' p.1 = .inr () then 1 else 0 := by
    filter_upwards [hsupport] with p hp
    by_cases he : q p.1 ≠ q p.2 ∨ q p.1 = none
    · have he' := (hrel p.1 p.2).mpr he
      simpa only [he, he', ↓reduceIte] using hp
    · have he' : ¬(q' p.1 ≠ q' p.2 ∨ q' p.1 = .inr ()) :=
        fun h => he ((hrel p.1 p.2).mp h)
      simpa only [he, he', ↓reduceIte] using hp
  have hb := MultipartiteModelValue.objective_le_split_add_missing_tail W hW q' hq' ha hmax' hs
  simpa only [anchor, mass, hanchor, classMass] using hb
end Erdos1017.MultipartiteClassMasses
end
end
-- FullForwardSelectorEnvelope
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.ForwardPeak
def selectorEnvelope (ell A : ℝ) : ℝ :=
  (2 - 3 * ell) * A ^ 2 + 2 * ell * Benchmark.splitValue A
theorem selectorEnvelope_eq_collision {A : ℝ} (hA : 0 < A) (ell : ℝ) :
    selectorEnvelope ell A =
      A ^ 2 * (2 - 3 * ell + 2 * ell * Selector.Collision.collisionCurve ((1 - A) / A)) := by
  rw [selectorEnvelope, ← Multipartite.collision_curve_normalization hA]
  ring
end Erdos1017.ForwardPeak
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem selector_envelope (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (i : S.I) (hpos : 0 < S.forwardClassMass q i)
    (hmax : ∀ j, S.forwardClassMass q j ≤ S.forwardClassMass q i) :
    2 * (c - m * d) + m ≤ ForwardPeak.selectorEnvelope (-m) (S.forwardClassMass q i) := by
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hs : ∀ᵐ p ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q),
      hq.endpoint.moment CappedColor.adjacency p =
        if S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none
        then 1 else 0 := hq.endpoint_collapsed_support hW hd hgap
  have hcost := MultipartiteClassMasses.objective_le_class_bound_sq hq.endpoint
    (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by filter_upwards [hs] with p hp; split_ifs at hp ⊢ <;> exact hp)
    (S.forwardClassMass q i) hmax
  have hcollision := MultipartiteClassMasses.objective_le_split_add_tail hq.endpoint
    (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by filter_upwards [hs] with p hp; split_ifs at hp ⊢ <;> exact hp) i hpos hmax
  change objective hq.endpoint ≤ Benchmark.splitValue (S.forwardClassMass q i) +
    (1 - 2 * density hq.endpoint - (S.forwardClassMass q i) ^ 2) / 2 at hcollision
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hfirst := mul_le_mul_of_nonneg_left hcost (show 0 ≤ 1 + m by linarith)
  have hsecond := mul_le_mul_of_nonneg_left hcollision (neg_nonneg.mpr hm.le)
  have hbudget := hq.endpoint_budget hW
  have henergy := hq.energy_nonnegative hW hd hgap
  unfold ForwardPeak.selectorEnvelope
  nlinarith
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem exists_original_forward_selector_envelope (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    0 < forwardPeakGap d c m ∧ ∃ i : S.I,
      0 < S.originalAtomMass i ∧
      ((∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.H) ∨
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.N)) ∧
      (∀ (r : Ω × Ω → ℝ), S.IsFullForwardFlow r →
        0 < S.forwardClassMass r i ∧
        ForwardPeak.massPeak (S.forwardClassMass r) = S.forwardClassMass r i ∧
        ForwardPeak.IsSeparatedPeak (S.forwardClassMass r) (forwardPeakGap d c m) i) ∧
      (∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i) ∧
      (2 * (c - m * d) + m + (-m) * (∑' k, (S.originalAtomMass k) ^ 2) ≤
        2 * (S.originalAtomMass i) ^ 2) ∧
      ((∑' k : {k : S.I // k ≠ i}, (S.originalAtomMass k.val) ^ 2) <
        (S.originalAtomMass i) ^ 2) ∧
      2 * (c - m * d) + m ≤ ForwardPeak.selectorEnvelope (-m) (S.originalAtomMass i) := by
  obtain ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, hmajority⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hret := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  change S.forwardClassMass q i = S.originalAtomMass i at hret
  have hmax (k : S.I) : S.forwardClassMass q k ≤ S.forwardClassMass q i := by
    by_cases hki : k = i
    · rw [hki]
    · have hsep := (hpeak q hq).2.2 k hki
      linarith
  have h := hq.selector_envelope hW hd hgap hell i (hpeak q hq).1 hmax
  rw [hret] at h
  exact ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, hmajority, h⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- ForwardSelectorQuarterBound
section
noncomputable section
open Set
namespace Erdos1017.ForwardPeak
theorem twice_split_sub_sq_le_quarter {A : ℝ} (hA : A ∈ Icc (0 : ℝ) (1 / 4)) :
    2 * Benchmark.splitValue A - A ^ 2 ≤ 1 / 32 := by
  by_cases hsmall : A ≤ 1 / 6
  · have hs := (Benchmark.splitValue_bounds ⟨hA.1, by linarith [hA.2]⟩).2
    have hsq : A ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by gcongr; exact hA.1
    nlinarith
  by_cases hmiddle : A ≤ 1 / 5
  · have hc := Benchmark.splitValue_on_cell 4 (r := A)
      (by constructor <;> norm_num <;> linarith)
    norm_num [Benchmark.splitPolynomial] at hc
    have hp := mul_nonneg (sub_nonneg.mpr hmiddle)
      (show 0 ≤ 24 - 52 * (A + 1 / 5) by linarith)
    nlinarith
  · have hc := Benchmark.splitValue_on_cell 3 (r := A)
      (by constructor <;> norm_num <;> linarith [hA.2])
    norm_num [Benchmark.splitPolynomial] at hc
    have hp := mul_nonneg (sub_nonneg.mpr hA.2)
      (show 0 ≤ 20 - 38 * (A + 1 / 4) by linarith [hA.2])
    nlinarith
theorem selectorEnvelope_le_quarter {ell A : ℝ}
    (hell : ell ∈ Icc (0 : ℝ) 1) (hA : A ∈ Icc (0 : ℝ) (1 / 4)) :
    selectorEnvelope ell A ≤ (4 - 3 * ell) / 32 := by
  have hsq : A ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by gcongr; exact hA.1; exact hA.2
  have hfirst := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * (1 - ell) by linarith [hell.2])
  have hsecond := mul_le_mul_of_nonneg_left (twice_split_sub_sq_le_quarter hA) hell.1
  unfold selectorEnvelope
  nlinarith
end Erdos1017.ForwardPeak
namespace Erdos1017.LowerE2Scalar
theorem quarter_gap_identity {q : ℝ} (hq : 0 ≤ q) :
    (gapFloor q - (4 - 3 * multiplier q) / 32) *
      (32 * denominator q * (q + 2)) = 25 * q ^ 3 + 29 * q ^ 2 + 11 * q - 2 := by
  have hR := (denominator_pos hq).ne'
  have hq2 : q + 2 ≠ 0 := by linarith
  unfold gapFloor multiplier
  field_simp
  unfold denominator
  ring
theorem quarter_gap_pos {q : ℝ} (hq : 2 / 15 ≤ q) :
    (4 - 3 * multiplier q) / 32 < gapFloor q := by
  have hq0 : 0 ≤ q := by linarith
  have hpoly : 0 < 25 * q ^ 3 + 29 * q ^ 2 + 11 * q - 2 := by
    have h2 : (2 / 15 : ℝ) ^ 2 ≤ q ^ 2 := by gcongr
    have h3 : (2 / 15 : ℝ) ^ 3 ≤ q ^ 3 := by gcongr
    nlinarith
  rw [← quarter_gap_identity hq0] at hpoly
  have hden : 0 < 32 * denominator q * (q + 2) := by
    have hR := denominator_pos hq0
    have hq2 : 0 < q + 2 := by linarith
    positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hden).mp hpoly)
end Erdos1017.LowerE2Scalar
end
end
-- E2PrivateCurvatureCertificates
section
noncomputable section
namespace Erdos1017.E2PrivateCurvature
open LowerE2Scalar
def derivativeFactor (q : ℝ) : ℝ := 1 - 3 * q ^ 2 - 7 * q ^ 3
def curvature (q : ℝ) : ℝ :=
  32 * denominator q ^ 3 / (9 * (q + 2) ^ 3 * derivativeFactor q)
def curvatureMargin (q : ℝ) : ℝ :=
  400 - 24 * q - 5772 * q ^ 2 - 17234 * q ^ 3 -
    10308 * q ^ 4 - 3102 * q ^ 5 - 410 * q ^ 6
def effectiveCurvature (q ν z : ℝ) : ℝ :=
  curvature q * ν / (ν + curvature q * (z - missingMass q) ^ 2)
def singleSourceEnvelope (z : ℝ) : ℝ :=
  12 * z * (z - 7 / 20) / (1 + 6 * (z - 1 / 4) ^ 2)
theorem derivativeFactor_pos {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 5)) :
    0 < derivativeFactor q := by
  have h2 : q ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
    gcongr
    · exact hq.1
    · exact hq.2
  have h3 : q ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := by
    gcongr
    · exact hq.1
    · exact hq.2
  unfold derivativeFactor
  norm_num at h2 h3
  linarith
theorem multiplier_hasDerivAt {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt multiplier (-4 / (q + 2) ^ 2) q := by
  have hi := hasDerivAt_id q
  have hq2 : 2 + q ≠ 0 := by linarith
  convert ((hasDerivAt_const q (2 : ℝ)).sub hi).div (hi.const_add 2) hq2 using 1
  · rfl
  · dsimp
    field_simp
    ring
theorem missingMass_hasDerivAt {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt missingMass
      (-9 * (q + 2) * derivativeFactor q / (4 * denominator q ^ 3)) q := by
  have hi := hasDerivAt_id q
  have hN := ((hi.add_const 2).pow 2).mul
    (((hasDerivAt_const q (1 : ℝ)).add (hi.const_mul 4)).add ((hi.pow 2).const_mul 13))
  have hbase := ((hasDerivAt_const q (1 : ℝ)).add (hi.const_mul 7)).add (hi.pow 2)
  have hD := (hbase.pow 2).const_mul 8
  have hR := ne_of_gt (denominator_pos hq)
  convert hN.div hD (mul_ne_zero (by norm_num) (pow_ne_zero 2 hR)) using 1
  · rfl
  · dsimp [denominator, derivativeFactor] at *
    field_simp
    ring
theorem curvature_eq_deriv_ratio {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 5)) :
    curvature q = 2 * deriv multiplier q / deriv missingMass q := by
  rw [(multiplier_hasDerivAt hq.1).deriv, (missingMass_hasDerivAt hq.1).deriv]
  have hR := ne_of_gt (denominator_pos hq.1)
  have hF := ne_of_gt (derivativeFactor_pos hq)
  have hq2 : q + 2 ≠ 0 := by linarith [hq.1]
  unfold curvature
  field_simp
  ring
theorem curvature_margin_identity (q : ℝ) :
    6 * (9 * (q + 2) ^ 3 * derivativeFactor q) - 32 * denominator q ^ 3 =
      curvatureMargin q := by
  unfold denominator derivativeFactor curvatureMargin
  ring
theorem curvature_pos_lt_six {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 5)) :
    0 < curvature q ∧ curvature q < 6 := by
  have hR := denominator_pos hq.1
  have hF := derivativeFactor_pos hq
  have hq2 : 0 < q + 2 := by linarith [hq.1]
  have hD : 0 < 9 * (q + 2) ^ 3 * derivativeFactor q := by positivity
  have hmargin : 0 < curvatureMargin q := by
    have hlo : curvatureMargin (1 / 5) ≤ curvatureMargin q := by
      unfold curvatureMargin
      gcongr <;> first | exact hq.1 | exact hq.2
    have hend : curvatureMargin (1 / 5) = (27926 / 3125 : ℝ) := by
      norm_num [curvatureMargin]
    rw [hend] at hlo
    linarith
  constructor
  · exact div_pos (by positivity) hD
  · apply (div_lt_iff₀ hD).mpr
    rw [← curvature_margin_identity] at hmargin
    linarith
theorem curvature_one_fifth : curvature (1 / 5) = (7263392 / 1233837 : ℝ) := by
  norm_num [curvature, denominator, derivativeFactor]
theorem missingMass_lt_quarter {q : ℝ}
    (hq : q ∈ Set.Icc (187 / 1000 : ℝ) (1 / 5)) : missingMass q < 1 / 4 := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have h2 : (187 / 1000 : ℝ) ^ 2 ≤ q ^ 2 := by
    gcongr
    exact hq.1
  have h3 : q ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := by
    gcongr
    exact hq.2
  have h4 : q ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := by
    gcongr
    exact hq.2
  have hpoly : 0 < -2 + 8 * q + 33 * q ^ 2 - 28 * q ^ 3 - 11 * q ^ 4 := by
    norm_num at h2 h3 h4
    linarith [hq.1]
  apply (div_lt_iff₀ (by positivity : 0 < 8 * denominator q ^ 2)).mpr
  change (q + 2) ^ 2 * (1 + 4 * q + 13 * q ^ 2) < _
  unfold denominator
  nlinarith [hpoly]
theorem multiplier_ge_nine_elevenths {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 5)) : (9 / 11 : ℝ) ≤ multiplier q := by
  have hq2 : 0 < 2 + q := by linarith [hq.1]
  apply (le_div_iff₀ hq2).mpr
  linarith [hq.2]
theorem singleSourceEnvelope_gap (z : ℝ) :
    (882 / 1163 - singleSourceEnvelope z) * (1 + 6 * (z - 1 / 4) ^ 2) =
      (21 / 40 - z) * (8664 * z + 2310) / 1163 := by
  have hD : 1 + 6 * (z - 1 / 4) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  unfold singleSourceEnvelope
  field_simp
  ring
theorem singleSourceEnvelope_le {z : ℝ} (hz : z ∈ Set.Icc (7 / 20 : ℝ) (21 / 40)) :
    singleSourceEnvelope z ≤ 882 / 1163 := by
  have hD : 0 < 1 + 6 * (z - 1 / 4) ^ 2 := by positivity
  have hgap : 0 ≤ (21 / 40 - z) * (8664 * z + 2310) / 1163 := by
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (sub_nonneg.mpr hz.2) (by linarith [hz.1])
  rw [← singleSourceEnvelope_gap] at hgap
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hD).mp hgap)
theorem effectiveCurvature_pos_le {q ν z : ℝ}
    (hq : q ∈ Set.Icc (187 / 1000 : ℝ) (1 / 5))
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hz : z ∈ Set.Icc (7 / 20 : ℝ) (21 / 40)) :
    0 < effectiveCurvature q ν z ∧
      effectiveCurvature q ν z ≤ 6 / (1 + 6 * (z - 1 / 4) ^ 2) := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hC := curvature_pos_lt_six (show q ∈ Set.Icc (0 : ℝ) (1 / 5) from ⟨hq0, hq.2⟩)
  have hCpos := hC.1
  have hνpos := hν.1
  have hh := missingMass_lt_quarter hq
  have hD : 0 < ν + curvature q * (z - missingMass q) ^ 2 := by positivity
  have hB : 0 < 1 + 6 * (z - 1 / 4) ^ 2 := by positivity
  have hsq : (z - 1 / 4) ^ 2 ≤ (z - missingMass q) ^ 2 := by
    gcongr
    linarith [hz.1]
  have hνsq : ν * (z - 1 / 4) ^ 2 ≤ (z - missingMass q) ^ 2 :=
    (mul_le_mul_of_nonneg_right hν.2 (sq_nonneg _)).trans (by simpa using hsq)
  constructor
  · exact div_pos (mul_pos hC.1 hν.1) hD
  · apply (div_le_div_iff₀ hD hB).mpr
    have hfirst := mul_le_mul_of_nonneg_right hC.2.le hν.1.le
    have hsecond := mul_le_mul_of_nonneg_left hνsq hC.1.le
    nlinarith
theorem single_source_contradiction {q ν z A k E D : ℝ}
    (hq : q ∈ Set.Icc (187 / 1000 : ℝ) (1 / 5))
    (hz : z ∈ Set.Icc (7 / 20 : ℝ) (21 / 40))
    (hA : 0 ≤ A) (hk : 0 < k) (hkz : k ≤ z - 7 / 20) (hAk : A + k ≤ z)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1)
    (hstar : multiplier q * k < E) (hdegree : D ≤ k * (A + k))
    (hschur : E ≤ 2 * effectiveCurvature q ν z * k * D) : False := by
  have hC := effectiveCurvature_pos_le hq hν hz
  have hCpos := hC.1
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hell := multiplier_ge_nine_elevenths
    (show q ∈ Set.Icc (0 : ℝ) (1 / 5) from ⟨hq0, hq.2⟩)
  have hupper : E ≤ (2 * effectiveCurvature q ν z * k * (A + k)) * k := by
    calc
      E ≤ 2 * effectiveCurvature q ν z * k * D := hschur
      _ ≤ 2 * effectiveCurvature q ν z * k * (k * (A + k)) :=
        mul_le_mul_of_nonneg_left hdegree (by positivity)
      _ = _ := by ring
  have hellupper : multiplier q < 2 * effectiveCurvature q ν z * k * (A + k) :=
    (mul_lt_mul_iff_of_pos_right hk).mp (hstar.trans_le hupper)
  have hprod : k * (A + k) ≤ (z - 7 / 20) * z :=
    mul_le_mul hkz hAk (by positivity) (by linarith [hkz, hk])
  have hbound : 2 * effectiveCurvature q ν z * k * (A + k) ≤ singleSourceEnvelope z := by
    calc
      _ = (2 * effectiveCurvature q ν z) * (k * (A + k)) := by ring
      _ ≤ (2 * (6 / (1 + 6 * (z - 1 / 4) ^ 2))) * ((z - 7 / 20) * z) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hC.2 (by norm_num)
        · exact hprod
        · positivity
        · positivity
      _ = _ := by
        unfold singleSourceEnvelope
        ring
  have hfinal := singleSourceEnvelope_le hz
  have hgap : (882 / 1163 : ℝ) < 9 / 11 := by norm_num
  linarith
end Erdos1017.E2PrivateCurvature
end
end
-- BenchmarkE2Curvature
section
noncomputable section
open Filter Set
open scoped Topology
namespace Erdos1017.Benchmark
open LowerE2Scalar
def e2ContactDensity (q : ℝ) : ℝ := (1 - missingMass q) / 2
def e2ContactParameter (d : ℝ) : ℝ := 3 * twoHeadInverse (1 / 2 - d) - 2
private theorem contDiffAt_inverse_of_left_inverse {f g : ℝ → ℝ} {a r : ℝ}
    (hf : ContDiffAt ℝ 2 f a) (hf1 : HasDerivAt f r a) (hr : r ≠ 0)
    (hleft : ∀ᶠ x in nhds a, g (f x) = x) : ContDiffAt ℝ 2 g (f a) := by
  have hstrict := hf.hasStrictFDerivAt' (hf1.hasFDerivAt_equiv hr) (by norm_num)
  have heq := hstrict.localInverse_unique hleft
  have hc := hf.to_localInverse (hf1.hasFDerivAt_equiv hr) (by norm_num)
  exact hc.congr_of_eventuallyEq heq
theorem e2_density_mem {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    e2ContactDensity q ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
  have he := e2_q_density_mem hq
  constructor <;> dsimp only [e2ContactDensity] <;>
    linarith [he.1, he.2, tenth_lt_epsilonC]
theorem e2ContactParameter_e2ContactDensity {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) (1 / 4)) : e2ContactParameter (e2ContactDensity q) = q := by
  have he : 1 / 2 - e2ContactDensity q = missingMass q / 2 := by
    unfold e2ContactDensity
    ring
  unfold e2ContactParameter
  rw [he, twoHeadInverse_e2_q_of_lt_quarter hq]
  ring
private theorem e2ContactDensity_hasDerivAt {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt e2ContactDensity (-deriv missingMass q / 2) q := by
  have hh := (E2PrivateCurvature.missingMass_hasDerivAt hq).differentiableAt.hasDerivAt
  convert ((hasDerivAt_const q (1 : ℝ)).sub hh).div_const 2 using 1
  · rfl
  · ring
private theorem e2ContactDensity_deriv_pos {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    0 < deriv e2ContactDensity q := by
  rw [(e2ContactDensity_hasDerivAt hq.1.le).deriv,
    (E2PrivateCurvature.missingMass_hasDerivAt hq.1.le).deriv]
  have hR := denominator_pos hq.1.le
  have hF := E2PrivateCurvature.derivativeFactor_pos ⟨hq.1.le, hq.2⟩
  have hq2 : 0 < q + 2 := by linarith [hq.1]
  have hneg : -9 * (q + 2) * E2PrivateCurvature.derivativeFactor q /
      (4 * denominator q ^ 3) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  linarith
private theorem e2ContactDensity_contDiffAt {q : ℝ} (hq : 0 ≤ q) :
    ContDiffAt ℝ 2 e2ContactDensity q := by
  have hR := ne_of_gt (denominator_pos hq)
  have hh : ContDiffAt ℝ 2 missingMass q := by
    unfold missingMass
    apply ContDiffAt.div
    · fun_prop
    · unfold denominator
      fun_prop
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hR)
  exact (contDiffAt_const.sub hh).div_const 2
theorem e2ContactParameter_contDiffAt {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    ContDiffAt ℝ 2 e2ContactParameter (e2ContactDensity q) := by
  have hf := e2ContactDensity_contDiffAt hq.1.le
  have hf1 := (e2ContactDensity_hasDerivAt hq.1.le).differentiableAt.hasDerivAt
  have hne := ne_of_gt (e2ContactDensity_deriv_pos hq)
  apply contDiffAt_inverse_of_left_inverse hf hf1 hne
  filter_upwards [Ioo_mem_nhds hq.1 (by linarith [hq.2] : q < 1 / 4)] with x hx
  exact e2ContactParameter_e2ContactDensity hx
theorem e2ContactParameter_hasDerivAt {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    HasDerivAt e2ContactParameter (deriv e2ContactDensity q)⁻¹ (e2ContactDensity q) := by
  have hg := (e2ContactParameter_contDiffAt hq).differentiableAt (by norm_num)
  have hf := (e2ContactDensity_hasDerivAt hq.1.le).differentiableAt.hasDerivAt
  have hcomp := hg.hasDerivAt.comp q hf
  have hleft : ∀ᶠ x in nhds q, e2ContactParameter (e2ContactDensity x) = x := by
    filter_upwards [Ioo_mem_nhds hq.1 (by linarith [hq.2] : q < 1 / 4)] with x hx
    exact e2ContactParameter_e2ContactDensity hx
  have hleft' : (e2ContactParameter ∘ e2ContactDensity) =ᶠ[nhds q] (fun x : ℝ => x) := hleft
  have hid : HasDerivAt (fun x : ℝ => x)
      (deriv e2ContactParameter (e2ContactDensity q) * deriv e2ContactDensity q) q :=
    hcomp.congr_of_eventuallyEq hleft'.symm
  have hprod := hid.unique (hasDerivAt_id q)
  have hratio : deriv e2ContactParameter (e2ContactDensity q) =
      (deriv e2ContactDensity q)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff (ne_of_gt (e2ContactDensity_deriv_pos hq))).mpr hprod
  simpa only [hratio] using hg.hasDerivAt
theorem twoHeadInverse_contDiffAt_e2_q {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    ContDiffAt ℝ 2 twoHeadInverse (missingMass q / 2) := by
  have harg : 1 / 2 - missingMass q / 2 = e2ContactDensity q := by
    unfold e2ContactDensity
    ring
  have hg : ContDiffAt ℝ 2 e2ContactParameter (1 / 2 - missingMass q / 2) :=
    harg.symm ▸ e2ContactParameter_contDiffAt hq
  have hinner : ContDiffAt ℝ 2 (fun e => e2ContactParameter (1 / 2 - e))
      (missingMass q / 2) := hg.comp (missingMass q / 2) (by fun_prop)
  have hc : ContDiffAt ℝ 2 (fun e => (e2ContactParameter (1 / 2 - e) + 2) / 3)
      (missingMass q / 2) := (hinner.add contDiffAt_const).div_const 3
  convert hc using 1
  funext e
  unfold e2ContactParameter
  have he : 1 / 2 - (1 / 2 - e) = e := by ring
  rw [he]
  ring
private theorem twoHeadValue_contDiffAt {z : ℝ} (hz : 2 / 3 ≤ z) :
    ContDiffAt ℝ 2 twoHeadValue z := by
  have hR := ne_of_gt (twoHeadDenominator_pos hz)
  have hdensity : ContDiffAt ℝ 2 twoHeadDensity z := by
    unfold twoHeadDensity
    apply ContDiffAt.div
    · fun_prop
    · unfold twoHeadDenominator
      fun_prop
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hR)
  change ContDiffAt ℝ 2 (fun w => twoHeadDensity w +
    (3 * w - 2) ^ 2 * (1 - w) * (3 * w - 1) / (24 * twoHeadDenominator w ^ 2)) z
  apply hdensity.add
  apply ContDiffAt.div
  · fun_prop
  · unfold twoHeadDenominator
    fun_prop
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hR)
private theorem strict_twoHead_eventually {d : ℝ}
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (he : epsilonC < 1 / 2 - d)
    (hactive : mixedCurve (1 / 2 - d) < twoHeadCurve (1 / 2 - d)) :
    ∀ᶠ x in nhds d, x ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧ epsilonC < 1 / 2 - x ∧
      mixedCurve (1 / 2 - x) < twoHeadCurve (1 / 2 - x) := by
  have he0 : 0 < 1 / 2 - d := by linarith [hd.2]
  have hehi : 1 / 2 - d < 1 / 4 := by linarith [hd.1]
  have hm := (mixedCurve_continuousOn (1 / 2 - d) ⟨he0.le, hehi.le⟩).continuousAt
    (Icc_mem_nhds he0 hehi)
  have ht := (twoHeadCurve_continuousOn (1 / 2 - d) ⟨he0.le, hehi.le⟩).continuousAt
    (Icc_mem_nhds he0 hehi)
  have hmc : ContinuousAt (fun x : ℝ => mixedCurve (1 / 2 - x)) d := hm.comp (by fun_prop)
  have htc : ContinuousAt (fun x : ℝ => twoHeadCurve (1 / 2 - x)) d := ht.comp (by fun_prop)
  have hec : ContinuousAt (fun x : ℝ => 1 / 2 - x) d := by fun_prop
  have hnearE : ∀ᶠ x in nhds d, epsilonC < 1 / 2 - x :=
    hec.eventually (eventually_gt_nhds he)
  filter_upwards [Ioo_mem_nhds hd.1 hd.2, hnearE, hmc.eventually_lt htc hactive]
    with x hx hxe hxa
  exact ⟨hx, hxe, hxa⟩
private theorem benchmark_twoHead_eventually {d : ℝ}
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (he : epsilonC < 1 / 2 - d)
    (hactive : mixedCurve (1 / 2 - d) < twoHeadCurve (1 / 2 - d)) :
    benchmark =ᶠ[nhds d] (fun x => twoHeadValue (twoHeadInverse (1 / 2 - x))) := by
  filter_upwards [strict_twoHead_eventually hd he hactive] with x hx
  have he0 : 1 / 2 - x ≠ 0 := by linarith [hx.1.2]
  rw [show benchmark x = max (mixedCurve (1 / 2 - x)) (twoHeadCurve (1 / 2 - x)) by
    simp only [benchmark, not_le.mpr hx.1.1, ite_false, hx.1.2, ite_true],
    max_eq_right hx.2.2.le]
  simp only [twoHeadCurve, he0, ite_false, not_le.mpr hx.2.1]
private theorem benchmark_twoHead_hasDerivAt_of_strict {d : ℝ}
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (he : epsilonC < 1 / 2 - d)
    (hactive : mixedCurve (1 / 2 - d) < twoHeadCurve (1 / 2 - d)) :
    HasDerivAt benchmark
      (-((4 - 3 * twoHeadInverse (1 / 2 - d)) / (3 * twoHeadInverse (1 / 2 - d)))) d := by
  have hs := twoHeadStationary_hasDerivAt ⟨he, by linarith [hd.1]⟩
  have hf : HasDerivAt (fun x => twoHeadValue (twoHeadInverse (1 / 2 - x)))
      (-((4 - 3 * twoHeadInverse (1 / 2 - d)) / (3 * twoHeadInverse (1 / 2 - d)))) d := by
    convert hs.comp d ((hasDerivAt_const d (1 / 2 : ℝ)).sub (hasDerivAt_id d)) using 1
    · rfl
    · ring
  exact hf.congr_of_eventuallyEq (benchmark_twoHead_eventually hd he hactive)
theorem benchmark_contDiffAt_e2_q {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    ContDiffAt ℝ 2 benchmark (e2ContactDensity q) := by
  have he := e2_q_density_mem hq
  have hd := e2_density_mem hq
  have harg : 1 / 2 - e2ContactDensity q = missingMass q / 2 := by
    unfold e2ContactDensity
    ring
  have hInv : ContDiffAt ℝ 2 twoHeadInverse (1 / 2 - e2ContactDensity q) := by
    simpa only [harg] using twoHeadInverse_contDiffAt_e2_q hq
  have hinner : ContDiffAt ℝ 2 (fun x => twoHeadInverse (1 / 2 - x)) (e2ContactDensity q) :=
    hInv.comp (e2ContactDensity q) (by fun_prop)
  have hi := (twoHeadInverse_spec ⟨he.1.le, he.2.le⟩).1.1
  have hv : ContDiffAt ℝ 2 twoHeadValue (twoHeadInverse (1 / 2 - e2ContactDensity q)) := by
    rw [harg]
    exact twoHeadValue_contDiffAt hi
  have hc := hv.comp (e2ContactDensity q) hinner
  apply hc.congr_of_eventuallyEq
  apply benchmark_twoHead_eventually hd
  · simpa only [harg] using he.1
  · simpa only [harg] using mixedCurve_lt_twoHeadCurve_e2_q hq
theorem benchmark_hasDerivAt_e2_q {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    HasDerivAt benchmark (-multiplier q) (e2ContactDensity q) := by
  have he := e2_q_density_mem hq
  have harg : 1 / 2 - e2ContactDensity q = missingMass q / 2 := by
    unfold e2ContactDensity
    ring
  have hfirst := benchmark_twoHead_hasDerivAt_of_strict (e2_density_mem hq)
    (by simpa only [harg] using he.1)
    (by simpa only [harg] using mixedCurve_lt_twoHeadCurve_e2_q hq)
  convert hfirst using 1
  rw [harg, twoHeadInverse_e2_q hq]
  have hq2 : q + 2 ≠ 0 := by linarith [hq.1]
  have h2q : 2 + q ≠ 0 := by linarith [hq.1]
  unfold multiplier
  field_simp
  ring
theorem benchmark_second_deriv_e2_q {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    deriv (deriv benchmark) (e2ContactDensity q) = E2PrivateCurvature.curvature q := by
  have he := e2_q_density_mem hq
  have harg : 1 / 2 - e2ContactDensity q = missingMass q / 2 := by
    unfold e2ContactDensity
    ring
  have hnear := strict_twoHead_eventually (e2_density_mem hq)
    (by simpa only [harg] using he.1)
    (by simpa only [harg] using mixedCurve_lt_twoHeadCurve_e2_q hq)
  have hderiv : deriv benchmark =ᶠ[nhds (e2ContactDensity q)]
      (fun x => -multiplier (e2ContactParameter x)) := by
    filter_upwards [hnear] with x hx
    rw [(benchmark_twoHead_hasDerivAt_of_strict hx.1 hx.2.1 hx.2.2).deriv]
    have hix := twoHeadInverse_spec ⟨hx.2.1.le, by linarith [hx.1.1]⟩
    have hiz : twoHeadInverse (1 / 2 - x) ≠ 0 := by linarith [hix.1.1]
    unfold multiplier e2ContactParameter
    field_simp
    ring
  have hQ0 := e2ContactParameter_e2ContactDensity
    (show q ∈ Ioo (0 : ℝ) (1 / 4) from ⟨hq.1, by linarith [hq.2]⟩)
  have houter := (E2PrivateCurvature.multiplier_hasDerivAt hq.1.le).neg
  have hcomposed := houter.comp_of_eq (e2ContactDensity q)
    (e2ContactParameter_hasDerivAt hq) hQ0.symm
  have hsecond := (hcomposed.congr_of_eventuallyEq hderiv).deriv
  rw [hsecond, (e2ContactDensity_hasDerivAt hq.1.le).deriv,
    (E2PrivateCurvature.missingMass_hasDerivAt hq.1.le).deriv]
  have hR := ne_of_gt (denominator_pos hq.1.le)
  have hF := ne_of_gt (E2PrivateCurvature.derivativeFactor_pos ⟨hq.1.le, hq.2⟩)
  have hq2 : q + 2 ≠ 0 := by linarith [hq.1]
  unfold E2PrivateCurvature.curvature
  field_simp
  ring
end Erdos1017.Benchmark
end
end
-- FullE2ContactCurvature
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.e2_contact_curvature
    {d c m q : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    m = -LowerE2Scalar.multiplier q ∧
      ∀ f : Lp ℝ 2 μ, f ∈ KernelOperator.boundedL2Submodule μ →
        (∫ x, f x ∂μ) = 0 →
        ⟪shiftedOperator W m f, f⟫ ≤ E2PrivateCurvature.curvature q *
          ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ ^ 2 := by
  have hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  have hstructure := hW.strict_gap_structure hd hgap
  have hWdq : density W = (1 - LowerE2Scalar.missingMass q) / 2 := hW.density_eq.trans hdq
  have hB : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) (density W) := by
    rw [hWdq]
    exact Benchmark.benchmark_hasDerivAt_e2_q hq
  have hC2 : ContDiffAt ℝ 2 benchmark (density W) := by
    rw [hWdq]
    exact Benchmark.benchmark_contDiffAt_e2_q hq
  have hm := full_stationary_multiplier_eq_benchmark_deriv W hW.full hglobal hB
    m _ hW.stationary hstructure.nonconstant_degree
  refine ⟨hm, ?_⟩
  intro f hf hmean
  have hcurvature := full_stationary_benchmark_curvature W hW.full hglobal hC2
    m _ hW.stationary hstructure.nonconstant_degree f hf hmean
  have hsecond := Benchmark.benchmark_second_deriv_e2_q hq
  change deriv (deriv benchmark) ((1 - LowerE2Scalar.missingMass q) / 2) =
    E2PrivateCurvature.curvature q at hsecond
  rwa [hWdq, hsecond] at hcurvature
theorem FullStationaryClass.e2_contact_curvature_le_six
    {d c m q : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hmean : (∫ x, f x ∂μ) = 0) :
    ⟪shiftedOperator W m f, f⟫ ≤
      6 * ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ ^ 2 := by
  have hcurvature := (hW.e2_contact_curvature hq hdq hgap hglobal).2 f hf hmean
  have hcap := (E2PrivateCurvature.curvature_pos_lt_six ⟨hq.1.le, hq.2⟩).2
  exact hcurvature.trans (mul_le_mul_of_nonneg_right hcap.le (sq_nonneg _))
end Erdos1017.CappedModel
end
end
-- FullForwardQuarterFloor
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m q : ℝ}
theorem FullStationaryClass.e2_gamma_floor (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    m = -LowerE2Scalar.multiplier q ∧ -m ∈ Ioo (0 : ℝ) 1 ∧
      LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m := by
  have hm := (hW.e2_contact_curvature hq hdq hgap hglobal).1
  have hbounds : LowerE2Scalar.multiplier q ∈ Ioo (0 : ℝ) 1 := by
    have hden : 0 < 2 + q := by linarith [hq.1]
    constructor
    · exact div_pos (by linarith [hq.2]) hden
    · exact (div_lt_one hden).mpr (by linarith [hq.1])
  refine ⟨hm, by simpa only [hm, neg_neg] using hbounds, ?_⟩
  have hB : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3) := by
    rw [hdq]
    exact Benchmark.benchmark_e2_q hq
  rw [LowerE2Scalar.gapFloor_eq_twoHeadValue hq.1.le, hm, hdq]
  rw [hB] at hgap
  nlinarith
theorem FullStationaryClass.e2_selector_quarter_floor (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (2 / 15 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    {A : ℝ} (hA : 0 ≤ A)
    (henvelope : 2 * (c - m * d) + m ≤ ForwardPeak.selectorEnvelope (-m) A) :
    1 / 4 < A := by
  obtain ⟨hm, hell, hfloor⟩ := hW.e2_gamma_floor ⟨by linarith [hq.1], hq.2⟩ hdq hgap hglobal
  by_contra h
  have hbound := ForwardPeak.selectorEnvelope_le_quarter ⟨hell.1.le, hell.2.le⟩
    ⟨hA, le_of_not_gt h⟩
  have hstrict := LowerE2Scalar.quarter_gap_pos hq.1
  rw [hm] at hfloor
  rw [hm, neg_neg] at henvelope
  rw [hm, neg_neg] at hbound
  linarith
theorem SelectedHighLowStructure.exists_original_forward_quarter_peak
    (S : SelectedHighLowStructure W m) (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (2 / 15 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    0 < forwardPeakGap d c m ∧ ∃ i : S.I,
      1 / 4 < S.originalAtomMass i ∧
      ((∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.H) ∨
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.N)) ∧
      (∀ (r : Ω × Ω → ℝ), S.IsFullForwardFlow r →
        0 < S.forwardClassMass r i ∧
        ForwardPeak.massPeak (S.forwardClassMass r) = S.forwardClassMass r i ∧
        ForwardPeak.IsSeparatedPeak (S.forwardClassMass r) (forwardPeakGap d c m) i) ∧
      (∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i) ∧
      (2 * (c - m * d) + m + (-m) * (∑' k, (S.originalAtomMass k) ^ 2) ≤
        2 * (S.originalAtomMass i) ^ 2) ∧
      ((∑' k : {k : S.I // k ≠ i}, (S.originalAtomMass k.val) ^ 2) <
        (S.originalAtomMass i) ^ 2) ∧
      2 * (c - m * d) + m ≤ ForwardPeak.selectorEnvelope (-m) (S.originalAtomMass i) := by
  have hq' : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨by linarith [hq.1], hq.2⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq'
  have hell := (hW.e2_gamma_floor hq' hdq hgap hglobal).2.1.2
  obtain ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, hmajority, henvelope⟩ :=
    S.exists_original_forward_selector_envelope hW hd hgap hell
  exact ⟨hΔ, i, hW.e2_selector_quarter_floor hq hdq hgap hglobal hA.le henvelope,
    hside, hpeak, hlargest, hreserve, hmajority, henvelope⟩
end Erdos1017.CappedModel
end
end
-- FullLowerE2Saturation
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [StandardBorelSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m q : ℝ}
theorem FullStationaryClass.lowerE2_saturated_mass_floor (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 10))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    m = -LowerE2Scalar.multiplier q ∧ -m ∈ Ioo (0 : ℝ) 1 ∧
      LowerE2Scalar.pairFloor q <
        (μ.prod μ).real {p | chargeKernel W p.1 p.2 = 1} / 2 := by
  have hq' : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨hq.1, by linarith [hq.2]⟩
  obtain ⟨hm, hell, _⟩ := hW.e2_gamma_floor hq' hdq hgap hglobal
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq'
  have hB : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3) := by
    rw [hdq]
    exact Benchmark.benchmark_e2_q hq'
  have hfloor := LowerE2Scalar.pairFloor_eq_twoHeadValue hq.1.le
  rw [← hdq] at hfloor
  rw [hB] at hgap
  have hstrict : LowerE2Scalar.pairFloor q < (3 * c - d) / 2 := by linarith
  have hmass := hW.saturated_charge_mass_lower_bound hd.2 (by rwa [hB])
  exact ⟨hm, hell, hstrict.trans_le hmass⟩
theorem SelectedHighLowStructure.exists_lowerE2_saturated_atoms
    (S : SelectedHighLowStructure W m) (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 10))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    ∃ r u : S.I, S.IsSaturatedAtomPair r u ∧
      LowerE2Scalar.pairFloor q <
        μ.real {x | S.ρ x = r.val} * μ.real {x | S.ρ x = u.val} := by
  obtain ⟨_, hell, hfloor⟩ := hW.lowerE2_saturated_mass_floor hq hdq hgap hglobal
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem ⟨hq.1, by linarith [hq.2]⟩
  have hpositive := LowerE2Scalar.pairFloor_pos ⟨hq.1.le, hq.2⟩
  have hmass : 0 < (μ.prod μ).real {p | chargeKernel W p.1 p.2 = 1} := by linarith
  obtain ⟨r, u, hru⟩ := S.exists_saturated_atom_pair_of_positive_mass hW hd hgap hell.2 hmass
  have heq := hru.saturated_mass_eq hW hd hgap hell.2
  exact ⟨r, u, hru, by rw [heq] at hfloor; linarith⟩
end Erdos1017.CappedModel
end
end
-- OriginalMissingCrossInventory
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {W : Model Ω μ} {m : ℝ}
theorem original_squares_add_missing_cross_le (S : SelectedHighLowStructure W m)
    (r u : S.I) (hru : r ≠ u)
    (hzero : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = u.val →
      adjacencyKernel W p.1 p.2 = 0) :
    (∑' i, (S.originalAtomMass i) ^ 2) +
      2 * S.originalAtomMass r * S.originalAtomMass u ≤ 1 - 2 * density W := by
  let : Countable S.I := S.hI.to_subtype
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let X := MultipartiteClassMasses.independentPairs S.collapsedPartLabel
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Iu : Set Ω := {x | S.ρ x = u.val}
  let C := (Ir ×ˢ Iu) ∪ (Iu ×ˢ Ir)
  have hIr : MeasurableSet Ir := (S.hfibers r.val r.property).1
  have hIu : MeasurableSet Iu := (S.hfibers u.val u.property).1
  have hX : MeasurableSet X := MultipartiteClassMasses.independentPairs_measurable
    S.collapsedPartLabel S.measurable_collapsedPartLabel
  have hC : MeasurableSet C := (hIr.prod hIu).union (hIu.prod hIr)
  have hdisC : Disjoint (Ir ×ˢ Iu) (Iu ×ˢ Ir) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact hru (Subtype.ext (hp.1.symm.trans hq.1))
  have hsame (p : Ω × Ω) (hp : p ∈ X) : S.ρ p.1 = S.ρ p.2 := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rw [S.collapsedPartLabel_fiber i] at hi
    exact hi.1.trans hi.2.symm
  have hdis : Disjoint X C := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have he := hsame p hp
    rcases hq with hq | hq
    · exact hru (Subtype.ext (hq.1.symm.trans (he.trans hq.2)))
    · exact hru (Subtype.ext (hq.2.symm.trans (he.symm.trans hq.1)))
  have hzeroX := HalfGraphMultipartite.ae_sameAtom_adjacency_zero
    (adjacencyKernel W) S.ρ S.hρ.measurable S.I S.hI
    (fun r hr => (S.hfibers r hr).2.2.1)
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    hzero
  have hz : ∀ᵐ p ∂μ.prod μ, p ∈ X ∪ C → adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [hzeroX, hzero, hswap, adjacencyKernel_symm W] with p hx hr hu hs hp
    rcases hp with hp | hp
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      rw [S.collapsedPartLabel_fiber i] at hi
      exact hx ⟨i.val, i.property, hi.1, hi.2⟩
    · rcases hp with hp | hp
      · exact hr hp.1 hp.2
      · exact hs.trans (hu hp.2 hp.1)
  have ha := integrable_bounded_moment W CappedColor.adjacency
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
  have hle : (∫ p, (X ∪ C).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) ≤
      ∫ p, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
    apply integral_mono_ae ((integrable_const (1 : ℝ)).indicator (hX.union hC))
      ((integrable_const 1).sub ha)
    filter_upwards [hz] with p hp
    change (X ∪ C).indicator (fun _ => (1 : ℝ)) p ≤ 1 - adjacencyKernel W p.1 p.2
    by_cases hmem : p ∈ X ∪ C
    · simp only [indicator_of_mem hmem, hp hmem, sub_zero, le_refl]
    · simp only [indicator_of_notMem hmem]
      exact sub_nonneg.mpr (adjacency_moment_mem W p).2
  have hXmass : (μ.prod μ).real X = ∑' i, (S.originalAtomMass i) ^ 2 := by
    rw [MultipartiteClassMasses.independentPairs_mass _ S.measurable_collapsedPartLabel]
    apply tsum_congr
    intro i
    rw [MultipartiteClassMasses.classMass, S.collapsedPartLabel_fiber i]
    rfl
  have hCmass : (μ.prod μ).real C = 2 * S.originalAtomMass r * S.originalAtomMass u := by
    rw [measureReal_union hdisC (hIu.prod hIr), measureReal_prod_prod, measureReal_prod_prod]
    change μ.real Ir * μ.real Iu + μ.real Iu * μ.real Ir = 2 * μ.real Ir * μ.real Iu
    ring
  rw [integral_indicator (hX.union hC), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_union hdis hC, hXmass, hCmass] at hle
  have hsub := integral_sub (integrable_const (1 : ℝ)) ha
  change (∫ p, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ) = _ at hsub
  rw [hsub] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  unfold density
  linarith
theorem three_original_squares_add_missing_cross_le (S : SelectedHighLowStructure W m)
    (k r u : S.I) (hkr : k ≠ r) (hku : k ≠ u) (hru : r ≠ u)
    (hzero : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = 0) :
    (S.originalAtomMass k) ^ 2 + (S.originalAtomMass r) ^ 2 +
      (S.originalAtomMass u) ^ 2 + 2 * S.originalAtomMass k * S.originalAtomMass r ≤
        1 - 2 * density W := by
  let : Countable S.I := S.hI.to_subtype
  have hfinite := Summable.sum_le_tsum (s := {k, r, u})
    (fun i _ => sq_nonneg (S.originalAtomMass i)) S.originalAtomMass_sq_summable
  have hnot : k ∉ ({r, u} : Finset S.I) := by simpa only [Finset.mem_insert,
    Finset.mem_singleton, not_or] using And.intro hkr hku
  have hsum : (S.originalAtomMass k) ^ 2 + (S.originalAtomMass r) ^ 2 +
      (S.originalAtomMass u) ^ 2 ≤ ∑' i, (S.originalAtomMass i) ^ 2 := by
    simpa only [Finset.sum_insert hnot, Finset.sum_pair hru, add_assoc] using hfinite
  linarith [S.original_squares_add_missing_cross_le k r hkr hzero]
theorem five_product_le_missing_density_of_missing_cross (S : SelectedHighLowStructure W m)
    (k r u : S.I) (hkr : k ≠ r) (hku : k ≠ u) (hru : r ≠ u)
    (hr : S.originalAtomMass r ≤ S.originalAtomMass k)
    (hu : S.originalAtomMass u ≤ S.originalAtomMass k)
    (hzero : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = 0) :
    5 * S.originalAtomMass r * S.originalAtomMass u ≤ 1 - 2 * density W := by
  have hA := S.originalAtomMass_summable.1 k
  have ha := S.originalAtomMass_summable.1 r
  have hAa : S.originalAtomMass r * S.originalAtomMass u ≤
      S.originalAtomMass k * S.originalAtomMass r := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hu ha
  have hAA : S.originalAtomMass r * S.originalAtomMass u ≤
      (S.originalAtomMass k) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hr hA
    nlinarith
  have hsquare := sq_nonneg (S.originalAtomMass r - S.originalAtomMass u)
  have hbound := S.three_original_squares_add_missing_cross_le k r u hkr hku hru hzero
  nlinarith
theorem thirtyThree_fifths_product_le_missing_density (S : SelectedHighLowStructure W m)
    (k r u : S.I) (hkr : k ≠ r) (hku : k ≠ u) (hru : r ≠ u)
    (hmajority : (S.originalAtomMass r) ^ 2 + (S.originalAtomMass u) ^ 2 ≤
      (S.originalAtomMass k) ^ 2)
    (hzero : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = 0) :
    (33 / 5 : ℝ) * S.originalAtomMass r * S.originalAtomMass u ≤ 1 - 2 * density W := by
  let A := S.originalAtomMass k
  let a := S.originalAtomMass r
  let b := S.originalAtomMass u
  have hA : 0 ≤ A := S.originalAtomMass_summable.1 k
  have ha : 0 ≤ a := S.originalAtomMass_summable.1 r
  have hb : 0 ≤ b := S.originalAtomMass_summable.1 u
  change a ^ 2 + b ^ 2 ≤ A ^ 2 at hmajority
  have hlinear : 3 * a + 4 * b ≤ 5 * A := by
    by_contra hn
    have hn' : 5 * A < 3 * a + 4 * b := lt_of_not_ge hn
    have hplus : 0 < 3 * a + 4 * b + 5 * A := by linarith
    have hprod := mul_pos (sub_pos.mpr hn') hplus
    nlinarith [sq_nonneg (4 * a - 3 * b)]
  have hcross := mul_le_mul_of_nonneg_right hlinear ha
  have hbound := S.three_original_squares_add_missing_cross_le k r u hkr hku hru hzero
  change A ^ 2 + a ^ 2 + b ^ 2 + 2 * A * a ≤ 1 - 2 * density W at hbound
  change (33 / 5 : ℝ) * a * b ≤ 1 - 2 * density W
  nlinarith [sq_nonneg (4 * b - 5 * a)]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- LowerE2PeakScalar
section
noncomputable section
namespace Erdos1017.LowerE2Scalar
theorem pairFloor_gt_two_fortyNine {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    (2 / 49 : ℝ) < pairFloor q := by
  have hR := denominator_pos hq.1
  have h2 : q ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hq.1 hq.2 2
  have h4 : q ^ 4 ≤ (1 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ hq.1 hq.2 4
  have h3 : 0 ≤ q ^ 3 := pow_nonneg hq.1 3
  have hRb : denominator q ≤ 171 / 100 := by
    unfold denominator
    nlinarith [hq.2]
  have hR2 : (denominator q) ^ 2 ≤ (171 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hR.le hRb 2
  apply (lt_div_iff₀ (by positivity : 0 < 16 * (denominator q) ^ 2)).mpr
  unfold pairNumerator
  nlinarith [hq.2]
theorem missingMass_lt_thirtyThree_fifths_pairFloor {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    missingMass q < (33 / 5 : ℝ) * pairFloor q := by
  have hR := denominator_pos hq.1
  have hid : ((33 / 5 : ℝ) * pairFloor q - missingMass q) *
      (80 * (denominator q) ^ 2) =
      92 - 728 * q - 1977 * q ^ 2 + 1288 * q ^ 3 - 295 * q ^ 4 := by
    unfold pairFloor pairNumerator missingMass
    field_simp
    ring
  have hpositive : 0 < 92 - 728 * q - 1977 * q ^ 2 + 1288 * q ^ 3 - 295 * q ^ 4 := by
    by_cases hsmall : q ≤ 9 / 100
    · have h2 : q ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hq.1 hsmall 2
      have h4 : q ^ 4 ≤ (9 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hq.1 hsmall 4
      have h3 : 0 ≤ q ^ 3 := pow_nonneg hq.1 3
      nlinarith
    · have h2 : q ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hq.1 hq.2 2
      have h4 : q ^ 4 ≤ (1 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ hq.1 hq.2 4
      have h3 : (9 / 100 : ℝ) ^ 3 ≤ q ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (le_of_not_ge hsmall) 3
      nlinarith [hq.2]
  rw [← hid] at hpositive
  exact sub_pos.mp ((mul_pos_iff_of_pos_right (by positivity)).mp hpositive)
theorem deficit_eq_gap_mul_ratio {q : ℝ} (hq : 0 ≤ q) :
    1 - multiplier q - 2 * gapFloor q =
      (1 - multiplier q) * (9 * q / (2 * denominator q)) := by
  have hR := ne_of_gt (denominator_pos hq)
  have hq2 : 2 + q ≠ 0 := by linarith
  unfold multiplier gapFloor
  field_simp
  unfold denominator
  ring
end Erdos1017.LowerE2Scalar
end
end
-- SelectedSaturatedCommonMass
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
private theorem row_pos_on_joined_atom (S : SelectedHighLowStructure W m) (r k : S.I)
    (hjoined : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = 1) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, 0 < r.val x := by
  have hIr := S.hfibers r.val r.property
  have hIk := S.hfibers k.val k.property
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    hjoined
  have hreverse : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = k.val →
      adjacencyKernel W p.1 p.2 = 1 := by
    filter_upwards [hswap, adjacencyKernel_symm W] with p hp hs hr hk
    exact hs.trans (hp hk hr)
  have hrows := hIr.2.2.2.rows.mono (fun _ hx => hx.2.1)
  obtain ⟨x, hx, hrow, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIr.2.1.ne'
    (hrows.and (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hreverse)))
  filter_upwards [ae_restrict_of_ae hrow, ae_restrict_of_ae hsection,
    ae_restrict_mem hIk.1] with y hy hj hk
  have heq : (if 0 < r.val y then (1 : ℝ) else 0) = 1 := hy.symm.trans (hj hx hk)
  by_contra hn
  simp only [hn, ↓reduceIte] at heq
  norm_num at heq
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
private theorem score_region_mass_bound
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (T : Set Ω) (hT : MeasurableSet T)
    (hscore : ∀ᵐ x ∂μ.restrict T, r.val x + u.val x ≤ -2 * m) :
    (1 + m) * μ.real T ≤ 1 - m - 2 * (2 * (c - m * d)) := by
  have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hu : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
  have hglobal := S.ae_saturated_head_score_le hW hd hgap hell r u hpair.1 hpair.2
  have hraw := (ae_restrict_iff' hT).mp hscore
  have hi : (∫ x, T.indicator (fun _ => 1 + m) x ∂μ) ≤
      ∫ x, (1 - m) - (r.val x + u.val x) ∂μ := by
    apply integral_mono_ae ((integrable_const (1 + m)).indicator hT)
      ((integrable_const (1 - m)).sub (hr.add hu))
    filter_upwards [hglobal, hraw] with x hg ht
    change T.indicator (fun _ => 1 + m) x ≤ (1 - m) - (r.val x + u.val x)
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      linarith [ht hx]
    · rw [indicator_of_notMem hx]
      linarith
  have hsub := integral_sub (integrable_const (1 - m)) (hr.add hu)
  simp only [Pi.add_apply] at hsub
  rw [integral_indicator hT, setIntegral_const, hsub, integral_add hr hu,
    S.row_integral_of_stationary r hW, S.row_integral_of_stationary u hW] at hi
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
  nlinarith
theorem IsSaturatedAtomPair.common_neighbor_mass_bound
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    (1 + m) * μ.real {x | 0 < r.val x ∧ 0 < u.val x} ≤
      1 - m - 2 * (2 * (c - m * d)) := by
  have hT : MeasurableSet {x | 0 < r.val x ∧ 0 < u.val x} :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) (Lp.stronglyMeasurable r.val).measurable).inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) (Lp.stronglyMeasurable u.val).measurable)
  apply score_region_mass_bound hpair hW hd hgap hell _ hT
  filter_upwards [ae_restrict_of_ae (hpair.ae_common_neighbor_score_le hW hd hgap),
    ae_restrict_mem hT] with x hx ht
  exact hx ht.1 ht.2
theorem IsSaturatedAtomPair.joined_atom_mass_bound
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) (k : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hr : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = 1)
    (hu : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = u.val →
      adjacencyKernel W p.1 p.2 = 1) :
    (1 + m) * S.originalAtomMass k ≤ 1 - m - 2 * (2 * (c - m * d)) := by
  apply score_region_mass_bound hpair hW hd hgap hell _ (S.hfibers k.val k.property).1
  filter_upwards [row_pos_on_joined_atom S r k hr, row_pos_on_joined_atom S u k hu,
    ae_restrict_of_ae (hpair.ae_common_neighbor_score_le hW hd hgap)] with x hx hy hc
  exact hc hx hy
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- FullLowerE2PeakIncidence
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [StandardBorelSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m q : ℝ}
theorem IsSaturatedAtomPair.lowerE2_majority_atom_joined
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) (k : S.I) (hkr : k ≠ r) (hku : k ≠ u)
    (hmajority : (S.originalAtomMass r) ^ 2 + (S.originalAtomMass u) ^ 2 ≤
      (S.originalAtomMass k) ^ 2)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioc (0 : ℝ) (1 / 10))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    (∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = 1) ∧
    (∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = u.val →
      adjacencyKernel W p.1 p.2 = 1) := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem ⟨hq.1, by linarith [hq.2]⟩
  obtain ⟨_, hell, hfloor⟩ := hW.lowerE2_saturated_mass_floor hq hdq hgap hglobal
  rw [hpair.saturated_mass_eq hW hd hgap hell.2] at hfloor
  change LowerE2Scalar.pairFloor q <
    2 * S.originalAtomMass r * S.originalAtomMass u / 2 at hfloor
  have hproduct : LowerE2Scalar.pairFloor q < S.originalAtomMass r * S.originalAtomMass u :=
    by linarith
  have hscalar := LowerE2Scalar.missingMass_lt_thirtyThree_fifths_pairFloor ⟨hq.1.le, hq.2⟩
  have hmissing : 1 - 2 * density W = LowerE2Scalar.missingMass q := by
    rw [hW.density_eq, hdq]
    ring
  have hjoined (v : S.I)
      (hbound : (∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = v.val →
          adjacencyKernel W p.1 p.2 = 0) →
        (33 / 5 : ℝ) * S.originalAtomMass r * S.originalAtomMass u ≤ 1 - 2 * density W) :
      ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = v.val →
        adjacencyKernel W p.1 p.2 = 1 := by
    have hIk := S.hfibers k.val k.property
    have hIv := S.hfibers v.val v.property
    have hcases := KernelOperator.whole_row_cross_block_missing_or_joined
      (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ
      k.val v.val hIk.2.1 hIv.2.1 hIk.2.2.2 hIv.2.2.2
      (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
      (chargeKernel_measurable W)
      ((shiftedMoment_symm W m).mono (fun _ hx => hx.symm)) hW.moment_mem
    rcases hcases with hzero | hone
    · rw [Measure.prod_restrict] at hzero
      have hraw := (ae_restrict_iff' (hIk.1.prod hIv.1)).mp hzero
      have hz : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = v.val →
          adjacencyKernel W p.1 p.2 = 0 := by
        filter_upwards [hraw] with p hp hk hv
        exact hp ⟨hk, hv⟩
      have hi := hbound hz
      rw [hmissing] at hi
      exact False.elim (by linarith)
    · rw [Measure.prod_restrict] at hone
      have hraw := (ae_restrict_iff' (hIk.1.prod hIv.1)).mp hone
      filter_upwards [hraw] with p hp hk hv
      exact hp ⟨hk, hv⟩
  constructor
  · exact hjoined r (S.thirtyThree_fifths_product_le_missing_density
      k r u hkr hku hpair.1 hmajority)
  · apply hjoined u
    intro hz
    have h := S.thirtyThree_fifths_product_le_missing_density
      k u r hku hkr hpair.1.symm (by simpa only [add_comm] using hmajority) hz
    nlinarith
theorem IsSaturatedAtomPair.not_lowerE2_off_pair_majority
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) (k : S.I) (hkr : k ≠ r) (hku : k ≠ u)
    (hmajority : (S.originalAtomMass r) ^ 2 + (S.originalAtomMass u) ^ 2 <
      (S.originalAtomMass k) ^ 2)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioc (0 : ℝ) (1 / 10))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  have hq' : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨hq.1, by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq'
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_gamma_floor hq' hdq hgap hglobal
  obtain ⟨hkrJoin, hkuJoin⟩ :=
    hpair.lowerE2_majority_atom_joined k hkr hku hmajority.le hW hq hdq hgap hglobal
  have hbudget := hpair.joined_atom_mass_bound k hW hd hgap hell.2 hkrJoin hkuJoin
  have hdelta : 0 < 1 + m := by linarith [hell.2]
  have hratio : S.originalAtomMass k < 9 * q / (2 * LowerE2Scalar.denominator q) := by
    apply (mul_lt_mul_iff_of_pos_left hdelta).mp
    calc
      (1 + m) * S.originalAtomMass k ≤ 1 - m - 2 * (2 * (c - m * d)) := hbudget
      _ < 1 + m - 2 * LowerE2Scalar.gapFloor q := by linarith
      _ = (1 + m) * (9 * q / (2 * LowerE2Scalar.denominator q)) := by
        rw [hm]
        simpa only [sub_eq_add_neg] using LowerE2Scalar.deficit_eq_gap_mul_ratio hq.1.le
  have hupper : S.originalAtomMass k < 2 / 7 :=
    hratio.trans (LowerE2Scalar.ratio_lt_two_sevenths ⟨hq.1.le, by linarith [hq.2]⟩)
  obtain ⟨_, _, hfloor⟩ := hW.lowerE2_saturated_mass_floor hq hdq hgap hglobal
  rw [hpair.saturated_mass_eq hW hd hgap hell.2] at hfloor
  change LowerE2Scalar.pairFloor q <
    2 * S.originalAtomMass r * S.originalAtomMass u / 2 at hfloor
  have hP := LowerE2Scalar.pairFloor_gt_two_fortyNine ⟨hq.1.le, hq.2⟩
  have hA := S.originalAtomMass_summable.1 k
  have hprod := mul_pos (sub_pos.mpr hupper)
    (by linarith : 0 < 2 / 7 + S.originalAtomMass k)
  nlinarith [sq_nonneg (S.originalAtomMass r - S.originalAtomMass u)]
theorem exists_lowerE2_universal_saturated_peak
    (S : SelectedHighLowStructure W m) (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 10))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    ∃ k u : S.I, S.IsSaturatedAtomPair k u ∧ S.IsCommonForwardPeak d c k ∧
      (∀ j : S.I, j ≠ k → S.originalAtomMass j < S.originalAtomMass k) ∧
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.N) ∧
      (∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val →
        adjacencyKernel W p.1 p.2 = if S.ρ p.2 = k.val then 0 else 1) := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem ⟨hq.1, by linarith [hq.2]⟩
  have hell := (hW.e2_gamma_floor ⟨hq.1, by linarith [hq.2]⟩ hdq hgap hglobal).2.1.2
  obtain ⟨_, k, _, hside, hpeak, hlargest, _, hmajority⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  obtain ⟨r, u, hru, _⟩ := S.exists_lowerE2_saturated_atoms hW hq hdq hgap hglobal
  obtain ⟨v, hkv⟩ : ∃ v : S.I, S.IsSaturatedAtomPair k v := by
    by_cases hkr : k = r
    · subst r
      exact ⟨u, hru⟩
    by_cases hku : k = u
    · subst u
      exact ⟨r, hru.symm⟩
    let r' : {j : S.I // j ≠ k} := ⟨r, fun h => hkr h.symm⟩
    let u' : {j : S.I // j ≠ k} := ⟨u, fun h => hku h.symm⟩
    have hne : r' ≠ u' := fun h => hru.1 (congrArg Subtype.val h)
    have hsum : Summable (fun j : {j : S.I // j ≠ k} => (S.originalAtomMass j.val) ^ 2) :=
      S.originalAtomMass_sq_summable.comp_injective Subtype.val_injective
    have hfinite := Summable.sum_le_tsum (s := {r', u'})
      (fun j _ => sq_nonneg (S.originalAtomMass j.val)) hsum
    have hpairMajority : (S.originalAtomMass r) ^ 2 + (S.originalAtomMass u) ^ 2 <
        (S.originalAtomMass k) ^ 2 := by
      have hle : (S.originalAtomMass r) ^ 2 + (S.originalAtomMass u) ^ 2 ≤
          ∑' j : {j : S.I // j ≠ k}, (S.originalAtomMass j.val) ^ 2 := by
        simpa only [Finset.sum_pair hne] using hfinite
      exact hle.trans_lt hmajority
    exact False.elim (hru.not_lowerE2_off_pair_majority k hkr hku
      hpairMajority hW hq hdq hgap hglobal)
  have hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.N := by
    rcases hside with hH | hN
    · have hz := hkv.high_head_null hW hd hgap hell
      have hraw := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hH
      have heq : μ ({x | S.ρ x = k.val} ∩ S.H) = μ {x | S.ρ x = k.val} := by
        apply measure_congr
        filter_upwards [hraw] with x hx
        exact ⟨fun h => h.1, fun h => ⟨h, hx h⟩⟩
      rw [heq] at hz
      exact False.elim ((S.hfibers k.val k.property).2.1.ne' hz)
    · exact hN
  exact ⟨k, v, hkv, hpeak, hlargest, hN, S.neutral_atom_adjacency k hW hd hgap hN⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- LowerE2UniversalRatio
section
noncomputable section
namespace Erdos1017.UniversalDeficit
theorem false_of_small_ratio_square {A b u y : ℝ}
    (hA : 0 < A) (hb : b < A) (hAy : A ≤ y) (hy : y < 8 / 25) (hu : 0 ≤ u)
    (hsquare : (1 - A - b - y) ^ 2 ≤ (y - A) * (y - u)) : False := by
  have hfirst := mul_pos (hA.trans_le hAy)
    (show (0 : ℝ) < 8 - 25 * y by linarith only [hy])
  have hlast := mul_pos (sub_pos.mpr hb)
    (show (0 : ℝ) < 2 - 3 * A - 2 * y - b by linarith only [hb, hAy, hy])
  have huE := mul_nonneg hu (sub_nonneg.mpr hAy)
  nlinarith only [hsquare, sq_nonneg (y - A + (4 - 13 * y) / 8), hfirst, hlast, huE]
end Erdos1017.UniversalDeficit
end
end
-- FiniteSupportCloning
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.FractionalGraph
variable {n : ℕ}
open scoped Classical
def neighborhoodRowCount (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.image G.neighborSet).card
private def cloneClassMap (G : SimpleGraph (Fin n)) (b a : Fin n) (x : Fin n) : Fin n :=
  if G.neighborSet x = G.neighborSet b then a else x
private theorem clone_row_count_lt (G : SimpleGraph (Fin n)) (b a : Fin n)
    (hab : G.neighborSet a ≠ G.neighborSet b) :
    neighborhoodRowCount (G.comap (cloneClassMap G b a)) < neighborhoodRowCount G := by
  classical
  let π := cloneClassMap G b a
  let rows := Finset.univ.image G.neighborSet
  have hπ (x : Fin n) : G.neighborSet (π x) ≠ G.neighborSet b := by
    by_cases hx : G.neighborSet x = G.neighborSet b
    · simpa only [π, cloneClassMap, hx, ite_true] using hab
    · change G.neighborSet (if G.neighborSet x = G.neighborSet b then a else x) ≠ _
      rw [ite_eq_right hx]
      exact hx
  have hsub : Finset.univ.image (G.comap π).neighborSet ⊆
      (rows.erase (G.neighborSet b)).image (Set.preimage π) := by
    intro s hs
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
    apply Finset.mem_image.mpr
    refine ⟨G.neighborSet (π x), Finset.mem_erase.mpr ⟨hπ x, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨π x, Finset.mem_univ _, rfl⟩
    · rfl
  have hb : G.neighborSet b ∈ rows := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card hsub).trans_lt
    ((Finset.card_image_le).trans_lt (Finset.card_erase_lt_of_mem hb))
private theorem row_eq_nonadj (G : SimpleGraph (Fin n)) {x b : Fin n}
    (hx : G.neighborSet x = G.neighborSet b) : ¬G.Adj x b := by
  intro h
  have hb : b ∈ G.neighborSet b := hx ▸ h
  exact G.irrefl hb
private theorem row_eq_adj_iff (G : SimpleGraph (Fin n)) {x b a : Fin n}
    (hx : G.neighborSet x = G.neighborSet b) : G.Adj x a ↔ G.Adj b a := by
  change a ∈ G.neighborSet x ↔ a ∈ G.neighborSet b
  rw [hx]
private theorem clone_sum_identity (G : SimpleGraph (Fin n)) (b a : Fin n)
    (hab : ¬G.Adj a b) (z : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, z i j = z j i) (hzero : ∀ i j, ¬G.Adj i j → z i j = 0) :
    (∑ i, ∑ j, z (cloneClassMap G b a i) (cloneClassMap G b a j)) =
      (∑ i, ∑ j, z i j) +
        2 * ∑ i, if G.neighborSet i = G.neighborSet b then
          (∑ j, z a j) - (∑ j, z i j) else 0 := by
  classical
  let B := fun x => G.neighborSet x = G.neighborSet b
  have hBzero (i j : Fin n) (hi : B i) (hj : B j) : z i j = 0 := by
    apply hzero
    intro hij
    have hbj : G.Adj b j := (row_eq_adj_iff G hi).mp hij
    exact row_eq_nonadj G hj (G.adj_symm hbj)
  have haB (j : Fin n) (hj : B j) : z a j = 0 := by
    apply hzero
    intro haj
    exact hab (G.adj_symm ((row_eq_adj_iff G hj).mp (G.adj_symm haj)))
  have hterm (i j : Fin n) :
      z (cloneClassMap G b a i) (cloneClassMap G b a j) = z i j +
        (if B i then z a j - z i j else 0) +
        (if B j then z i a - z i j else 0) := by
    by_cases hi : B i <;> by_cases hj : B j
    · have hia : z i a = 0 := (hsym i a).trans (haB i hi)
      simp only [cloneClassMap, show G.neighborSet i = G.neighborSet b from hi, hi,
        show G.neighborSet j = G.neighborSet b from hj, hj, ite_true,
        hzero a a G.irrefl, hBzero i j hi hj, haB j hj, hia, sub_self, add_zero]
    · simp only [cloneClassMap, show G.neighborSet i = G.neighborSet b from hi, hi,
        show ¬G.neighborSet j = G.neighborSet b from hj, hj, ite_true, ite_false]
      ring
    · simp only [cloneClassMap, show ¬G.neighborSet i = G.neighborSet b from hi, hi,
        show G.neighborSet j = G.neighborSet b from hj, hj, ite_false, ite_true]
      ring
    · simp only [cloneClassMap, show ¬G.neighborSet i = G.neighborSet b from hi, hi,
        show ¬G.neighborSet j = G.neighborSet b from hj, hj, ite_false, add_zero]
  have hleft : (∑ i, ∑ j, if B i then z a j - z i j else 0) =
      ∑ i, if B i then (∑ j, z a j) - (∑ j, z i j) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : B i <;> simp only [hi, ite_true, ite_false, Finset.sum_const_zero,
      Finset.sum_sub_distrib]
  have hright : (∑ i, ∑ j, if B j then z i a - z i j else 0) =
      ∑ i, if B i then (∑ j, z a j) - (∑ j, z i j) else 0 := by
    rw [Finset.sum_comm]
    have heq (i j : Fin n) : z j a - z j i = z a j - z i j := by
      rw [hsym j a, hsym j i]
    simp_rw [heq]
    exact hleft
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hleft, hright]
  ring
private theorem support_objective_eq (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) :
    WeightedGraph.objective (fun _ => 1) y + (G.edgeSet.ncard : ℝ) =
      (∑ i, ∑ j, (y i j + (if G.Adj i j then 1 else 0))) / 2 := by
  classical
  have hcount : (∑ i, ∑ j, if G.Adj i j then (1 : ℝ) else 0) =
      2 * (G.edgeSet.ncard : ℝ) := by exact_mod_cast ordered_edge_count G
  simp only [WeightedGraph.objective, mul_one, Finset.sum_add_distrib]
  rw [hcount]
  ring
private theorem clone_support_ge (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hopt : WeightedGraph.objective (fun _ => 1) y = value G)
    (b a : Fin n) (hab : ¬G.Adj a b)
    (hprice : ∀ i, G.neighborSet i = G.neighborSet b →
      (∑ j, (y i j + (if G.Adj i j then 1 else 0))) ≤
        ∑ j, (y a j + (if G.Adj a j then 1 else 0))) :
    value G + (G.edgeSet.ncard : ℝ) ≤
      value (G.comap (cloneClassMap G b a)) +
        ((G.comap (cloneClassMap G b a)).edgeSet.ncard : ℝ) := by
  classical
  let z := fun i j => y i j + (if G.Adj i j then (1 : ℝ) else 0)
  let π := cloneClassMap G b a
  have hsym (i j : Fin n) : z i j = z j i := by
    dsimp [z]
    rw [hy.1 i j, G.adj_comm]
  have hzero (i j : Fin n) (hij : ¬G.Adj i j) : z i j = 0 := by
    simp only [z, hy.2.1 i j hij, hij, ite_false, add_zero]
  have hgain : 0 ≤ ∑ i, if G.neighborSet i = G.neighborSet b then
      (∑ j, z a j) - (∑ j, z i j) else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs with hi
    · exact sub_nonneg.mpr (hprice i hi)
    · exact le_rfl
  have hsum := clone_sum_identity G b a hab z hsym hzero
  have hweak := WeightedGraph.dual_objective_le_value (G.comap π)
    (fun i j => y (π i) (π j)) (WeightedGraph.dualFeasible_comap G π y hy)
  have hold := support_objective_eq G y
  have hnew := support_objective_eq (G.comap π) (fun i j => y (π i) (π j))
  rw [hopt] at hold
  change WeightedGraph.objective (fun _ => 1) (fun i j => y (π i) (π j)) +
    ((G.comap π).edgeSet.ncard : ℝ) = (∑ i, ∑ j, z (π i) (π j)) / 2 at hnew
  change value G + (G.edgeSet.ncard : ℝ) = (∑ i, ∑ j, z i j) / 2 at hold
  change (∑ i, ∑ j, z (π i) (π j)) = _ at hsum
  linarith
theorem exists_support_clone (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hopt : WeightedGraph.objective (fun _ => 1) y = value G)
    (hnot : ¬G.IsCompleteMultipartite) :
    ∃ H : SimpleGraph (Fin n),
      value G + (G.edgeSet.ncard : ℝ) ≤ value H + (H.edgeSet.ncard : ℝ) ∧
        neighborhoodRowCount H < neighborhoodRowCount G := by
  classical
  have hbad : ∃ b a, ¬G.Adj a b ∧ G.neighborSet a ≠ G.neighborSet b := by
    by_contra h
    push Not at h
    apply hnot
    refine ⟨?_⟩
    intro x v z hxv hvz hxz
    have heq := h v x hxv
    apply hvz
    change z ∈ G.neighborSet v
    rw [← heq]
    exact hxz
  obtain ⟨b, a, hab, hrows⟩ := hbad
  let price := fun i => ∑ j, (y i j + (if G.Adj i j then (1 : ℝ) else 0))
  let C := Finset.univ.filter fun i =>
    G.neighborSet i = G.neighborSet a ∨ G.neighborSet i = G.neighborSet b
  have haC : a ∈ C := by simp [C]
  obtain ⟨v, hv, hmax⟩ := C.exists_max_image price ⟨a, haC⟩
  have hvclass := (Finset.mem_filter.mp hv).2
  rcases hvclass with hva | hvb
  · have hvb : G.neighborSet v ≠ G.neighborSet b := fun h => hrows (hva.symm.trans h)
    refine ⟨G.comap (cloneClassMap G b v), ?_, clone_row_count_lt G b v hvb⟩
    apply clone_support_ge G y hy hopt b v
    · exact fun h => hab ((row_eq_adj_iff G hva).mp h)
    · intro i hi
      apply hmax i
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr hi
  · have hva : G.neighborSet v ≠ G.neighborSet a := fun h => hrows (h.symm.trans hvb)
    refine ⟨G.comap (cloneClassMap G a v), ?_, clone_row_count_lt G a v hva⟩
    apply clone_support_ge G y hy hopt a v
    · intro h
      exact hab (G.adj_symm ((row_eq_adj_iff G hvb).mp h))
    · intro i hi
      apply hmax i
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl hi
end Erdos1017.FractionalGraph
end
end
-- BenchmarkSupportEnvelope
section
namespace Erdos1017.Benchmark
private theorem support_index_polynomial_nonneg (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ (j : ℝ) ^ 3 + 6 * (j : ℝ) ^ 2 - 41 * (j : ℝ) + 50 := by
  rcases eq_or_lt_of_le hj with rfl | hj
  · norm_num
  by_cases htwo : j = 2
  · subst j
    norm_num
  have hthree : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
  have hid : (j : ℝ) ^ 3 + 6 * (j : ℝ) ^ 2 - 41 * (j : ℝ) + 50 =
      ((j : ℝ) - 3) ^ 3 + 15 * ((j : ℝ) - 3) ^ 2 + 22 * ((j : ℝ) - 3) + 8 := by
    ring
  rw [hid]
  have ht : 0 ≤ (j : ℝ) - 3 := sub_nonneg.mpr hthree
  positivity
private theorem splitPolynomial_sub_half_square_le (j : ℕ) (hj : 1 ≤ j) (a : ℝ) :
    splitPolynomial j a - a ^ 2 / 2 ≤ 1 / 48 := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  let D : ℝ := (j : ℝ) * ((j : ℝ) + 1)
  let C : ℝ := (j : ℝ) ^ 2 + 5 * (j : ℝ) + 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hid : 48 * D * C * (1 / 48 - splitPolynomial j a + a ^ 2 / 2) =
      24 * (C * a - 2 * ((j : ℝ) + 1)) ^ 2 +
        (j : ℝ) * ((j : ℝ) ^ 3 + 6 * (j : ℝ) ^ 2 - 41 * (j : ℝ) + 50) := by
    dsimp [D, C]
    unfold splitPolynomial
    field_simp
    ring
  have hnonneg : 0 ≤ 48 * D * C * (1 / 48 - splitPolynomial j a + a ^ 2 / 2) := by
    rw [hid]
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg hj0.le (support_index_polynomial_nonneg j hj))
  have h := (mul_nonneg_iff_of_pos_left (by positivity : 0 < 48 * D * C)).mp hnonneg
  linarith
theorem splitValue_sub_half_square_le {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    splitValue a - a ^ 2 / 2 ≤ 1 / 48 := by
  by_cases hzero : a = 0
  · subst a
    norm_num [splitValue]
  have hindex : 1 ≤ splitIndex a := le_max_left _ _
  have hvalue : splitValue a = splitPolynomial (splitIndex a) a := by
    simp only [splitValue, hzero, ↓reduceIte, splitPolynomial]
  rw [hvalue]
  exact splitPolynomial_sub_half_square_le (splitIndex a) hindex a
end Erdos1017.Benchmark
end
-- MultipartiteSupportBound
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.Multipartite
theorem anchored_value_add_density_le {m : ℕ} (a : Option (Fin m) → ℝ)
    (ha : 0 < a none) (hsecondary : ∀ i, 0 ≤ a (some i) ∧ a (some i) ≤ a none)
    (hsum : ∑ i, a i = 1) :
    value a + (1 - ∑ i, a i ^ 2) / 2 ≤ 25 / 48 := by
  have htail : 0 ≤ ∑ i, a (some i) :=
    Finset.sum_nonneg (fun i _ => (hsecondary i).1)
  have hsum' := hsum
  simp only [Fintype.sum_option] at hsum'
  have hanchor : a none ≤ 1 := by
    linarith
  have hcollision := value_le_split_add_collision a ha hsecondary hsum
  have hsupport := Benchmark.splitValue_sub_half_square_le ⟨ha.le, hanchor⟩
  rw [Fintype.sum_option]
  linarith
theorem value_add_density_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    value a + (1 - ∑ i, a i ^ 2) / 2 ≤ 25 / 48 := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    simp at hsum
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ a (Finset.univ_nonempty_iff.mpr hne)
  have hpos : 0 < a i := by
    by_contra h
    have hle : (∑ j, a j) ≤ 0 := Finset.sum_nonpos (fun j _ =>
      (hi j (Finset.mem_univ j)).trans (le_of_not_gt h))
    linarith
  let e : Option (Fin (Fintype.card {j : ι // j ≠ i})) ≃ ι :=
    (Equiv.optionCongr (Fintype.equivFin {j : ι // j ≠ i}).symm).trans
      (Equiv.optionSubtypeNe i)
  have he : e none = i := by rfl
  have h := anchored_value_add_density_le (fun j => a (e j)) (by simpa [he] using hpos)
    (fun j => ⟨ha _, hi _ (Finset.mem_univ _)⟩) ((e.sum_comp a).trans hsum)
  rw [value_reindex e a] at h
  have hsquares : (∑ j, (a (e j)) ^ 2) = ∑ j, (a j) ^ 2 := e.sum_comp (fun j => (a j) ^ 2)
  rwa [hsquares] at h
end Erdos1017.Multipartite
namespace Erdos1017.FractionalMultipartite
theorem value_add_edge_count_le {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hG : G.IsCompleteMultipartite) :
    FractionalGraph.value G + (G.edgeSet.ncard : ℝ) ≤ 25 * (n : ℝ) ^ 2 / 48 := by
  obtain ⟨ι, hι, hdec, a, ha, hsum, hdensity, hvalue⟩ := exists_actual_class_model G hn hG
  have h := Multipartite.value_add_density_le a ha hsum
  rw [← hdensity] at h
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnormalized : (FractionalGraph.value G + (G.edgeSet.ncard : ℝ)) / (n : ℝ) ^ 2 ≤
      25 / 48 := by
    rw [add_div]
    linarith
  have hscaled := (div_le_iff₀ (sq_pos_of_pos hnreal)).mp hnormalized
  linarith
end Erdos1017.FractionalMultipartite
end
end
-- FractionalSupportSymmetrization
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.FractionalGraph
variable {n : ℕ}
theorem exists_completeMultipartite_support_ge (G : SimpleGraph (Fin n)) :
    ∃ H : SimpleGraph (Fin n), H.IsCompleteMultipartite ∧
      value G + (G.edgeSet.ncard : ℝ) ≤ value H + (H.edgeSet.ncard : ℝ) := by
  classical
  let F := fun H : SimpleGraph (Fin n) => value H + (H.edgeSet.ncard : ℝ)
  obtain ⟨H, _, hmax⟩ := Finset.univ.exists_max_image F
    (Finset.univ_nonempty_iff.mpr ⟨G⟩)
  let M := Finset.univ.filter fun K : SimpleGraph (Fin n) => F K = F H
  have hHM : H ∈ M := by simp [M]
  obtain ⟨K, hKM, hmin⟩ := M.exists_min_image neighborhoodRowCount ⟨H, hHM⟩
  have hKeq : F K = F H := (Finset.mem_filter.mp hKM).2
  refine ⟨K, ?_, ?_⟩
  · by_contra hnot
    obtain ⟨y, hy, _, hopt⟩ := exists_bounded_dual K
    obtain ⟨L, hKL, hrows⟩ := exists_support_clone K y hy hopt hnot
    have hLeq : F L = F H := le_antisymm (hmax L (Finset.mem_univ _))
      (hKeq ▸ hKL)
    have hLM : L ∈ M := by
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hLeq
    exact (not_lt_of_ge (hmin L hLM)) hrows
  · change F G ≤ F K
    rw [hKeq]
    exact hmax G (Finset.mem_univ _)
theorem value_add_edge_count_le_all (G : SimpleGraph (Fin n)) :
    value G + (G.edgeSet.ncard : ℝ) ≤ 25 * (n : ℝ) ^ 2 / 48 := by
  by_cases hn : 0 < n
  · obtain ⟨H, hH, hGH⟩ := exists_completeMultipartite_support_ge G
    exact hGH.trans (FractionalMultipartite.value_add_edge_count_le H hn hH)
  · have hn0 : n = 0 := by omega
    subst n
    obtain ⟨y, _, _, hopt⟩ := exists_bounded_dual G
    have hvalue : value G = 0 := by simpa [WeightedGraph.objective] using hopt.symm
    have hcount := ordered_edge_count G
    have hedge : G.edgeSet.ncard = 0 := by simpa using hcount.symm
    simp only [hvalue, hedge, Nat.cast_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div, le_refl]
end Erdos1017.FractionalGraph
end
end
-- BoundedKernelSupportBound
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Erdos1017.FractionalGraph
theorem densityLimit_add_density_le {d : ℝ} (hd : d ∈ Icc (0 : ℝ) (1 / 2)) :
    densityLimit d + d ≤ 25 / 48 := by
  have hbound : densityLimit d ≤ 25 / 48 - d := by
    apply csSup_le (densityCandidates_nonempty d)
    rintro c (rfl | ⟨N, G, rfl⟩)
    · linarith [hd.2]
    · have hn : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      have hfinite := value_add_edge_count_le_all G
      have hnormalized : value G / ((N + 1 : ℕ) : ℝ) ^ 2 +
          (G.edgeSet.ncard : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 25 / 48 := by
        rw [← add_div]
        apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
        linarith
      have habs := neg_abs_le ((G.edgeSet.ncard : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 - d)
      have hnonneg := abs_nonneg ((G.edgeSet.ncard : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 - d)
      linarith
  linarith
end Erdos1017.FractionalGraph
namespace Erdos1017.FiniteCappedSamplingCost
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem physicalObjective_add_density_le [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Integrable (Function.uncurry Y) (μ.prod μ))
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    physicalObjective μ Y + physicalDensity μ A ≤ 25 / 48 := by
  have hvalue := physicalObjective_le_densityLimit_of_full_scalar_tests
    A hsym hA Y hY hYsym hzero hfull
  have hsupport := FractionalGraph.densityLimit_add_density_le
    (physicalDensity_mem_Icc (μ := μ) A hsym hA)
  linarith
theorem physicalObjective_add_density_le_mass_sq [IsFiniteMeasure μ]
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (B : ℝ) (hB : ∀ p : Ω × Ω, ‖Y p.1 p.2‖ ≤ B)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    physicalObjective μ Y + physicalDensity μ A ≤ 25 * (μ.real univ) ^ 2 / 48 := by
  by_cases hμ : μ = 0
  · subst μ
    simp [physicalObjective, physicalDensity]
  have hmass : μ univ ≠ 0 := fun h => hμ (Measure.measure_univ_eq_zero.mp h)
  let ν := μ[|univ]
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hmass
  have hac : ν ≪ μ := cond_absolutelyContinuous
  have hpac := hac.prod hac
  have hfullν : ∀ n, FiniteArity.FeasibleOrder ν A Y n :=
    fun n => (DecoratedKernel.pi_absolutelyContinuous hac n).ae_le (hfull n)
  have hi : Integrable (Function.uncurry Y) (ν.prod ν) :=
    Integrable.of_bound hY.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hprob := physicalObjective_add_density_le A hsym hA Y hi
    (hpac.ae_le hYsym) (hpac.ae_le hzero) hfullν
  have hnormal : μ = (μ univ) • ν := by
    dsimp [ν, ProbabilityTheory.cond]
    rw [Measure.restrict_univ, smul_smul,
      ENNReal.mul_inv_cancel hmass (measure_ne_top μ univ), one_smul]
  have hproduct : μ.prod μ = (μ univ) ^ 2 • ν.prod ν := by
    calc
      μ.prod μ = ((μ univ) • ν).prod ((μ univ) • ν) :=
        congrArg₂ Measure.prod hnormal hnormal
      _ = (μ univ) ^ 2 • ν.prod ν := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_two]
  have hscale (f : Ω × Ω → ℝ) :
      (∫ p, f p ∂μ.prod μ) = (μ.real univ) ^ 2 * ∫ p, f p ∂ν.prod ν := by
    rw [hproduct, integral_smul_measure]
    simp only [ENNReal.toReal_pow, measureReal_def, smul_eq_mul]
  have hobjective : physicalObjective μ Y = (μ.real univ) ^ 2 * physicalObjective ν Y := by
    unfold physicalObjective
    rw [hscale]
    ring
  have hdensity : physicalDensity μ A = (μ.real univ) ^ 2 * physicalDensity ν A := by
    unfold physicalDensity
    rw [hscale]
    ring
  rw [hobjective, hdensity, ← mul_add]
  have hscaled := mul_le_mul_of_nonneg_left hprob (sq_nonneg (μ.real univ))
  linarith
end Erdos1017.FiniteCappedSamplingCost
end
end
-- IndependentHeadSupport
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Erdos1017.FiniteCappedSamplingCost
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem integral_rescaled_pair (I R : Set Ω) (t : ℝ≥0∞) (ht : t ≠ ⊤)
    (f : Ω × Ω → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ p, ‖f p‖ ≤ B) :
    (∫ p, f p ∂(t • μ.restrict I + μ.restrict R).prod
      (t • μ.restrict I + μ.restrict R)) =
      t.toReal ^ 2 * (∫ p, f p ∂(μ.restrict I).prod (μ.restrict I)) +
        t.toReal * (∫ p, f p ∂(μ.restrict I).prod (μ.restrict R)) +
        t.toReal * (∫ p, f p ∂(μ.restrict R).prod (μ.restrict I)) +
        ∫ p, f p ∂(μ.restrict R).prod (μ.restrict R) := by
  let : IsFiniteMeasure (t • μ.restrict I) := (μ.restrict I).smul_finite ht
  have hi (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add,
    integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _),
    integral_add_measure (hi _) (hi _)]
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    integral_smul_measure, ENNReal.toReal_mul, smul_eq_mul]
  ring
private theorem restricted_pair_mass (I R : Set Ω) :
    ((μ.restrict I).prod (μ.restrict R)).real univ = μ.real I * μ.real R := by
  rw [← Set.univ_prod_univ, measureReal_prod_prod,
    measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
theorem independent_head_support_at_mass
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (B : ℝ) (hB : ∀ p : Ω × Ω, ‖Y p.1 p.2‖ ≤ B)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (I R : Set Ω) (_hI : MeasurableSet I) (_hR : MeasurableSet R)
    (hIpos : 0 < μ I) (_hdisjoint : Disjoint I R)
    (hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I), A p.1 p.2 = false)
    (hjoin : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict R), A p.1 p.2 = true)
    (z : ℝ) (hz : 0 ≤ z) :
    let r := μ.real R
    let HI := (∫ p, Y p.1 p.2 ∂(μ.restrict I).prod (μ.restrict R)) / μ.real I
    let Q := ∫ p, (1 - if A p.1 p.2 = true then (1 : ℝ) else 0)
      ∂(μ.restrict R).prod (μ.restrict R)
    physicalObjective (μ.restrict R) Y ≤
      25 * z ^ 2 / 48 + (r / 24 - HI) * z + r ^ 2 / 48 + Q / 2 := by
  let a := μ.real I
  let r := μ.real R
  let HI := (∫ p, Y p.1 p.2 ∂(μ.restrict I).prod (μ.restrict R)) / a
  let Q := ∫ p, (1 - if A p.1 p.2 = true then (1 : ℝ) else 0)
    ∂(μ.restrict R).prod (μ.restrict R)
  let G : Ω × Ω → ℝ := fun p => if A p.1 p.2 = true then 1 else 0
  let F : Ω × Ω → ℝ := fun p => Y p.1 p.2 + G p
  have ha : 0 < a := ENNReal.toReal_pos hIpos.ne' (measure_ne_top μ I)
  have hG : Measurable G :=
    (measurable_of_countable (fun b : Bool => if b = true then (1 : ℝ) else 0)).comp hA
  have hGb (p : Ω × Ω) : ‖G p‖ ≤ 1 := by dsimp [G]; split_ifs <;> norm_num
  have hF : Measurable F := hY.add hG
  have hFb (p : Ω × Ω) : ‖F p‖ ≤ B + 1 :=
    (norm_add_le _ _).trans (add_le_add (hB p) (hGb p))
  have hiY (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] :
      Integrable (fun p => Y p.1 p.2) ν :=
    Integrable.of_bound hY.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hiG (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] : Integrable G ν :=
    Integrable.of_bound hG.aestronglyMeasurable 1 (Filter.Eventually.of_forall hGb)
  have hFsym : ∀ᵐ p ∂μ.prod μ, F p = F p.swap := by
    filter_upwards [hYsym] with p hp
    dsimp [F, G]
    rw [hp, hsym p.1 p.2]
  have hII : (∫ p, F p ∂(μ.restrict I).prod (μ.restrict I)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hind, ae_mono (Measure.prod_mono Measure.restrict_le_self
      Measure.restrict_le_self) hzero] with p hp hz
    simp only [F, G, hp, Bool.false_eq_true, ite_false, hz hp, add_zero, Pi.zero_apply]
  have hIR : (∫ p, F p ∂(μ.restrict I).prod (μ.restrict R)) =
      (∫ p, Y p.1 p.2 ∂(μ.restrict I).prod (μ.restrict R)) + a * r := by
    rw [integral_add (hiY _) (hiG _)]
    have he : (∫ p, G p ∂(μ.restrict I).prod (μ.restrict R)) = a * r := by
      have heq : G =ᵐ[(μ.restrict I).prod (μ.restrict R)] fun _ => 1 :=
        hjoin.mono (fun p hp => by simp only [G, hp, ite_true])
      rw [integral_congr_ae heq, integral_const, restricted_pair_mass,
        smul_eq_mul, mul_one]
    rw [he]
  have hRI : (∫ p, F p ∂(μ.restrict R).prod (μ.restrict I)) =
      ∫ p, F p ∂(μ.restrict I).prod (μ.restrict R) := by
    calc
      _ = ∫ p, F p.swap ∂(μ.restrict R).prod (μ.restrict I) :=
        integral_congr_ae (ae_mono (Measure.prod_mono Measure.restrict_le_self
          Measure.restrict_le_self) hFsym)
      _ = _ := integral_prod_swap F
  have hRR : (∫ p, F p ∂(μ.restrict R).prod (μ.restrict R)) =
      2 * physicalObjective (μ.restrict R) Y + r ^ 2 - Q := by
    have hQ : Q = r ^ 2 - ∫ p, G p ∂(μ.restrict R).prod (μ.restrict R) := by
      dsimp only [Q]
      rw [integral_sub (integrable_const 1) (hiG _), integral_const,
        restricted_pair_mass, smul_eq_mul, mul_one]
      change r * r - _ = r ^ 2 - _
      ring
    rw [integral_add (hiY _) (hiG _)]
    unfold physicalObjective
    linarith
  let t := ENNReal.ofReal (z / a)
  let ν := t • μ.restrict I + μ.restrict R
  have ht : t ≠ ⊤ := ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (t • μ.restrict I) := (μ.restrict I).smul_finite ht
  have htval : t.toReal = z / a := ENNReal.toReal_ofReal (div_nonneg hz ha.le)
  have hac : ν ≪ μ := Measure.AbsolutelyContinuous.add_left
    (Measure.absolutelyContinuous_restrict.smul_left t) Measure.absolutelyContinuous_restrict
  have hfullν : ∀ n, FiniteArity.FeasibleOrder ν A Y n :=
    fun n => (DecoratedKernel.pi_absolutelyContinuous hac n).ae_le (hfull n)
  have hsupport := physicalObjective_add_density_le_mass_sq (μ := ν)
    A hsym hA Y hY B hB ((hac.prod hac).ae_le hYsym) ((hac.prod hac).ae_le hzero) hfullν
  have hmass : ν.real univ = z + r := by
    dsimp only [ν]
    rw [measureReal_add_apply]
    simp only [measureReal_def, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.toReal_mul, htval]
    change z / a * a + r = z + r
    rw [div_mul_cancel₀ z ha.ne']
  have hsum := integral_rescaled_pair (μ := μ) I R t ht F hF (B + 1) hFb
  rw [htval, hII, hRI, hIR, hRR] at hsum
  have hcross : z / a *
      ((∫ p, Y p.1 p.2 ∂(μ.restrict I).prod (μ.restrict R)) + a * r) =
      z * HI + z * r := by
    dsimp only [HI]
    field_simp [ha.ne']
  rw [hcross] at hsum
  have hsumν : (∫ p, F p ∂ν.prod ν) =
      2 * physicalObjective ν Y + 2 * physicalDensity ν A := by
    rw [integral_add (hiY _) (hiG _)]
    unfold physicalObjective physicalDensity
    dsimp only [G]
    ring
  rw [hmass] at hsupport
  change (∫ p, F p ∂ν.prod ν) = _ at hsum
  rw [hsumν] at hsum
  change physicalObjective (μ.restrict R) Y ≤
    25 * z ^ 2 / 48 + (r / 24 - HI) * z + r ^ 2 / 48 + Q / 2
  nlinarith
theorem independent_head_support_optimized
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (B : ℝ) (hB : ∀ p : Ω × Ω, ‖Y p.1 p.2‖ ≤ B)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (I R : Set Ω) (hI : MeasurableSet I) (hR : MeasurableSet R)
    (hIpos : 0 < μ I) (hdisjoint : Disjoint I R)
    (hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I), A p.1 p.2 = false)
    (hjoin : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict R), A p.1 p.2 = true) :
    let r := μ.real R
    let HI := (∫ p, Y p.1 p.2 ∂(μ.restrict I).prod (μ.restrict R)) / μ.real I
    let Q := ∫ p, (1 - if A p.1 p.2 = true then (1 : ℝ) else 0)
      ∂(μ.restrict R).prod (μ.restrict R)
    physicalObjective (μ.restrict R) Y ≤
      r ^ 2 / 48 + Q / 2 - (12 / 25) * (max (HI - r / 24) 0) ^ 2 := by
  let r := μ.real R
  let HI := (∫ p, Y p.1 p.2 ∂(μ.restrict I).prod (μ.restrict R)) / μ.real I
  let Q := ∫ p, (1 - if A p.1 p.2 = true then (1 : ℝ) else 0)
    ∂(μ.restrict R).prod (μ.restrict R)
  let t := max (HI - r / 24) 0
  have ht : 0 ≤ t := le_max_right _ _
  have h := independent_head_support_at_mass A hsym hA Y hY B hB hYsym hzero hfull
    I R hI hR hIpos hdisjoint hind hjoin ((24 / 25) * t) (mul_nonneg (by norm_num) ht)
  change physicalObjective (μ.restrict R) Y ≤
    25 * ((24 / 25) * t) ^ 2 / 48 + (r / 24 - HI) * ((24 / 25) * t) +
      r ^ 2 / 48 + Q / 2 at h
  change physicalObjective (μ.restrict R) Y ≤ r ^ 2 / 48 + Q / 2 - (12 / 25) * t ^ 2
  by_cases hpos : 0 ≤ HI - r / 24
  · have he : t = HI - r / 24 := max_eq_left hpos
    rw [he] at h ⊢
    nlinarith
  · have he : t = 0 := max_eq_right (le_of_not_ge hpos)
    rw [he] at h ⊢
    nlinarith
end Erdos1017.FiniteCappedSamplingCost
end
end
