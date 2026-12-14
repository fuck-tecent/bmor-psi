import Conjectures.Erdos.P1017.Part026
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- FullForwardPeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel
def forwardPeakGap (d c m : ℝ) : ℝ :=
  ForwardPeak.peakGap (-m) (2 * (c - m * d) + m) (2 * c - (1 - 2 * d))
namespace SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def forwardClassMass (S : SelectedHighLowStructure W m) (q : Ω × Ω → ℝ) (i : S.I) : ℝ :=
  (missingFlowEndpointLaw μ q).real (S.collapsedPartLabel ⁻¹' {some i})
namespace IsFullForwardFlow
variable {S : SelectedHighLowStructure W m} {q r : Ω × Ω → ℝ}
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem classMass_properties (hq : S.IsFullForwardFlow q) :
    (∀ i, S.forwardClassMass q i ∈ Icc (0 : ℝ) 1) ∧
      Summable (S.forwardClassMass q) ∧ (∑' i, S.forwardClassMass q i) ≤ 1 := by
  let := hq.endpoint_probability
  let : Countable S.I := S.hI.to_subtype
  exact ⟨fun i => ⟨MultipartiteClassMasses.classMass_nonneg _ _ i,
      MultipartiteClassMasses.classMass_le_one _ i⟩,
    MultipartiteClassMasses.classMass_summable _ S.measurable_collapsedPartLabel,
    MultipartiteClassMasses.tsum_classMass_le_one _ S.measurable_collapsedPartLabel⟩
theorem classMass_affine (hq : S.IsFullForwardFlow q) (hr : S.IsFullForwardFlow r)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (i : S.I) :
    S.forwardClassMass (fun p => (1 - θ) * q p + θ * r p) i =
      ForwardPeak.affineMass (S.forwardClassMass q) (S.forwardClassMass r) θ i := by
  let A := S.collapsedPartLabel ⁻¹' {some i}
  have hA : MeasurableSet A := S.measurable_collapsedPartLabel (by trivial)
  have hmass (u : Ω × Ω → ℝ) (hu : S.IsFullForwardFlow u) :
      S.forwardClassMass u i = μ.real A + ∫ x in A, MissingFlow.direction μ u x ∂μ := by
    have h := integrableTilt_real_set (MissingFlow.direction μ u)
      (MissingFlow.integrable_direction hu.integrable)
      (MissingFlow.direction_ge_neg_one hu.nonnegative hu.supply_le_one)
      1 ⟨by norm_num, le_rfl⟩ A hA
    simpa only [forwardClassMass, missingFlowEndpointLaw, A, one_mul] using h
  have hdir : (∫ x in A, MissingFlow.direction μ (fun p => (1 - θ) * q p + θ * r p) x ∂μ) =
      (1 - θ) * (∫ x in A, MissingFlow.direction μ q x ∂μ) +
        θ * ∫ x in A, MissingFlow.direction μ r x ∂μ := by
    rw [integral_congr_ae (Measure.absolutelyContinuous_restrict.ae_le (hq.direction_affine hr θ)),
      integral_add ((MissingFlow.integrable_direction hq.integrable).restrict.const_mul _)
        ((MissingFlow.integrable_direction hr.integrable).restrict.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hmass _ (hq.convex hr θ hθ), hdir]
  unfold ForwardPeak.affineMass
  rw [hmass q hq, hmass r hr]
  ring
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem missing_density_eq_classMass_sq (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    1 - 2 * density hq.endpoint = ∑' i, (S.forwardClassMass q i) ^ 2 := by
  let := hq.endpoint_probability
  let : Countable S.I := S.hI.to_subtype
  apply MultipartiteClassMasses.one_sub_two_density_eq_tsum_classMass_sq
    hq.endpoint S.collapsedPartLabel S.measurable_collapsedPartLabel
  filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
  split_ifs at hp ⊢ <;> exact hp
theorem objective_le_peak_sq (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    objective hq.endpoint ≤ (ForwardPeak.massPeak (S.forwardClassMass q)) ^ 2 := by
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hbdd : BddAbove (insert (0 : ℝ) (range (S.forwardClassMass q))) := by
    refine ⟨1, ?_⟩
    rintro x (rfl | ⟨i, rfl⟩)
    · exact zero_le_one
    · exact (hq.classMass_properties.1 i).2
  apply MultipartiteClassMasses.objective_le_class_bound_sq hq.endpoint (hq.endpoint_fullFeasible hW.full)
    S.collapsedPartLabel S.measurable_collapsedPartLabel
  · filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
    split_ifs at hp ⊢ <;> exact hp
  · intro i
    exact le_csSup hbdd (Or.inr (mem_range_self i))
theorem exists_separated_peak (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∃ i, 0 < S.forwardClassMass q i ∧
      ForwardPeak.massPeak (S.forwardClassMass q) = S.forwardClassMass q i ∧
      0 < forwardPeakGap d c m ∧
      ForwardPeak.IsSeparatedPeak (S.forwardClassMass q) (forwardPeakGap d c m) i := by
  have hs := hW.strict_gap_structure hd hgap
  have hgamma : 0 < 2 * (c - m * d) + m := hs.gamma_pos
  have hbase := Benchmark.benchmark_ge_missing ⟨hd.1.le, hd.2.le⟩
  have hdelta : 0 < 2 * c - (1 - 2 * d) := by linarith
  have hE := hq.energy_nonnegative hW hd hgap
  have hbudget := hq.endpoint_budget hW
  have hcost := hq.objective_le_peak_sq hW hd hgap
  have hreturn := hq.endpoint_density_gt hW hd hgap
  have hmass := hq.classMass_properties
  exact ForwardPeak.exists_separated_peak_of_summable_budget (S.forwardClassMass q)
    hmass.2.1 (fun i => (hmass.1 i).1) hmass.2.2 hgamma hdelta (neg_nonneg.mpr hs.multiplier_neg.le)
    (hq.missing_density_eq_classMass_sq hW hd hgap).symm.le
    (show 1 - 2 * density hq.endpoint < 1 - 2 * d by linarith)
    (show 2 * (c - m * d) + m = (1 - -m) * (1 - 2 * d) + (2 * c - (1 - 2 * d)) by ring)
    (show 2 * (c - m * d) + m ≤
      2 * (ForwardPeak.massPeak (S.forwardClassMass q)) ^ 2 - -m * (1 - 2 * density hq.endpoint) by
      nlinarith)
end IsFullForwardFlow
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem exists_unique_common_forward_peak (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 < forwardPeakGap d c m ∧ ∃! i : S.I, ∀ (q : Ω × Ω → ℝ), S.IsFullForwardFlow q →
      0 < S.forwardClassMass q i ∧
      ForwardPeak.massPeak (S.forwardClassMass q) = S.forwardClassMass q i ∧
      ForwardPeak.IsSeparatedPeak (S.forwardClassMass q) (forwardPeakGap d c m) i := by
  obtain ⟨q₀, hq₀⟩ := S.exists_fullForwardFlow
  obtain ⟨i₀, _, _, hΔ, hi₀⟩ := hq₀.exists_separated_peak hW hd hgap
  have hall (q : Ω × Ω → ℝ) (hq : S.IsFullForwardFlow q) :
      0 < S.forwardClassMass q i₀ ∧
      ForwardPeak.massPeak (S.forwardClassMass q) = S.forwardClassMass q i₀ ∧
      ForwardPeak.IsSeparatedPeak (S.forwardClassMass q) (forwardPeakGap d c m) i₀ := by
    have hpeak (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
        ∃ i, ForwardPeak.IsSeparatedPeak
          (ForwardPeak.affineMass (S.forwardClassMass q₀) (S.forwardClassMass q) θ)
          (forwardPeakGap d c m) i := by
      obtain ⟨i, _, _, _, hi⟩ := (hq₀.convex hq θ hθ).exists_separated_peak hW hd hgap
      have heq : S.forwardClassMass (fun p => (1 - θ) * q₀ p + θ * q p) =
          ForwardPeak.affineMass (S.forwardClassMass q₀) (S.forwardClassMass q) θ :=
        funext (hq₀.classMass_affine hq θ hθ)
      rw [heq] at hi
      exact ⟨i, hi⟩
    obtain ⟨i, hi⟩ := ForwardPeak.exists_common_separated_peak
      (S.forwardClassMass q₀) (S.forwardClassMass q) hq₀.classMass_properties.1
      hq.classMass_properties.1 (forwardPeakGap d c m) hΔ hpeak
    have hstart : ForwardPeak.IsSeparatedPeak (S.forwardClassMass q₀) (forwardPeakGap d c m) i := by
      intro j hj
      simpa only [ForwardPeak.affineMass, sub_zero, one_mul, zero_mul, add_zero] using
        hi 0 ⟨le_rfl, zero_le_one⟩ j hj
    have heq : i = i₀ := hstart.unique hi₀ hΔ
    have hend : ForwardPeak.IsSeparatedPeak (S.forwardClassMass q) (forwardPeakGap d c m) i₀ := by
      have hh := hi 1 ⟨zero_le_one, le_rfl⟩
      rw [heq] at hh
      intro j hj
      simpa only [ForwardPeak.affineMass, sub_self, zero_mul, one_mul, zero_add] using hh j hj
    obtain ⟨j, hj, hmax, _, hsep⟩ := hq.exists_separated_peak hW hd hgap
    have hjEq : j = i₀ := hsep.unique hend hΔ
    exact ⟨hjEq ▸ hj, hjEq ▸ hmax, hend⟩
  refine ⟨hΔ, i₀, hall, ?_⟩
  intro j hj
  exact (hj q₀ hq₀).2.2.unique hi₀ hΔ
theorem forward_slope_mem_Ioo (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    -m ∈ Ioo (0 : ℝ) 2 := by
  have hs := hW.strict_gap_structure hd hgap
  refine ⟨neg_pos.mpr hs.multiplier_neg, ?_⟩
  obtain ⟨q, hq⟩ := S.exists_fullForwardFlow
  obtain ⟨i, _, hpeak, _, _⟩ := hq.exists_separated_peak hW hd hgap
  have hmass := hq.classMass_properties
  have hsumSq : Summable (fun j => (S.forwardClassMass q j) ^ 2) :=
    hmass.2.1.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => by
      nlinarith [(hmass.1 j).1, (hmass.1 j).2])
  have hsingle : (S.forwardClassMass q i) ^ 2 ≤ 1 - 2 * density hq.endpoint :=
    (hsumSq.le_tsum i (fun j _ => sq_nonneg _)).trans_eq
      (hq.missing_density_eq_classMass_sq hW hd hgap).symm
  have hE := hq.energy_nonnegative hW hd hgap
  have hbudget := hq.endpoint_budget hW
  have hcost := hq.objective_le_peak_sq hW hd hgap
  rw [hpeak] at hcost
  have hgamma : 0 < 2 * (c - m * d) + m := hs.gamma_pos
  by_contra hnot
  have hlarge : 2 ≤ -m := le_of_not_gt hnot
  have hmissing : 0 ≤ 1 - 2 * density hq.endpoint := (sq_nonneg _).trans hsingle
  nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) hmissing]
end SelectedHighLowStructure
end Erdos1017.CappedModel
end
end
-- WholeRowMissingMass
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
def SelectedHighLowStructure.sameAtomRelation {W : Model Ω μ} {m : ℝ}
    (S : SelectedHighLowStructure W m) : Set (Ω × Ω) :=
  {p | S.ρ p.1 = S.ρ p.2 ∧ S.ρ p.1 ∈ S.I}
def SelectedHighLowStructure.ownIndependentMass {W : Model Ω μ} {m : ℝ}
    (S : SelectedHighLowStructure W m) (y : Ω) : ℝ :=
  μ.real {x | (x, y) ∈ S.sameAtomRelation}
def SelectedHighLowStructure.outsideSectionMass {W : Model Ω μ} {m : ℝ}
    (S : SelectedHighLowStructure W m) (y : Ω) : ℝ :=
  MissingFlow.columnMass μ (actualZeroRelation W m S.ρ) y
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem SelectedHighLowStructure.measurableSet_sameAtomRelation
    {W : Model Ω μ} {m : ℝ} (S : SelectedHighLowStructure W m) :
    MeasurableSet S.sameAtomRelation := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  exact (measurableSet_eq_fun (S.hρ.measurable.comp measurable_fst)
    (S.hρ.measurable.comp measurable_snd)).inter
    (S.hρ.measurable.comp measurable_fst S.hI.measurableSet)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem SelectedHighLowStructure.measurable_ownIndependentMass
    {W : Model Ω μ} {m : ℝ} (S : SelectedHighLowStructure W m) :
    Measurable S.ownIndependentMass :=
  (measurable_measure_prodMk_right (μ := μ) S.measurableSet_sameAtomRelation).ennreal_toReal
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem SelectedHighLowStructure.measurable_outsideSectionMass
    {W : Model Ω μ} {m : ℝ} (S : SelectedHighLowStructure W m) :
    Measurable S.outsideSectionMass :=
  MissingFlow.measurable_columnMass (μ := μ)
    (actualZeroRelation W m S.ρ) (measurableSet_actualZeroRelation W m S.ρ S.hρ)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem SelectedHighLowStructure.ownIndependentMass_eq_fiber
    {W : Model Ω μ} {m : ℝ} (S : SelectedHighLowStructure W m)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I) (y : Ω) (hy : S.ρ y = r) :
    S.ownIndependentMass y = μ.real {x | S.ρ x = r} := by
  have heq : {x | (x, y) ∈ S.sameAtomRelation} = {x | S.ρ x = r} := by
    ext x
    constructor
    · rintro ⟨hxy, hI⟩
      exact hxy.trans hy
    · intro hx
      exact ⟨hx.trans hy.symm, hx ▸ hr⟩
  exact congrArg μ.real heq
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem SelectedHighLowStructure.ownIndependentMass_eq_zero_of_not_mem
    {W : Model Ω μ} {m : ℝ} (S : SelectedHighLowStructure W m)
    (y : Ω) (hy : S.ρ y ∉ S.I) : S.ownIndependentMass y = 0 := by
  have heq : {x | (x, y) ∈ S.sameAtomRelation} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hy (hx.1 ▸ hx.2)
  simp only [SelectedHighLowStructure.ownIndependentMass, heq, measureReal_empty]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem section_union_real_eq_add_right
    (A Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) (hdisj : Disjoint A Z)
    (y : Ω) :
    μ.real {x | (x, y) ∈ A ∪ Z} =
      μ.real {x | (x, y) ∈ A} + μ.real {x | (x, y) ∈ Z} := by
  have hsecZ : MeasurableSet {x | (x, y) ∈ Z} := measurable_prodMk_right hZ
  have hsecDisj : Disjoint {x | (x, y) ∈ A} {x | (x, y) ∈ Z} := by
    apply Set.disjoint_left.mpr
    intro x hxA hxZ
    exact Set.disjoint_left.mp hdisj hxA hxZ
  have hsecUnion : {x | (x, y) ∈ A ∪ Z} =
      {x | (x, y) ∈ A} ∪ {x | (x, y) ∈ Z} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_union]
  rw [hsecUnion, measureReal_union hsecDisj hsecZ]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem degree_mass (r : Lp ℝ 2 μ) :
    wholeRowDegree r = μ.real {x | 0 < r x} := by
  let s := {x | 0 < r x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (Lp.stronglyMeasurable r).measurable
  have hfun : (fun x => if 0 < r x then (1 : ℝ) else 0) = s.indicator (fun _ => 1) := by
    funext x
    by_cases hx : 0 < r x
    · have hsx : x ∈ s := hx
      simp only [hx, ↓reduceIte, Set.indicator_of_mem hsx]
    · have hsx : x ∉ s := hx
      simp only [hx, ↓reduceIte, Set.indicator_of_notMem hsx]
  rw [wholeRowDegree, hfun]
  change (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real s
  exact integral_indicator_one hs
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem one_sub_degree_mass (r : Lp ℝ 2 μ) :
    1 - wholeRowDegree r = μ.real {x | r x ≤ 0} := by
  let s := {x | 0 < r x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (Lp.stronglyMeasurable r).measurable
  have hcompl : {x | r x ≤ 0} = sᶜ := by
    ext x
    change (r x ≤ 0) ↔ ¬ (0 < r x)
    exact (not_lt).symm
  rw [degree_mass, hcompl, measureReal_compl hs, probReal_univ]
theorem SelectedHighLowStructure.ae_sameAtomRelation_zero
    {d c m : ℝ} {W : Model Ω μ} (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, p ∈ S.sameAtomRelation →
      shiftedKernel W m p.1 p.2 = 0 := by
  have hsupport := (hW.strict_gap_structure hd hgap).strict_support
  have hzero (r : Lp ℝ 2 μ) (hr : r ∈ S.I) :
      ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r → S.ρ p.2 = r →
        shiftedKernel W m p.1 p.2 = 0 := by
    let Br := {x | S.ρ x = r}
    have hBr := (S.hfibers r hr).1
    have hrr := shiftedKernel_zero_of_adjacency_zero W m hW.moment_mem hsupport
      Br Br (S.hfibers r hr).2.2.1
    rw [Measure.prod_restrict] at hrr
    have hglobal := (ae_restrict_iff' (hBr.prod hBr)).mp hrr
    filter_upwards [hglobal] with p hp hpr hps
    exact hp ⟨hpr, hps⟩
  have hall : ∀ᵐ p ∂μ.prod μ, ∀ r ∈ S.I,
      S.ρ p.1 = r → S.ρ p.2 = r → shiftedKernel W m p.1 p.2 = 0 := by
    apply (ae_ball_iff S.hI).mpr
    intro r hr
    exact hzero r hr
  filter_upwards [hall] with p hp hA
  exact hp (S.ρ p.1) hA.2 rfl hA.1.symm
theorem SelectedHighLowStructure.ae_zero_iff_sameAtom_or_relation
    {d c m : ℝ} {W : Model Ω μ} (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 ↔
      p ∈ S.sameAtomRelation ∨ p ∈ actualZeroRelation W m S.ρ := by
  filter_upwards [S.hcoverage, S.ae_sameAtomRelation_zero hW hd hgap]
    with p hcover hA
  constructor
  · intro hzero
    rcases hcover hzero with ⟨r, hr, hx, hy⟩ | hZ
    · exact Or.inl ⟨hx.trans hy.symm, hx ▸ hr⟩
    · exact Or.inr hZ
  · rintro (hAtom | hZ)
    · exact hA hAtom
    · exact hZ.1
theorem SelectedHighLowStructure.ae_missing_mass_decomposition
    {d c m : ℝ} {W : Model Ω μ} (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ y ∂μ, 1 - adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) y =
      S.ownIndependentMass y + S.outsideSectionMass y := by
  let K := shiftedKernel W m
  let A := S.sameAtomRelation
  let Z := actualZeroRelation W m S.ρ
  have hsupport := (hW.strict_gap_structure hd hgap).strict_support
  have hdegree := ae_degree_eq_wholeRowDegree W m S.ρ S.hrow hsupport
  have hzero := S.ae_zero_iff_sameAtom_or_relation hW hd hgap
  have hzeroSwap :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hzero
  have hKsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hzeroIncoming : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 ↔
      p.swap ∈ A ∪ Z := by
    filter_upwards [hzeroSwap, hKsym] with p hz hs
    change (K p.2 p.1 = 0 ↔ p.swap ∈ A ∨ p.swap ∈ Z) at hz
    rw [hs]
    exact hz
  have hzeroSections := Measure.ae_ae_of_ae_prod hzeroIncoming
  have hnonnegSections := Measure.ae_ae_of_ae_prod
    (hW.moment_mem.mono fun _ hp => hp.1)
  have hA : MeasurableSet A := S.measurableSet_sameAtomRelation
  have hZ : MeasurableSet Z := measurableSet_actualZeroRelation W m S.ρ S.hρ
  have hdisj : Disjoint A Z := by
    apply Set.disjoint_left.mpr
    intro p hpA hpZ
    exact hpZ.2 hpA.1
  filter_upwards [hdegree, S.hrow, hzeroSections, hnonnegSections]
    with y hgy hrowy hzeroY hnonnegY
  have hmeasure : μ.real {x | S.ρ y x ≤ 0} = μ.real {x | (x, y) ∈ A ∪ Z} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hrowy, hzeroY, hnonnegY] with x hr hz hn

    change (S.ρ y x ≤ 0) ↔ (y, x).swap ∈ A ∪ Z
    rw [hr]
    constructor
    · intro h
      exact hz.mp (le_antisymm h hn)
    · intro h
      exact (hz.mpr h).le
  calc
    1 - adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) y =
        μ.real {x | S.ρ y x ≤ 0} := by rw [hgy]; exact one_sub_degree_mass (S.ρ y)
    _ = μ.real {x | (x, y) ∈ A ∪ Z} := hmeasure
    _ = S.ownIndependentMass y + S.outsideSectionMass y :=
      section_union_real_eq_add_right A Z hZ hdisj y
end Erdos1017.CappedModel
end
end
-- SelectedAtomAvoidance
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
def SelectedHighLowStructure.reducedZeroRelation {W : Model Ω μ} {m : ℝ}
    (S : SelectedHighLowStructure W m) (r : Lp ℝ 2 μ) : Set (Ω × Ω) :=
  {p | p ∈ actualZeroRelation W m S.ρ ∧ S.ρ p.1 ≠ r}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem SelectedHighLowStructure.measurableSet_reducedZeroRelation
    {W : Model Ω μ} {m : ℝ} (S : SelectedHighLowStructure W m)
    (r : Lp ℝ 2 μ) : MeasurableSet (S.reducedZeroRelation r) := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  exact (measurableSet_actualZeroRelation W m S.ρ S.hρ).inter
    (S.hρ.measurable.comp measurable_fst (measurableSet_singleton r)).compl
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem SelectedHighLowStructure.outsideSectionMass_eq_deleted_add_reduced
    {W : Model Ω μ} {m : ℝ} (S : SelectedHighLowStructure W m)
    (r : Lp ℝ 2 μ) (y : Ω) :
    S.outsideSectionMass y =
      μ.real {x | (x, y) ∈ actualZeroRelation W m S.ρ ∧ S.ρ x = r} +
        MissingFlow.columnMass μ (S.reducedZeroRelation r) y := by
  let Z := actualZeroRelation W m S.ρ
  let Br := {x | S.ρ x = r}
  have hBr : MeasurableSet Br := by
    let : MeasurableSpace (Lp ℝ 2 μ) := borel _
    let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
    exact S.hρ.measurable (measurableSet_singleton r)
  have hsplit := measureReal_inter_add_sdiff (μ := μ)
    (s := {x | (x, y) ∈ Z}) hBr
  have hleft : {x | (x, y) ∈ Z ∧ S.ρ x = r} = {x | (x, y) ∈ Z} ∩ Br := rfl
  have hright : {x | (x, y) ∈ S.reducedZeroRelation r} =
      {x | (x, y) ∈ Z} \ Br := by
    ext x
    change ((x, y) ∈ Z ∧ S.ρ x ≠ r) ↔ ((x, y) ∈ Z ∧ ¬S.ρ x = r)
    simp only [ne_eq]
  change μ.real {x | (x, y) ∈ Z} =
    μ.real {x | (x, y) ∈ Z ∧ S.ρ x = r} +
      μ.real {x | (x, y) ∈ S.reducedZeroRelation r}
  rw [hleft, hright]
  exact hsplit.symm
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem ae_forward_wholeFiberMissingSet_relation
    (K : Ω → Ω → ℝ) (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R)
    (r : Lp ℝ 2 μ)
    (hrows : ∀ᵐ x ∂μ.restrict {x | R x = r}, K x =ᵐ[μ] (r : Ω → ℝ))
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2) :
    ∀ᵐ x ∂μ.restrict {x | R x = r}, ∀ᵐ y ∂μ,
      (K x y = 0 ∧ R x ≠ R y) ↔ y ∈ KernelOperator.wholeFiberMissingSet R r := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hrmeas : MeasurableSet {x | R x = r} := hR.measurable (measurableSet_singleton r)
  filter_upwards [hrows, ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hK0),
    ae_restrict_mem hrmeas] with x hx hk hxr
  filter_upwards [hx, hk] with y hxy hky
  change (K x y = 0 ∧ R x ≠ R y) ↔ (R y ≠ r ∧ r y ≤ 0)
  rw [hxr, hxy]
  constructor
  · rintro ⟨hz, hne⟩
    exact ⟨hne.symm, hz.le⟩
  · rintro ⟨hne, hle⟩
    exact ⟨le_antisymm hle (hxy ▸ hky), hne.symm⟩
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem SelectedHighLowStructure.ae_outsideSectionMass_eq_missingRegion_on_fiber
    {d c m : ℝ} {W : Model Ω μ} (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m) (r : Lp ℝ 2 μ) (hr : r ∈ S.I) :
    ∀ᵐ y ∂μ.restrict {y | S.ρ y = r},
      S.outsideSectionMass y = μ.real (KernelOperator.wholeFiberMissingSet S.ρ r) := by
  let Z := actualZeroRelation W m S.ρ
  let N := KernelOperator.wholeFiberMissingSet S.ρ r
  have hrows := (S.hfibers r hr).2.2.2.rows.mono (fun _ hx => hx.1)
  have hsection := ae_forward_wholeFiberMissingSet_relation
    (shiftedKernel W m) S.ρ S.hρ r hrows (hW.moment_mem.mono fun _ hp => hp.1)
  have hsym := ae_restrict_of_ae (s := {y | S.ρ y = r})
    (Measure.ae_ae_of_ae_prod (actualZeroRelation_symm W m S.ρ))
  filter_upwards [hsection, hsym] with y hsec hsy
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hsec, hsy] with x hx hy

  change ((x, y) ∈ Z) ↔ x ∈ N
  exact hy.symm.trans hx
theorem SelectedHighLowStructure.one_sub_wholeRowDegree_eq_fiber_add_missing
    {d c m : ℝ} {W : Model Ω μ} (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I) :
    1 - wholeRowDegree r = μ.real {x | S.ρ x = r} +
      μ.real (KernelOperator.wholeFiberMissingSet S.ρ r) := by
  let Br := {x | S.ρ x = r}
  have hBr := S.hfibers r hr
  have hmass := ae_restrict_of_ae (s := Br) (S.ae_missing_mass_decomposition hW hd hgap)
  have hdegree := wholeRowFiber_degree W m S.ρ r hBr.2.2.2
  have hsection := S.ae_outsideSectionMass_eq_missingRegion_on_fiber hW r hr
  obtain ⟨y, _, hy, hgy, hmy, hsy⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hBr.2.1.ne'
      ((ae_restrict_mem hBr.1).and (hdegree.and (hmass.and hsection)))
  rw [hgy] at hmy
  rw [S.ownIndependentMass_eq_fiber r hr y hy, hsy] at hmy
  exact hmy
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem incident_fiber_mass_le_missing
    (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R) (r u : Lp ℝ 2 μ)
    (hru : r ≠ u)
    (hzero : (r : Ω → ℝ) =ᵐ[μ.restrict {x | R x = u}] fun _ => 0) :
    μ.real {x | R x = u} ≤ μ.real (KernelOperator.wholeFiberMissingSet R r) := by
  let F := {x | R x = u}
  let N := KernelOperator.wholeFiberMissingSet R r
  have hF : MeasurableSet F := by
    let : MeasurableSpace (Lp ℝ 2 μ) := borel _
    have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
    exact hR.measurable (measurableSet_singleton u)
  have hsub : F ≤ᵐ[μ] N := by
    apply (ae_restrict_iff' hF).mp
    filter_upwards [hzero, ae_restrict_mem hF] with x hx hFx
    exact ⟨fun he => hru (he.symm.trans hFx), le_of_eq hx⟩
  exact ENNReal.toReal_mono (measure_ne_top μ N) (measure_mono_ae hsub)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [IsProbabilityMeasure μ]
  [NullSingletonClass μ] in
private theorem ae_own_mass_le_of_incident_bounds
    (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R) (I : Set (Lp ℝ 2 μ)) (hI : I.Countable)
    (N : Set Ω) (a : Ω → ℝ)
    (ha_in : ∀ u ∈ I, ∀ y, R y = u → a y = μ.real {x | R x = u})
    (ha_out : ∀ y, R y ∉ I → a y = 0)
    (hbound : ∀ u ∈ I, 0 < μ (N ∩ {x | R x = u}) →
      μ.real {x | R x = u} ≤ μ.real N) :
    ∀ᵐ y ∂μ.restrict N, a y ≤ μ.real N := by
  have h_each : ∀ᵐ y ∂μ.restrict N,
      ∀ u ∈ I, R y = u → a y ≤ μ.real N := by
    apply (ae_ball_iff hI).mpr
    intro u hu
    by_cases hpos : 0 < μ (N ∩ {x | R x = u})
    · filter_upwards [] with y
      intro hy
      rw [ha_in u hu y hy]
      exact hbound u hu hpos
    · have hzero : μ (N ∩ {x | R x = u}) = 0 :=
        le_antisymm (le_of_not_gt hpos) bot_le
      have hnot : ∀ᵐ y ∂μ.restrict N, R y ≠ u := by
        rw [ae_iff]
        have heq : {y | ¬ R y ≠ u} = {y | R y = u} := by
          ext y
          simp only [ne_eq, not_not]
        have hF : MeasurableSet {y | R y = u} := by
          let : MeasurableSpace (Lp ℝ 2 μ) := borel _
          have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
          exact hR.measurable (measurableSet_singleton u)
        rw [heq, Measure.restrict_apply hF]
        exact (Set.inter_comm _ _).symm ▸ hzero
      filter_upwards [hnot] with y hy hmatch
      exact (hy hmatch).elim
  filter_upwards [h_each] with y hy
  by_cases hmem : R y ∈ I
  · exact hy (R y) hmem rfl
  · rw [ha_out y hmem]
    exact measureReal_nonneg
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem SelectedHighLowStructure.ae_ownIndependentMass_le_missingRegion
    {d c m : ℝ} {W : Model Ω μ} (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m) (r : Lp ℝ 2 μ) (hr : r ∈ S.I) :
    ∀ᵐ y ∂μ.restrict (KernelOperator.wholeFiberMissingSet S.ρ r),
      S.ownIndependentMass y ≤
        μ.real (KernelOperator.wholeFiberMissingSet S.ρ r) := by
  let N := KernelOperator.wholeFiberMissingSet S.ρ r
  have hN : MeasurableSet N := KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ r
  have hKsym : ∀ᵐ p ∂μ.prod μ,
      shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hbound (u : Lp ℝ 2 μ) (hu : u ∈ S.I)
      (hpos : 0 < μ (N ∩ {x | S.ρ x = u})) :
      μ.real {x | S.ρ x = u} ≤ μ.real N := by
    have hru : r ≠ u := by
      intro heq
      have hzero : N ∩ {x | S.ρ x = u} = ∅ := by
        ext x
        simp only [N, KernelOperator.wholeFiberMissingSet, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hx
        exact hx.1.1 (hx.2.trans heq.symm)
      rw [hzero, measure_empty] at hpos
      exact (lt_irrefl _ hpos).elim
    have hpos' : 0 < μ ({x | S.ρ x = u} ∩ {x | r x ≤ 0}) := by
      apply lt_of_lt_of_le hpos
      apply measure_mono
      intro x hx
      exact ⟨hx.2, hx.1.2⟩
    have hzero := KernelOperator.whole_row_cross_block_zero_of_positive_nonpositive
      (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ r u
      (S.hfibers r hr).2.1 (S.hfibers u hu).2.1
      (S.hfibers r hr).2.2.2 (S.hfibers u hu).2.2.2
      (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
      (chargeKernel_measurable W) hKsym hW.moment_mem (S.hfibers u hu).1 hpos'
    exact incident_fiber_mass_le_missing S.ρ S.hρ r u hru hzero.1
  exact ae_own_mass_le_of_incident_bounds S.ρ S.hρ S.I S.hI N
    S.ownIndependentMass
    (fun u hu y hy => S.ownIndependentMass_eq_fiber u hu y hy)
    (fun y hy => S.ownIndependentMass_eq_zero_of_not_mem y hy) hbound
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem SelectedHighLowStructure.ae_missingRegion_low_degree_lt
    {d c m : ℝ} {W : Model Ω μ} (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m) (r : Lp ℝ 2 μ) (hr : r ∈ S.I)
    (hHigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r}, x ∈ S.H) :
    ∀ᵐ y ∂μ.restrict (KernelOperator.wholeFiberMissingSet S.ρ r),
      y ∈ S.L ∧
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) y < wholeRowDegree r := by
  let Br := {x | S.ρ x = r}
  let N := KernelOperator.wholeFiberMissingSet S.ρ r
  let g : Ω → ℝ := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hBr := S.hfibers r hr
  have hN : MeasurableSet N := KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ r
  have hKzero := KernelOperator.ae_zero_fiber_prod_missingSet
    (shiftedKernel W m) S.ρ S.hρ r
    (hBr.2.2.2.rows.mono (fun _ hx => hx.1))
    (shiftedKernel_measurable W m) (hW.moment_mem.mono fun _ hp => hp.1)
  have hle : (μ.restrict Br).prod (μ.restrict N) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hZrelation := Measure.ae_ae_of_ae_prod (ae_mono hle S.hrelation)
  have hzeroNested := Measure.ae_ae_of_ae_prod hKzero
  have hdegree := wholeRowFiber_degree W m S.ρ r hBr.2.2.2
  obtain ⟨_, hLmeas, _, _, hHL, _, _⟩ := S.hpartition
  have hg : Measurable g := (Lp.stronglyMeasurable _).measurable
  have hgood : ∀ᵐ x ∂μ.restrict Br, ∀ᵐ y ∂μ.restrict N,
      y ∈ S.L ∧ g y < wholeRowDegree r := by
    filter_upwards [hHigh, hdegree, ae_restrict_mem hBr.1, hzeroNested, hZrelation]
      with x hxH hxg hxBr hxzero hxrel
    filter_upwards [ae_restrict_mem hN, hxzero, hxrel] with y hyN hxy hrel
    have hZxy : (x, y) ∈ actualZeroRelation W m S.ρ := by
      refine ⟨hxy, ?_⟩
      intro heq
      exact hyN.1 (heq.symm.trans hxBr)
    rcases hrel hZxy with h | h
    · exact ⟨h.2.1, hxg ▸ h.2.2⟩
    · exact (Set.disjoint_left.mp hHL hxH h.2.1).elim
  have hgoodProd : ∀ᵐ p ∂(μ.restrict Br).prod (μ.restrict N),
      p.2 ∈ S.L ∧ g p.2 < wholeRowDegree r := by
    apply (Measure.ae_prod_iff_ae_ae
      ((hLmeas.preimage measurable_snd).inter
        (measurableSet_lt (hg.comp measurable_snd) measurable_const))).mpr
    exact hgood
  have hswap := (Measure.measurePreserving_swap (μ := μ.restrict N)
    (ν := μ.restrict Br)).quasiMeasurePreserving.ae hgoodProd
  have hgoodY := Measure.ae_ae_of_ae_prod hswap
  filter_upwards [hgoodY] with y hy
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hBr.2.1.ne' hy
  exact hx
theorem SelectedHighLowStructure.ae_outsideSectionMass_gt_atomMass_on_missing
    {d c m : ℝ} {W : Model Ω μ} (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I)
    (hHigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r}, x ∈ S.H) :
    ∀ᵐ y ∂μ.restrict (KernelOperator.wholeFiberMissingSet S.ρ r),
      μ.real {x | S.ρ x = r} < S.outsideSectionMass y := by
  let N := KernelOperator.wholeFiberMissingSet S.ρ r
  have hmass := ae_restrict_of_ae (s := N) (S.ae_missing_mass_decomposition hW hd hgap)
  have hbound := S.ae_ownIndependentMass_le_missingRegion hW r hr
  have horder := S.ae_missingRegion_low_degree_lt hW r hr hHigh
  have href := S.one_sub_wholeRowDegree_eq_fiber_add_missing hW hd hgap r hr
  filter_upwards [hmass, hbound, horder] with y hm hb ho
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_columns_of_homogeneous_rows
    (K : Ω → Ω → ℝ)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (s : Set Ω) (r : Ω → ℝ) (hr : StronglyMeasurable r)
    (hrows : ∀ᵐ x ∂μ.restrict s, K x =ᵐ[μ] r) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ.restrict s, K x y = r x := by
  have hle : (μ.restrict s).prod μ ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hm := hK.mono_measure hle
  have hgood : ∀ᵐ x ∂μ.restrict s, ∀ᵐ y ∂μ,
      hm.mk (fun p : Ω × Ω => K p.1 p.2) (x, y) = r y := by
    filter_upwards [hrows, Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with x hx heq
    filter_upwards [hx, heq] with y hy hz
    exact hz.symm.trans hy
  have hprod : ∀ᵐ p ∂(μ.restrict s).prod μ, K p.1 p.2 = r p.2 := by
    apply hm.ae_eq_mk.trans
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm.stronglyMeasurable_mk.measurable
      (hr.comp_measurable measurable_snd).measurable)).mpr hgood
  have hswap :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ.restrict s)).quasiMeasurePreserving.ae hprod
  have hsym' : ∀ᵐ p ∂μ.prod (μ.restrict s), K p.1 p.2 = K p.2 p.1 :=
    ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self) hsym
  apply Measure.ae_ae_of_ae_prod (p := fun p : Ω × Ω => K p.1 p.2 = r p.1)
  filter_upwards [hswap, hsym'] with p hp hq
  exact hq.trans hp
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem SelectedHighLowStructure.ae_outsideSectionMass_pos_of_low
    {W : Model Ω μ} {m : ℝ} (S : SelectedHighLowStructure W m) :
    ∀ᵐ y ∂μ, y ∈ S.L → 0 < S.outsideSectionMass y := by
  let Z := actualZeroRelation W m S.ρ
  let g : Ω → ℝ := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hsym := Measure.ae_ae_of_ae_prod (actualZeroRelation_symm W m S.ρ)
  filter_upwards [hsym] with y hy hLow
  have hsection : S.outsideSectionMass y = μ.real {x | (y, x) ∈ Z} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hy] with x hx

    exact hx.symm
  have hright : 0 < OrderedZeroRelation.rightNeighborMass μ Z g y := by
    rw [S.hL] at hLow
    exact hLow.1
  have hsub : {x | (y, x) ∈ Z ∧ g y < g x} ⊆ {x | (y, x) ∈ Z} :=
    fun _ hx => hx.1
  have hpos : 0 < μ {x | (y, x) ∈ Z} :=
    lt_of_lt_of_le hright (measure_mono hsub)
  rw [hsection]
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem SelectedHighLowStructure.ae_deletedSection_zero_outside_missing
    {W : Model Ω μ} {m : ℝ} (S : SelectedHighLowStructure W m)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I) :
    ∀ᵐ y ∂μ, y ∉ KernelOperator.wholeFiberMissingSet S.ρ r →
      μ.real {x | (x, y) ∈ actualZeroRelation W m S.ρ ∧ S.ρ x = r} = 0 := by
  let K := shiftedKernel W m
  let Br := {x | S.ρ x = r}
  let N := KernelOperator.wholeFiberMissingSet S.ρ r
  let Z := actualZeroRelation W m S.ρ
  have hKsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hcolumns : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ.restrict Br, K y x = r y :=
    ae_columns_of_homogeneous_rows K (shiftedKernel_measurable W m) hKsym
      Br r (Lp.stronglyMeasurable r)
      ((S.hfibers r hr).2.2.2.rows.mono fun _ hx => hx.1)
  have hsymSections := Measure.ae_ae_of_ae_prod hKsym
  have hBr : MeasurableSet Br := (S.hfibers r hr).1
  filter_upwards [hcolumns, hsymSections] with y hcol hsym hyNotN
  have hcolGlobal := (ae_restrict_iff' hBr).mp hcol
  have hno : ∀ᵐ x ∂μ, ¬((x, y) ∈ Z ∧ S.ρ x = r) := by
    filter_upwards [hcolGlobal, hsym] with x hx hs
    rintro ⟨hZxy, hxr⟩
    have hyNe : S.ρ y ≠ r := by
      intro hyEq
      exact hZxy.2 (hxr.trans hyEq.symm)
    have hKzero : K x y = 0 := hZxy.1
    have hry : r y = 0 := (hx hxr).symm.trans (hs.trans hKzero)
    exact hyNotN ⟨hyNe, hry.le⟩
  have hzero : μ {x | (x, y) ∈ Z ∧ S.ρ x = r} = 0 := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hno
  change (μ {x | (x, y) ∈ Z ∧ S.ρ x = r}).toReal = 0
  rw [hzero]
  simp
theorem SelectedHighLowStructure.ae_reducedZeroRelation_columnMass_pos_of_low
    {d c m : ℝ} {W : Model Ω μ} (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (r : Lp ℝ 2 μ) (hr : r ∈ S.I)
    (hHigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r}, x ∈ S.H) :
    ∀ᵐ y ∂μ, y ∈ S.L →
      0 < MissingFlow.columnMass μ (S.reducedZeroRelation r) y := by
  let N := KernelOperator.wholeFiberMissingSet S.ρ r
  have hN : MeasurableSet N := KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ r
  have hgt := (ae_restrict_iff' hN).mp
    (S.ae_outsideSectionMass_gt_atomMass_on_missing hW hd hgap r hr hHigh)
  have hzero := S.ae_deletedSection_zero_outside_missing r hr
  have hpos := S.ae_outsideSectionMass_pos_of_low
  filter_upwards [hgt, hzero, hpos] with y hgreater hzeroY hposY hLow
  have hsplit := S.outsideSectionMass_eq_deleted_add_reduced r y
  have hbound : μ.real {x | (x, y) ∈ actualZeroRelation W m S.ρ ∧ S.ρ x = r} ≤
      μ.real {x | S.ρ x = r} := by
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono
    intro x hx
    exact hx.2
  by_cases hyN : y ∈ N
  · have hstrict := hgreater hyN
    linarith
  · rw [hzeroY hyN] at hsplit
    have hstrict := hposY hLow
    linarith
end Erdos1017.CappedModel
end
end
-- FullForwardPeakAtom
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
theorem collapsedPartLabel_fiber (S : SelectedHighLowStructure W m) (i : S.I) :
    S.collapsedPartLabel ⁻¹' {some i} = {x | S.ρ x = i} := by
  ext x
  change (if h : S.ρ x ∈ S.I then some ⟨S.ρ x, h⟩ else none) = some i ↔ S.ρ x = i
  by_cases hx : S.ρ x ∈ S.I
  · simp only [hx, ↓reduceDIte, Option.some.injEq, Subtype.ext_iff]
  · simp only [hx, ↓reduceDIte, reduceCtorEq, false_iff]
    exact fun he => hx (he ▸ i.property)
theorem forwardClassMass_eq_fiber (S : SelectedHighLowStructure W m)
    (q : Ω × Ω → ℝ) (i : S.I) :
    S.forwardClassMass q i = (missingFlowEndpointLaw μ q).real {x | S.ρ x = i} := by
  rw [forwardClassMass, S.collapsedPartLabel_fiber]
namespace IsFullForwardFlow
variable {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem receipt_zero_of_avoids_atom (_hq : S.IsFullForwardFlow q) (i : S.I)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) :
    ∀ᵐ x ∂μ, S.ρ x = i → MissingFlow.receipt μ q x = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod havoid] with x hx hxi
  apply integral_eq_zero_of_ae
  filter_upwards [hx] with y hy
  by_contra hne
  exact hy hne hxi
theorem classMass_eq_original_of_avoids_nonlow (hq : S.IsFullForwardFlow q) (i : S.I)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) :
    S.forwardClassMass q i = μ.real {x | S.ρ x = i} := by
  rw [S.forwardClassMass_eq_fiber]
  apply MissingFlow.endpoint_real_set_eq_original q hq.integrable hq.nonnegative
    hq.supply_le_one _ (S.hfibers i i.property).1 (hq.receipt_zero_of_avoids_atom i havoid)
  filter_upwards [hq.supply, (ae_restrict_iff' (S.hfibers i i.property).1).mp hnonlow]
    with x hs hn hxi
  rw [hs, indicator_of_notMem (hn hxi)]
theorem avoids_atom_of_nonhigh (hq : S.IsFullForwardFlow q) (i : S.I)
    (hnonhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.H) :
    ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i := by
  have hh := (ae_restrict_iff' (S.hfibers i i.property).1).mp hnonhigh
  filter_upwards [hq.support, Measure.quasiMeasurePreserving_fst.ae hh] with p hp hh hqz hxi
  exact hh hxi (hp hqz).2.1
theorem classMass_eq_original_of_neutral (hq : S.IsFullForwardFlow q) (i : S.I)
    (hneutral : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.N) :
    S.forwardClassMass q i = μ.real {x | S.ρ x = i} := by
  have hnL : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L :=
    hneutral.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  have hnH : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.H :=
    hneutral.mono (fun _ hx hH => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 hH hx)
  exact hq.classMass_eq_original_of_avoids_nonlow i hnL (hq.avoids_atom_of_nonhigh i hnH)
theorem classMass_eq_zero_of_low (hq : S.IsFullForwardFlow q) (i : S.I)
    (hlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.L) :
    S.forwardClassMass q i = 0 := by
  rw [S.forwardClassMass_eq_fiber]
  have hdirection : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, MissingFlow.direction μ q x = -1 := by
    filter_upwards [hlow, ae_restrict_of_ae hq.endpoint_removes_low] with x hx he
    linarith [he hx]
  have he := integrableTilt_real_set (MissingFlow.direction μ q)
    (MissingFlow.integrable_direction hq.integrable)
    (MissingFlow.direction_ge_neg_one hq.nonnegative hq.supply_le_one)
    1 ⟨by norm_num, le_rfl⟩ {x | S.ρ x = i} (S.hfibers i i.property).1
  change (missingFlowEndpointLaw μ q).real {x | S.ρ x = i} = _ at he
  rw [he, integral_congr_ae hdirection, setIntegral_const, smul_eq_mul]
  ring
end IsFullForwardFlow
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
def highAtomAvoidingFlow (S : SelectedHighLowStructure W m) (i : S.I) : Ω × Ω → ℝ :=
  MissingFlow.normalizedDensity μ {p | p ∈ S.reducedZeroRelation i ∧ p.2 ∈ S.L}
theorem highAtomAvoidingFlow_properties (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (i : S.I)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.H) :
    S.IsFullForwardFlow (S.highAtomAvoidingFlow i) ∧
      (∀ᵐ p ∂μ.prod μ, S.highAtomAvoidingFlow i p ≠ 0 → S.ρ p.1 ≠ i) := by
  let Z : Set (Ω × Ω) := {p | p ∈ S.reducedZeroRelation i ∧ p.2 ∈ S.L}
  have hZ : MeasurableSet Z := (S.measurableSet_reducedZeroRelation i).inter
    (S.hpartition.2.1.preimage measurable_snd)
  have hmem (p : Ω × Ω) (hp : S.highAtomAvoidingFlow i p ≠ 0) : p ∈ Z := by
    by_contra hn
    exact hp (MissingFlow.normalizedDensity_eq_zero_of_notMem Z p hn)
  have hsource : ∀ᵐ y ∂μ, y ∈ MissingFlow.positiveSources μ Z ↔ y ∈ S.L := by
    filter_upwards [S.ae_reducedZeroRelation_columnMass_pos_of_low hW hd hgap i i.property hhigh]
      with y hy
    by_cases hL : y ∈ S.L
    · have heq : MissingFlow.columnMass μ Z y =
          MissingFlow.columnMass μ (S.reducedZeroRelation i) y := by
        unfold MissingFlow.columnMass
        congr 1
        ext x
        simp only [Z, mem_ofPred_eq, hL, and_true]
      change (0 < MissingFlow.columnMass μ Z y) ↔ _
      rw [heq]
      exact iff_of_true (hy hL) hL
    · have hz : MissingFlow.columnMass μ Z y = 0 := by
        simp [MissingFlow.columnMass, Z, hL]
      change (0 < MissingFlow.columnMass μ Z y) ↔ _
      rw [hz]
      exact iff_of_false (lt_irrefl _) hL
  refine ⟨⟨MissingFlow.integrable_normalizedDensity Z hZ,
    Eventually.of_forall (MissingFlow.normalizedDensity_nonneg Z), ?_, ?_⟩, ?_⟩
  · change MissingFlow.supply μ (MissingFlow.normalizedDensity μ Z) =ᵐ[μ] _
    rw [MissingFlow.supply_normalizedDensity Z hZ]
    filter_upwards [hsource] with y hy
    change (if y ∈ MissingFlow.positiveSources μ Z then (1 : ℝ) else 0) =
      (if y ∈ S.L then 1 else 0)
    rw [hy]
  · filter_upwards [S.hrelation] with p hp hq
    have hm := hmem p hq
    refine ⟨hm.1.1, ?_, hm.2⟩
    rcases hp hm.1.1 with h | h
    · exact h.1
    · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 h.1 hm.2)
  · exact Eventually.of_forall (fun p hp => (hmem p hp).1.2)
theorem exists_fullForwardFlow_avoiding_atom (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (i : S.I) :
    ∃ q, S.IsFullForwardFlow q ∧
      (∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) := by
  rcases S.hfiberClass i i.property with hH | hL | hN
  · exact ⟨S.highAtomAvoidingFlow i, S.highAtomAvoidingFlow_properties hW hd hgap i hH⟩
  · refine ⟨S.forwardFlow, S.forwardFlow_isFullForwardFlow,
      S.forwardFlow_isFullForwardFlow.avoids_atom_of_nonhigh i ?_⟩
    exact hL.mono (fun _ hx hH => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hH hx)
  · refine ⟨S.forwardFlow, S.forwardFlow_isFullForwardFlow,
      S.forwardFlow_isFullForwardFlow.avoids_atom_of_nonhigh i ?_⟩
    exact hN.mono (fun _ hx hH => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 hH hx)
theorem exists_common_forward_peak_atom (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 < forwardPeakGap d c m ∧ ∃ (i : S.I) (q : Ω × Ω → ℝ),
      S.IsFullForwardFlow q ∧
      (∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) ∧
      ((∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.H) ∨
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.N)) ∧
      S.forwardClassMass q i = μ.real {x | S.ρ x = i} ∧
      (∀ (u : Ω × Ω → ℝ), S.IsFullForwardFlow u →
        0 < S.forwardClassMass u i ∧
        ForwardPeak.massPeak (S.forwardClassMass u) = S.forwardClassMass u i ∧
        ForwardPeak.IsSeparatedPeak (S.forwardClassMass u) (forwardPeakGap d c m) i) ∧
      (∀ (u : Ω × Ω → ℝ) (hu : S.IsFullForwardFlow u),
        (∀ᵐ p ∂μ.prod μ, u p ≠ 0 → S.ρ p.1 ≠ i) →
          S.forwardClassMass u i = μ.real {x | S.ρ x = i} ∧
          objective hu.endpoint ≤ (μ.real {x | S.ρ x = i}) ^ 2 ∧
          (2 * (c - m * d) + m) + KernelOperator.kernelEnergy (μ := μ)
            (shiftedKernel W m) (MissingFlow.direction μ u) ≤
              2 * (μ.real {x | S.ρ x = i}) ^ 2 + m * (1 - 2 * density hu.endpoint)) ∧
      (∀ k : S.I, k ≠ i → (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H) →
        μ.real {x | S.ρ x = k} + μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) ≤
          μ.real {x | S.ρ x = i} - forwardPeakGap d c m) ∧
      (∀ k : S.I, k ≠ i → (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.N) →
        μ.real {x | S.ρ x = k} ≤ μ.real {x | S.ρ x = i} - forwardPeakGap d c m) := by
  obtain ⟨hΔ, i, hi, _⟩ := S.exists_unique_common_forward_peak hW hd hgap
  have hside : (∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.H) ∨
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.N) := by
    rcases S.hfiberClass i i.property with hH | hL | hN
    · exact Or.inl hH
    · have hp := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).1
      rw [S.forwardFlow_isFullForwardFlow.classMass_eq_zero_of_low i hL] at hp
      exact False.elim (lt_irrefl _ hp)
    · exact Or.inr hN
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hmass := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  refine ⟨hΔ, i, q, hq, havoid, hside, hmass, hi, ?_, ?_, ?_⟩
  · intro u hu havoidU
    have hmassU := hu.classMass_eq_original_of_avoids_nonlow i hnonlow havoidU
    have hcost := hu.objective_le_peak_sq hW hd hgap
    rw [(hi u hu).2.1, hmassU] at hcost
    refine ⟨hmassU, hcost, ?_⟩
    rw [hu.endpoint_budget hW]
    linarith
  · intro k hki hhigh
    have hredirect := hq.atomRedirect_of_stationary hW k k.property hhigh
    have hne : (k : Lp ℝ 2 μ) ≠ i := fun he => hki (Subtype.ext he)
    have hstill := S.atomRedirect_avoids k i hne q havoid
    have hmassI := hredirect.classMass_eq_original_of_avoids_nonlow i hnonlow hstill
    have hmassK : S.forwardClassMass (S.atomRedirect k q) k =
        μ.real {x | S.ρ x = k} + μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) := by
      rw [S.forwardClassMass_eq_fiber]
      exact hq.atomRedirect_endpoint_mass hW k k.property hhigh
    have hsep := (hi (S.atomRedirect k q) hredirect).2.2 k hki
    rw [hmassI, hmassK] at hsep
    linarith
  · intro k hki hneutral
    have hmassK := hq.classMass_eq_original_of_neutral k hneutral
    have hsep := (hi q hq).2.2 k hki
    rw [hmass, hmassK] at hsep
    linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- ReverseAssignmentMinimizer
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology ENNReal
namespace Erdos1017.ReverseAssignment
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
def dualObjective (a : ℕ → ℝ) (d : DualFamily μ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal ((a i + d i (Lp.const 2 μ (1 : ℝ))) ^ 2)
theorem lowerSemicontinuous_dualObjective (a : ℕ → ℝ) :
    LowerSemicontinuous (dualObjective (μ := μ) a) := by
  apply lowerSemicontinuous_tsum
  intro i
  have hc : Continuous (fun d : DualFamily μ => a i + d i (Lp.const 2 μ (1 : ℝ))) :=
    continuous_const.add ((WeakDual.eval_continuous _).comp (continuous_apply i))
  exact (ENNReal.continuous_ofReal.comp (hc.pow 2)).lowerSemicontinuous
theorem ofReal_objective_decode {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : Summable a) (d : DualFamily μ)
    (hd : Feasible allowed δ (decode d)) :
    ENNReal.ofReal (objective a (decode d)) = dualObjective a d := by
  unfold objective dualObjective
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg (mass a (decode d) i))
    (hd.square_mass_summable ha haSum)]
  simp only [mass_decode]
theorem exists_minimizer {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : Summable a)
    (q0 : ℕ → Lp ℝ 2 μ) (hq0 : Feasible allowed δ q0) :
    ∃ q : ℕ → Lp ℝ 2 μ, Feasible allowed δ q ∧
      ∀ v : ℕ → Lp ℝ 2 μ, Feasible allowed δ v → objective a q ≤ objective a v := by
  have hnonempty : (dualFeasibleSet (μ := μ) allowed δ).Nonempty :=
    ⟨encode q0, encode_mem_dualFeasibleSet hq0⟩
  obtain ⟨d, hd, hmin⟩ :=
    ((lowerSemicontinuous_dualObjective a).lowerSemicontinuousOn _).exists_isMinOn
      hnonempty (isCompact_dualFeasibleSet hallowed hδ)
  have hfeas : Feasible allowed δ (decode d) := hd
  refine ⟨decode d, hfeas, ?_⟩
  intro v hv
  have hv' : Feasible allowed δ (decode (encode v)) := by
    simpa only [decode_encode] using hv
  have hcomparison := (isMinOn_iff.mp hmin) (encode v) (encode_mem_dualFeasibleSet hv)
  rw [← ofReal_objective_decode ha haSum d hfeas,
    ← ofReal_objective_decode ha haSum (encode v) hv', decode_encode] at hcomparison
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun i => sq_nonneg (mass a v i)))).mp
    hcomparison
end Erdos1017.ReverseAssignment
end
end
-- ReverseAssignmentExchange
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Erdos1017.ReverseAssignment
private theorem tsum_sub_eq_sum_of_eq_off {u v : ℕ → ℝ} (hu : Summable u)
    (hv : Summable v) (J : Finset ℕ) (heq : ∀ i ∉ J, u i = v i) :
    (∑' i, u i) - ∑' i, v i = ∑ i ∈ J, (u i - v i) := by
  rw [← hu.tsum_sub hv]
  apply tsum_eq_sum
  intro i hi
  rw [heq i hi, sub_self]
private theorem exists_positive_finite_argmax {u : ℕ → ℝ} (hu : Summable u)
    (hpositive : ∃ i, 0 < u i) :
    ∃ t : ℝ, 0 < t ∧ ∃ P : Finset ℕ, P.Nonempty ∧
      (∀ i, u i ≤ t) ∧ (∀ i, u i = t ↔ i ∈ P) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hpositive
  have hnear : ∀ᶠ i in cofinite, u i < u i₀ / 2 :=
    hu.tendsto_cofinite_zero.eventually_lt_const (by linarith)
  have hfinite : {i | u i₀ / 2 ≤ u i}.Finite := by
    apply (mem_cofinite.mp hnear).subset
    intro i hi
    change u i₀ / 2 ≤ u i at hi
    change ¬u i < u i₀ / 2
    exact not_lt.mpr hi
  let F := hfinite.toFinset
  have hi₀F : i₀ ∈ F := by
    exact hfinite.mem_toFinset.mpr (by dsimp; linarith)
  obtain ⟨i, hiF, hmax⟩ := F.exists_max_image u ⟨i₀, hi₀F⟩
  have hit : 0 < u i := hi₀.trans_le (hmax i₀ hi₀F)
  have hglobal (j : ℕ) : u j ≤ u i := by
    by_cases hj : j ∈ F
    · exact hmax j hj
    · have hjlt : u j < u i₀ / 2 := lt_of_not_ge (fun h => hj (hfinite.mem_toFinset.mpr h))
      linarith [hmax i₀ hi₀F]
  refine ⟨u i, hit, F.filter (fun j => u j = u i), ?_, hglobal, ?_⟩
  · exact ⟨i, Finset.mem_filter.mpr ⟨hiF, rfl⟩⟩
  · intro j
    constructor
    · intro hj
      apply Finset.mem_filter.mpr
      refine ⟨hfinite.mem_toFinset.mpr ?_, hj⟩
      change u i₀ / 2 ≤ u j
      rw [hj]
      linarith [hmax i₀ hi₀F]
    · exact fun hj => (Finset.mem_filter.mp hj).2
def compulsorySource {Ω : Type*} (allowed : ℕ → Set Ω) (δ : Ω → ℝ)
    (P : Finset ℕ) : Set Ω :=
  {x | δ x = 0 ∧ (∃ i, x ∈ allowed i) ∧ ∀ i, x ∈ allowed i → i ∈ P}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
omit [IsFiniteMeasure μ] in
theorem measurableSet_compulsorySource {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ) (P : Finset ℕ) :
    MeasurableSet (compulsorySource allowed δ P) := by
  have hsubset (i : ℕ) : MeasurableSet {x | x ∈ allowed i → i ∈ P} := by
    by_cases hi : i ∈ P
    · have heq : {x | x ∈ allowed i → i ∈ P} = univ := by
        ext x
        simp only [mem_ofPred_eq, hi, implies_true, mem_univ]
      rw [heq]
      exact MeasurableSet.univ
    · have heq : {x | x ∈ allowed i → i ∈ P} = (allowed i)ᶜ := by
        ext x
        simp only [mem_ofPred_eq, hi, imp_false, mem_compl_iff]
      rw [heq]
      exact (hallowed i).compl
  simp only [compulsorySource, ofPred_and, ofPred_exists, ofPred_forall, ofPred_mem_eq]
  exact (measurableSet_eq_fun hδ measurable_const).inter
    ((MeasurableSet.iUnion hallowed).inter (MeasurableSet.iInter hsubset))
omit [IsFiniteMeasure μ] in
private theorem feasible_delete_coordinate {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q) (i : ℕ) (h : Lp ℝ 2 μ)
    (hh0 : ∀ᵐ x ∂μ, 0 ≤ h x) (hhle : ∀ᵐ x ∂μ, h x ≤ q i x)
    (hpattern : ∀ J : Finset ℕ, ∀ᵐ x ∂μ.restrict (finitePattern allowed δ J), h x = 0) :
    Feasible allowed δ (Function.update q i (q i - h)) := by
  classical
  let q' := Function.update q i (q i - h)
  have heq : ∀ᵐ x ∂μ, ∀ k, q' k x = q k x - if k = i then h x else 0 := by
    filter_upwards [Lp.coeFn_sub (q i) h] with x hx k
    by_cases hk : k = i
    · subst k
      simpa only [q', Function.update_self, ite_true, Pi.sub_apply] using hx
    · simp only [q', Function.update_of_ne hk, hk, ite_false, sub_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    filter_upwards [heq, hh0, hhle, hq.box k] with x he hx0 hle hb
    rw [he k]
    by_cases hk : k = i
    · subst k
      simp only [ite_true]
      exact ⟨by linarith, by linarith [hb.2]⟩
    · simpa only [hk, ite_false, sub_zero] using hb
  · intro k
    filter_upwards [heq, hh0, hhle, hq.support k] with x he hx0 hle hs hx
    rw [he k, hs hx]
    by_cases hk : k = i
    · subst k
      have hh : h x = 0 := le_antisymm (by simpa only [hs hx] using hle) hx0
      simp only [ite_true, hh, sub_self]
    · simp only [hk, ite_false, sub_zero]
  · intro J
    filter_upwards [heq, hh0, hq.partial_sum J] with x he hx0 hp
    calc
      ∑ k ∈ J, q' k x ≤ ∑ k ∈ J, q k x := by
        apply Finset.sum_le_sum
        intro k hk
        rw [he k]
        by_cases hki : k = i <;> simp only [hki, ite_true, ite_false, sub_zero]
        · linarith
        · exact le_rfl
      _ ≤ 1 := hp
  · intro J
    filter_upwards [ae_restrict_of_ae heq, hq.full_pattern J, hpattern J] with x he hp hh
    calc
      ∑ k ∈ J, q' k x = ∑ k ∈ J, q k x := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [he k, hh]
        simp only [ite_self, sub_zero]
      _ = 1 := hp
omit [IsFiniteMeasure μ] in
private theorem feasible_transfer_coordinate {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ)
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q) {i j : ℕ} (hij : i ≠ j)
    (h : Lp ℝ 2 μ) (hh0 : ∀ᵐ x ∂μ, 0 ≤ h x) (hhle : ∀ᵐ x ∂μ, h x ≤ q i x)
    (hsupport : ∀ᵐ x ∂μ, x ∉ allowed j → h x = 0) :
    Feasible allowed δ (Function.update (Function.update q i (q i - h)) j (q j + h)) := by
  classical
  let q' := Function.update (Function.update q i (q i - h)) j (q j + h)
  have heq : ∀ᵐ x ∂μ, ∀ k, q' k x = q k x +
      (if k = j then h x else 0) - (if k = i then h x else 0) := by
    filter_upwards [Lp.coeFn_sub (q i) h, Lp.coeFn_add (q j) h] with x hs ha k
    by_cases hki : k = i
    · subst k
      simpa only [q', Function.update_of_ne hij, Function.update_self, hij, ite_false,
        ite_true, add_zero, Pi.sub_apply] using hs
    · by_cases hkj : k = j
      · subst k
        simpa only [q', Function.update_self, hki, ite_false, ite_true, sub_zero,
          Pi.add_apply] using ha
      · simp only [q', Function.update_of_ne hkj, Function.update_of_ne hki, hki, hkj,
          ite_false, add_zero, sub_zero]
  have hsum (x : Ω) (he : ∀ k, q' k x = q k x +
      (if k = j then h x else 0) - (if k = i then h x else 0)) (J : Finset ℕ) :
      ∑ k ∈ J, q' k x = (∑ k ∈ J, q k x) +
        (if j ∈ J then h x else 0) - (if i ∈ J then h x else 0) := by
    simp_rw [he]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    filter_upwards [heq, hh0, hhle, hq.box k, hq.partial_sum {i, j}]
      with x he hx0 hle hb hp
    have hpij : q i x + q j x ≤ 1 := by simpa only [Finset.sum_pair hij] using hp
    rw [he k]
    by_cases hki : k = i
    · subst k
      simp only [hij, ite_false, ite_true, add_zero]
      exact ⟨by linarith, by linarith [hb.2]⟩
    · by_cases hkj : k = j
      · subst k
        simp only [hki, ite_false, ite_true, sub_zero]
        exact ⟨by linarith [hb.1], by linarith⟩
      · simpa only [hki, hkj, ite_false, add_zero, sub_zero] using hb
  · intro k
    filter_upwards [heq, hh0, hhle, hq.support k, hsupport]
      with x he hx0 hle hs hj hx
    rw [he k, hs hx]
    by_cases hki : k = i
    · subst k
      have hh : h x = 0 := le_antisymm (by simpa only [hs hx] using hle) hx0
      simp only [hh, ite_self, add_zero, sub_zero]
    · by_cases hkj : k = j
      · subst k
        simp only [hj hx, ite_self, add_zero, sub_zero]
      · simp only [hki, hkj, ite_false, add_zero, sub_zero]
  · intro J
    filter_upwards [heq, hh0, hhle, hq.partial_sum J, hq.partial_sum (insert i J)]
      with x he hx0 hle hp hins
    rw [hsum x he J]
    by_cases hi : i ∈ J
    · by_cases hj : j ∈ J <;> simp only [hi, hj, ite_true, ite_false] <;> linarith
    · have hplus : (∑ k ∈ J, q k x) + q i x ≤ 1 := by
        rw [Finset.sum_insert hi] at hins
        linarith
      by_cases hj : j ∈ J <;> simp only [hi, hj, ite_true, ite_false] <;> linarith
  · intro J
    filter_upwards [ae_restrict_of_ae heq, ae_restrict_of_ae hh0, ae_restrict_of_ae hhle,
      ae_restrict_of_ae (hq.support i), ae_restrict_of_ae hsupport, hq.full_pattern J,
      ae_restrict_mem (measurableSet_finitePattern hallowed hδ J)]
      with x he hx0 hle hi hs hp hx
    rw [hsum x he J]
    by_cases hh : h x = 0
    · simpa only [hh, ite_self, add_zero, sub_zero] using hp
    · have hqi : q i x ≠ 0 := by
        intro hz
        exact hh (le_antisymm (by simpa only [hz] using hle) hx0)
      have hia : x ∈ allowed i := by
        by_contra hnot
        exact hqi (hi hnot)
      have hja : x ∈ allowed j := by
        by_contra hnot
        exact hh (hs hnot)
      have hiJ : i ∈ J := hx.2 i |>.mpr hia
      have hjJ : j ∈ J := hx.2 j |>.mpr hja
      simpa only [hiJ, hjJ, ite_true, add_sub_cancel_right] using hp
theorem Feasible.no_diffuse_receipt_of_minimum {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : Summable a)
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q)
    (hmin : ∀ q' : ℕ → Lp ℝ 2 μ,
      Feasible allowed δ q' → objective a q ≤ objective a q') (i : ℕ) :
    ∀ᵐ x ∂μ, δ x ≠ 0 → q i x = 0 := by
  classical
  let E := {x | δ x ≠ 0}
  have hE : MeasurableSet E := (measurableSet_eq_fun hδ measurable_const).compl
  have hmem : MemLp (E.indicator (q i)) 2 μ :=
    MemLp.indicator hE.nullMeasurableSet (Lp.memLp (q i))
  let h : Lp ℝ 2 μ := hmem.toLp (E.indicator (q i))
  have heq : ∀ᵐ x ∂μ, h x = E.indicator (q i) x := hmem.coeFn_toLp
  have hh0 : ∀ᵐ x ∂μ, 0 ≤ h x := by
    filter_upwards [heq, hq.box i] with x he hb
    rw [he]
    by_cases hx : x ∈ E
    · simpa only [indicator_of_mem hx] using hb.1
    · simp only [indicator_of_notMem hx, le_refl]
  have hhle : ∀ᵐ x ∂μ, h x ≤ q i x := by
    filter_upwards [heq, hq.box i] with x he hb
    rw [he]
    by_cases hx : x ∈ E
    · simp only [indicator_of_mem hx, le_refl]
    · simpa only [indicator_of_notMem hx] using hb.1
  have hpattern : ∀ J : Finset ℕ,
      ∀ᵐ x ∂μ.restrict (finitePattern allowed δ J), h x = 0 := by
    intro J
    filter_upwards [ae_restrict_of_ae heq,
      ae_restrict_mem (measurableSet_finitePattern hallowed hδ J)] with x he hx
    rw [he]
    exact indicator_of_notMem (show x ∉ E from fun hne => hne hx.1) _
  let q' := Function.update q i (q i - h)
  have hq' : Feasible allowed δ q' := feasible_delete_coordinate hq i h hh0 hhle hpattern
  have hint : Integrable h μ := (Lp.memLp h).integrable (by norm_num)
  let e := ∫ x, h x ∂μ
  have he0 : 0 ≤ e := integral_nonneg_of_ae hh0
  have hemass : e ≤ mass a q i := by
    have hle := integral_mono_ae hint (coordinate_integrable q i) hhle
    dsimp only [mass]
    linarith [ha i]
  have hmassi : mass a q' i = mass a q i - e := by
    simp only [q', mass, Function.update_self]
    rw [integral_congr_ae (Lp.coeFn_sub (q i) h)]
    simp only [Pi.sub_apply]
    rw [integral_sub (coordinate_integrable q i) hint]
    dsimp only [e]
    ring
  have hobj : objective a q' - objective a q =
      (mass a q i - e) ^ 2 - mass a q i ^ 2 := by
    have hsum := tsum_sub_eq_sum_of_eq_off (hq'.square_mass_summable ha haSum)
      (hq.square_mass_summable ha haSum) {i} (fun k hk => by
        have hki : k ≠ i := by simpa only [Finset.mem_singleton] using hk
        simp only [q', mass, Function.update_of_ne hki])
    simpa only [objective, Finset.sum_singleton, hmassi] using hsum
  have hcompare := hmin q' hq'
  have hezero : e = 0 := by
    have hproduct := mul_nonneg he0 (sub_nonneg.mpr hemass)
    nlinarith [sq_nonneg e]
  have hz : ∀ᵐ x ∂μ, h x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hh0 hint).mp hezero
  filter_upwards [heq, hz] with x he hx hδx
  have hxE : x ∈ E := hδx
  simpa only [indicator_of_mem hxE] using he.symm.trans hx
theorem Feasible.no_receipt_of_mass_lt {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : Summable a)
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q)
    (hmin : ∀ q' : ℕ → Lp ℝ 2 μ,
      Feasible allowed δ q' → objective a q ≤ objective a q')
    {i j : ℕ} (hlt : mass a q j < mass a q i) :
    ∀ᵐ x ∂μ, x ∈ allowed j → q i x = 0 := by
  classical
  have hij : i ≠ j := by
    intro he
    subst j
    exact (lt_irrefl _ hlt)
  have hmem : MemLp ((allowed j).indicator (q i)) 2 μ :=
    MemLp.indicator (hallowed j).nullMeasurableSet (Lp.memLp (q i))
  let v : Lp ℝ 2 μ := hmem.toLp ((allowed j).indicator (q i))
  have heq : ∀ᵐ x ∂μ, v x = (allowed j).indicator (q i) x := hmem.coeFn_toLp
  have hv : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ q i x := by
    filter_upwards [heq, hq.box i] with x he hb
    rw [he]
    by_cases hx : x ∈ allowed j
    · simp only [indicator_of_mem hx, le_refl, and_true]
      exact hb.1
    · simp only [indicator_of_notMem hx, le_refl, true_and]
      exact hb.1
  have hvInt : Integrable v μ := (Lp.memLp v).integrable (by norm_num)
  let e := ∫ x, v x ∂μ
  have he0 : 0 ≤ e := integral_nonneg_of_ae (hv.mono (fun _ hx => hx.1))
  have hezero : e = 0 := by
    by_contra hne
    have hepos : 0 < e := lt_of_le_of_ne he0 (fun hz => hne hz.symm)
    let gap := mass a q i - mass a q j
    have hgap : 0 < gap := sub_pos.mpr hlt
    let θ := min (1 : ℝ) (gap / (2 * e))
    have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hgap (by positivity))
    have hθle : θ ≤ 1 := min_le_left _ _
    have hεpos : 0 < θ * e := mul_pos hθ0 hepos
    have hεlt : θ * e < gap := by
      have hle := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (gap / (2 * e))) hepos.le
      have hid : gap / (2 * e) * e = gap / 2 := by field_simp
      rw [hid] at hle
      exact hle.trans_lt (by linarith)
    let h : Lp ℝ 2 μ := θ • v
    have hh : ∀ᵐ x ∂μ, h x = θ * v x := by
      filter_upwards [Lp.coeFn_smul θ v] with x hx
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
    have hh0 : ∀ᵐ x ∂μ, 0 ≤ h x := by
      filter_upwards [hh, hv] with x he hx
      rw [he]
      exact mul_nonneg hθ0.le hx.1
    have hhle : ∀ᵐ x ∂μ, h x ≤ q i x := by
      filter_upwards [hh, hv] with x he hx
      rw [he]
      have hmul : θ * v x ≤ v x := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hθle hx.1
      exact hmul.trans hx.2
    have hsupport : ∀ᵐ x ∂μ, x ∉ allowed j → h x = 0 := by
      filter_upwards [hh, heq] with x he hx hnot
      rw [he, hx, indicator_of_notMem hnot, mul_zero]
    let q' := Function.update (Function.update q i (q i - h)) j (q j + h)
    have hq' : Feasible allowed δ q' :=
      feasible_transfer_coordinate hallowed hδ hq hij h hh0 hhle hsupport
    have hInt : Integrable h μ := (Lp.memLp h).integrable (by norm_num)
    have hintegral : (∫ x, h x ∂μ) = θ * e := by
      rw [integral_congr_ae hh, integral_const_mul]
    have hmi : mass a q' i = mass a q i - θ * e := by
      simp only [q', mass, Function.update_of_ne hij, Function.update_self]
      rw [integral_congr_ae (Lp.coeFn_sub (q i) h)]
      simp only [Pi.sub_apply]
      rw [integral_sub (coordinate_integrable q i) hInt, hintegral]
      ring
    have hmj : mass a q' j = mass a q j + θ * e := by
      simp only [q', mass, Function.update_self]
      rw [integral_congr_ae (Lp.coeFn_add (q j) h)]
      simp only [Pi.add_apply]
      rw [integral_add (coordinate_integrable q j) hInt, hintegral]
      ring
    have hobj : objective a q' - objective a q = -2 * (θ * e) * gap + 2 * (θ * e) ^ 2 := by
      have hsum := tsum_sub_eq_sum_of_eq_off (hq'.square_mass_summable ha haSum)
        (hq.square_mass_summable ha haSum) {i, j} (fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp only [q', mass, Function.update_of_ne hk.2, Function.update_of_ne hk.1])
      change objective a q' - objective a q = _ at hsum
      rw [hsum, Finset.sum_pair hij, hmi, hmj]
      dsimp only [gap]
      ring
    have hcompare := hmin q' hq'
    have hpositive := mul_pos hεpos (sub_pos.mpr hεlt)
    nlinarith
  have hz : ∀ᵐ x ∂μ, v x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hv.mono (fun _ hx => hx.1)) hvInt).mp hezero
  filter_upwards [heq, hz] with x he hx hallowedx
  simpa only [indicator_of_mem hallowedx] using he.symm.trans hx
theorem Feasible.exists_top_plateau_entire_source {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : Summable a)
    (hpositive : ∃ i, 0 < a i) {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q)
    (hmin : ∀ q' : ℕ → Lp ℝ 2 μ,
      Feasible allowed δ q' → objective a q ≤ objective a q') :
    ∃ t : ℝ, 0 < t ∧ ∃ P : Finset ℕ, P.Nonempty ∧
      (∀ i, mass a q i ≤ t) ∧ (∀ i, mass a q i = t ↔ i ∈ P) ∧
      (∀ᵐ x ∂μ, (∑ i ∈ P, q i x) = (compulsorySource allowed δ P).indicator (fun _ => 1) x) ∧
      (P.card : ℝ) * t = (∑ i ∈ P, a i) + μ.real (compulsorySource allowed δ P) := by
  classical
  have hmassPositive : ∃ i, 0 < mass a q i := by
    obtain ⟨i, hi⟩ := hpositive
    have hr : 0 ≤ ∫ x, q i x ∂μ :=
      integral_nonneg_of_ae ((hq.box i).mono (fun _ hx => hx.1))
    refine ⟨i, ?_⟩
    dsimp only [mass]
    linarith
  obtain ⟨t, ht, P, hP, hmax, hmaxiff⟩ :=
    exists_positive_finite_argmax (hq.mass_summable ha haSum) hmassPositive
  have hsupport : ∀ᵐ x ∂μ, ∀ i, x ∉ allowed i → q i x = 0 := ae_all_iff.mpr hq.support
  have hdiffuse : ∀ᵐ x ∂μ, ∀ i, δ x ≠ 0 → q i x = 0 :=
    ae_all_iff.mpr (fun i => hq.no_diffuse_receipt_of_minimum hallowed hδ ha haSum hmin i)
  have hpair : ∀ᵐ x ∂μ, ∀ i j, mass a q j < mass a q i → x ∈ allowed j → q i x = 0 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hlt : mass a q j < mass a q i
    · exact (hq.no_receipt_of_mass_lt hallowed hδ ha haSum hmin hlt).mono (fun _ hx _ => hx)
    · exact Eventually.of_forall (fun _ h => False.elim (hlt h))
  have hpatterns : ∀ᵐ x ∂μ, ∀ J : Finset ℕ,
      x ∈ finitePattern allowed δ J → ∑ i ∈ J, q i x = 1 := by
    apply ae_all_iff.mpr
    intro J
    exact (ae_restrict_iff' (measurableSet_finitePattern hallowed hδ J)).mp (hq.full_pattern J)
  have hreceipt : ∀ᵐ x ∂μ,
      (∑ i ∈ P, q i x) = (compulsorySource allowed δ P).indicator (fun _ => 1) x := by
    filter_upwards [hsupport, hdiffuse, hpair, hpatterns] with x hs hd hp hf
    by_cases hx : x ∈ compulsorySource allowed δ P
    · rw [indicator_of_mem hx]
      let J := P.filter (fun i => x ∈ allowed i)
      have hxPattern : x ∈ finitePattern allowed δ J := by
        refine ⟨hx.1, ?_⟩
        intro i
        constructor
        · exact fun hi => (Finset.mem_filter.mp hi).2
        · exact fun hi => Finset.mem_filter.mpr ⟨hx.2.2 i hi, hi⟩
      have hsum : (∑ i ∈ J, q i x) = ∑ i ∈ P, q i x := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hiP hiJ
        apply hs i
        intro hi
        exact hiJ (Finset.mem_filter.mpr ⟨hiP, hi⟩)
      rw [← hsum]
      exact hf J hxPattern
    · rw [indicator_of_notMem hx]
      apply Finset.sum_eq_zero
      intro i hiP
      by_contra hne
      have hia : x ∈ allowed i := by
        by_contra hnot
        exact hne (hs i hnot)
      have hδzero : δ x = 0 := by
        by_contra hnot
        exact hne (hd i hnot)
      have hsubset (j : ℕ) (hj : x ∈ allowed j) : j ∈ P := by
        by_contra hjP
        have hjlt : mass a q j < t := lt_of_le_of_ne (hmax j)
          (fun he => hjP ((hmaxiff j).mp he))
        have hilt : mass a q j < mass a q i := by rwa [(hmaxiff i).mpr hiP]
        exact hne (hp i j hilt hj)
      exact hx ⟨hδzero, ⟨i, hia⟩, hsubset⟩
  have hsumMass : (∑ i ∈ P, mass a q i) = (P.card : ℝ) * t := by
    calc
      (∑ i ∈ P, mass a q i) = ∑ _i ∈ P, t :=
        Finset.sum_congr rfl (fun i hi => (hmaxiff i).mpr hi)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hsumReceipt : (∑ i ∈ P, ∫ x, q i x ∂μ) = μ.real (compulsorySource allowed δ P) := by
    calc
      (∑ i ∈ P, ∫ x, q i x ∂μ) = ∫ x, ∑ i ∈ P, q i x ∂μ :=
        (integral_finsetSum P (fun i _ => coordinate_integrable q i)).symm
      _ = ∫ x, (compulsorySource allowed δ P).indicator (fun _ => (1 : ℝ)) x ∂μ :=
        integral_congr_ae hreceipt
      _ = _ := by
        rw [integral_indicator (measurableSet_compulsorySource hallowed hδ P), setIntegral_const]
        simp
  refine ⟨t, ht, P, hP, hmax, hmaxiff, hreceipt, ?_⟩
  rw [← hsumMass]
  simp only [mass, Finset.sum_add_distrib, hsumReceipt]
theorem exists_minimizer_top_plateau {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : Summable a)
    (hpositive : ∃ i, 0 < a i) (q0 : ℕ → Lp ℝ 2 μ) (hq0 : Feasible allowed δ q0) :
    ∃ q : ℕ → Lp ℝ 2 μ, Feasible allowed δ q ∧
      (∀ v : ℕ → Lp ℝ 2 μ, Feasible allowed δ v → objective a q ≤ objective a v) ∧
      ∃ t : ℝ, 0 < t ∧ ∃ P : Finset ℕ, P.Nonempty ∧
        (∀ i, mass a q i ≤ t) ∧ (∀ i, mass a q i = t ↔ i ∈ P) ∧
        (∀ᵐ x ∂μ,
          (∑ i ∈ P, q i x) = (compulsorySource allowed δ P).indicator (fun _ => 1) x) ∧
        (P.card : ℝ) * t = (∑ i ∈ P, a i) + μ.real (compulsorySource allowed δ P) := by
  obtain ⟨q, hq, hmin⟩ := exists_minimizer hallowed hδ ha haSum q0 hq0
  exact ⟨q, hq, hmin, hq.exists_top_plateau_entire_source hallowed hδ ha haSum hpositive hmin⟩
end Erdos1017.ReverseAssignment
end
end
-- ReverseAssignmentResidual
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1017.ReverseAssignment
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def total (q : ℕ → Lp ℝ 2 μ) (x : Ω) : ℝ := ∑' i, q i x
def residual (q : ℕ → Lp ℝ 2 μ) (x : Ω) : ℝ := max 0 (min 1 (1 - total q x))
theorem measurable_total (q : ℕ → Lp ℝ 2 μ) : Measurable (total q) :=
  Measurable.tsum (fun i => (Lp.stronglyMeasurable (q i)).measurable)
theorem residual_mem (q : ℕ → Lp ℝ 2 μ) (x : Ω) : residual q x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
theorem measurable_residual (q : ℕ → Lp ℝ 2 μ) : Measurable (residual q) :=
  measurable_const.max (measurable_const.min (measurable_const.sub (measurable_total q)))
theorem stronglyMeasurable_residual (q : ℕ → Lp ℝ 2 μ) : StronglyMeasurable (residual q) :=
  (measurable_residual q).stronglyMeasurable
theorem Feasible.ae_summable_and_total_le_one {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q) :
    ∀ᵐ x ∂μ, Summable (fun i => q i x) ∧ total q x ∈ Icc (0 : ℝ) 1 := by
  have hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ q i x :=
    ae_all_iff.mpr (fun i => (hq.box i).mono fun _ hx => hx.1)
  have hp : ∀ᵐ x ∂μ, ∀ J : Finset ℕ, ∑ i ∈ J, q i x ≤ 1 :=
    ae_all_iff.mpr hq.partial_sum
  filter_upwards [hn, hp] with x hn hp
  have hsum : Summable (fun i => q i x) := summable_of_sum_le hn hp
  exact ⟨hsum, tsum_nonneg hn, hsum.tsum_le_of_sum_le hp⟩
theorem Feasible.ae_hasSum_total {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q) :
    ∀ᵐ x ∂μ, HasSum (fun i => q i x) (total q x) :=
  hq.ae_summable_and_total_le_one.mono (fun _ hx => hx.1.hasSum)
theorem Feasible.residual_eq {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q) :
    residual q =ᵐ[μ] (fun x => 1 - total q x) := by
  filter_upwards [hq.ae_summable_and_total_le_one] with x hx
  unfold residual
  rw [min_eq_right (by linarith [hx.2.1]), max_eq_right (by linarith [hx.2.2])]
theorem Feasible.residual_infinite_allowed {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q)
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ) :
    ∀ᵐ x ∂μ, δ x = 0 → 0 < residual q x → {i | x ∈ allowed i}.Infinite := by
  classical
  have hs : ∀ᵐ x ∂μ, ∀ i, x ∉ allowed i → q i x = 0 := ae_all_iff.mpr hq.support
  have hp : ∀ᵐ x ∂μ, ∀ J : Finset ℕ,
      x ∈ finitePattern allowed δ J → ∑ i ∈ J, q i x = 1 := by
    apply ae_all_iff.mpr
    intro J
    exact (ae_restrict_iff' (measurableSet_finitePattern hallowed hδ J)).mp (hq.full_pattern J)
  filter_upwards [hs, hp, hq.residual_eq] with x hs hp hr hδx hpos
  by_contra hnot
  have hfinite : {i | x ∈ allowed i}.Finite := Set.not_infinite.mp hnot
  let J := hfinite.toFinset
  have hx : x ∈ finitePattern allowed δ J :=
    ⟨hδx, fun i => hfinite.mem_toFinset⟩
  have ht : total q x = ∑ i ∈ J, q i x := by
    apply tsum_eq_sum
    intro i hi
    apply hs i
    exact fun hia => hi (hfinite.mem_toFinset.mpr hia)
  rw [hr, ht, hp J hx, sub_self] at hpos
  exact lt_irrefl 0 hpos
variable [IsFiniteMeasure μ]
theorem Feasible.total_integrable {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q) : Integrable (total q) μ := by
  apply Integrable.of_bound (measurable_total q).aestronglyMeasurable 1
  filter_upwards [hq.ae_summable_and_total_le_one] with x hx
  rw [Real.norm_of_nonneg hx.2.1]
  exact hx.2.2
theorem residual_integrable (q : ℕ → Lp ℝ 2 μ) : Integrable (residual q) μ := by
  apply Integrable.of_bound (measurable_residual q).aestronglyMeasurable 1
  exact ae_of_all μ (fun x => by
    rw [Real.norm_of_nonneg (residual_mem q x).1]
    exact (residual_mem q x).2)
end Erdos1017.ReverseAssignment
end
end
-- CountableResidualRouting
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Erdos1017.CountableResidualRouting
private theorem count_first {p : ℕ → Prop} [DecidablePred p] (K n : ℕ) :
    Nat.count (fun i => p i ∧ Nat.count p i < K) n = min K (Nat.count p n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, ih, Nat.count_succ]
    by_cases hp : p n
    · by_cases hc : Nat.count p n < K
      · simp only [hp, hc, and_self, ite_true]
        rw [min_eq_right hc.le, min_eq_right (Nat.succ_le_iff.mpr hc)]
      · have hle : K ≤ Nat.count p n := Nat.le_of_not_gt hc
        simp only [hp, hc, and_false, ite_false, ite_true, add_zero]
        rw [min_eq_left hle, min_eq_left (hle.trans (Nat.le_succ _))]
    · simp only [hp, false_and, ite_false, add_zero]
variable {Ω : Type*} [MeasurableSpace Ω]
private def eligible (E : ℕ → Set Ω) (B : Finset ℕ) (x : Ω) (i : ℕ) : Prop :=
  i ∉ B ∧ x ∈ E i
private def rank (E : ℕ → Set Ω) (B : Finset ℕ) (n : ℕ) (x : Ω) : ℕ := by
  classical
  exact Nat.count (eligible E B x) n
private def chosen (E : ℕ → Set Ω) (B : Finset ℕ) (K i : ℕ) : Set Ω :=
  {x | eligible E B x i ∧ rank E B i x < K}
private def routing (E : ℕ → Set Ω) (B : Finset ℕ) (K : ℕ)
    (r : Ω → ℝ) (i : ℕ) : Ω → ℝ :=
  (chosen E B K i).indicator (fun x => max (r x) 0 / (K : ℝ))
private theorem measurableSet_eligible (E : ℕ → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (B : Finset ℕ) (i : ℕ) :
    MeasurableSet {x | eligible E B x i} := by
  by_cases hi : i ∈ B
  · simp [eligible, hi]
  · simpa [eligible, hi] using hE i
private theorem measurable_rank (E : ℕ → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (B : Finset ℕ) (n : ℕ) :
    Measurable (rank E B n) := by
  classical
  induction n with
  | zero =>
    change Measurable (fun x => Nat.count (eligible E B x) 0)
    simpa only [Nat.count_zero] using measurable_const (a := (0 : ℕ))
  | succ n ih =>
    have hm : Measurable (fun x => if eligible E B x n then (1 : ℕ) else 0) :=
      Measurable.ite (measurableSet_eligible E hE B n) measurable_const measurable_const
    change Measurable (fun x => Nat.count (eligible E B x) (n + 1))
    change Measurable (fun x => Nat.count (eligible E B x) n) at ih
    simp only [Nat.count_succ]
    convert ih.add hm using 1
private theorem measurableSet_chosen (E : ℕ → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (B : Finset ℕ) (K i : ℕ) :
    MeasurableSet (chosen E B K i) :=
  (measurableSet_eligible E hE B i).inter
    (measurableSet_lt (measurable_rank E hE B i) measurable_const)
omit [MeasurableSpace Ω] in
private theorem routing_sum (E : ℕ → Set Ω) (B : Finset ℕ) (K n : ℕ)
    (r : Ω → ℝ) (x : Ω) :
    (∑ i ∈ Finset.range n, routing E B K r i x) =
      (min K (rank E B n x) : ℕ) * (max (r x) 0 / (K : ℝ)) := by
  classical
  calc
    _ = ∑ i ∈ (Finset.range n).filter
        (fun i => eligible E B x i ∧ Nat.count (eligible E B x) i < K),
        max (r x) 0 / (K : ℝ) := by
      simp only [Finset.sum_filter, routing, indicator_apply, chosen, mem_ofPred_eq, rank]
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← Nat.count_eq_card_filter_range, count_first]
      rfl
omit [MeasurableSpace Ω] in
private theorem routing_nonneg (E : ℕ → Set Ω) (B : Finset ℕ) (K : ℕ)
    (r : Ω → ℝ) (i : ℕ) (x : Ω) : 0 ≤ routing E B K r i x := by
  classical
  exact indicator_nonneg (fun x _ => div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) x
omit [MeasurableSpace Ω] in
private theorem routing_le (E : ℕ → Set Ω) (B : Finset ℕ) (K : ℕ)
    (r : Ω → ℝ) (i : ℕ) (x : Ω) :
    routing E B K r i x ≤ max (r x) 0 / (K : ℝ) := by
  classical
  by_cases hx : x ∈ chosen E B K i
  · simp only [routing, indicator_of_mem hx, le_refl]
  · simp only [routing, indicator_of_notMem hx]
    positivity
omit [MeasurableSpace Ω] in
private theorem routing_partial_bound (E : ℕ → Set Ω) (B : Finset ℕ) {K : ℕ}
    (hK : 0 < K) (r : Ω → ℝ) (n : ℕ) (x : Ω) :
    (∑ i ∈ Finset.range n, routing E B K r i x) ≤ max (r x) 0 := by
  rw [routing_sum]
  have hm : ((min K (rank E B n x) : ℕ) : ℝ) ≤ K :=
    Nat.cast_le.mpr (min_le_left _ _)
  have hpos : 0 ≤ max (r x) 0 / (K : ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_right hm hpos
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simpa only [mul_div_cancel₀ _ hK0] using h
omit [MeasurableSpace Ω] in
private theorem routing_eventually_complete (E : ℕ → Set Ω) (B : Finset ℕ) {K : ℕ}
    (hK : 0 < K) (r : Ω → ℝ) (x : Ω)
    (hInf : {i | eligible E B x i}.Infinite) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      (∑ i ∈ Finset.range n, routing E B K r i x) = max (r x) 0 := by
  classical
  refine ⟨Nat.nth (eligible E B x) K, fun n hn => ?_⟩
  rw [routing_sum]
  have hcount : K ≤ rank E B n x := by
    have hm := Nat.count_monotone (eligible E B x) hn
    rw [Nat.count_nth_of_infinite hInf K] at hm
    exact hm
  rw [min_eq_left hcount]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK.ne')
variable {μ : Measure Ω}
theorem exists_capped_routing (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (B : Finset ℕ) (r : Ω → ℝ) (hr : Measurable r) (hrInt : Integrable r μ)
    (hr0 : ∀ᵐ x ∂μ, 0 ≤ r x) {ε : ℝ} (hε : 0 < ε)
    (hInf : ∀ᵐ x ∂μ, 0 < r x → {i | x ∈ E i}.Infinite) :
    ∃ q : ℕ → Ω → ℝ,
      (∀ i, Measurable (q i) ∧ Integrable (q i) μ) ∧
      (∀ i x, 0 ≤ q i x) ∧
      (∀ i x, i ∈ B ∨ x ∉ E i → q i x = 0) ∧
      (∀ i, (∫ x, q i x ∂μ) ≤ ε) ∧
      (∀ n x, (∑ i ∈ Finset.range n, q i x) ≤ max (r x) 0) ∧
      (∀ᵐ x ∂μ, ∃ N : ℕ, ∀ n, N ≤ n → (∑ i ∈ Finset.range n, q i x) = r x) ∧
      (∀ᵐ x ∂μ, HasSum (fun i => q i x) (r x)) ∧
      HasSum (fun i => ∫ x, q i x ∂μ) (∫ x, r x ∂μ) := by
  classical
  have hrPos : Integrable (fun x => max (r x) 0) μ := hrInt.pos_part
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x, max (r x) 0 ∂μ) / ε)
  let K := N + 1
  have hK : 0 < K := Nat.succ_pos N
  have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hcap : (∫ x, max (r x) 0 ∂μ) / (K : ℝ) ≤ ε := by
    apply (div_le_iff₀ hKreal).mpr
    have hmass := (div_lt_iff₀ hε).mp hN
    dsimp only [K]
    push_cast
    nlinarith
  let q := routing E B K r
  have hmeas (i : ℕ) : Measurable (q i) :=
    ((hr.max measurable_const).div_const (K : ℝ)).indicator
      (measurableSet_chosen E hE B K i)
  have hint (i : ℕ) : Integrable (q i) μ :=
    (hrPos.div_const (K : ℝ)).indicator (measurableSet_chosen E hE B K i)
  have hnonneg (i : ℕ) (x : Ω) : 0 ≤ q i x := routing_nonneg E B K r i x
  have hsupport (i : ℕ) (x : Ω) (hbad : i ∈ B ∨ x ∉ E i) : q i x = 0 := by
    apply indicator_of_notMem
    intro hx
    rcases hx.1 with ⟨hi, hxE⟩
    exact hbad.elim hi (fun hxnot => hxnot hxE)
  have hreceipt (i : ℕ) : (∫ x, q i x ∂μ) ≤ ε := by
    calc
      _ ≤ ∫ x, max (r x) 0 / (K : ℝ) ∂μ :=
        integral_mono (hint i) (hrPos.div_const _) (routing_le E B K r i)
      _ = (∫ x, max (r x) 0 ∂μ) / (K : ℝ) := integral_div _ _
      _ ≤ ε := hcap
  have hpartial (n : ℕ) (x : Ω) :
      (∑ i ∈ Finset.range n, q i x) ≤ max (r x) 0 :=
    routing_partial_bound E B hK r n x
  have hcomplete : ∀ᵐ x ∂μ, ∃ N : ℕ, ∀ n, N ≤ n →
      (∑ i ∈ Finset.range n, q i x) = r x := by
    filter_upwards [hr0, hInf] with x hx0 hxInf
    by_cases hx : r x = 0
    · refine ⟨0, fun n _ => ?_⟩
      change (∑ i ∈ Finset.range n, routing E B K r i x) = r x
      rw [routing_sum, hx]
      simp
    · have hxpos : 0 < r x := lt_of_le_of_ne hx0 (Ne.symm hx)
      have hInf' : {i | eligible E B x i}.Infinite := by
        have heq : {i | eligible E B x i} = {i | x ∈ E i} \ (B : Set ℕ) := by
          ext i
          simp only [eligible, mem_ofPred_eq, Set.mem_sdiff, Finset.mem_coe, and_comm]
        rw [heq]
        exact (hxInf hxpos).sdiff B.finite_toSet
      obtain ⟨N, hN⟩ := routing_eventually_complete E B hK r x hInf'
      exact ⟨N, fun n hn => by simpa only [max_eq_left hx0] using hN n hn⟩
  have hsum : ∀ᵐ x ∂μ, HasSum (fun i => q i x) (r x) := by
    filter_upwards [hcomplete] with x hx
    obtain ⟨N, hN⟩ := hx
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => hnonneg i x) (r x)).mpr
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hN n hn).symm
  have hmass : HasSum (fun i => ∫ x, q i x ∂μ) (∫ x, r x ∂μ) := by
    apply hasSum_integral_of_dominated_convergence q
      (fun i => (hmeas i).aestronglyMeasurable)
    · intro i
      exact Eventually.of_forall (fun x => by rw [Real.norm_of_nonneg (hnonneg i x)])
    · exact hsum.mono (fun _ hx => hx.summable)
    · exact hrInt.congr (hsum.mono (fun _ hx => hx.tsum_eq.symm))
    · exact hsum
  exact ⟨q, fun i => ⟨hmeas i, hint i⟩, hnonneg, hsupport, hreceipt,
    hpartial, hcomplete, hsum, hmass⟩
end Erdos1017.CountableResidualRouting
end
end
-- ReverseAssignmentAtomicCompletion
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Erdos1017.ReverseAssignment
private theorem finite_large_coordinates {u : ℕ → ℝ} (hu : Summable u)
    {ε : ℝ} (hε : 0 < ε) : {i | ε ≤ u i}.Finite := by
  have hnear : ∀ᶠ i in cofinite, u i < ε :=
    hu.tendsto_cofinite_zero.eventually_lt_const hε
  apply (mem_cofinite.mp hnear).subset
  intro i hi
  change ε ≤ u i at hi
  change ¬u i < ε
  exact not_lt.mpr hi
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
private def atomicResidual (δ : Ω → ℝ) (q : ℕ → Lp ℝ 2 μ) : Ω → ℝ :=
  {x | δ x = 0}.indicator (residual q)
omit [IsFiniteMeasure μ] in
private theorem atomicResidual_of_eq (δ : Ω → ℝ) (q : ℕ → Lp ℝ 2 μ)
    {x : Ω} (hx : δ x = 0) : atomicResidual δ q x = residual q x :=
  indicator_of_mem (show x ∈ {y | δ y = 0} from hx) _
omit [IsFiniteMeasure μ] in
private theorem atomicResidual_of_ne (δ : Ω → ℝ) (q : ℕ → Lp ℝ 2 μ)
    {x : Ω} (hx : δ x ≠ 0) : atomicResidual δ q x = 0 :=
  indicator_of_notMem (show x ∉ {y | δ y = 0} from hx) _
omit [IsFiniteMeasure μ] in
private theorem atomicResidual_mem (δ : Ω → ℝ) (q : ℕ → Lp ℝ 2 μ) (x : Ω) :
    atomicResidual δ q x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : δ x = 0
  · rw [atomicResidual_of_eq δ q hx]
    exact residual_mem q x
  · rw [atomicResidual_of_ne δ q hx]
    exact ⟨le_rfl, by norm_num⟩
theorem Feasible.exists_capped_atomic_extension {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ)
    {q : ℕ → Lp ℝ 2 μ} (hq : Feasible allowed δ q) (B : Finset ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q' : ℕ → Lp ℝ 2 μ, Feasible allowed δ q' ∧
      (∀ᵐ x ∂μ, ∀ i, q i x ≤ q' i x) ∧
      (∀ i, (∫ x, q' i x ∂μ) - ∫ x, q i x ∂μ ≤ ε) ∧
      (∀ i ∈ B, q' i = q i) ∧
      (∀ᵐ x ∂μ, δ x = 0 → HasSum (fun i => q' i x) 1) ∧
      (∀ᵐ x ∂μ, δ x ≠ 0 → ∀ i, q' i x = q i x) := by
  classical
  have hzero : MeasurableSet {x | δ x = 0} := measurableSet_eq_fun hδ measurable_const
  have hr : Measurable (atomicResidual δ q) := (measurable_residual q).indicator hzero
  have hrInt : Integrable (atomicResidual δ q) μ := (residual_integrable q).indicator hzero
  have hInf : ∀ᵐ x ∂μ, 0 < atomicResidual δ q x → {i | x ∈ allowed i}.Infinite := by
    filter_upwards [hq.residual_infinite_allowed hallowed hδ] with x hx hpos
    by_cases hδx : δ x = 0
    · apply hx hδx
      rwa [atomicResidual_of_eq δ q hδx] at hpos
    · rw [atomicResidual_of_ne δ q hδx] at hpos
      exact (lt_irrefl (0 : ℝ) hpos).elim
  obtain ⟨c, hc, hc0, hcs, hcap, hprefix, _, hsum, _⟩ :=
    CountableResidualRouting.exists_capped_routing allowed hallowed B (atomicResidual δ q)
      hr hrInt (ae_of_all μ (fun x => (atomicResidual_mem δ q x).1)) hε hInf
  have hcLe (i : ℕ) (x : Ω) : c i x ≤ atomicResidual δ q x := by
    calc
      c i x ≤ ∑ j ∈ Finset.range (i + 1), c j x :=
        Finset.single_le_sum (fun j _ => hc0 j x) (Finset.mem_range.mpr (Nat.lt_succ_self i))
      _ ≤ max (atomicResidual δ q x) 0 := hprefix (i + 1) x
      _ = _ := max_eq_left (atomicResidual_mem δ q x).1
  have hmem (i : ℕ) : MemLp (c i) 2 μ := by
    apply MemLp.of_bound (hc i).1.aestronglyMeasurable 1
    exact ae_of_all μ (fun x => by
      rw [Real.norm_of_nonneg (hc0 i x)]
      exact (hcLe i x).trans (atomicResidual_mem δ q x).2)
  let z : ℕ → Lp ℝ 2 μ := fun i => (hmem i).toLp (c i)
  let q' : ℕ → Lp ℝ 2 μ := fun i => q i + z i
  have hz (i : ℕ) : ∀ᵐ x ∂μ, z i x = c i x := (hmem i).coeFn_toLp
  have heq : ∀ᵐ x ∂μ, ∀ i, q' i x = q i x + c i x := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Lp.coeFn_add (q i) (z i), hz i] with x ha he
    simpa only [Pi.add_apply, he] using ha
  have hnonneg : ∀ᵐ x ∂μ, ∀ i, 0 ≤ q' i x := by
    filter_upwards [heq, ae_all_iff.mpr hq.box] with x he hb i
    rw [he i]
    exact add_nonneg (hb i).1 (hc0 i x)
  have hnewSum : ∀ᵐ x ∂μ,
      HasSum (fun i => q' i x) (total q x + atomicResidual δ q x) := by
    filter_upwards [heq, hq.ae_hasSum_total, hsum] with x he hqsum hcsum
    have heqfun : (fun i => q' i x) = (fun i => q i x + c i x) := funext he
    rw [heqfun]
    exact hqsum.add hcsum
  have hsumLe : ∀ᵐ x ∂μ, total q x + atomicResidual δ q x ≤ 1 := by
    filter_upwards [hq.ae_summable_and_total_le_one, hq.residual_eq] with x ht he
    by_cases hδx : δ x = 0
    · rw [atomicResidual_of_eq δ q hδx, he]
      linarith
    · rw [atomicResidual_of_ne δ q hδx, add_zero]
      exact ht.2.2
  have hpartial (J : Finset ℕ) : ∀ᵐ x ∂μ, ∑ i ∈ J, q' i x ≤ 1 := by
    filter_upwards [hnewSum, hnonneg, hsumLe] with x hs hn hle
    have h := hs.summable.sum_le_tsum J (fun i _ => hn i)
    rw [hs.tsum_eq] at h
    exact h.trans hle
  have hsupport : ∀ᵐ x ∂μ, ∀ i, x ∉ allowed i → q' i x = 0 := by
    filter_upwards [heq, ae_all_iff.mpr hq.support] with x he hs i hi
    rw [he i, hs i hi, hcs i x (Or.inr hi), add_zero]
  have hfull : ∀ᵐ x ∂μ, δ x = 0 → HasSum (fun i => q' i x) 1 := by
    filter_upwards [hnewSum, hq.residual_eq] with x hs he hδx
    have hid : total q x + atomicResidual δ q x = 1 := by
      rw [atomicResidual_of_eq δ q hδx, he]
      ring
    rwa [hid] at hs
  have hq' : Feasible allowed δ q' := by
    refine ⟨?_, ?_, hpartial, ?_⟩
    · intro i
      filter_upwards [hnonneg, hpartial {i}] with x hn hp
      exact ⟨hn i, by simpa only [Finset.sum_singleton] using hp⟩
    · intro i
      exact hsupport.mono (fun _ hx => hx i)
    · intro J
      filter_upwards [ae_restrict_of_ae hfull, ae_restrict_of_ae hsupport,
        ae_restrict_mem (measurableSet_finitePattern hallowed hδ J)] with x hf hs hx
      have hsum' := hf hx.1
      have htsum : (∑' i, q' i x) = ∑ i ∈ J, q' i x := by
        apply tsum_eq_sum
        intro i hi
        exact hs i (fun hia => hi ((hx.2 i).mpr hia))
      exact htsum.symm.trans hsum'.tsum_eq
  refine ⟨q', hq', ?_, ?_, ?_, hfull, ?_⟩
  · filter_upwards [heq] with x he i
    rw [he i]
    linarith [hc0 i x]
  · intro i
    have hint : (∫ x, q' i x ∂μ) = (∫ x, q i x ∂μ) + ∫ x, c i x ∂μ := by
      rw [integral_congr_ae (heq.mono (fun _ hx => hx i))]
      exact integral_add (coordinate_integrable q i) (hc i).2
    linarith [hcap i]
  · intro i hiB
    have hzi : z i = 0 := by
      apply Lp.ext
      filter_upwards [hz i, Lp.coeFn_zero ℝ 2 μ] with x he hzero'
      rw [he, hcs i x (Or.inl hiB), hzero']
      simp only [Pi.zero_apply]
    simp only [q', hzi, add_zero]
  · filter_upwards [heq] with x he hδx i
    have hzero' : atomicResidual δ q x = 0 := atomicResidual_of_ne δ q hδx
    have hci : c i x = 0 := le_antisymm (by simpa only [hzero'] using hcLe i x) (hc0 i x)
    rw [he i, hci, add_zero]
theorem exists_completed_atomic_assignment {allowed : ℕ → Set Ω} {δ : Ω → ℝ}
    (hallowed : ∀ i, MeasurableSet (allowed i)) (hδ : Measurable δ)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (haSum : Summable a)
    (hpositive : ∃ i, 0 < a i) (q0 : ℕ → Lp ℝ 2 μ) (hq0 : Feasible allowed δ q0) :
    ∃ q : ℕ → Lp ℝ 2 μ, Feasible allowed δ q ∧
      ∃ t : ℝ, 0 < t ∧ ∃ P : Finset ℕ, P.Nonempty ∧
        (∀ i, mass a q i ≤ t) ∧ (∀ i, mass a q i = t ↔ i ∈ P) ∧
        (∀ᵐ x ∂μ, δ x = 0 → HasSum (fun i => q i x) 1) ∧
        (∀ᵐ x ∂μ, δ x ≠ 0 → ∀ i, q i x = 0) ∧
        (∀ᵐ x ∂μ,
          (∑ i ∈ P, q i x) = (compulsorySource allowed δ P).indicator (fun _ => 1) x) ∧
        (P.card : ℝ) * t = (∑ i ∈ P, a i) + μ.real (compulsorySource allowed δ P) := by
  classical
  obtain ⟨q, hq, hmin, t, ht, P, hP, hmax, hmaxiff, hreceipt, hcard⟩ :=
    exists_minimizer_top_plateau hallowed hδ ha haSum hpositive q0 hq0
  have hfinite : {i | t / 4 ≤ mass a q i}.Finite :=
    finite_large_coordinates (hq.mass_summable ha haSum) (by linarith)
  let B := hfinite.toFinset
  have hBiff (i : ℕ) : i ∈ B ↔ t / 4 ≤ mass a q i := hfinite.mem_toFinset
  have hPB : P ⊆ B := by
    intro i hi
    apply (hBiff i).mpr
    rw [(hmaxiff i).mpr hi]
    linarith
  obtain ⟨q', hq', _, hcap, hunchanged, hfull, hdiffuse⟩ :=
    hq.exists_capped_atomic_extension hallowed hδ B (show 0 < t / 4 by linarith)
  have hmass_same (i : ℕ) (hi : i ∈ B) : mass a q' i = mass a q i := by
    simp only [mass, hunchanged i hi]
  have hmass_cap (i : ℕ) : mass a q' i ≤ mass a q i + t / 4 := by
    dsimp only [mass]
    linarith [hcap i]
  have hsmall (i : ℕ) (hi : i ∉ B) : mass a q' i < t / 2 := by
    have hlt : mass a q i < t / 4 := lt_of_not_ge (fun h => hi ((hBiff i).mpr h))
    linarith [hmass_cap i]
  have hmax' (i : ℕ) : mass a q' i ≤ t := by
    by_cases hi : i ∈ B
    · rw [hmass_same i hi]
      exact hmax i
    · have hlt := hsmall i hi
      linarith
  have hmaxiff' (i : ℕ) : mass a q' i = t ↔ i ∈ P := by
    constructor
    · intro heq
      by_cases hi : i ∈ B
      · apply (hmaxiff i).mp
        rwa [hmass_same i hi] at heq
      · have hlt := hsmall i hi
        linarith
    · intro hi
      rw [hmass_same i (hPB hi)]
      exact (hmaxiff i).mpr hi
  have hzero : ∀ᵐ x ∂μ, δ x ≠ 0 → ∀ i, q' i x = 0 := by
    have hold : ∀ᵐ x ∂μ, ∀ i, δ x ≠ 0 → q i x = 0 :=
      ae_all_iff.mpr (fun i => hq.no_diffuse_receipt_of_minimum hallowed hδ ha haSum hmin i)
    filter_upwards [hdiffuse, hold] with x hn hz hδx i
    rw [hn hδx i, hz i hδx]
  have hreceipt' : ∀ᵐ x ∂μ,
      (∑ i ∈ P, q' i x) = (compulsorySource allowed δ P).indicator (fun _ => 1) x := by
    filter_upwards [hreceipt] with x hx
    calc
      (∑ i ∈ P, q' i x) = ∑ i ∈ P, q i x := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hunchanged i (hPB hi)]
      _ = _ := hx
  exact ⟨q', hq', t, ht, P, hP, hmax', hmaxiff', hfull, hzero, hreceipt', hcard⟩
end Erdos1017.ReverseAssignment
end
end
-- AtomicAssignmentFlow
section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Erdos1017.MissingFlow.AtomicAssignment
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
def recipientDensity (μ : Measure Ω) (I : Set Ω) : Ω → ℝ :=
  I.indicator (fun _ => (μ.real I)⁻¹)
def density (μ : Measure Ω) (I : ℕ → Set Ω) (f : ℕ → Ω → ℝ) : Ω × Ω → ℝ :=
  fun p => ∑' i, recipientDensity μ (I i) p.1 * f i p.2
omit [IsFiniteMeasure μ] in
private theorem recipient_nonneg (I : Set Ω) (x : Ω) :
    0 ≤ recipientDensity μ I x :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) x
private theorem recipient_integrable (I : Set Ω) (hI : MeasurableSet I) :
    Integrable (recipientDensity μ I) μ :=
  (integrable_const _).indicator hI
private theorem recipient_integral (I : Set Ω) (hI : MeasurableSet I) :
    (∫ x, recipientDensity μ I x ∂μ) = if μ I = 0 then 0 else 1 := by
  rw [recipientDensity, integral_indicator hI, setIntegral_const]
  change μ.real I * (μ.real I)⁻¹ = _
  by_cases hzero : μ I = 0
  · simp [hzero, measureReal_def]
  · rw [ite_eq_right hzero]
    exact mul_inv_cancel₀ (ne_of_gt (ENNReal.toReal_pos hzero (measure_ne_top μ I)))
private theorem integrable_tsum_and_summable {X : Type*} [MeasurableSpace X]
    {ν : Measure X} (F : ℕ → X → ℝ) (hF : ∀ i, Integrable (F i) ν)
    (hsum : Summable (fun i => ∫ x, ‖F i x‖ ∂ν)) :
    Integrable (fun x => ∑' i, F i x) ν ∧
      ∀ᵐ x ∂ν, Summable (fun i => F i x) := by
  let L : ℕ → Lp ℝ 1 ν := fun i => (hF i).toL1 (F i)
  have hnorm : Summable (fun i => ‖L i‖) := by
    convert hsum using 1
    funext i
    exact (Integrable.norm_toL1_eq_lintegral_enorm (F i) (hF i)).trans
      (integral_norm_eq_lintegral_enorm (hF i).aestronglyMeasurable).symm
  have henorm : ∑' i, ‖L i‖ₑ ≠ ∞ := tsum_enorm_ne_top_iff_summable_norm.mpr hnorm
  have hpoint : ∀ᵐ x ∂ν, ∀ i, L i x = F i x :=
    ae_all_iff.mpr (fun i => (hF i).coeFn_toL1)
  have hhas : ∀ᵐ x ∂ν, HasSum (fun i => F i x) ((∑' i, L i) x) := by
    filter_upwards [Lp.hasSum_coeFn_tsum henorm, hpoint] with x hx hFx
    have heq : (fun i => L i x) = (fun i => F i x) := funext hFx
    rwa [heq] at hx
  exact ⟨(L1.integrable_coeFn (∑' i, L i)).congr
    (hhas.mono (fun _ hx => hx.tsum_eq.symm)), hhas.mono (fun _ hx => hx.summable)⟩
omit [IsFiniteMeasure μ] in
private theorem summable_integral_norm (f : ℕ → Ω → ℝ)
    (hf : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x) (hsum : Summable (fun i => ∫ x, f i x ∂μ)) :
    Summable (fun i => ∫ x, ‖f i x‖ ∂μ) := by
  convert hsum using 1
  funext i
  exact integral_congr_ae ((hf i).mono (fun _ hx => Real.norm_of_nonneg hx))
private theorem term_integrable (I : Set Ω) (hI : MeasurableSet I)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    Integrable (fun p : Ω × Ω => recipientDensity μ I p.1 * f p.2) (μ.prod μ) :=
  (recipient_integrable I hI).mul_prod hf
private theorem term_integral_norm (I : Set Ω) (hI : MeasurableSet I)
    (f : Ω → ℝ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hzero : μ I = 0 → f =ᵐ[μ] 0) :
    (∫ p : Ω × Ω, ‖recipientDensity μ I p.1 * f p.2‖ ∂μ.prod μ) = ∫ x, f x ∂μ := by
  have heq : (fun p : Ω × Ω => ‖recipientDensity μ I p.1 * f p.2‖) =ᵐ[μ.prod μ]
      (fun p => recipientDensity μ I p.1 * f p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hf] with p hp
    exact Real.norm_of_nonneg (mul_nonneg (recipient_nonneg I p.1) hp)
  rw [integral_congr_ae heq, integral_prod_mul, recipient_integral I hI]
  by_cases hz : μ I = 0
  · rw [ite_eq_left hz, zero_mul, integral_congr_ae (hzero hz)]
    simp
  · rw [ite_eq_right hz, one_mul]
theorem integrable_density (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (f : ℕ → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (hf0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x)
    (hzero : ∀ i, μ (I i) = 0 → f i =ᵐ[μ] 0)
    (hsum : Summable (fun i => ∫ x, f i x ∂μ)) :
    Integrable (density μ I f) (μ.prod μ) := by
  apply (integrable_tsum_and_summable
    (fun i (p : Ω × Ω) => recipientDensity μ (I i) p.1 * f i p.2)
    (fun i => term_integrable (I i) (hI i) (f i) (hf i)) ?_).1
  convert hsum using 1
  funext i
  exact term_integral_norm (I i) (hI i) (f i) (hf0 i) (hzero i)
theorem nonnegative_density (I : ℕ → Set Ω) (f : ℕ → Ω → ℝ)
    (hf0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x) :
    ∀ᵐ p ∂μ.prod μ, 0 ≤ density μ I f p := by
  have hsource : ∀ᵐ x ∂μ, ∀ i, 0 ≤ f i x := ae_all_iff.mpr hf0
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hsource] with p hp
  exact tsum_nonneg (fun i => mul_nonneg (recipient_nonneg (I i) p.1) (hp i))
private theorem column_integral (I : Set Ω) (hI : MeasurableSet I) (z : ℝ)
    (hzero : μ I = 0 → z = 0) :
    (∫ x, recipientDensity μ I x * z ∂μ) = z := by
  rw [integral_mul_const, recipient_integral I hI]
  by_cases hz : μ I = 0
  · simp only [ite_eq_left hz, zero_mul, hzero hz]
  · rw [ite_eq_right hz, one_mul]
theorem hasSum_supply (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (f : ℕ → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (hf0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x)
    (hzero : ∀ i, μ (I i) = 0 → f i =ᵐ[μ] 0)
    (hsum : Summable (fun i => ∫ x, f i x ∂μ)) :
    ∀ᵐ y ∂μ, HasSum (fun i => f i y) (supply μ (density μ I f) y) := by
  have hsource := (integrable_tsum_and_summable f hf
    (summable_integral_norm f hf0 hsum)).2
  have hnonneg : ∀ᵐ y ∂μ, ∀ i, 0 ≤ f i y := ae_all_iff.mpr hf0
  have hinactive : ∀ᵐ y ∂μ, ∀ i, μ (I i) = 0 → f i y = 0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : μ (I i) = 0
    · exact (hzero i hi).mono (fun _ hx _ => hx)
    · exact Eventually.of_forall (fun _ hx => (hi hx).elim)
  filter_upwards [hsource, hnonneg, hinactive] with y hy hfy hzy
  have hint (i : ℕ) : Integrable (fun x => recipientDensity μ (I i) x * f i y) μ :=
    (recipient_integrable (I i) (hI i)).mul_const _
  have hnorm (i : ℕ) :
      (∫ x, ‖recipientDensity μ (I i) x * f i y‖ ∂μ) = f i y := by
    rw [integral_congr_ae (Eventually.of_forall (fun x =>
      Real.norm_of_nonneg (mul_nonneg (recipient_nonneg (I i) x) (hfy i))))]
    exact column_integral (I i) (hI i) (f i y) (hzy i)
  have hnormSum : Summable
      (fun i => ∫ x, ‖recipientDensity μ (I i) x * f i y‖ ∂μ) :=
    hy.congr (fun i => (hnorm i).symm)
  have hhas := hasSum_integral_of_summable_integral_norm hint hnormSum
  have heq : (fun i => ∫ x, recipientDensity μ (I i) x * f i y ∂μ) =
      (fun i => f i y) := funext (fun i => column_integral (I i) (hI i) (f i y) (hzy i))
  rw [heq] at hhas
  exact hhas
theorem integral_density (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (f : ℕ → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (hf0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x)
    (hzero : ∀ i, μ (I i) = 0 → f i =ᵐ[μ] 0)
    (hsum : Summable (fun i => ∫ x, f i x ∂μ)) :
    (∫ p, density μ I f p ∂μ.prod μ) = ∑' i, ∫ x, f i x ∂μ := by
  have hq := integrable_density I hI f hf hf0 hzero hsum
  rw [← (integral_marginals hq).2,
    integral_congr_ae ((hasSum_supply I hI f hf hf0 hzero hsum).mono
      (fun _ hx => hx.tsum_eq.symm))]
  exact (hasSum_integral_of_summable_integral_norm hf
    (summable_integral_norm f hf0 hsum)).tsum_eq.symm
omit [IsFiniteMeasure μ] in
theorem receipt_on_atom (I : ℕ → Set Ω) (f : ℕ → Ω → ℝ)
    (hdisjoint : Pairwise (fun i j => Disjoint (I i) (I j)))
    (i : ℕ) (x : Ω) (hx : x ∈ I i) :
    receipt μ (density μ I f) x = (∫ y, f i y ∂μ) / μ.real (I i) := by
  have hrow (y : Ω) : density μ I f (x, y) = (μ.real (I i))⁻¹ * f i y := by
    have hterm (j : ℕ) (hji : j ≠ i) : recipientDensity μ (I j) x * f j y = 0 := by
      have hxj : x ∉ I j := fun hxj => Set.disjoint_left.mp (hdisjoint hji) hxj hx
      simp only [recipientDensity, indicator_of_notMem hxj, zero_mul]
    rw [density, tsum_eq_single i hterm]
    simp only [recipientDensity, indicator_of_mem hx]
  change (∫ y, density μ I f (x, y) ∂μ) = _
  simp_rw [hrow]
  rw [integral_const_mul, div_eq_mul_inv, mul_comm]
theorem receipt_mass (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (f : ℕ → Ω → ℝ) (hdisjoint : Pairwise (fun i j => Disjoint (I i) (I j))) (i : ℕ)
    (hzero : μ (I i) = 0 → f i =ᵐ[μ] 0) :
    (∫ x in I i, receipt μ (density μ I f) x ∂μ) = ∫ y, f i y ∂μ := by
  rw [setIntegral_congr_fun (hI i) (fun x hx => receipt_on_atom I f hdisjoint i x hx),
    setIntegral_const]
  change μ.real (I i) * ((∫ y, f i y ∂μ) / μ.real (I i)) = _
  by_cases hz : μ (I i) = 0
  · rw [integral_congr_ae (hzero hz)]
    simp
  · have hmass : μ.real (I i) ≠ 0 :=
      ne_of_gt (ENNReal.toReal_pos hz (measure_ne_top μ (I i)))
    field_simp
theorem endpoint_mass_on_atom (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (f : ℕ → Ω → ℝ) (hf : ∀ j, Integrable (f j) μ)
    (hf0 : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x)
    (hzero : ∀ j, μ (I j) = 0 → f j =ᵐ[μ] 0)
    (hsum : Summable (fun j => ∫ x, f j x ∂μ))
    (hdisjoint : Pairwise (fun j k => Disjoint (I j) (I k))) (i : ℕ)
    (hsource : ∀ j, ∀ᵐ x ∂μ, x ∈ I i → f j x = 0) :
    (∫ x in I i, (1 + direction μ (density μ I f) x) ∂μ) =
      μ.real (I i) + ∫ x, f i x ∂μ := by
  have hq := integrable_density I hI f hf hf0 hzero hsum
  have hreceipt := (integrable_marginals hq).1
  have hsup : ∀ᵐ x ∂μ, x ∈ I i → supply μ (density μ I f) x = 0 := by
    filter_upwards [hasSum_supply I hI f hf hf0 hzero hsum, ae_all_iff.mpr hsource]
      with x hx hs hxi
    rw [← hx.tsum_eq]
    simp only [fun j => hs j hxi, tsum_zero]
  have heq : (fun x => 1 + direction μ (density μ I f) x) =ᵐ[μ.restrict (I i)]
      (fun x => 1 + receipt μ (density μ I f) x) := by
    apply (ae_restrict_iff' (hI i)).mpr
    filter_upwards [hsup] with x hx hxi
    simp only [direction, hx hxi, sub_zero]
  calc
    _ = ∫ x in I i, (1 + receipt μ (density μ I f) x) ∂μ := integral_congr_ae heq
    _ = μ.real (I i) + ∫ x in I i, receipt μ (density μ I f) x ∂μ := by
      rw [integral_add (integrable_const 1) hreceipt.integrableOn, setIntegral_const]
      simp
    _ = _ := by rw [receipt_mass I hI f hdisjoint i (hzero i)]
theorem supported_density (I E : ℕ → Set Ω) (f : ℕ → Ω → ℝ) (Z : Set (Ω × Ω))
    (hf : ∀ i, ∀ᵐ y ∂μ, y ∉ E i → f i y = 0)
    (hrect : ∀ i, ∀ᵐ p ∂μ.prod μ, p.1 ∈ I i → p.2 ∈ E i → p ∈ Z) :
    ∀ᵐ p ∂μ.prod μ, p ∉ Z → density μ I f p = 0 := by
  have hsource : ∀ᵐ y ∂μ, ∀ i, y ∉ E i → f i y = 0 := ae_all_iff.mpr hf
  have hrects : ∀ᵐ p ∂μ.prod μ, ∀ i, p.1 ∈ I i → p.2 ∈ E i → p ∈ Z :=
    ae_all_iff.mpr hrect
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hsource, hrects] with p hp hr hZ
  have heq (i : ℕ) : recipientDensity μ (I i) p.1 * f i p.2 = 0 := by
    by_cases hx : p.1 ∈ I i
    · by_cases hy : p.2 ∈ E i
      · exact (hZ (hr i hx hy)).elim
      · rw [hp i hy, mul_zero]
    · simp only [recipientDensity, indicator_of_notMem hx, zero_mul]
  simp only [density, heq, tsum_zero]
theorem direction_properties (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (f : ℕ → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (hf0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x)
    (hzero : ∀ i, μ (I i) = 0 → f i =ᵐ[μ] 0)
    (hsum : Summable (fun i => ∫ x, f i x ∂μ))
    (hsupply : ∀ᵐ x ∂μ, (∑' i, f i x) ≤ 1) :
    Integrable (direction μ (density μ I f)) μ ∧
      (∫ x, direction μ (density μ I f) x ∂μ) = 0 ∧
      ∀ᵐ x ∂μ, -1 ≤ direction μ (density μ I f) x := by
  have hq := integrable_density I hI f hf hf0 hzero hsum
  refine ⟨integrable_direction hq, integral_direction hq, ?_⟩
  apply direction_ge_neg_one (nonnegative_density I f hf0)
  filter_upwards [hasSum_supply I hI f hf hf0 hzero hsum, hsupply] with x hx hs
  rwa [← hx.tsum_eq]
end Erdos1017.MissingFlow.AtomicAssignment
end
end
-- RestrictedAtomicAssignmentFlow
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.MissingFlow.RestrictedAtomicAssignment
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
def liftFraction (H : Set Ω) (q : ℕ → Lp ℝ 2 (μ.restrict H)) (i : ℕ) : Ω → ℝ :=
  H.indicator (fun x => q i x)
def density (μ : Measure Ω) (H : Set Ω) (I : ℕ → Set Ω)
    (q : ℕ → Lp ℝ 2 (μ.restrict H)) : Ω × Ω → ℝ :=
  AtomicAssignment.density μ I (liftFraction H q)
private theorem integrable_lift (H : Set Ω) (hH : MeasurableSet H)
    (q : ℕ → Lp ℝ 2 (μ.restrict H)) (i : ℕ) : Integrable (liftFraction H q i) μ := by
  apply (integrable_indicator_iff hH).mpr
  exact (Lp.memLp (q i)).integrable (by norm_num)
omit [IsFiniteMeasure μ] in
private theorem integral_lift (H : Set Ω) (hH : MeasurableSet H)
    (q : ℕ → Lp ℝ 2 (μ.restrict H)) (i : ℕ) :
    (∫ x, liftFraction H q i x ∂μ) = ∫ x, q i x ∂μ.restrict H :=
  integral_indicator hH
omit [IsFiniteMeasure μ] in
private theorem nonnegative_lift (H : Set Ω) (hH : MeasurableSet H)
    (q : ℕ → Lp ℝ 2 (μ.restrict H)) (i : ℕ)
    (hq : ∀ᵐ x ∂μ.restrict H, 0 ≤ q i x) :
    ∀ᵐ x ∂μ, 0 ≤ liftFraction H q i x := by
  filter_upwards [(ae_restrict_iff' hH).mp hq] with x hx
  by_cases hmem : x ∈ H
  · simpa only [liftFraction, indicator_of_mem hmem] using hx hmem
  · simp only [liftFraction, indicator_of_notMem hmem, le_refl]
omit [IsFiniteMeasure μ] in
private theorem zero_lift (H : Set Ω) (hH : MeasurableSet H)
    (q : ℕ → Lp ℝ 2 (μ.restrict H)) (i : ℕ)
    (hq : (q i : Ω → ℝ) =ᵐ[μ.restrict H] 0) :
    liftFraction H q i =ᵐ[μ] 0 :=
  indicator_ae_eq_zero_of_restrict_ae_eq_zero hH hq
omit [IsFiniteMeasure μ] in
private theorem summable_lift (H : Set Ω) (hH : MeasurableSet H)
    (q : ℕ → Lp ℝ 2 (μ.restrict H))
    (hsum : Summable (fun i => ∫ x, q i x ∂μ.restrict H)) :
    Summable (fun i => ∫ x, liftFraction H q i x ∂μ) :=
  hsum.congr (fun i => (integral_lift H hH q i).symm)
theorem lift_assignment_properties (H : Set Ω) (hH : MeasurableSet H)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (q : ℕ → Lp ℝ 2 (μ.restrict H))
    (hq0 : ∀ i, ∀ᵐ x ∂μ.restrict H, 0 ≤ q i x)
    (hzero : ∀ i, μ (I i) = 0 → (q i : Ω → ℝ) =ᵐ[μ.restrict H] 0)
    (hsum : Summable (fun i => ∫ x, q i x ∂μ.restrict H)) :
    (∀ i, Integrable (liftFraction H q i) μ ∧
      (∀ᵐ x ∂μ, 0 ≤ liftFraction H q i x) ∧
      (∫ x, liftFraction H q i x ∂μ) = (∫ x, q i x ∂μ.restrict H) ∧
      (μ (I i) = 0 → liftFraction H q i =ᵐ[μ] 0)) ∧
      Integrable (density μ H I q) (μ.prod μ) ∧
      (∀ᵐ p ∂μ.prod μ, 0 ≤ density μ H I q p) ∧
      (∫ p, density μ H I q p ∂μ.prod μ) = ∑' i, ∫ x, q i x ∂μ.restrict H := by
  have hi := integrable_lift H hH q
  have hn := fun i => nonnegative_lift H hH q i (hq0 i)
  have hz := fun i h => zero_lift H hH q i (hzero i h)
  have hs := summable_lift H hH q hsum
  refine ⟨fun i => ⟨hi i, hn i, integral_lift H hH q i, hz i⟩,
    AtomicAssignment.integrable_density I hI _ hi hn hz hs,
    AtomicAssignment.nonnegative_density I _ hn, ?_⟩
  rw [density, AtomicAssignment.integral_density I hI _ hi hn hz hs]
  exact tsum_congr (integral_lift H hH q)
theorem hasSum_supply (H : Set Ω) (hH : MeasurableSet H)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (q : ℕ → Lp ℝ 2 (μ.restrict H))
    (hq0 : ∀ i, ∀ᵐ x ∂μ.restrict H, 0 ≤ q i x)
    (hzero : ∀ i, μ (I i) = 0 → (q i : Ω → ℝ) =ᵐ[μ.restrict H] 0)
    (hsum : Summable (fun i => ∫ x, q i x ∂μ.restrict H)) (r : Ω → ℝ)
    (hsource : ∀ᵐ x ∂μ.restrict H, HasSum (fun i => q i x) (r x)) :
    ∀ᵐ x ∂μ, HasSum (fun i => liftFraction H q i x) (H.indicator r x) ∧
      supply μ (density μ H I q) x = H.indicator r x := by
  have hlift : ∀ᵐ x ∂μ, HasSum (fun i => liftFraction H q i x) (H.indicator r x) := by
    filter_upwards [(ae_restrict_iff' hH).mp hsource] with x hx
    by_cases hmem : x ∈ H
    · simpa only [liftFraction, indicator_of_mem hmem] using hx hmem
    · simp only [liftFraction, indicator_of_notMem hmem]
      exact hasSum_zero
  have hactual := AtomicAssignment.hasSum_supply I hI (liftFraction H q)
    (integrable_lift H hH q) (fun i => nonnegative_lift H hH q i (hq0 i))
    (fun i h => zero_lift H hH q i (hzero i h)) (summable_lift H hH q hsum)
  filter_upwards [hlift, hactual] with x hx hy
  exact ⟨hx, hy.unique hx⟩
theorem direction_properties (H : Set Ω) (hH : MeasurableSet H)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (q : ℕ → Lp ℝ 2 (μ.restrict H))
    (hq0 : ∀ i, ∀ᵐ x ∂μ.restrict H, 0 ≤ q i x)
    (hzero : ∀ i, μ (I i) = 0 → (q i : Ω → ℝ) =ᵐ[μ.restrict H] 0)
    (hsum : Summable (fun i => ∫ x, q i x ∂μ.restrict H))
    (hcap : ∀ᵐ x ∂μ.restrict H, (∑' i, q i x) ≤ 1) :
    Integrable (direction μ (density μ H I q)) μ ∧
      (∫ x, direction μ (density μ H I q) x ∂μ) = 0 ∧
      ∀ᵐ x ∂μ, -1 ≤ direction μ (density μ H I q) x := by
  have hcap' : ∀ᵐ x ∂μ, (∑' i, liftFraction H q i x) ≤ 1 := by
    filter_upwards [(ae_restrict_iff' hH).mp hcap] with x hx
    by_cases hmem : x ∈ H
    · simpa only [liftFraction, indicator_of_mem hmem] using hx hmem
    · simp only [liftFraction, indicator_of_notMem hmem, tsum_zero, zero_le_one]
  exact AtomicAssignment.direction_properties I hI (liftFraction H q)
    (integrable_lift H hH q) (fun i => nonnegative_lift H hH q i (hq0 i))
    (fun i h => zero_lift H hH q i (hzero i h)) (summable_lift H hH q hsum) hcap'
theorem endpoint_mass_on_atom (H : Set Ω) (hH : MeasurableSet H)
    (I : ℕ → Set Ω) (hI : ∀ i, MeasurableSet (I i))
    (q : ℕ → Lp ℝ 2 (μ.restrict H))
    (hq0 : ∀ i, ∀ᵐ x ∂μ.restrict H, 0 ≤ q i x)
    (hzero : ∀ i, μ (I i) = 0 → (q i : Ω → ℝ) =ᵐ[μ.restrict H] 0)
    (hsum : Summable (fun i => ∫ x, q i x ∂μ.restrict H))
    (hdisjoint : Pairwise (fun j k => Disjoint (I j) (I k))) (i : ℕ)
    (hHI : μ (H ∩ I i) = 0) :
    (∫ x in I i, (1 + direction μ (density μ H I q) x) ∂μ) =
      μ.real (I i) + ∫ x, q i x ∂μ.restrict H := by
  have hnot : ∀ᵐ x ∂μ, x ∉ H ∩ I i := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hHI
  have hsource (j : ℕ) : ∀ᵐ x ∂μ, x ∈ I i → liftFraction H q j x = 0 := by
    filter_upwards [hnot] with x hx hxi
    exact indicator_of_notMem (fun hxH => hx ⟨hxH, hxi⟩) _
  have h := AtomicAssignment.endpoint_mass_on_atom I hI (liftFraction H q)
    (integrable_lift H hH q) (fun j => nonnegative_lift H hH q j (hq0 j))
    (fun j h => zero_lift H hH q j (hzero j h)) (summable_lift H hH q hsum)
    hdisjoint i hsource
  rw [integral_lift H hH q i] at h
  exact h
theorem supported_density (H : Set Ω) (hH : MeasurableSet H)
    (I E : ℕ → Set Ω) (q : ℕ → Lp ℝ 2 (μ.restrict H)) (Z : Set (Ω × Ω))
    (hsupport : ∀ i, ∀ᵐ x ∂μ.restrict H, x ∉ E i → q i x = 0)
    (hrect : ∀ i, ∀ᵐ p ∂μ.prod μ, p.1 ∈ I i → p.2 ∈ H ∩ E i → p ∈ Z) :
    ∀ᵐ p ∂μ.prod μ, p ∉ Z → density μ H I q p = 0 := by
  apply AtomicAssignment.supported_density I (fun i => H ∩ E i) (liftFraction H q) Z
  · intro i
    filter_upwards [(ae_restrict_iff' hH).mp (hsupport i)] with x hx hnot
    by_cases hmem : x ∈ H
    · have hEi : x ∉ E i := fun hxE => hnot ⟨hmem, hxE⟩
      simpa only [liftFraction, indicator_of_mem hmem] using hx hmem hEi
    · exact indicator_of_notMem hmem _
  · exact hrect
end Erdos1017.MissingFlow.RestrictedAtomicAssignment
end
end
