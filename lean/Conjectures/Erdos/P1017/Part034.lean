import Conjectures.Erdos.P1017.Part033
import Mathlib.Data.Set.Finite.Lemmas

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedReverseSourceColumns
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
def plateauRegion (R : S.ReverseRecovery) : Set Ω :=
  ⋃ r ∈ R.plateau, {x | S.ρ x = r.val}
theorem measurableSet_plateauRegion (R : S.ReverseRecovery) :
    MeasurableSet R.plateauRegion :=
  Finset.measurableSet_biUnion _ (fun r _ => (S.hfibers r.val r.property).1)
theorem coded_plateau_region_eq (R : S.ReverseRecovery) :
    (⋃ i ∈ R.codePlateau, S.reverseAllAtomFiber R.data.code i) = R.plateauRegion := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (R.active_codePlateau i hi)
    have hc := R.data.label_code i r hr
    have hp : r ∈ R.plateau :=
      (R.data.mem_plateauLabels R.codePlateau r).mpr ⟨i, hi, hr⟩
    exact mem_iUnion₂.mpr ⟨r, hp, by
      simpa only [← hc, S.reverseAllAtomFiber_code] using hx⟩
  · intro hx
    obtain ⟨r, hr, hx⟩ := mem_iUnion₂.mp hx
    have hi := (R.data.code_mem_iff_plateauLabels R.codePlateau R.active_codePlateau r).mpr hr
    exact mem_iUnion₂.mpr ⟨R.data.code r, hi, by
      simpa only [S.reverseAllAtomFiber_code] using hx⟩
theorem column_plateau_eq_source (R : S.ReverseRecovery)
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    (fun x => ∫ y in R.plateauRegion, R.flow (y, x) ∂μ) =ᵐ[μ]
      (S.reverseCompulsorySource R.plateau).indicator (fun _ => 1) := by
  have hcol := MissingFlow.CompletedAtomicRelation.setIntegral_column_on_finset
    S.measurable_oriented_relations.2 S.hpartition.1
    (S.measurableSet_reverseAllAtomFiber R.data.code)
    (R.data.raw_feasible hW R.fractions R.feasible)
    (S.reverseAllAtomFiber_pairwise R.data.code) R.codePlateau
  rw [R.coded_plateau_region_eq] at hcol
  filter_upwards [hcol, R.original_entire_source_fractions] with x hx hy
  change (∫ y in R.plateauRegion,
    MissingFlow.CompletedAtomicRelation.density μ S.H S.reverseAssignmentRelation
      (S.reverseAllAtomFiber R.data.code) R.fractions (y, x) ∂μ) = _
  change (∫ y in R.plateauRegion,
    MissingFlow.CompletedAtomicRelation.density μ S.H S.reverseAssignmentRelation
      (S.reverseAllAtomFiber R.data.code) R.fractions (y, x) ∂μ) = _ at hx
  simp only [reverseAssignmentRelation] at hx ⊢
  rw [hx, ← hy]
  by_cases h : x ∈ S.H
  · simp only [MissingFlow.RestrictedAtomicAssignment.liftFraction, indicator_of_mem h]
  · simp only [MissingFlow.RestrictedAtomicAssignment.liftFraction, indicator_of_notMem h,
      Finset.sum_const_zero]
theorem codePlateau_eq_singleton (R : S.ReverseRecovery) (r : S.I)
    (hr : R.plateau = {r}) : R.codePlateau = {R.data.code r} := by
  have h := R.data.plateauLabels_code_image R.codePlateau R.active_codePlateau
  change R.plateau.image R.data.code = R.codePlateau at h
  rw [hr, Finset.image_singleton] at h
  exact h.symm
theorem singleton_fraction_eq_source (R : S.ReverseRecovery) (r : S.I)
    (hr : R.plateau = {r}) :
    MissingFlow.RestrictedAtomicAssignment.liftFraction S.H R.fractions (R.data.code r) =ᵐ[μ]
      (S.reverseCompulsorySource {r}).indicator (fun _ => 1) := by
  change ∀ᵐ x ∂μ, MissingFlow.RestrictedAtomicAssignment.liftFraction S.H R.fractions
    (R.data.code r) x = (S.reverseCompulsorySource {r}).indicator (fun _ => 1) x
  have h := R.original_entire_source_fractions
  simpa only [R.codePlateau_eq_singleton r hr, Finset.sum_singleton, hr] using h
theorem flow_on_original_atom (R : S.ReverseRecovery) (r : S.I) (x y : Ω)
    (hy : S.ρ y = r.val) :
    R.flow (y, x) = (μ.real {z | S.ρ z = r.val})⁻¹ *
      MissingFlow.RestrictedAtomicAssignment.liftFraction S.H R.fractions (R.data.code r) x := by
  let I := S.reverseAllAtomFiber R.data.code
  have hyr : y ∈ I (R.data.code r) := by
    change y ∈ S.reverseAllAtomFiber R.data.code (R.data.code r)
    rw [S.reverseAllAtomFiber_code]
    exact hy
  have hterm (j : ℕ) (hj : j ≠ R.data.code r) :
      MissingFlow.AtomicAssignment.recipientDensity μ (I j) y *
        MissingFlow.RestrictedAtomicAssignment.liftFraction S.H R.fractions j x = 0 := by
    have hyj : y ∉ I j := fun hyj =>
      Set.disjoint_left.mp (S.reverseAllAtomFiber_pairwise R.data.code hj) hyj hyr
    simp only [MissingFlow.AtomicAssignment.recipientDensity, indicator_of_notMem hyj, zero_mul]
  have hd : (y, x) ∉ MissingFlow.CompletedAtomicRelation.diffuseRelation
      S.reverseAssignmentRelation I := fun hp => hp.2.1 (mem_iUnion.mpr ⟨_, hyr⟩)
  change (∑' j, MissingFlow.AtomicAssignment.recipientDensity μ (I j) y *
    MissingFlow.RestrictedAtomicAssignment.liftFraction S.H R.fractions j x) +
      MissingFlow.normalizedDensity μ
        (MissingFlow.CompletedAtomicRelation.diffuseRelation S.reverseAssignmentRelation I) (y, x) = _
  rw [MissingFlow.normalizedDensity_eq_zero_of_notMem _ _ hd, add_zero,
    tsum_eq_single (R.data.code r) hterm]
  rw [MissingFlow.AtomicAssignment.recipientDensity, indicator_of_mem hyr]
  simp only [I, S.reverseAllAtomFiber_code]
private theorem ae_zero_on_rectangle_of_column_zero {q : Ω × Ω → ℝ}
    (hq : Integrable q (μ.prod μ)) (hn : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hc : ∀ᵐ x ∂μ, x ∈ B → (∫ y in A, q (y, x) ∂μ) = 0) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ A → p.2 ∈ B → q p = 0 := by
  let f : Ω × Ω → ℝ := (A ×ˢ B).indicator q
  have hi : Integrable f (μ.prod μ) := hq.indicator (hA.prod hB)
  have hf : ∀ᵐ p ∂μ.prod μ, 0 ≤ f p := by
    filter_upwards [hn] with p hp
    exact indicator_nonneg (fun _ _ => hp) _
  have he : (∫ p, f p ∂μ.prod μ) = 0 := by
    rw [integral_prod_symm _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards [hc] with x hx
    change (∫ y, f (y, x) ∂μ) = 0
    by_cases hxB : x ∈ B
    · have heq : (fun y => f (y, x)) = A.indicator (fun y => q (y, x)) := by
        funext y
        simp only [f, indicator, mem_prod, hxB, and_true]
      rw [heq, integral_indicator hA, hx hxB]
    · have heq : (fun y => f (y, x)) = 0 := by
        funext y
        simp only [f, indicator, mem_prod, hxB, and_false, ite_false, Pi.zero_apply]
      rw [heq]
      change (∫ _ : Ω, (0 : ℝ) ∂μ) = 0
      exact integral_zero _ _
  have hz := (integral_eq_zero_iff_of_nonneg_ae hf hi).mp he
  filter_upwards [hz] with p hp hpa hpb
  simpa only [f, indicator_of_mem (show p ∈ A ×ˢ B from ⟨hpa, hpb⟩), Pi.zero_apply] using hp
theorem ae_plateau_source_iff (R : S.ReverseRecovery)
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ∀ᵐ p ∂μ.prod μ, R.flow p ≠ 0 →
      (p.1 ∈ R.plateauRegion ↔ p.2 ∈ S.reverseCompulsorySource R.plateau) := by
  have hfirst := ae_zero_on_rectangle_of_column_zero R.isFullReverseFlow.integrable R.isFullReverseFlow.nonnegative
    R.measurableSet_plateauRegion R.measurableSet_source.compl (by
      filter_upwards [R.column_plateau_eq_source hW] with x hx hxc
      rw [hx, indicator_of_notMem hxc])
  have hsecond := ae_zero_on_rectangle_of_column_zero R.isFullReverseFlow.integrable R.isFullReverseFlow.nonnegative
    R.measurableSet_plateauRegion.compl R.measurableSet_source (by
      filter_upwards [R.column_plateau_eq_source hW, R.isFullReverseFlow.supply,
        R.isFullReverseFlow.integrable.prod_left_ae] with x hx hs hi hxc
      have hxH : x ∈ S.H := hxc.1
      have hsum := integral_add_compl R.measurableSet_plateauRegion hi
      change (∫ y in R.plateauRegion, R.flow (y, x) ∂μ) +
        (∫ y in R.plateauRegionᶜ, R.flow (y, x) ∂μ) =
        MissingFlow.supply μ R.flow x at hsum
      rw [hx, indicator_of_mem hxc, hs, indicator_of_mem hxH] at hsum
      linarith)
  filter_upwards [hfirst, hsecond] with p hp hq hne
  exact ⟨fun h => by_contra fun hn => hne (hp h hn),
    fun h => by_contra fun hn => hne (hq hn h)⟩
theorem sourceSlice_singleton (R : S.ReverseRecovery)
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {d c : ℝ}
    (hW : FullStationaryClass d c W m) (r : S.I) (hr : R.plateau = {r}) :
    MissingFlow.sourceSlice (S.reverseCompulsorySource {r}) R.flow =ᵐ[μ.prod μ]
      (fun p => MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = r.val} p.1 *
        (S.reverseCompulsorySource {r}).indicator (fun _ => 1) p.2) := by
  have hprod := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae
    (R.singleton_fraction_eq_source r hr)
  filter_upwards [hprod, R.ae_plateau_source_iff hW] with p hp hs
  have hregion : R.plateauRegion = {x | S.ρ x = r.val} := by
    simp only [plateauRegion, hr, Finset.mem_singleton, iUnion_iUnion_eq_left]
  by_cases hc : p.2 ∈ S.reverseCompulsorySource {r}
  · simp only [MissingFlow.sourceSlice, ite_eq_left hc, indicator_of_mem hc]
    by_cases hi : S.ρ p.1 = r.val
    · have him : p.1 ∈ {x | S.ρ x = r.val} := hi
      change R.flow (p.1, p.2) = _
      rw [R.flow_on_original_atom r p.2 p.1 hi, hp,
        MissingFlow.AtomicAssignment.recipientDensity, indicator_of_mem him,
        indicator_of_mem hc]
    · have hz : R.flow p = 0 := by
        by_contra hne
        have hm := (hs hne).mpr (by simpa only [hr] using hc)
        exact hi (by simpa only [hregion, mem_ofPred_eq] using hm)
      have him : p.1 ∉ {x | S.ρ x = r.val} := hi
      rw [hz, MissingFlow.AtomicAssignment.recipientDensity, indicator_of_notMem him, zero_mul]
  · simp only [MissingFlow.sourceSlice, ite_eq_right hc, indicator_of_notMem hc, mul_zero]
theorem sourceSlice_compl_avoids_singleton (R : S.ReverseRecovery)
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {d c : ℝ}
    (hW : FullStationaryClass d c W m) (r : S.I) (hr : R.plateau = {r}) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      MissingFlow.sourceSlice (S.reverseCompulsorySource {r})ᶜ R.flow p = 0 := by
  filter_upwards [R.ae_plateau_source_iff hW] with p hp hi
  by_cases hc : p.2 ∈ S.reverseCompulsorySource {r}
  · simp only [MissingFlow.sourceSlice, mem_compl_iff, hc, not_true_eq_false, ite_false]
  · have hz : R.flow p = 0 := by
      by_contra hne
      apply hc
      have hm : p.1 ∈ R.plateauRegion := by
        simp only [plateauRegion, hr, Finset.mem_singleton, iUnion_iUnion_eq_left]
        exact hi
      simpa only [hr] using (hp hne).mp hm
    simp only [MissingFlow.sourceSlice, mem_compl_iff, hc, not_false_eq_true, ite_true, hz]
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedReverseSingletonGeometry
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
theorem mem_singleton_compulsorySource_missing (r : S.I) {x : Ω}
    (hx : x ∈ S.reverseCompulsorySource {r}) :
    x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val := by
  obtain ⟨u, hu, hxu⟩ := hx.2.2.1
  have hur : u = r := Finset.mem_singleton.mp (hx.2.2.2 u hu hxu)
  exact hur ▸ hxu
theorem disjoint_singleton_fiber_source (r : S.I) :
    Disjoint {x | S.ρ x = r.val} (S.reverseCompulsorySource {r}) := by
  apply disjoint_left.mpr
  intro x hx hc
  exact (S.mem_singleton_compulsorySource_missing r hc).1 hx
namespace ReverseRecovery
variable (R : S.ReverseRecovery)
def singletonOther (r : S.I) : Set Ω := S.Hᶜ \ {x | S.ρ x = r.val}
def retainedWeight : Ω → ℝ :=
  integrableTiltWeight (MissingFlow.direction μ
    (MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau)ᶜ R.flow)) 1
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem ae_no_diffuse_reverse_pair_to_source :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.reverseCompulsorySource R.plateau →
      p ∉ S.reverseAssignmentRelation := by
  let Z := (S.D ×ˢ S.reverseCompulsorySource R.plateau) ∩ S.reverseAssignmentRelation
  have hZ : MeasurableSet Z :=
    (S.hD.prod R.measurableSet_source).inter S.measurable_oriented_relations.2
  have hsec := (ae_restrict_iff' S.hpartition.1).mp
    S.ae_reverseRawDiffuse_eq_reverseDiffuseSupply
  have hzero : ∀ᵐ x ∂μ, μ {y | (y, x) ∈ Z} = 0 := by
    filter_upwards [hsec] with x hx
    by_cases hc : x ∈ S.reverseCompulsorySource R.plateau
    · have hm : μ.real {y | y ∈ S.D ∧ (y, x) ∈ S.reverseAssignmentRelation} = 0 :=
        (hx hc.1).trans hc.2.1
      have hz : μ {y | y ∈ S.D ∧ (y, x) ∈ S.reverseAssignmentRelation} = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hm |>.resolve_right (measure_ne_top _ _)
      have he : {y | (y, x) ∈ Z} =
          {y | y ∈ S.D ∧ (y, x) ∈ S.reverseAssignmentRelation} := by
        ext y
        simp only [Z, mem_inter_iff, mem_prod, hc, and_true, mem_ofPred_eq]
      rw [he, hz]
    · have he : {y | (y, x) ∈ Z} = ∅ := by
        ext y
        simp only [Z, mem_inter_iff, mem_prod, hc, and_false, false_and,
          mem_ofPred_eq, mem_empty_iff_false]
      rw [he, measure_empty]
  have hswap : (μ.prod μ) (Prod.swap ⁻¹' Z) = 0 :=
    (Measure.measure_prod_null (measurable_swap hZ)).mpr hzero
  have hz : (μ.prod μ) Z = 0 := by
    simpa only [Measure.measurePreserving_swap.measure_preimage hZ.nullMeasurableSet] using hswap
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p hp hD hC hR
  exact hp ⟨⟨hD, hC⟩, hR⟩
theorem ae_reverse_pair_to_singleton_source (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) (hr : R.plateau = {r}) :
    ∀ᵐ p ∂μ.prod μ, p.2 ∈ S.reverseCompulsorySource {r} →
      p ∈ S.reverseAssignmentRelation → S.ρ p.1 = r.val := by
  let : Countable S.I := S.hI.to_subtype
  have hrows : ∀ᵐ p ∂μ.prod μ, ∀ u : S.I,
      S.ρ p.1 = u.val → p.2 ∈ S.H →
        (p ∈ S.reverseAssignmentRelation ↔
          p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ u.val) :=
    ae_all_iff.mpr (fun u => S.ae_reverse_fiber_relation_iff_missing u.val u.property
      (hW.moment_mem.mono (fun _ hp => hp.1)))
  have heligible : ∀ᵐ x ∂μ, ∀ u : S.I,
      u ∉ S.eligibleReverseAtom → S.ρ x = u.val → x ∈ S.H :=
    ae_all_iff.mpr (fun u => by
      by_cases hu : u ∈ S.eligibleReverseAtom
      · exact Eventually.of_forall (fun _ h => False.elim (h hu))
      · filter_upwards [(ae_restrict_iff' (S.hfibers u.val u.property).1).mp
          (S.ae_high_of_not_eligibleReverseAtom u hu)] with x hx _ hxu
        exact hx hxu)
  filter_upwards [hrows, Measure.quasiMeasurePreserving_fst.ae heligible,
    R.ae_no_diffuse_reverse_pair_to_source, S.hrelation] with p hp he hd hz hc hR
  have hC : p.2 ∈ S.reverseCompulsorySource R.plateau := by simpa only [hr] using hc
  have hnD : p.1 ∉ S.D := fun h => hd h hC hR
  have hU : p.1 ∈ ⋃ u ∈ S.I, {x | S.ρ x = u} := by
    by_contra h
    exact hnD (by rw [S.hDeq]; exact h)
  obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.mp hU
  let v : S.I := ⟨u, hu⟩
  have hv : v ∈ S.eligibleReverseAtom := by
    by_contra hnot
    have hH := he v hnot hpu
    rcases hz hR.1 with h | h
    · exact (not_lt_of_ge h.2.2.le) hR.2
    · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hH h.2.1
  have hmissing := (hp v hpu hc.1).mp hR
  have hvr : v = r := Finset.mem_singleton.mp (hc.2.2.2 v hv hmissing)
  exact hpu.trans (congrArg Subtype.val hvr)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_fiber_high_iff :
    ∀ᵐ x ∂μ, ∀ u : S.I, S.ρ x = u.val →
      (x ∈ S.H ↔ u ∉ S.eligibleReverseAtom) := by
  let : Countable S.I := S.hI.to_subtype
  apply ae_all_iff.mpr
  intro u
  by_cases hu : u ∈ S.eligibleReverseAtom
  · filter_upwards [(ae_restrict_iff' (S.hfibers u.val u.property).1).mp hu] with x hx hxu
    exact ⟨fun h => False.elim (hx hxu h), fun h => False.elim (h hu)⟩
  · filter_upwards [(ae_restrict_iff' (S.hfibers u.val u.property).1).mp
      (S.ae_high_of_not_eligibleReverseAtom u hu)] with x hx hxu
    exact ⟨fun _ => hu, fun _ => hx hxu⟩
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem singleton_zero_II (r : S.I) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = 0 := by
  have h := (S.hfibers r.val r.property).2.2.1
  rw [Measure.prod_restrict] at h
  exact (ae_restrict_iff' ((S.hfibers r.val r.property).1.prod
    (S.hfibers r.val r.property).1)).mp h |>.mono (fun _ hp hx hy => hp ⟨hx, hy⟩)
theorem singleton_zero_IC (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → p.2 ∈ S.reverseCompulsorySource {r} →
      adjacencyKernel W p.1 p.2 = 0 := by
  filter_upwards [S.ae_kernel_eq_fiber_row r.val r.property, hW.moment_mem,
    (hW.strict_gap_structure hd hgap).strict_support] with p hp hn hs hi hc
  have hzero : shiftedMoment W m p = 0 :=
    le_antisymm ((hp hi).trans_le (S.mem_singleton_compulsorySource_missing r hc).2) hn.1
  change W.moment CappedColor.adjacency p = 0
  simpa only [hzero, lt_self_iff_false, ite_false] using hs
theorem singleton_joined_IO (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hr : R.plateau = {r}) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → p.2 ∈ singletonOther (S := S) r →
      adjacencyKernel W p.1 p.2 = 1 := by
  have hel := R.plateau_eligible r (by rw [hr]; exact Finset.mem_singleton_self _)
  have hnot := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hel
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hnot, S.hcoverage, S.hrelation,
    hW.moment_mem, (hW.strict_gap_structure hd hgap).strict_support]
    with p hp hc hz hn hs hi ho
  have hpnot := hp hi
  have hpos : 0 < shiftedMoment W m p := by
    apply lt_of_le_of_ne hn.1
    intro he
    rcases hc he.symm with ⟨u, _, hxu, hyu⟩ | hZ
    · exact ho.2 (hyu.trans (hxu.symm.trans hi))
    · rcases hz hZ with h | h
      · exact hpnot h.1
      · exact ho.1 h.1
  change W.moment CappedColor.adjacency p = 1
  simpa only [hpos, ite_true] using hs
theorem singleton_joined_CO (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hr : R.plateau = {r}) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.reverseCompulsorySource {r} →
      p.2 ∈ singletonOther (S := S) r → adjacencyKernel W p.1 p.2 = 1 := by
  have hraw := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (R.ae_reverse_pair_to_singleton_source r hW hr)
  filter_upwards [hraw, Measure.quasiMeasurePreserving_fst.ae (ae_fiber_high_iff (S := S)),
    Measure.quasiMeasurePreserving_snd.ae (ae_fiber_high_iff (S := S)),
    S.hcoverage, S.hrelation, actualZeroRelation_symm W m S.ρ,
    hW.moment_mem, (hW.strict_gap_structure hd hgap).strict_support]
    with p hp hf hg hc hz hsym hn hs hC hO
  have hpos : 0 < shiftedMoment W m p := by
    apply lt_of_le_of_ne hn.1
    intro he
    rcases hc he.symm with ⟨u, hu, hxu, hyu⟩ | hZ
    · let v : S.I := ⟨u, hu⟩
      exact hO.1 ((hg v hyu).mpr ((hf v hxu).mp hC.1))
    · have hlt : adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 <
          adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 := by
        rcases hz hZ with h | h
        · exact h.2.2
        · exact False.elim (hO.1 h.1)
      have hR : (p.2, p.1) ∈ S.reverseAssignmentRelation := ⟨hsym.mp hZ, hlt⟩
      exact hO.2 (hp hC hR)
  change W.moment CappedColor.adjacency p = 1
  simpa only [hpos, ite_true] using hs
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem retainedWeight_on_singleton_atom (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hr : R.plateau = {r}) :
    ∀ᵐ x ∂μ, S.ρ x = r.val → R.retainedWeight x = 1 := by
  have havoid := Measure.ae_ae_of_ae_prod (R.sourceSlice_compl_avoids_singleton hW r hr)
  have hel := R.plateau_eligible r (by rw [hr]; exact Finset.mem_singleton_self _)
  have hnot := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hel
  filter_upwards [havoid, hnot,
    R.isFullReverseFlow.sourceSlice_compl_supply (S.reverseCompulsorySource {r})]
    with x hx hn hs hi
  have hreceipt : MissingFlow.receipt μ
      (MissingFlow.sourceSlice (S.reverseCompulsorySource {r})ᶜ R.flow) x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with y hy
    exact hy hi
  have hns : x ∉ S.H \ S.reverseCompulsorySource {r} := fun h => hn hi h.1
  simp only [retainedWeight, hr, integrableTiltWeight, one_mul]
  change 1 + (MissingFlow.receipt μ _ x - MissingFlow.supply μ _ x) = 1
  rw [hreceipt, hs, indicator_of_notMem hns]
  ring
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem retainedWeight_on_source :
    ∀ᵐ x ∂μ, x ∈ S.reverseCompulsorySource R.plateau → R.retainedWeight x = 1 := by
  filter_upwards [R.isFullReverseFlow.sourceSlice_receipt_zero_off_low
    (S.reverseCompulsorySource R.plateau)ᶜ,
    R.isFullReverseFlow.sourceSlice_compl_supply (S.reverseCompulsorySource R.plateau)]
    with x hx hs hc
  have hnL : x ∉ S.L := fun h => disjoint_left.mp S.hpartition.2.2.2.2.1 hc.1 h
  have hns : x ∉ S.H \ S.reverseCompulsorySource R.plateau := fun h => h.2 hc
  simp only [retainedWeight, integrableTiltWeight, one_mul]
  change 1 + (MissingFlow.receipt μ _ x - MissingFlow.supply μ _ x) = 1
  rw [hx hnL, hs, indicator_of_notMem hns]
  ring
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem retainedWeight_zero_off_singleton (r : S.I) (hr : R.plateau = {r}) :
    ∀ᵐ x ∂μ, x ∉ {x | S.ρ x = r.val} ∪ S.reverseCompulsorySource {r} ∪
      singletonOther (S := S) r → R.retainedWeight x = 0 := by
  filter_upwards [R.isFullReverseFlow.sourceSlice_receipt_zero_off_low
    (S.reverseCompulsorySource R.plateau)ᶜ,
    R.isFullReverseFlow.sourceSlice_compl_supply (S.reverseCompulsorySource R.plateau)]
    with x hx hs hnot
  have hni : S.ρ x ≠ r.val := fun h => hnot (Or.inl (Or.inl h))
  have hnC : x ∉ S.reverseCompulsorySource {r} := fun h => hnot (Or.inl (Or.inr h))
  have hxH : x ∈ S.H := by
    by_contra h
    exact hnot (Or.inr ⟨h, hni⟩)
  have hnL : x ∉ S.L := fun h => disjoint_left.mp S.hpartition.2.2.2.2.1 hxH h
  have hmem : x ∈ S.H \ S.reverseCompulsorySource R.plateau :=
    ⟨hxH, by simpa only [hr] using hnC⟩
  simp only [retainedWeight, integrableTiltWeight, one_mul]
  change 1 + (MissingFlow.receipt μ _ x - MissingFlow.supply μ _ x) = 0
  rw [hx hnL, hs, indicator_of_mem hmem]
  ring
theorem singleton_retainedSourceGeometry (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hr : R.plateau = {r}) :
    MissingFlow.OneCenter.RetainedSourceGeometry (μ := μ) (adjacencyKernel W)
      {x | S.ρ x = r.val} (S.reverseCompulsorySource {r})
      (singletonOther (S := S) r) R.retainedWeight := by
  have hC : MeasurableSet (S.reverseCompulsorySource {r}) := by
    simpa only [hr] using R.measurableSet_source
  refine {
    measurable_I := (S.hfibers r.val r.property).1
    measurable_C := hC
    measurable_O := S.hpartition.1.compl.diff (S.hfibers r.val r.property).1
    positive_I := ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top _ _)
    disjoint_IC := S.disjoint_singleton_fiber_source r
    disjoint_IO := disjoint_left.mpr (fun _ hi ho => ho.2 hi)
    disjoint_CO := disjoint_left.mpr (fun _ hc ho => ho.1 hc.1)
    integrable_weight := integrableTiltWeight_integrable _
      (MissingFlow.integrable_direction (MissingFlow.integrable_sourceSlice
        R.isFullReverseFlow.integrable R.measurableSet_source.compl)) 1
    weight_I := R.retainedWeight_on_singleton_atom r hW hr
    weight_C := ?_
    weight_off := R.retainedWeight_zero_off_singleton r hr
    zero_II := singleton_zero_II r
    zero_IC := singleton_zero_IC r hW hd hgap
    joined_IO := R.singleton_joined_IO r hW hd hgap hr
    joined_CO := R.singleton_joined_CO r hW hd hgap hr
  }
  simpa only [hr] using R.retainedWeight_on_source
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedOneCenterSourceCredit
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem singleton_measurableSet_source (R : S.ReverseRecovery) (r : S.I)
    (hr : R.plateau = {r}) : MeasurableSet (S.reverseCompulsorySource {r}) := by
  simpa only [hr] using R.measurableSet_source
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem singleton_height_eq_mass_add_source (R : S.ReverseRecovery) (r : S.I)
    (hr : R.plateau = {r}) :
    R.height = μ.real {x | S.ρ x = r.val} + μ.real (S.reverseCompulsorySource {r}) := by
  have h := R.original_source_balance
  simpa only [hr, Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_singleton] using h
theorem singleton_source_direction (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (r : S.I) (hr : R.plateau = {r}) :
    MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource {r}) R.flow) =ᵐ[μ]
      MissingFlow.OneCenter.sourceDirection μ {x | S.ρ x = r.val} (S.reverseCompulsorySource {r}) := by
  have hI := S.hfibers r.val r.property
  have hIpos : 0 < μ.real {x | S.ρ x = r.val} :=
    ENNReal.toReal_pos hI.2.1.ne' (measure_ne_top μ _)
  exact MissingFlow.OneCenter.direction_sourceSlice hI.1 hIpos
    (R.singleton_measurableSet_source r hr) (R.sourceSlice_singleton hW r hr)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem singleton_source_energy (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) (hr : R.plateau = {r}) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource {r}) R.flow)) =
      ∫ p in (S.reverseCompulsorySource {r}) ×ˢ (S.reverseCompulsorySource {r}),
        shiftedKernel W m p.1 p.2 ∂μ.prod μ := by
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hII : ∀ᵐ p ∂μ.prod μ, p.1 ∈ {x | S.ρ x = r.val} → p.2 ∈ {x | S.ρ x = r.val} →
      shiftedKernel W m p.1 p.2 = 0 := by
    filter_upwards [hW.complementary, hg.zero_II] with p hc hz hx hy
    change (1 - adjacencyKernel W p.1 p.2) * shiftedKernel W m p.1 p.2 = 0 at hc
    simpa only [hz hx hy, sub_zero, one_mul] using hc
  have hIC : ∀ᵐ p ∂μ.prod μ, p.1 ∈ {x | S.ρ x = r.val} → p.2 ∈ S.reverseCompulsorySource {r} →
      shiftedKernel W m p.1 p.2 = 0 := by
    filter_upwards [hW.complementary, hg.zero_IC] with p hc hz hx hy
    change (1 - adjacencyKernel W p.1 p.2) * shiftedKernel W m p.1 p.2 = 0 at hc
    simpa only [hz hx hy, sub_zero, one_mul] using hc
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 :=
    (shiftedMoment_symm W m).mono (fun _ hx => hx.symm)
  exact MissingFlow.OneCenter.energy_sourceSlice (shiftedKernel W m)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hsym hg.measurable_I hg.positive_I
    hg.measurable_C (R.sourceSlice_singleton hW r hr) hII hIC
theorem singleton_energy_credits (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) (hr : R.plateau = {r}) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource {r})ᶜ R.flow)) +
      (∫ p in (S.reverseCompulsorySource {r}) ×ˢ (S.reverseCompulsorySource {r}),
        shiftedKernel W m p.1 p.2 ∂μ.prod μ) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) := by
  have h := R.isFullReverseFlow.sourceSlice_energy_add_le hW hd hgap
    (R.singleton_measurableSet_source r hr)
  rw [R.singleton_source_energy hW hd hgap r hr] at h
  linarith
theorem singleton_density_drop (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) (hr : R.plateau = {r}) :
    density (R.isFullReverseFlow.retainedEndpoint (R.singleton_measurableSet_source r hr)) -
        density R.isFullReverseFlow.endpoint =
      (∫ p in (S.reverseCompulsorySource {r}) ×ˢ (S.reverseCompulsorySource {r}),
        adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 := by
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  simp only [retainedWeight, hr] at hg
  have h := R.isFullReverseFlow.endpoint_density_eq_retained_sub hg (R.sourceSlice_singleton hW r hr)
  linarith
theorem singleton_credit (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) (hr : R.plateau = {r}) :
    c + (-m) * ((∫ p in (S.reverseCompulsorySource {r}) ×ˢ (S.reverseCompulsorySource {r}),
      adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2) +
      (KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource {r})ᶜ R.flow)) +
          ∫ p in (S.reverseCompulsorySource {r}) ×ˢ (S.reverseCompulsorySource {r}),
            shiftedKernel W m p.1 p.2 ∂μ.prod μ) / 2 ≤
      (μ.real {x | S.ρ x = r.val} + μ.real (S.reverseCompulsorySource {r})) ^ 2 := by
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  simp only [retainedWeight, hr] at hg
  have h := R.isFullReverseFlow.one_center_source_credit hW hd hgap (R.classMass_le hW) hg
    (R.sourceSlice_singleton hW r hr)
  rwa [R.singleton_height_eq_mass_add_source r hr] at h
theorem singleton_source_credit (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) (hr : R.plateau = {r}) :
    c + (-m) * ((∫ p in (S.reverseCompulsorySource {r}) ×ˢ (S.reverseCompulsorySource {r}),
      adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2) +
      (∫ p in (S.reverseCompulsorySource {r}) ×ˢ (S.reverseCompulsorySource {r}),
        shiftedKernel W m p.1 p.2 ∂μ.prod μ) / 2 ≤
      (μ.real {x | S.ρ x = r.val} + μ.real (S.reverseCompulsorySource {r})) ^ 2 := by
  have h := R.singleton_credit hW hd hgap r hr
  have hnonneg := R.isFullReverseFlow.sourceSlice_energy_nonnegative hW hd hgap
    (R.singleton_measurableSet_source r hr).compl
  linarith
theorem singleton_retained_credit (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) (hr : R.plateau = {r}) :
    c + (-m) * ((∫ p in (S.reverseCompulsorySource {r}) ×ˢ (S.reverseCompulsorySource {r}),
      adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2) +
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource {r})ᶜ R.flow)) / 2 ≤
      (μ.real {x | S.ρ x = r.val} + μ.real (S.reverseCompulsorySource {r})) ^ 2 := by
  have h := R.singleton_credit hW hd hgap r hr
  have hnonneg := R.isFullReverseFlow.sourceSlice_energy_nonnegative hW hd hgap
    (R.singleton_measurableSet_source r hr)
  rw [R.singleton_source_energy hW hd hgap r hr] at hnonneg
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedEmptySource
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem empty_source_height_eq_original_mass (r : S.I) (hr : R.plateau = {r})
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    R.height = μ.real {x | S.ρ x = r.val} := by
  have h := R.singleton_height_eq_mass_add_source r hr
  rw [hr] at hnull
  simpa only [measureReal_def, hnull, ENNReal.toReal_zero, add_zero] using h
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem empty_source_objective_le_sq (r : S.I) (hr : R.plateau = {r})
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    c ≤ (μ.real {x | S.ρ x = r.val}) ^ 2 := by
  have h := R.singleton_source_credit hW hd hgap r hr
  rw [hr] at hnull
  have hp : (μ.prod μ) (S.reverseCompulsorySource {r} ×ˢ S.reverseCompulsorySource {r}) = 0 := by
    rw [Measure.prod_prod, hnull, zero_mul]
  have hz : (μ.prod μ).restrict
      (S.reverseCompulsorySource {r} ×ˢ S.reverseCompulsorySource {r}) = 0 :=
    Measure.restrict_eq_zero.mpr hp
  simpa only [hz, integral_zero_measure, zero_div, mul_zero, add_zero,
    measureReal_def, hnull, ENNReal.toReal_zero] using h
theorem empty_source_missing_lt_twice_objective
    {d c : ℝ} (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    1 - 2 * d < 2 * c := by
  have h := Benchmark.benchmark_ge_missing ⟨hd.1.le, hd.2.le⟩
  linarith
theorem empty_source_is_original_peak (r : S.I) (hr : R.plateau = {r})
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    S.IsCommonForwardPeak d c r ∧
      ∀ k : S.I, k ≠ r → S.originalAtomMass k < S.originalAtomMass r := by
  have hb := R.empty_source_objective_le_sq r hr hW hd hgap hnull
  have hstrict := empty_source_missing_lt_twice_objective hd hgap
  obtain ⟨_, i, _, _, hpeak, _, hlt, _, _⟩ :=
    S.exists_unique_largest_original_forward_peak hW hd hgap
  have hir : i = r := by
    by_contra hne
    have hs := S.two_originalAtomMass_sq_le_missing_density i r hne
    rw [hW.density_eq] at hs
    have hl := hlt r (Ne.symm hne)
    have hri := S.originalAtomMass_summable.1 r
    change c ≤ (S.originalAtomMass r) ^ 2 at hb
    nlinarith
  subst i
  exact ⟨hpeak, hlt⟩
theorem empty_source_head_neutral (r : S.I) (hr : R.plateau = {r})
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N := by
  apply R.common_peak_head_neutral r
    (show r ∈ R.plateau by rw [hr]; simp)
  exact (R.empty_source_is_original_peak r hr hW hd hgap hnull).1
theorem empty_source_head_adjacency (r : S.I) (hr : R.plateau = {r})
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → adjacencyKernel W p.1 p.2 =
      if S.ρ p.2 = r.val then 0 else 1 :=
  S.neutral_atom_adjacency r hW hd hgap
    (R.empty_source_head_neutral r hr hW hd hgap hnull)
theorem exists_empty_source_universal_peak
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hcard : R.plateau.card = 1)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    ∃ r : S.I, R.plateau = {r} ∧ S.IsCommonForwardPeak d c r ∧
      (∀ k : S.I, k ≠ r → S.originalAtomMass k < S.originalAtomMass r) ∧
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) ∧
      R.height = S.originalAtomMass r ∧ c ≤ (S.originalAtomMass r) ^ 2 ∧
      ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → adjacencyKernel W p.1 p.2 =
        if S.ρ p.2 = r.val then 0 else 1 := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  have hp := R.empty_source_is_original_peak r hr hW hd hgap hnull
  exact ⟨r, hr, hp.1, hp.2, R.empty_source_head_neutral r hr hW hd hgap hnull,
    R.empty_source_height_eq_original_mass r hr hnull,
    R.empty_source_objective_le_sq r hr hW hd hgap hnull,
    R.empty_source_head_adjacency r hr hW hd hgap hnull⟩
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- UniversalCopyCubic
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_universal_positive_body_row (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
      {x | S.ρ x = r.val}
    let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
      {x | S.ρ x = r.val}
    ∀ᵐ p ∂μ.prod μ, μ.real {x | S.ρ x = r.val} * (K p.1 p.2) ^ 2 +
      (2 * (c - m * d) + m) * K p.1 p.2 ≤
      K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
        KernelOperator.composedKernel (μ := μ) J K p.2 p.1) := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = r.val}
  let K := IndependentAtomCopy.positiveBody Y I
  let J := IndependentAtomCopy.missingBody A I
  have hA := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hI := (S.hfibers r.val r.property).1
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have huniv := S.neutral_atom_physical_adjacency r hW hd hgap hN
  have hreverse :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae huniv
  have hrows : ∀ᵐ x ∂μ, x ∉ I → ∀ᵐ z ∂μ, z ∈ I → A x z = true := by
    filter_upwards [Measure.ae_ae_of_ae_prod hreverse] with x hx hxi
    filter_upwards [hx] with z hz hzi
    change PhysicalRepresentative.adjacency W m x z = true
    rw [PhysicalRepresentative.adjacency_symm W m]
    exact (hz hzi).mpr hxi
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  filter_upwards [S.ae_universal_copy_inequality r hW hd hgap hN,
    Measure.quasiMeasurePreserving_fst.ae hrows, Measure.quasiMeasurePreserving_snd.ae hrows]
    with p hp hx hy
  change μ.real I * (K p.1 p.2) ^ 2 + (2 * (c - m * d) + m) * K p.1 p.2 ≤
    K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
      KernelOperator.composedKernel (μ := μ) J K p.2 p.1)
  by_cases hpos : 0 < K p.1 p.2
  · have hout : p.1 ∉ I ∧ p.2 ∉ I := by
      by_contra h
      simp [K, IndependentAtomCopy.positiveBody, h] at hpos
    have hKeq : K p.1 p.2 = Y p.1 p.2 := by
      have hmax : 0 < max (Y p.1 p.2) 0 := by
        simpa [K, IndependentAtomCopy.positiveBody, hout] using hpos
      have hypos : 0 < Y p.1 p.2 := by
        simpa only [lt_max_iff, lt_self_iff_false, or_false] using hmax
      simp [K, IndependentAtomCopy.positiveBody, hout, max_eq_left hypos.le]
    have hypos : 0 < Y p.1 p.2 := by rwa [hKeq] at hpos
    have hc := hp hout.1 hout.2 hypos
    have h₁ := IndependentAtomCopy.missing_integral_le_body_composed A hA Y hY I hI
      (PhysicalRepresentative.charge_bound W m) hY1 (PhysicalRepresentative.charge_symm W m)
      p.1 p.2 hout.1 hout.2 (hx hout.1)
    have h₂ := IndependentAtomCopy.missing_integral_le_body_composed A hA Y hY I hI
      (PhysicalRepresentative.charge_bound W m) hY1 (PhysicalRepresentative.charge_symm W m)
      p.2 p.1 hout.2 hout.1 (hy hout.2)
    have hmass : 0 ≤ μ.real (IndependentAtomCopy.missingSection A p.1 ∩
        IndependentAtomCopy.missingSection A p.2) := measureReal_nonneg
    have hbound : μ.real I * K p.1 p.2 + (2 * (c - m * d) + m) ≤
        KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
          KernelOperator.composedKernel (μ := μ) J K p.2 p.1 := by
      change μ.real I * Y p.1 p.2 + _ - m * μ.real _ ≤ _ at hc
      rw [hKeq]
      dsimp only [J, K] at *
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hm.le hmass]
    have h := mul_le_mul_of_nonneg_right hbound hpos.le
    nlinarith
  · have hzero : K p.1 p.2 = 0 := le_antisymm (le_of_not_gt hpos)
      (IndependentAtomCopy.positiveBody_mem Y I hY1 p.1 p.2).1
    rw [hzero]
    simp
theorem universal_missing_body_square_integral (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    (∫ p : Ω × Ω, (IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
      {x | S.ρ x = r.val} p.1 p.2) ^ 2 ∂μ.prod μ) =
        1 - 2 * d - (μ.real {x | S.ρ x = r.val}) ^ 2 := by
  have he := IndependentAtomCopy.missingBody_square_integral
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.measurable_adjacency W m)
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1
    (S.neutral_atom_physical_adjacency r hW hd hgap hN)
    (PhysicalRepresentative.adjacency_symm W m)
  have hdensity := PhysicalRepresentative.density_eq W m
    (hW.strict_gap_structure hd hgap).strict_support
  rw [hW.density_eq] at hdensity
  unfold FiniteCappedSamplingCost.physicalDensity at hdensity
  linarith
theorem universal_positive_body_cubic (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
      {x | S.ρ x = r.val}
    let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
      {x | S.ρ x = r.val}
    (μ.real {x | S.ρ x = r.val} + (2 * (c - m * d) + m)) *
      (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) ≤
        2 * (∫ p : Ω × Ω, J p.1 p.2 *
          KernelOperator.composedKernel (μ := μ) K K p.1 p.2 ∂μ.prod μ) := by
  let Y := PhysicalRepresentative.charge W m
  let A := PhysicalRepresentative.adjacency W m
  let I := {x | S.ρ x = r.val}
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  apply KernelOperator.integrated_copy_row_bound
    (IndependentAtomCopy.positiveBody Y I) (IndependentAtomCopy.missingBody A I)
    (IndependentAtomCopy.measurable_positiveBody Y (PhysicalRepresentative.measurable_charge W m)
      I (S.hfibers r.val r.property).1)
    (IndependentAtomCopy.measurable_missingBody A (PhysicalRepresentative.measurable_adjacency W m)
      I (S.hfibers r.val r.property).1)
    (IndependentAtomCopy.positiveBody_mem Y I hY1)
    (fun x y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (IndependentAtomCopy.missingBody_mem A I x y).1]
      exact (IndependentAtomCopy.missingBody_mem A I x y).2)
    (IndependentAtomCopy.positiveBody_symm Y I (PhysicalRepresentative.charge_symm W m))
    (μ.real I) (2 * (c - m * d) + m) (hW.strict_gap_structure hd hgap).gamma_pos.le
  exact S.ae_universal_positive_body_row r hW hd hgap hN
theorem universal_positive_body_trace (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpositive : 0 < ∫ p : Ω × Ω,
      (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        {x | S.ρ x = r.val} p.1 p.2) ^ 2 ∂μ.prod μ) :
    3 * (μ.real {x | S.ρ x = r.val}) ^ 2 +
      2 * μ.real {x | S.ρ x = r.val} * (2 * (c - m * d) + m) +
      (2 * (c - m * d) + m) ^ 2 ≤ 2 * (1 - 2 * d) := by
  let Y := PhysicalRepresentative.charge W m
  let A := PhysicalRepresentative.adjacency W m
  let I := {x | S.ρ x = r.val}
  let K := IndependentAtomCopy.positiveBody Y I
  let J := IndependentAtomCopy.missingBody A I
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hgamma := (hW.strict_gap_structure hd hgap).gamma_pos
  have horth : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0 := by
    calc
      _ = ∫ _p : Ω × Ω, (0 : ℝ) ∂μ.prod μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => IndependentAtomCopy.missingBody_positiveBody_mul
          A Y I (PhysicalRepresentative.charge_zero_of_nonedge W m) p.1 p.2)
      _ = 0 := integral_zero _ _
  have htrace := KernelOperator.copy_row_trace_bound K J
    (IndependentAtomCopy.measurable_positiveBody Y (PhysicalRepresentative.measurable_charge W m)
      I (S.hfibers r.val r.property).1)
    (IndependentAtomCopy.measurable_missingBody A (PhysicalRepresentative.measurable_adjacency W m)
      I (S.hfibers r.val r.property).1)
    (IndependentAtomCopy.positiveBody_mem Y I hY1)
    (fun x y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (IndependentAtomCopy.missingBody_mem A I x y).1]
      exact (IndependentAtomCopy.missingBody_mem A I x y).2)
    (IndependentAtomCopy.positiveBody_symm Y I (PhysicalRepresentative.charge_symm W m))
    (μ.real I) (2 * (c - m * d) + m) hgamma.le (by positivity) hpositive horth
    (S.ae_universal_positive_body_row r hW hd hgap hN)
  have hinventory := S.universal_missing_body_square_integral r hW hd hgap hN
  change (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ) = 1 - 2 * d - (μ.real I) ^ 2
    at hinventory
  rw [hinventory] at htrace
  nlinarith
theorem ReverseRecovery.common_peak_head_positive_body_trace
    {S : SelectedHighLowStructure W m} (R : S.ReverseRecovery)
    (r : S.I) (hr : r ∈ R.plateau) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c r)
    (hpositive : 0 < ∫ p : Ω × Ω,
      (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        {x | S.ρ x = r.val} p.1 p.2) ^ 2 ∂μ.prod μ) :
    3 * (μ.real {x | S.ρ x = r.val}) ^ 2 +
      2 * μ.real {x | S.ρ x = r.val} * (2 * (c - m * d) + m) +
      (2 * (c - m * d) + m) ^ 2 ≤ 2 * (1 - 2 * d) :=
  S.universal_positive_body_trace r hW hd hgap (R.common_peak_head_neutral r hr hpeak) hpositive
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWPositiveBody
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.SmoothWScalar
theorem not_trace_of_sharp_guards {A g h : ℝ}
    (hA : 357 / 1000 < A) (hg : 103 / 1000 < g) (hh : h < 1163 / 5000) :
    ¬(3 * A ^ 2 + 2 * A * g + g ^ 2 ≤ 2 * h) := by
  have hA0 : 0 < A := by linarith
  have hg0 : 0 < g := by linarith
  have hAsq := mul_pos (sub_pos.mpr hA) (show 0 < A + 357 / 1000 by linarith)
  have hgsq := mul_pos (sub_pos.mpr hg) (show 0 < g + 103 / 1000 by linarith)
  have hprod := mul_lt_mul hA hg.le (by norm_num : (0 : ℝ) < 103 / 1000) hA0.le
  intro htrace
  nlinarith
end Erdos1017.SmoothWScalar
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
theorem smoothW_common_peak_guards (S : SelectedHighLowStructure W m) (r : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r) :
    357 / 1000 < μ.real {x | S.ρ x = r.val} ∧
      103 / 1000 < 2 * (c - m * d) + m ∧ 1 - 2 * d < 1163 / 5000 := by
  obtain ⟨hΔ, i, hA, hg, _, hi, _, _⟩ :=
    S.exists_sharp_smoothW_peak hW hd hgap he hactive hglobal
  have heq : i = r := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst i
  have hh := (hW.smoothW_contact_parameters hd hgap he hactive hglobal).2.2.2.2.2
  exact ⟨hA, hg, hh⟩
theorem no_smoothW_universal_peak_positive_body (S : SelectedHighLowStructure W m) (r : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpositive : 0 < ∫ p : Ω × Ω,
      (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        {x | S.ρ x = r.val} p.1 p.2) ^ 2 ∂μ.prod μ) : False := by
  obtain ⟨hA, hg, hh⟩ := S.smoothW_common_peak_guards r hW hd hgap he hactive hglobal hpeak
  exact SmoothWScalar.not_trace_of_sharp_guards hA hg hh
    (S.universal_positive_body_trace r hW hd hgap hN hpositive)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredTwoExteriorNeighborBlocks
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Classical
namespace Erdos1017.CoveredTwoExteriorNeighbor
open VertexClassification
def blockAdjacency : Fin 5 → Fin 5 → Bool :=
  ![![false, true, false, false, true], ![true, false, true, true, true],
    ![false, true, false, true, true], ![false, true, true, false, true],
    ![true, true, true, true, true]]
def blockCharge (x : Coefficients) : Fin 5 → Fin 5 → ℝ :=
  ![![0, 1, 0, 0, -x 2], ![1, 0, x 0, x 1, x 2],
    ![0, x 0, 0, -x 3, -x 4], ![0, x 1, -x 3, 0, -x 5],
    ![-x 2, x 2, -x 4, -x 5, -x 6]]
theorem block_properties (x : Coefficients) :
    (∀ i j, blockAdjacency i j = blockAdjacency j i) ∧
      (∀ i j, blockCharge x i j = blockCharge x j i) ∧
      ∀ i j, blockAdjacency i j = false → blockCharge x i j = 0 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [blockAdjacency, blockCharge]
def repeatedAdjacency (i a b : Fin 5) : Bool :=
  if a = i ∧ b = i then true else blockAdjacency a b
def repeatedCharge (x : Coefficients) (i : Fin 5) (D : ℝ) (a b : Fin 5) : ℝ :=
  if a = i ∧ b = i then -D else blockCharge x a b
theorem repeated_properties (x : Coefficients) (i : Fin 5) (D : ℝ) :
    (∀ a b, repeatedAdjacency i a b = repeatedAdjacency i b a) ∧
      (∀ a b, repeatedCharge x i D a b = repeatedCharge x i D b a) ∧
      ∀ a b, repeatedAdjacency i a b = false → repeatedCharge x i D a b = 0 := by
  obtain ⟨hG, hY, hzero⟩ := block_properties x
  constructor
  · intro a b
    simp only [repeatedAdjacency, and_comm, hG a b]
  constructor
  · intro a b
    simp only [repeatedCharge, and_comm, hY a b]
  · intro a b hab
    by_cases hi : a = i ∧ b = i
    · simp [repeatedAdjacency, hi] at hab
    · simp only [repeatedAdjacency, hi, ite_false] at hab
      simpa only [repeatedCharge, hi, ite_false] using hzero a b hab
theorem repeated_tupleCharge_eq_counts (x : Coefficients) (D : ℝ)
    {n : ℕ} (v : Fin n → Fin 5) :
    let a : ℝ := PhysicalPrimal.labelCount v 0
    let b : ℝ := PhysicalPrimal.labelCount v 1
    let r : ℝ := PhysicalPrimal.labelCount v 2
    let s : ℝ := PhysicalPrimal.labelCount v 3
    let l : ℝ := PhysicalPrimal.labelCount v 4
    FiniteArity.tupleCharge (repeatedCharge x 2 D) v =
      a * b - a * l * x 2 + b * r * x 0 + b * s * x 1 + b * l * x 2 - r * s * x 3 -
        r * l * x 4 - s * l * x 5 - x 6 * l * (l - 1) / 2 - D * r * (r - 1) / 2 := by
  have hterm (i j : Fin n) : (if i = j then 0 else repeatedCharge x 2 D (v i) (v j)) =
      repeatedCharge x 2 D (v i) (v j) -
        if i = j then repeatedCharge x 2 D (v i) (v j) else 0 := by
    by_cases hij : i = j <;> simp [hij]
  change (∑ i, ∑ j, if i = j then 0 else repeatedCharge x 2 D (v i) (v j)) / 2 = _
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [PhysicalPrimal.sum_pairs_by_label,
    PhysicalPrimal.sum_by_label v (fun i => repeatedCharge x 2 D i i)]
  simp [repeatedCharge, blockCharge, Fin.sum_univ_succ]
  ring
private theorem blockCharge_eq_repeated_zero (x : Coefficients) :
    blockCharge x = repeatedCharge x 2 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [repeatedCharge, blockCharge]
theorem tupleCharge_eq_counts (x : Coefficients) {n : ℕ} (v : Fin n → Fin 5) :
    let a : ℝ := PhysicalPrimal.labelCount v 0
    let b : ℝ := PhysicalPrimal.labelCount v 1
    let r : ℝ := PhysicalPrimal.labelCount v 2
    let s : ℝ := PhysicalPrimal.labelCount v 3
    let l : ℝ := PhysicalPrimal.labelCount v 4
    FiniteArity.tupleCharge (blockCharge x) v =
      a * b - a * l * x 2 + b * r * x 0 + b * s * x 1 + b * l * x 2 - r * s * x 3 -
        r * l * x 4 - s * l * x 5 - x 6 * l * (l - 1) / 2 := by
  rw [blockCharge_eq_repeated_zero, repeated_tupleCharge_eq_counts]
  simp
private theorem repeated_clique_counts {n : ℕ} (v : Fin n → Fin 5)
    (hv : FiniteArity.TupleClique (repeatedAdjacency 2) v) :
    PhysicalPrimal.labelCount v 0 ≤ 1 ∧ PhysicalPrimal.labelCount v 1 ≤ 1 ∧
      PhysicalPrimal.labelCount v 3 ≤ 1 ∧
      (PhysicalPrimal.labelCount v 0 = 1 →
        PhysicalPrimal.labelCount v 2 = 0 ∧ PhysicalPrimal.labelCount v 3 = 0) := by
  have hatom (a : Fin 5) (ha : a = 0 ∨ a = 1 ∨ a = 3) :
      PhysicalPrimal.labelCount v a ≤ 1 := by
    apply PhysicalPrimal.labelCount_le_one
    intro i j hi hj
    by_contra hij
    have h := hv i j hij
    rcases ha with rfl | rfl | rfl <;>
      simp [hi, hj, repeatedAdjacency, blockAdjacency] at h
  refine ⟨hatom 0 (Or.inl rfl), hatom 1 (Or.inr (Or.inl rfl)),
    hatom 3 (Or.inr (Or.inr rfl)), ?_⟩
  intro ha
  have hex : ∃ i, v i = 0 := by
    by_contra h
    push Not at h
    simp [PhysicalPrimal.labelCount, h] at ha
  obtain ⟨i, hi⟩ := hex
  have hnot (a : Fin 5) (ha : a = 2 ∨ a = 3) (j : Fin n) : v j ≠ a := by
    intro hj
    have hij : i ≠ j := by
      intro h
      rcases ha with rfl | rfl <;> simp [h, hj] at hi
    have h := hv i j hij
    rcases ha with rfl | rfl <;>
      simp [hi, hj, repeatedAdjacency, blockAdjacency] at h
  exact ⟨by simp [PhysicalPrimal.labelCount, hnot 2 (Or.inl rfl)],
    by simp [PhysicalPrimal.labelCount, hnot 3 (Or.inr rfl)]⟩
private theorem a_charge_le_one (x : Coefficients) (hx : x ∈ feasible)
    (b n : ℕ) (hb : b ≤ 1) :
    (b : ℝ) - n * x 2 + b * n * x 2 - x 6 * n * ((n : ℝ) - 1) / 2 ≤ 1 := by
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  have hstar := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n) (hx.1 2))
    (show (b : ℝ) - 1 ≤ 0 by linarith)
  have hpen := mul_nonneg (hx.1 6)
    (show 0 ≤ (n : ℝ) * ((n : ℝ) - 1) by simpa using TightCounts.gap_nonneg 0 n)
  nlinarith only [hb', hstar, hpen]
theorem repeated_tupleCharge_le_one (x : Coefficients) (hx : x ∈ feasible)
    (D : ℝ) (hD : 0 ≤ D)
    (hfull : ∀ r b n, b ≤ 1 →
      Repeat.oneSidedCharge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) D r b n ≤ 1)
    {n : ℕ} (v : Fin n → Fin 5)
    (hv : FiniteArity.TupleClique (repeatedAdjacency 2) v) :
    FiniteArity.tupleCharge (repeatedCharge x 2 D) v ≤ 1 := by
  obtain ⟨ha, hb, hs, hA⟩ := repeated_clique_counts v hv
  rw [repeated_tupleCharge_eq_counts]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with ha | ha
  · rw [ha]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb
    · rw [hb]
      have h := Repeat.rootlessCharge_nonpos (x 3) (x 4) (x 5) (x 6) D
        (hx.1 3) (hx.1 4) (hx.1 5) (hx.1 6) hD
        (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3)
        (PhysicalPrimal.labelCount v 4)
      norm_num only [Nat.cast_zero, zero_mul, zero_add]
      unfold Repeat.pairs at h
      nlinarith only [h]
    · rw [hb]
      have h := hfull (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3)
        (PhysicalPrimal.labelCount v 4) hs
      unfold Repeat.oneSidedCharge Repeat.pairs at h
      norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul]
      nlinarith only [h]
  · obtain ⟨hr, hs⟩ := hA ha
    rw [ha, hr, hs]
    have h := a_charge_le_one x hx (PhysicalPrimal.labelCount v 1)
      (PhysicalPrimal.labelCount v 4) hb
    simpa only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, sub_zero, one_mul, add_zero, zero_div] using h
theorem block_tupleCharge_le_one (x : Coefficients) (hx : x ∈ feasible)
    {n : ℕ} (v : Fin n → Fin 5) (hv : FiniteArity.TupleClique blockAdjacency v) :
    FiniteArity.tupleCharge (blockCharge x) v ≤ 1 := by
  have hv' : FiniteArity.TupleClique (repeatedAdjacency 2) v := by
    intro i j hij
    unfold repeatedAdjacency
    split_ifs
    · rfl
    · exact hv i j hij
  obtain ⟨ha, hb, hs, hA⟩ := repeated_clique_counts v hv'
  have hr : PhysicalPrimal.labelCount v 2 ≤ 1 := by
    apply PhysicalPrimal.labelCount_le_one
    intro i j hi hj
    by_contra hij
    have h := hv i j hij
    simp [hi, hj, blockAdjacency] at h
  rw [tupleCharge_eq_counts]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with ha | ha
  · rw [ha]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb
    · rw [hb]
      have h := Repeat.rootlessCharge_nonpos (x 3) (x 4) (x 5) (x 6) 0
        (hx.1 3) (hx.1 4) (hx.1 5) (hx.1 6) le_rfl
        (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3)
        (PhysicalPrimal.labelCount v 4)
      norm_num only [Nat.cast_zero, zero_mul, zero_add]
      unfold Repeat.pairs at h
      nlinarith only [h]
    · rw [hb]
      have h := VertexRepeat.original_boolean_feasibility x hx
        (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3)
        (PhysicalPrimal.labelCount v 4) hr hs
      unfold Repeat.oneSidedCharge Repeat.pairs at h
      norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul]
      nlinarith only [h]
  · obtain ⟨hr, hs⟩ := hA ha
    rw [ha, hr, hs]
    have h := a_charge_le_one x hx (PhysicalPrimal.labelCount v 1)
      (PhysicalPrimal.labelCount v 4) hb
    simpa only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, sub_zero, one_mul, add_zero, zero_div] using h
theorem block_full_scalar_tests (x : Coefficients) (hx : x ∈ feasible)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Fin 5) :
    ∀ n, FiniteArity.FeasibleOrder μ
      (fun a b => blockAdjacency (label a) (label b))
      (fun a b => blockCharge x (label a) (label b)) n := by
  intro n
  exact Eventually.of_forall (fun v hv => block_tupleCharge_le_one x hx (fun i => label (v i)) hv)
theorem repeated_full_scalar_tests (x : Coefficients) (hx : x ∈ feasible)
    (D : ℝ) (hD : 0 ≤ D)
    (hfull : ∀ r b n, b ≤ 1 →
      Repeat.oneSidedCharge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) D r b n ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Fin 5) :
    ∀ n, FiniteArity.FeasibleOrder μ
      (fun a b => repeatedAdjacency 2 (label a) (label b))
      (fun a b => repeatedCharge x 2 D (label a) (label b)) n := by
  intro n
  exact Eventually.of_forall (fun v hv =>
    repeated_tupleCharge_le_one x hx D hD hfull (fun i => label (v i)) hv)
def swapLabel : Fin 5 → Fin 5 := ![0, 1, 3, 2, 4]
theorem swapLabel_involutive : Function.Involutive swapLabel := by
  intro i
  fin_cases i <;> rfl
theorem block_swap (x : Coefficients) (i j : Fin 5) :
    blockAdjacency (swapLabel i) (swapLabel j) = blockAdjacency i j ∧
      blockCharge (VertexRepeat.swap x) (swapLabel i) (swapLabel j) = blockCharge x i j := by
  fin_cases i <;> fin_cases j <;> simp [swapLabel, blockAdjacency, blockCharge, VertexRepeat.swap]
theorem repeated_swap (x : Coefficients) (D : ℝ) (i j : Fin 5) :
    repeatedAdjacency 2 (swapLabel i) (swapLabel j) = repeatedAdjacency 3 i j ∧
      repeatedCharge (VertexRepeat.swap x) 2 D (swapLabel i) (swapLabel j) =
        repeatedCharge x 3 D i j := by
  fin_cases i <;> fin_cases j <;>
    simp [swapLabel, repeatedAdjacency, repeatedCharge, blockAdjacency, blockCharge,
      VertexRepeat.swap]
theorem second_repeated_tupleCharge_le_one (x : Coefficients) (hx : x ∈ feasible)
    (D : ℝ) (hD : 0 ≤ D)
    (hfull : ∀ r b n, b ≤ 1 →
      Repeat.oneSidedCharge (x 1) (x 0) (x 2) (x 3) (x 5) (x 4) (x 6) D r b n ≤ 1)
    {n : ℕ} (v : Fin n → Fin 5)
    (hv : FiniteArity.TupleClique (repeatedAdjacency 3) v) :
    FiniteArity.tupleCharge (repeatedCharge x 3 D) v ≤ 1 := by
  have hfull' : ∀ r b n, b ≤ 1 →
      Repeat.oneSidedCharge ((VertexRepeat.swap x) 0) ((VertexRepeat.swap x) 1)
        ((VertexRepeat.swap x) 2) ((VertexRepeat.swap x) 3) ((VertexRepeat.swap x) 4)
        ((VertexRepeat.swap x) 5) ((VertexRepeat.swap x) 6) D r b n ≤ 1 := by
    simpa [VertexRepeat.swap] using hfull
  have hv' : FiniteArity.TupleClique (repeatedAdjacency 2) (fun i => swapLabel (v i)) := by
    intro i j hij
    rw [(repeated_swap x D (v i) (v j)).1]
    exact hv i j hij
  have ht := repeated_tupleCharge_le_one (VertexRepeat.swap x)
    (VertexRepeat.swap_feasible x hx) D hD hfull' (fun i => swapLabel (v i)) hv'
  have heq : FiniteArity.tupleCharge (repeatedCharge (VertexRepeat.swap x) 2 D)
      (fun i => swapLabel (v i)) = FiniteArity.tupleCharge (repeatedCharge x 3 D) v := by
    unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
    simp_rw [(repeated_swap x D _ _).2]
  rwa [heq] at ht
theorem second_repeated_full_scalar_tests (x : Coefficients) (hx : x ∈ feasible)
    (D : ℝ) (hD : 0 ≤ D)
    (hfull : ∀ r b n, b ≤ 1 →
      Repeat.oneSidedCharge (x 1) (x 0) (x 2) (x 3) (x 5) (x 4) (x 6) D r b n ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Fin 5) :
    ∀ n, FiniteArity.FeasibleOrder μ
      (fun a b => repeatedAdjacency 3 (label a) (label b))
      (fun a b => repeatedCharge x 3 D (label a) (label b)) n := by
  intro n
  exact Eventually.of_forall (fun v hv =>
    second_repeated_tupleCharge_le_one x hx D hD hfull (fun i => label (v i)) hv)
theorem exists_repeated_full_scalar_tests (x : Coefficients) (hx : x ∈ feasible)
    (h : VertexRepeat.HasRepeat x ∨ VertexRepeat.HasRepeat (VertexRepeat.swap x))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Fin 5) :
    ∃ (i : Fin 5) (D : ℝ), (i = 2 ∨ i = 3) ∧ 0 ≤ D ∧ D ≤ x 3 ∧
      ∀ n, FiniteArity.FeasibleOrder μ
        (fun a b => repeatedAdjacency i (label a) (label b))
        (fun a b => repeatedCharge x i D (label a) (label b)) n := by
  rcases h with ⟨D, hD, hbound, hfull⟩ | ⟨D, hD, hbound, hfull⟩
  · exact ⟨2, D, Or.inl rfl, hD, hbound, repeated_full_scalar_tests x hx D hD hfull μ label⟩
  · refine ⟨3, D, Or.inr rfl, hD, ?_, second_repeated_full_scalar_tests x hx D hD ?_ μ label⟩
    · simpa [VertexRepeat.swap] using hbound
    · simpa [VertexRepeat.swap] using hfull
end Erdos1017.CoveredTwoExteriorNeighbor
end
end
-- CoveredTwoExteriorNeighborFace
section
noncomputable section
open Set
open scoped Topology BigOperators Classical
namespace Erdos1017.CoveredTwoExteriorNeighbor
open VertexClassification
def objective (a b c1 c2 u : ℝ) : Coefficients →ₗ[ℝ] ℝ :=
  TwoHeadVertexComparison.objective b c1 c2 u -
    (a * u) • (LinearMap.proj 2 : Coefficients →ₗ[ℝ] ℝ)
theorem objective_apply (a b c1 c2 u : ℝ) (x : Coefficients) :
    objective a b c1 c2 u x = b * c1 * x 0 + b * c2 * x 1 + (b - a) * u * x 2 -
      c1 * c2 * x 3 - c1 * u * x 4 - c2 * u * x 5 - u ^ 2 * x 6 / 2 := by
  simp only [objective, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, TwoHeadVertexComparison.objective_apply]
  ring
def optimalFace (a b c1 c2 u V : ℝ) : Set Coefficients :=
  {x ∈ feasible | objective a b c1 c2 u x = V}
theorem optimalFace_isClosed (a b c1 c2 u V : ℝ) :
    IsClosed (optimalFace a b c1 c2 u V) :=
  TwoHeadVertexComparison.feasible_isClosed.inter
    (isClosed_eq (objective a b c1 c2 u).continuous_of_finiteDimensional continuous_const)
theorem penalty_sum_le {a b c1 c2 u V : ℝ} (hab : a ≤ b)
    (hb : 0 ≤ b) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hu : 0 ≤ u)
    {x : Coefficients} (hx : x ∈ optimalFace a b c1 c2 u V) :
    c1 * c2 * x 3 + c1 * u * x 4 + c2 * u * x 5 + u ^ 2 * x 6 / 2 ≤
      b * (c1 + c2) + (b - a) * u - V := by
  obtain ⟨ht1, ht2, hh⟩ := TwoHeadVertexComparison.star_bounds hx.1
  have h1 := mul_le_mul_of_nonneg_left ht1 (mul_nonneg hb hc1)
  have h2 := mul_le_mul_of_nonneg_left ht2 (mul_nonneg hb hc2)
  have h3 := mul_le_mul_of_nonneg_left hh (mul_nonneg (sub_nonneg.mpr hab) hu)
  have hobj := hx.2
  rw [objective_apply] at hobj
  nlinarith only [hobj, h1, h2, h3]
theorem optimalFace_isCompact {a b c1 c2 u V : ℝ} (hab : a < b)
    (hb : 0 < b) (hc1 : 0 < c1) (hc2 : 0 < c2) (hu : 0 < u) :
    IsCompact (optimalFace a b c1 c2 u V) := by
  let B := b * (c1 + c2) + (b - a) * u - V
  let U : Coefficients := ![1, 1, 1, B / (c1 * c2), B / (c1 * u),
    B / (c2 * u), 2 * B / u ^ 2]
  apply (isCompact_Icc : IsCompact (Icc (0 : Coefficients) U)).of_isClosed_subset
    (optimalFace_isClosed a b c1 c2 u V)
  intro x hx
  refine ⟨hx.1.1, ?_⟩
  obtain ⟨ht1, ht2, hh⟩ := TwoHeadVertexComparison.star_bounds hx.1
  have hp := penalty_sum_le hab.le hb.le hc1.le hc2.le hu.le hx
  have hp3 := mul_nonneg (mul_nonneg hc1.le hc2.le) (hx.1.1 3)
  have hp4 := mul_nonneg (mul_nonneg hc1.le hu.le) (hx.1.1 4)
  have hp5 := mul_nonneg (mul_nonneg hc2.le hu.le) (hx.1.1 5)
  have hp6 := div_nonneg (mul_nonneg (sq_nonneg u) (hx.1.1 6)) (by norm_num : (0 : ℝ) ≤ 2)
  intro i
  dsimp only [U]
  fin_cases i
  · exact ht1
  · exact ht2
  · exact hh
  · change x 3 ≤ B / (c1 * c2)
    apply (le_div_iff₀ (mul_pos hc1 hc2)).mpr
    dsimp only [B]
    nlinarith only [hp, hp4, hp5, hp6]
  · change x 4 ≤ B / (c1 * u)
    apply (le_div_iff₀ (mul_pos hc1 hu)).mpr
    dsimp only [B]
    nlinarith only [hp, hp3, hp5, hp6]
  · change x 5 ≤ B / (c2 * u)
    apply (le_div_iff₀ (mul_pos hc2 hu)).mpr
    dsimp only [B]
    nlinarith only [hp, hp3, hp4, hp6]
  · change x 6 ≤ 2 * B / u ^ 2
    apply (le_div_iff₀ (sq_pos_of_pos hu)).mpr
    dsimp only [B]
    nlinarith only [hp, hp3, hp4, hp5]
theorem optimalFace_isExposed (a b c1 c2 u V : ℝ)
    (hmax : ∀ x ∈ feasible, objective a b c1 c2 u x ≤ V) :
    IsExposed ℝ feasible (optimalFace a b c1 c2 u V) := by
  rintro ⟨x, hx⟩
  refine ⟨(objective a b c1 c2 u).toContinuousLinearMap, ?_⟩
  ext y
  constructor
  · intro hy
    exact ⟨hy.1, fun z hz => (hmax z hz).trans_eq hy.2.symm⟩
  · intro hy
    refine ⟨hy.1, le_antisymm (hmax y hy.1) ?_⟩
    exact hx.2 ▸ hy.2 x hx.1
theorem exists_optimal_vertex {a b c1 c2 u V : ℝ} (hab : a < b)
    (hb : 0 < b) (hc1 : 0 < c1) (hc2 : 0 < c2) (hu : 0 < u)
    (hne : (optimalFace a b c1 c2 u V).Nonempty)
    (hmax : ∀ x ∈ feasible, objective a b c1 c2 u x ≤ V) :
    ∃ x ∈ feasible.extremePoints ℝ, objective a b c1 c2 u x = V := by
  obtain ⟨x, hx⟩ := (optimalFace_isCompact hab hb hc1 hc2 hu (V := V)).extremePoints_nonempty hne
  have hface := optimalFace_isExposed a b c1 c2 u V hmax
  exact ⟨x, hface.isExtreme.extremePoints_subset_extremePoints hx, hx.1.2⟩
theorem exists_optimal_vertex_repeat {a b c1 c2 u V : ℝ} (hab : a < b)
    (hb : 0 < b) (hc1 : 0 < c1) (hc2 : 0 < c2) (hu : 0 < u)
    (hne : (optimalFace a b c1 c2 u V).Nonempty)
    (hmax : ∀ x ∈ feasible, objective a b c1 c2 u x ≤ V)
    (hpos : ∀ x ∈ optimalFace a b c1 c2 u V, ∀ i, 0 < x i) :
    ∃ x ∈ feasible.extremePoints ℝ, objective a b c1 c2 u x = V ∧
      (∀ i, 0 < x i) ∧
      (VertexRepeat.HasRepeat x ∨ VertexRepeat.HasRepeat (VertexRepeat.swap x)) := by
  obtain ⟨x, hx, hvalue⟩ := exists_optimal_vertex hab hb hc1 hc2 hu hne hmax
  have hpositive := hpos x ⟨hx.1, hvalue⟩
  exact ⟨x, hx, hvalue, hpositive, VertexRepeat.vertex_has_repeat x hx hpositive⟩
theorem no_optimal_face_with_strict_repeat {a b c1 c2 u V : ℝ} (hab : a < b)
    (hb : 0 < b) (hc1 : 0 < c1) (hc2 : 0 < c2) (hu : 0 < u)
    (hne : (optimalFace a b c1 c2 u V).Nonempty)
    (hmax : ∀ x ∈ feasible, objective a b c1 c2 u x ≤ V)
    (hpos : ∀ x ∈ optimalFace a b c1 c2 u V, ∀ i, 0 < x i)
    (hstrict : ∀ x ∈ optimalFace a b c1 c2 u V, ∀ y : Coefficients,
      (y = x ∨ y = VertexRepeat.swap x) → ∀ D : ℝ, 0 ≤ D →
        (∀ r b n : ℕ, b ≤ 1 →
          Repeat.oneSidedCharge (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) D r b n ≤ 1) →
        x 3 < D) : False := by
  obtain ⟨x, hx, hvalue, _, hrepeat⟩ :=
    exists_optimal_vertex_repeat hab hb hc1 hc2 hu hne hmax hpos
  rcases hrepeat with ⟨D, hD, hbound, hfull⟩ | ⟨D, hD, hbound, hfull⟩
  · exact (not_lt_of_ge hbound) (hstrict x ⟨hx.1, hvalue⟩ x (Or.inl rfl) D hD hfull)
  · have hbound' : D ≤ x 3 := by simpa [VertexRepeat.swap] using hbound
    exact (not_lt_of_ge hbound')
      (hstrict x ⟨hx.1, hvalue⟩ (VertexRepeat.swap x) (Or.inr rfl) D hD hfull)
end Erdos1017.CoveredTwoExteriorNeighbor
end
end
-- CoveredTwoExteriorNeighborBlockMoments
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Erdos1017.CoveredTwoExteriorNeighbor
open VertexClassification
private theorem integral_labels {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Fintype ι] [DiscreteMeasurableSpace ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    (label : Ω → ι) (hlabel : Measurable label) (f : ι → ℝ) :
    (∫ z, f (label z) ∂μ) = ∑ i, μ.real (label ⁻¹' {i}) * f i := by
  have he : (fun z => f (label z)) =
      fun z => ∑ i, (label ⁻¹' {i}).indicator (fun _ => f i) z := by
    funext z
    simp [Set.indicator_apply]
  rw [he, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hlabel (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hlabel (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
private theorem integral_label_pairs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (label : Ω → Fin 5) (hlabel : Measurable label)
    (f : Fin 5 → Fin 5 → ℝ) :
    (∫ p : Ω × Ω, f (label p.1) (label p.2) ∂μ.prod μ) =
      ∑ i, ∑ j, μ.real (label ⁻¹' {i}) * μ.real (label ⁻¹' {j}) * f i j := by
  have h := integral_labels (μ := μ.prod μ)
    (fun p : Ω × Ω => (label p.1, label p.2))
    ((hlabel.comp measurable_fst).prodMk (hlabel.comp measurable_snd))
    (fun ij => f ij.1 ij.2)
  rw [Fintype.sum_prod_type] at h
  refine h.trans (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
  have heq : (fun p : Ω × Ω => (label p.1, label p.2)) ⁻¹' {(i, j)} =
      (label ⁻¹' {i}) ×ˢ (label ⁻¹' {j}) := by
    ext p
    simp
  rw [heq, measureReal_prod_prod]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem block_physicalDensity (label : Ω → Fin 5) (hlabel : Measurable label) :
    let a := μ.real (label ⁻¹' {0})
    let b := μ.real (label ⁻¹' {1})
    let u1 := μ.real (label ⁻¹' {2})
    let u2 := μ.real (label ⁻¹' {3})
    FiniteCappedSamplingCost.physicalDensity μ
      (fun x y => blockAdjacency (label x) (label y)) =
        (1 - a ^ 2 - b ^ 2 - u1 ^ 2 - u2 ^ 2 - 2 * a * (u1 + u2)) / 2 := by
  have hmass : μ.real (label ⁻¹' {0}) + μ.real (label ⁻¹' {1}) +
      μ.real (label ⁻¹' {2}) + μ.real (label ⁻¹' {3}) + μ.real (label ⁻¹' {4}) = 1 := by
    have h := integral_labels (μ := μ) label hlabel (fun _ => (1 : ℝ))
    simpa [Fin.sum_univ_succ, add_assoc] using h.symm
  have hmass2 := congrArg (fun z : ℝ => z ^ 2) hmass
  change (∫ p : Ω × Ω,
    if blockAdjacency (label p.1) (label p.2) = true then (1 : ℝ) else 0 ∂μ.prod μ) / 2 = _
  rw [integral_label_pairs label hlabel (fun i j => if blockAdjacency i j = true then 1 else 0)]
  simp [blockAdjacency, Fin.sum_univ_succ]
  nlinarith only [hmass2]
omit [IsProbabilityMeasure μ] in
theorem block_physicalObjective [IsFiniteMeasure μ]
    (label : Ω → Fin 5) (hlabel : Measurable label) (x : Coefficients) :
    FiniteCappedSamplingCost.physicalObjective μ
      (fun v w => blockCharge x (label v) (label w)) =
        μ.real (label ⁻¹' {0}) * μ.real (label ⁻¹' {1}) +
          objective (μ.real (label ⁻¹' {0})) (μ.real (label ⁻¹' {1}))
            (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3})) (μ.real (label ⁻¹' {4})) x := by
  change (∫ p : Ω × Ω, blockCharge x (label p.1) (label p.2) ∂μ.prod μ) / 2 = _
  rw [integral_label_pairs label hlabel, objective_apply]
  simp [blockCharge, Fin.sum_univ_succ]
  ring
theorem repeated_physicalDensity (label : Ω → Fin 5) (hlabel : Measurable label)
    (i : Fin 5) (hi : i = 2 ∨ i = 3) :
    FiniteCappedSamplingCost.physicalDensity μ
      (fun a b => repeatedAdjacency i (label a) (label b)) =
        FiniteCappedSamplingCost.physicalDensity μ
          (fun a b => blockAdjacency (label a) (label b)) + μ.real (label ⁻¹' {i}) ^ 2 / 2 := by
  change (∫ p : Ω × Ω,
    if repeatedAdjacency i (label p.1) (label p.2) = true then (1 : ℝ) else 0 ∂μ.prod μ) / 2 =
      (∫ p : Ω × Ω,
        if blockAdjacency (label p.1) (label p.2) = true then (1 : ℝ) else 0 ∂μ.prod μ) / 2 + _
  rw [integral_label_pairs label hlabel
    (fun a b => if repeatedAdjacency i a b = true then 1 else 0),
    integral_label_pairs label hlabel (fun a b => if blockAdjacency a b = true then 1 else 0)]
  rcases hi with rfl | rfl <;> simp [repeatedAdjacency, blockAdjacency, Fin.sum_univ_succ] <;> ring
omit [IsProbabilityMeasure μ] in
theorem repeated_physicalObjective [IsFiniteMeasure μ]
    (label : Ω → Fin 5) (hlabel : Measurable label) (x : Coefficients)
    (i : Fin 5) (hi : i = 2 ∨ i = 3) (D : ℝ) :
    FiniteCappedSamplingCost.physicalObjective μ
      (fun a b => repeatedCharge x i D (label a) (label b)) =
        FiniteCappedSamplingCost.physicalObjective μ
          (fun a b => blockCharge x (label a) (label b)) - D * μ.real (label ⁻¹' {i}) ^ 2 / 2 := by
  change (∫ p : Ω × Ω, repeatedCharge x i D (label p.1) (label p.2) ∂μ.prod μ) / 2 =
      (∫ p : Ω × Ω, blockCharge x (label p.1) (label p.2) ∂μ.prod μ) / 2 - _
  rw [integral_label_pairs label hlabel, integral_label_pairs label hlabel]
  rcases hi with rfl | rfl <;> simp [repeatedCharge, blockCharge, Fin.sum_univ_succ] <;> ring
end Erdos1017.CoveredTwoExteriorNeighbor
end
end
-- FiniteBlockScalarModel
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem exists_boxed_finite_block_model (q : Ω → ι) (hq : Measurable q)
    (G : ι → ι → Bool) (hGsym : ∀ i j, G i j = G j i)
    (y : ι → ι → ℝ) (hysym : ∀ i j, y i j = y j i)
    (hyzero : ∀ i j, G i j = false → y i j = 0)
    (hybox : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ
      (fun x z => G (q x) (q z)) (fun x z => y (q x) (q z)) n) :
    ∃ V : Model Ω μ, FullFeasible V ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p = (if G (q p.1) (q p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p = y (q p.1) (q p.2)) ∧
      density V = FiniteCappedSamplingCost.physicalDensity μ (fun x z => G (q x) (q z)) ∧
      objective V = FiniteCappedSamplingCost.physicalObjective μ (fun x z => y (q x) (q z)) ∧
      ∀ p, ∀ᵐ z ∂V.kernel p,
        CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z := by
  classical
  have hpair : Measurable (fun p : Ω × Ω => (q p.1, q p.2)) :=
    (hq.comp measurable_fst).prodMk (hq.comp measurable_snd)
  have hG : Measurable (fun p : Ω × Ω => G (q p.1) (q p.2)) :=
    (measurable_of_countable (Function.uncurry G)).comp hpair
  have hy : Measurable (fun p : Ω × Ω => y (q p.1) (q p.2)) :=
    (measurable_of_countable (Function.uncurry y)).comp hpair
  let P (p : Ω × Ω) : unitInterval := if G (q p.1) (q p.2) = true then 1 else 0
  let Z (p : Ω × Ω) : Icc (-3 : ℝ) 1 := ⟨y (q p.1) (q p.2), hybox _ _⟩
  have hP : Measurable P :=
    measurable_const.ite (hG (measurableSet_singleton true)) measurable_const
  have hZ : Measurable Z := hy.subtype_mk
  have hPsym : ∀ᵐ p ∂μ.prod μ, P p.swap = P p :=
    Eventually.of_forall (fun p => by dsimp only [P, Prod.swap]; rw [hGsym])
  have hZsym : ∀ᵐ p ∂μ.prod μ, Z p.swap = Z p :=
    Eventually.of_forall (fun p => Subtype.ext (hysym _ _))
  let U := ScalarModel.model P Z hP hZ hPsym hZsym
  have hU : FullFeasible U := by
    apply ScalarModel.fullFeasible_model P Z hP hZ hPsym hZsym (fun x z => G (q x) (q z))
    · exact Eventually.of_forall (fun p hp => by simp [P, hp])
    · exact fun n _ => hfull n
  have hmom (p : Ω × Ω) :
      U.moment CappedColor.adjacency p = (if G (q p.1) (q p.2) = true then 1 else 0) ∧
      U.moment CappedColor.charge p = y (q p.1) (q p.2) := by
    constructor
    · rw [ScalarModel.adjacency_moment]
      by_cases hp : G (q p.1) (q p.2) = true <;> simp [P, hp]
    · rw [ScalarModel.charge_moment]
      by_cases hp : G (q p.1) (q p.2) = true
      · simp [P, Z, hp]
      · simp [P, Z, hp, hyzero _ _ (Bool.eq_false_iff.mpr hp)]
  refine ⟨averaged U, fun r => feasible_averaged U (hU r), ?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨(adjacency_moment_averaged U p).trans (hmom p).1,
      (charge_moment_averaged U p).trans (hmom p).2⟩
  · rw [density_averaged]
    unfold density FiniteCappedSamplingCost.physicalDensity
    congr 1
    exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).1))
  · rw [objective_averaged]
    unfold objective FiniteCappedSamplingCost.physicalObjective
    congr 1
    exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2))
  · intro p
    rw [conditionalCharge_averaged]
    exact averaged_deterministic U p
end Erdos1017.CappedModel
end
end
-- FiniteChargeBoundary
section
open Set
namespace Erdos1017
theorem exists_finite_charge_boundary {ι : Type*} [Finite ι]
    (y₀ y₁ : ι → ℝ) (L U : ℝ)
    (h₀ : ∀ i, L < y₀ i ∧ y₀ i ≤ U) (h₁ : ∀ i, y₁ i ≤ U)
    (hbad : ∃ i, y₁ i ≤ L) :
    ∃ t ∈ Ioc (0 : ℝ) 1,
      (∀ i, (1 - t) * y₀ i + t * y₁ i ∈ Icc L U) ∧
      ∃ i, (1 - t) * y₀ i + t * y₁ i = L := by
  let S := {i | y₁ i ≤ L}
  let time := fun i => (y₀ i - L) / (y₀ i - y₁ i)
  have hS : S.Nonempty := hbad
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image time (Set.toFinite S) hS
  have hden (j : ι) (hj : j ∈ S) : 0 < y₀ j - y₁ j := by
    have hj' : y₁ j ≤ L := hj
    linarith [(h₀ j).1]
  have htimepos : 0 < time i := div_pos (sub_pos.mpr (h₀ i).1) (hden i hi)
  have htimeone : time i ≤ 1 := by
    apply (div_le_one (hden i hi)).mpr
    have hi' : y₁ i ≤ L := hi
    linarith
  refine ⟨time i, ⟨htimepos, htimeone⟩, ?_, i, ?_⟩
  · intro j
    constructor
    · by_cases hj : j ∈ S
      · have htime : time i * (y₀ j - y₁ j) ≤ y₀ j - L :=
          (le_div_iff₀ (hden j hj)).mp (hmin j hj)
        nlinarith only [htime]
      · have hj' : L < y₁ j := lt_of_not_ge hj
        have hleft := mul_nonneg (sub_nonneg.mpr htimeone)
          (sub_nonneg.mpr (h₀ j).1.le)
        have hright := mul_nonneg htimepos.le (sub_nonneg.mpr hj'.le)
        nlinarith only [hleft, hright]
    · have hleft := mul_nonneg (sub_nonneg.mpr htimeone) (sub_nonneg.mpr (h₀ j).2)
      have hright := mul_nonneg htimepos.le (sub_nonneg.mpr (h₁ j))
      nlinarith only [hleft, hright]
  · have heq : time i * (y₀ i - y₁ i) = y₀ i - L :=
      div_mul_cancel₀ _ (hden i hi).ne'
    nlinarith only [heq]
end Erdos1017
end
-- DeterministicFullStationarity
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem exists_same_model_fullStationaryClass (W : Model Ω μ)
    (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < objective W) :
    ∃ m : ℝ, FullStationaryClass (density W) (objective W) W m := by
  have hregular := full_regular_of_strict_benchmark_gap W hW hopt hd hgap
  obtain ⟨m, ν, hm, _, _, hmem, hcomp, hrow, hν, hfinite, hindex⟩ :=
    exists_full_regular_kernel W hW hopt hregular (by linarith [hd.1]) hd.2
  have hdet := shiftedColor_deterministic_of_complementary W m hcomp hphysical
  rw [hν] at hrow
  exact ⟨m, hW, rfl, rfl, hopt, hm, hdet, hmem, hcomp, hrow, hfinite, hindex⟩
theorem ae_present_charge_gt_neg_three_of_full_optimum (W : Model Ω μ)
    (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < objective W) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p = 1 →
      -3 < W.moment CappedColor.charge p := by
  obtain ⟨m, hm⟩ := exists_same_model_fullStationaryClass W hW hopt hphysical hd hgap
  have hstrict := (hm.strict_gap_structure hd hgap).strict_support
  filter_upwards [hstrict] with p hp hG
  have hM : 0 < shiftedMoment W m p := by
    by_contra hn
    rw [ite_eq_right hn, hG] at hp
    norm_num at hp
  rw [shiftedMoment_eq, hG] at hM
  linarith [hm.multiplier_mem.1]
end Erdos1017.CappedModel
end
end
-- FiniteBlockDualBox
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel
private theorem block_property_of_ae {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (q : Ω → ι)
    (hpositive : ∀ i, 0 < μ (q ⁻¹' {i})) (P : ι → ι → Prop)
    (hP : ∀ᵐ p ∂μ.prod μ, P (q p.1) (q p.2)) : ∀ i j, P i j := by
  intro i j
  obtain ⟨x, hx, hpx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive i).ne' (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hP))
  obtain ⟨z, hz, hpz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive j).ne' (ae_restrict_of_ae hpx)
  exact hx ▸ hz ▸ hpz
private theorem full_scalar_tests_congr {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Ω → Ω → Bool) (Y Z : Ω → Ω → ℝ)
    (hYZ : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Z p.1 p.2)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    ∀ n, FiniteArity.FeasibleOrder μ A Z n := by
  intro n
  have hpairs := FiniteArity.ae_all_pairs μ n _ hYZ
  filter_upwards [hfull n, hpairs] with v hv hp hc
  have heq : FiniteArity.tupleCharge Z v = FiniteArity.tupleCharge Y v := by
    unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp only [hij, ite_true]
    · simp only [hij, ite_false, hp i j hij]
  rw [heq]
  exact hv hc
private theorem full_scalar_tests_convex {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Ω → Ω → Bool) (Y Z : Ω → Ω → ℝ)
    (hY : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (hZ : ∀ n, FiniteArity.FeasibleOrder μ A Z n)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ n, FiniteArity.FeasibleOrder μ A (fun x z => (1 - t) * Y x z + t * Z x z) n := by
  intro n
  filter_upwards [hY n, hZ n] with v hvY hvZ hc
  have hline : FiniteArity.tupleCharge (fun x z => (1 - t) * Y x z + t * Z x z) v =
      (1 - t) * FiniteArity.tupleCharge Y v + t * FiniteArity.tupleCharge Z v := by
    unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
    have hpoint (i j : Fin n) :
        (if i = j then 0 else (1 - t) * Y (v i) (v j) + t * Z (v i) (v j)) =
        (1 - t) * (if i = j then 0 else Y (v i) (v j)) +
          t * (if i = j then 0 else Z (v i) (v j)) := by
      by_cases hij : i = j <;> simp [hij]
    simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hline]
  have hle := add_le_add
    (mul_le_mul_of_nonneg_left (hvY hc) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hvZ hc) ht.1)
  nlinarith only [hle]
private theorem ae_charge_le_one_of_order_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hAsym : ∀ x z, A x z = A z x) (hYsym : ∀ x z, Y x z = Y z x)
    (hfull : FiniteArity.FeasibleOrder μ A Y 2) :
    ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = true → Y p.1 p.2 ≤ 1 := by
  have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
    (measurePreserving_finTwoArrow μ)
  filter_upwards [hmp.quasiMeasurePreserving.ae hfull] with p hp hA
  have hc : FiniteArity.TupleClique A ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have ht := hp hc
  change FiniteArity.tupleCharge Y ![p.1, p.2] ≤ 1 at ht
  simpa [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
    Fin.sum_univ_two, hYsym p.2 p.1] using ht
variable {Ω ι : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem finite_block_charges_mem_Ioc_of_full_scalar_optimum (W₀ : Model Ω μ)
    (hW₀ : FullFeasible W₀)
    (hopt₀ : objective W₀ = FractionalGraph.densityLimit (density W₀))
    (hphysical₀ : ∀ p, ∀ᵐ z ∂W₀.kernel p,
      CappedColor.charge z = conditionalCharge W₀ p * CappedColor.adjacency z)
    (hd : density W₀ ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W₀) < objective W₀)
    (q : Ω → ι) (hq : Measurable q) (hpositive : ∀ i, 0 < μ (q ⁻¹' {i}))
    (G : ι → ι → Bool) (hGsym : ∀ i j, G i j = G j i) (y₀ y₁ : ι → ι → ℝ)
    (hentry : ∀ᵐ p ∂μ.prod μ,
      W₀.moment CappedColor.adjacency p = (if G (q p.1) (q p.2) = true then 1 else 0) ∧
      W₀.moment CappedColor.charge p = y₀ (q p.1) (q p.2))
    (h₁sym : ∀ i j, y₁ i j = y₁ j i)
    (h₁zero : ∀ i j, G i j = false → y₁ i j = 0)
    (h₁full : ∀ n, FiniteArity.FeasibleOrder μ
      (fun x z => G (q x) (q z)) (fun x z => y₁ (q x) (q z)) n)
    (h₁cost : FiniteCappedSamplingCost.physicalObjective μ (fun x z => y₁ (q x) (q z)) =
      objective W₀) : ∀ i j, G i j = true → y₁ i j ∈ Ioc (-3 : ℝ) 1 := by
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    hentry
  have h₀sym : ∀ i j, y₀ i j = y₀ j i := by
    apply block_property_of_ae q hpositive
    filter_upwards [hentry, hswap, chargeKernel_symm W₀] with p hp hs he
    exact hp.2.symm.trans (he.trans hs.2)
  have h₀zero : ∀ i j, G i j = false → y₀ i j = 0 := by
    apply block_property_of_ae q hpositive
    filter_upwards [hentry] with p hp hG
    have hA : W₀.moment CappedColor.adjacency p = 0 := by simpa [hG] using hp.1
    have hlo := neg_three_adjacency_moment_le_charge W₀ p
    have hhi := charge_moment_le_adjacency W₀ p
    rw [hA] at hlo hhi
    linarith [hp.2]
  have h₀upper : ∀ i j, y₀ i j ≤ 1 := by
    apply block_property_of_ae q hpositive
    filter_upwards [hentry] with p hp
    have hhi := (charge_moment_le_adjacency W₀ p).trans (adjacency_moment_mem W₀ p).2
    linarith [hp.2]
  have h₀lower : ∀ i j, G i j = true → -3 < y₀ i j := by
    apply block_property_of_ae q hpositive
    filter_upwards [hentry, ae_present_charge_gt_neg_three_of_full_optimum W₀ hW₀ hopt₀
      hphysical₀ hd hgap] with p hp hs hG
    have hA : W₀.moment CappedColor.adjacency p = 1 := by simpa [hG] using hp.1
    rw [← hp.2]
    exact hs hA
  have h₁upper : ∀ i j, G i j = true → y₁ i j ≤ 1 := by
    apply block_property_of_ae q hpositive
    exact ae_charge_le_one_of_order_two (fun x z => G (q x) (q z))
      (fun x z => y₁ (q x) (q z)) (fun x z => hGsym _ _) (fun x z => h₁sym _ _) (h₁full 2)
  have hfull₀ : ∀ n, FiniteArity.FeasibleOrder μ
      (fun x z => G (q x) (q z)) (fun x z => y₀ (q x) (q z)) n := by
    apply full_scalar_tests_congr _ (fun x z => BinaryRepresentative.charge W₀
      (fun p => G (q p.1) (q p.2)) (x, z)) _
    · filter_upwards [BinaryRepresentative.charge_ae_eq W₀
        (fun p => G (q p.1) (q p.2)) (hentry.mono (fun _ h => h.1)), hentry] with p hp he
      exact hp.trans he.2
    · exact BinaryRepresentative.full_feasible W₀ hW₀ (fun p => G (q p.1) (q p.2))
        (hentry.mono (fun _ h => h.1))
  have hpair : Measurable (fun p : Ω × Ω => (q p.1, q p.2)) :=
    (hq.comp measurable_fst).prodMk (hq.comp measurable_snd)
  have hi₀ : Integrable (fun p : Ω × Ω => y₀ (q p.1) (q p.2)) (μ.prod μ) := by
    have hi := integrable_bounded_moment W₀ CappedColor.charge
      CappedColor.continuous_charge.measurable.stronglyMeasurable 3 (fun z => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(CappedColor.charge_mem z).1,
          (CappedColor.charge_mem z).2.trans (by norm_num)⟩)
    exact hi.congr (hentry.mono (fun _ h => h.2))
  have hi₁ : Integrable (fun p : Ω × Ω => y₁ (q p.1) (q p.2)) (μ.prod μ) := by
    obtain ⟨B, hB⟩ := (Set.finite_range (fun ij : ι × ι => ‖y₁ ij.1 ij.2‖)).bddAbove
    apply Integrable.of_bound
      (((measurable_of_countable (Function.uncurry y₁)).comp hpair).aestronglyMeasurable) B
    exact Eventually.of_forall (fun p => hB ⟨(q p.1, q p.2), rfl⟩)
  have hdgraph : FiniteCappedSamplingCost.physicalDensity μ (fun x z => G (q x) (q z)) =
      density W₀ := by
    unfold FiniteCappedSamplingCost.physicalDensity density
    congr 1
    exact integral_congr_ae (hentry.mono (fun _ h => h.1.symm))
  have hc₀ : FiniteCappedSamplingCost.physicalObjective μ (fun x z => y₀ (q x) (q z)) =
      objective W₀ := by
    unfold FiniteCappedSamplingCost.physicalObjective objective
    congr 1
    exact integral_congr_ae (hentry.mono (fun _ h => h.2.symm))
  have hlower : ∀ i j, G i j = true → -3 < y₁ i j := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i, j, hij, hbad⟩ := hnot
    let J := {ij : ι × ι // G ij.1 ij.2 = true}
    obtain ⟨t, ht, hbox, k, hk⟩ := exists_finite_charge_boundary
      (fun ij : J => y₀ ij.val.1 ij.val.2) (fun ij : J => y₁ ij.val.1 ij.val.2) (-3) 1
      (fun ij => ⟨h₀lower _ _ ij.property, h₀upper _ _⟩)
      (fun ij => h₁upper _ _ ij.property) ⟨⟨(i, j), hij⟩, hbad⟩
    let y (i j : ι) := (1 - t) * y₀ i j + t * y₁ i j
    have hysym : ∀ i j, y i j = y j i := by
      intro i j
      dsimp only [y]
      rw [h₀sym i j, h₁sym i j]
    have hyzero : ∀ i j, G i j = false → y i j = 0 := by
      intro i j hg
      simp only [y, h₀zero i j hg, h₁zero i j hg, mul_zero, add_zero]
    have hybox : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1 := by
      intro i j
      by_cases hg : G i j = true
      · exact hbox ⟨(i, j), hg⟩
      · rw [hyzero _ _ (Bool.eq_false_iff.mpr hg)]
        norm_num
    have hyfull : ∀ n, FiniteArity.FeasibleOrder μ
        (fun x z => G (q x) (q z)) (fun x z => y (q x) (q z)) n :=
      full_scalar_tests_convex _ _ _ hfull₀ h₁full t ⟨ht.1.le, ht.2⟩
    have hycost : FiniteCappedSamplingCost.physicalObjective μ (fun x z => y (q x) (q z)) =
        objective W₀ := by
      unfold FiniteCappedSamplingCost.physicalObjective at hc₀ h₁cost ⊢
      dsimp only at hc₀ h₁cost
      change (∫ p : Ω × Ω,
        (1 - t) * y₀ (q p.1) (q p.2) + t * y₁ (q p.1) (q p.2) ∂μ.prod μ) / 2 = _
      rw [integral_add (hi₀.const_mul _) (hi₁.const_mul _), integral_const_mul,
        integral_const_mul]
      have hI₀ : (∫ p : Ω × Ω, y₀ (q p.1) (q p.2) ∂μ.prod μ) = 2 * objective W₀ := by
        linarith only [hc₀]
      have hI₁ : (∫ p : Ω × Ω, y₁ (q p.1) (q p.2) ∂μ.prod μ) = 2 * objective W₀ := by
        linarith only [h₁cost]
      rw [hI₀, hI₁]
      ring
    obtain ⟨V, hV, hmom, hdV, hcV, hphysical⟩ :=
      exists_boxed_finite_block_model q hq G hGsym y hysym hyzero hybox hyfull
    have hdV' : density V = density W₀ := hdV.trans hdgraph
    have hcV' : objective V = objective W₀ := hcV.trans hycost
    have hoptV : objective V = FractionalGraph.densityLimit (density V) := by
      rw [hdV', hcV']
      exact hopt₀
    have hgapV : benchmark (density V) < objective V := by rwa [hdV', hcV']
    have hown := ae_present_charge_gt_neg_three_of_full_optimum V hV hoptV hphysical
      (hdV' ▸ hd) hgapV
    have hstrict : ∀ i j, G i j = true → -3 < y i j := by
      apply block_property_of_ae q hpositive
      filter_upwards [hown] with p hp hg
      have hA : V.moment CappedColor.adjacency p = 1 := by simpa [hg] using (hmom p).1
      rw [← (hmom p).2]
      exact hp hA
    have h := hstrict k.val.1 k.val.2 k.property
    change -3 < (1 - t) * y₀ k.val.1 k.val.2 + t * y₁ k.val.1 k.val.2 at h
    rw [hk] at h
    exact (lt_irrefl (-3 : ℝ)) h
  exact fun i j hg => ⟨hlower i j hg, h₁upper i j hg⟩
end Erdos1017.CappedModel
end
end
-- TwoAtomCountSpace
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
abbrev Coefficients := Fin 5 → ℝ
def countTest (k l : ℕ) : Coefficients →ₗ[ℝ] ℝ :=
  (k : ℝ) • (LinearMap.proj 0 : Coefficients →ₗ[ℝ] ℝ) +
    (l : ℝ) • (LinearMap.proj 1 : Coefficients →ₗ[ℝ] ℝ) -
    ((k : ℝ) * ((k : ℝ) - 1) / 2) • (LinearMap.proj 2 : Coefficients →ₗ[ℝ] ℝ) -
    ((l : ℝ) * ((l : ℝ) - 1) / 2) • (LinearMap.proj 3 : Coefficients →ₗ[ℝ] ℝ) -
    ((k : ℝ) * (l : ℝ)) • (LinearMap.proj 4 : Coefficients →ₗ[ℝ] ℝ)
def unanchoredTest (k l : ℕ) : Coefficients →ₗ[ℝ] ℝ :=
  -((k : ℝ) * ((k : ℝ) - 1) / 2) • (LinearMap.proj 2 : Coefficients →ₗ[ℝ] ℝ) -
    ((l : ℝ) * ((l : ℝ) - 1) / 2) • (LinearMap.proj 3 : Coefficients →ₗ[ℝ] ℝ) -
    ((k : ℝ) * (l : ℝ)) • (LinearMap.proj 4 : Coefficients →ₗ[ℝ] ℝ)
def firstAtomTest (k : ℕ) : Coefficients →ₗ[ℝ] ℝ :=
  -(k : ℝ) • (LinearMap.proj 0 : Coefficients →ₗ[ℝ] ℝ) -
    ((k : ℝ) * ((k : ℝ) - 1) / 2) • (LinearMap.proj 2 : Coefficients →ₗ[ℝ] ℝ)
def feasible : Set Coefficients :=
  {x | 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ (∀ k l, countTest k l x ≤ 1) ∧
    (∀ k l, unanchoredTest k l x ≤ 1) ∧ ∀ k, firstAtomTest k x ≤ 1}
theorem countTest_apply (x : Coefficients) (k l : ℕ) :
    countTest k l x = x 0 * k + x 1 * l - x 2 * k * ((k : ℝ) - 1) / 2 -
      x 3 * l * ((l : ℝ) - 1) / 2 - x 4 * k * l := by
  simp only [countTest, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  ring
theorem unanchoredTest_apply (x : Coefficients) (k l : ℕ) :
    unanchoredTest k l x = -x 2 * k * ((k : ℝ) - 1) / 2 -
      x 3 * l * ((l : ℝ) - 1) / 2 - x 4 * k * l := by
  simp only [unanchoredTest, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  ring
theorem firstAtomTest_apply (x : Coefficients) (k : ℕ) :
    firstAtomTest k x = -x 0 * k - x 2 * k * ((k : ℝ) - 1) / 2 := by
  simp only [firstAtomTest, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  ring
theorem mem_feasible_of_nonnegative (x : Coefficients) (hx : ∀ i, 0 ≤ x i)
    (hcount : ∀ k l, countTest k l x ≤ 1) : x ∈ feasible := by
  refine ⟨hx 2, hx 3, hcount, ?_, ?_⟩
  · intro k l
    rw [unanchoredTest_apply]
    have hk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      simpa using TightCounts.gap_nonneg 0 k
    have hl : 0 ≤ (l : ℝ) * ((l : ℝ) - 1) := by
      simpa using TightCounts.gap_nonneg 0 l
    have hp := mul_nonneg (hx 2) hk
    have hq := mul_nonneg (hx 3) hl
    have hr := mul_nonneg (mul_nonneg (hx 4) (Nat.cast_nonneg k)) (Nat.cast_nonneg l)
    nlinarith
  · intro k
    rw [firstAtomTest_apply]
    have hk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      simpa using TightCounts.gap_nonneg 0 k
    have hp := mul_nonneg (hx 2) hk
    have hh := mul_nonneg (hx 0) (Nat.cast_nonneg k)
    nlinarith
theorem feasible_isClosed : IsClosed feasible := by
  have heq : feasible = {x : Coefficients | 0 ≤ x 2} ∩ {x : Coefficients | 0 ≤ x 3} ∩
      (⋂ k : ℕ, ⋂ l : ℕ, {x | countTest k l x ≤ 1}) ∩
      (⋂ k : ℕ, ⋂ l : ℕ, {x | unanchoredTest k l x ≤ 1}) ∩
      (⋂ k : ℕ, {x | firstAtomTest k x ≤ 1}) := by
    ext x
    simp only [feasible, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    tauto
  rw [heq]
  exact ((((isClosed_le continuous_const (continuous_apply 2)).inter
    (isClosed_le continuous_const (continuous_apply 3))).inter
    (isClosed_iInter (fun k => isClosed_iInter (fun l =>
      isClosed_le (countTest k l).continuous_of_finiteDimensional continuous_const)))).inter
    (isClosed_iInter (fun k => isClosed_iInter (fun l =>
      isClosed_le (unanchoredTest k l).continuous_of_finiteDimensional continuous_const)))).inter
    (isClosed_iInter (fun k =>
      isClosed_le (firstAtomTest k).continuous_of_finiteDimensional continuous_const))
def chargeCoordinate (x : Coefficients) (i : Fin 5) : ℝ := if i < 2 then x i else -x i
theorem chargeCoordinate_le_one {x : Coefficients} (hx : x ∈ feasible) :
    ∀ i, chargeCoordinate x i ≤ 1 := by
  have hh := hx.2.2.1 1 0
  have hv := hx.2.2.1 0 1
  have hr := hx.2.2.2.1 1 1
  norm_num [countTest_apply, unanchoredTest_apply] at hh hv hr
  intro i
  fin_cases i <;> simp only [chargeCoordinate] <;> norm_num <;> linarith [hx.1, hx.2.1]
def objectiveWeights (a b u e : ℝ) : Fin 5 → ℝ :=
  ![u * (b - a), b * e, u ^ 2 / 2, e ^ 2 / 2, u * e]
def linearObjective (a b u e : ℝ) : Coefficients →ₗ[ℝ] ℝ :=
  (u * (b - a)) • (LinearMap.proj 0 : Coefficients →ₗ[ℝ] ℝ) +
    (b * e) • (LinearMap.proj 1 : Coefficients →ₗ[ℝ] ℝ) -
    (u ^ 2 / 2) • (LinearMap.proj 2 : Coefficients →ₗ[ℝ] ℝ) -
    (e ^ 2 / 2) • (LinearMap.proj 3 : Coefficients →ₗ[ℝ] ℝ) -
    (u * e) • (LinearMap.proj 4 : Coefficients →ₗ[ℝ] ℝ)
def objective (a b u e : ℝ) (x : Coefficients) : ℝ := a * b + linearObjective a b u e x
theorem objective_apply (a b u e : ℝ) (x : Coefficients) :
    objective a b u e x = a * b + u * (b - a) * x 0 + b * e * x 1 -
      u ^ 2 * x 2 / 2 - e ^ 2 * x 3 / 2 - u * e * x 4 := by
  simp only [objective, linearObjective, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  ring
theorem linearObjective_eq_sum (a b u e : ℝ) (x : Coefficients) :
    linearObjective a b u e x = ∑ i, objectiveWeights a b u e i * chargeCoordinate x i := by
  simp [linearObjective, objectiveWeights, chargeCoordinate, Fin.sum_univ_succ]
  ring
theorem objectiveWeights_pos {a b u e : ℝ} (hab : a < b) (hb : 0 < b)
    (hu : 0 < u) (he : 0 < e) : ∀ i, 0 < objectiveWeights a b u e i := by
  have hba : 0 < b - a := sub_pos.mpr hab
  intro i
  fin_cases i <;> norm_num [objectiveWeights] <;> positivity
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomBlockGeometry
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace Erdos1017.TwoAtomCountGate
def blockAdjacency : Fin 4 → Fin 4 → Bool :=
  ![![false, true, true, false], ![true, false, true, true],
    ![true, true, true, true], ![false, true, true, true]]
def blockCharge (x : Coefficients) : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, -x 0, 0], ![1, 0, x 0, x 1],
    ![-x 0, x 0, -x 2, -x 4], ![0, x 1, -x 4, -x 3]]
theorem block_charge_properties (x : Coefficients) :
    (∀ i j, blockAdjacency i j = blockAdjacency j i) ∧
      (∀ i j, blockCharge x i j = blockCharge x j i) ∧
      ∀ i j, blockAdjacency i j = false → blockCharge x i j = 0 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [blockAdjacency, blockCharge]
private theorem tupleCharge_eq_counts (x : Coefficients) {n : ℕ} (v : Fin n → Fin 4) :
    let a : ℝ := PhysicalPrimal.labelCount v 0
    let b : ℝ := PhysicalPrimal.labelCount v 1
    let k : ℝ := PhysicalPrimal.labelCount v 2
    let l : ℝ := PhysicalPrimal.labelCount v 3
    FiniteArity.tupleCharge (blockCharge x) v =
      a * b - a * k * x 0 + b * k * x 0 + b * l * x 1 -
        x 2 * k * (k - 1) / 2 - x 3 * l * (l - 1) / 2 - x 4 * k * l := by
  classical
  have hterm (i j : Fin n) : (if i = j then 0 else blockCharge x (v i) (v j)) =
      blockCharge x (v i) (v j) - if i = j then blockCharge x (v i) (v j) else 0 := by
    by_cases hij : i = j <;> simp [hij]
  change (∑ i, ∑ j, if i = j then 0 else blockCharge x (v i) (v j)) / 2 = _
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [PhysicalPrimal.sum_pairs_by_label,
    PhysicalPrimal.sum_by_label v (fun i => blockCharge x i i)]
  simp [blockCharge, Fin.sum_univ_succ]
  ring
theorem block_tupleCharge_eq_countTest (x : Coefficients) {n : ℕ} (v : Fin n → Fin 4)
    (hA : PhysicalPrimal.labelCount v 0 = 0) (hB : PhysicalPrimal.labelCount v 1 = 1) :
    FiniteArity.tupleCharge (blockCharge x) v =
      countTest (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3) x := by
  have h := tupleCharge_eq_counts x v
  rw [hA, hB] at h
  rw [h, countTest_apply]
  simp only [Nat.cast_zero, Nat.cast_one]
  ring
theorem block_tupleCharge_le_one (x : Coefficients) (hx : x ∈ feasible)
    {n : ℕ} (v : Fin n → Fin 4) (hclique : FiniteArity.TupleClique blockAdjacency v) :
    FiniteArity.tupleCharge (blockCharge x) v ≤ 1 := by
  classical
  have ha : PhysicalPrimal.labelCount v 0 ≤ 1 := by
    apply PhysicalPrimal.labelCount_le_one
    intro i j hi hj
    by_contra hij
    have h := hclique i j hij
    simp [hi, hj, blockAdjacency] at h
  have hb : PhysicalPrimal.labelCount v 1 ≤ 1 := by
    apply PhysicalPrimal.labelCount_le_one
    intro i j hi hj
    by_contra hij
    have h := hclique i j hij
    simp [hi, hj, blockAdjacency] at h
  have hAE : PhysicalPrimal.labelCount v 0 = 1 → PhysicalPrimal.labelCount v 3 = 0 := by
    intro ha
    have hex : ∃ i, v i = 0 := by
      by_contra h
      push Not at h
      simp [PhysicalPrimal.labelCount, h] at ha
    obtain ⟨i, hi⟩ := hex
    have hnot (j : Fin n) : v j ≠ 3 := by
      intro hj
      have hij : i ≠ j := fun h => by simp [h, hj] at hi
      have h := hclique i j hij
      simp [hi, hj, blockAdjacency] at h
    simp [PhysicalPrimal.labelCount, hnot]
  have hcharge := tupleCharge_eq_counts x v
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with ha | ha
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb
    · rw [ha, hb] at hcharge
      have h := hx.2.2.2.1 (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3)
      rw [unanchoredTest_apply] at h
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_sub] at hcharge
      linarith only [hcharge, h]
    · rw [ha, hb] at hcharge
      have h := hx.2.2.1 (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3)
      rw [countTest_apply] at h
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, zero_sub, one_mul] at hcharge
      linarith only [hcharge, h]
  · have hl := hAE ha
    rw [ha, hl] at hcharge
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb
    · rw [hb] at hcharge
      have h := hx.2.2.2.2 (PhysicalPrimal.labelCount v 2)
      rw [firstAtomTest_apply] at h
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, sub_zero, zero_sub,
        one_mul, add_zero] at hcharge
      linarith only [hcharge, h]
    · rw [hb] at hcharge
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, sub_zero, one_mul,
        mul_one, add_zero] at hcharge
      have hk : 0 ≤ (PhysicalPrimal.labelCount v 2 : ℝ) *
          ((PhysicalPrimal.labelCount v 2 : ℝ) - 1) := by
        simpa using TightCounts.gap_nonneg 0 (PhysicalPrimal.labelCount v 2)
      have hp := mul_nonneg (hx.1) hk
      nlinarith only [hcharge, hp]
theorem block_full_scalar_tests (x : Coefficients) (hx : x ∈ feasible)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Fin 4) :
    ∀ n, FiniteArity.FeasibleOrder μ
      (fun a b => blockAdjacency (label a) (label b))
      (fun a b => blockCharge x (label a) (label b)) n := by
  intro n
  exact Eventually.of_forall (fun v hv => block_tupleCharge_le_one x hx (fun i => label (v i)) hv)
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomBlockMoments
section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace Erdos1017.TwoAtomCountGate
private theorem integral_finite_labels {Ω ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι] [Fintype ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (qLabel : Ω → ι) (hq : Measurable qLabel) (f : ι → ℝ) :
    (∫ x, f (qLabel x) ∂μ) = ∑ i, μ.real (qLabel ⁻¹' {i}) * f i := by
  have he : (fun x => f (qLabel x)) =
      fun x => ∑ i, (qLabel ⁻¹' {i}).indicator (fun _ => f i) x := by
    funext x
    simp [Set.indicator_apply]
  rw [he, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hq (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hq (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
private theorem integral_finite_label_pairs {Ω ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι] [Fintype ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (qLabel : Ω → ι) (hq : Measurable qLabel) (f : ι → ι → ℝ) :
    (∫ p : Ω × Ω, f (qLabel p.1) (qLabel p.2) ∂μ.prod μ) =
      ∑ i, ∑ j, μ.real (qLabel ⁻¹' {i}) * μ.real (qLabel ⁻¹' {j}) * f i j := by
  have hi := integral_finite_labels (μ := μ.prod μ)
    (fun p : Ω × Ω => (qLabel p.1, qLabel p.2))
    ((hq.comp measurable_fst).prodMk (hq.comp measurable_snd))
    (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type] at hi
  refine hi.trans (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
  have he : (fun p : Ω × Ω => (qLabel p.1, qLabel p.2)) ⁻¹' {(i, j)} =
      (qLabel ⁻¹' {i}) ×ˢ (qLabel ⁻¹' {j}) := by
    ext p
    simp
  rw [he, measureReal_prod_prod]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem block_physicalDensity (qLabel : Ω → Fin 4) (hq : Measurable qLabel) :
    let a := μ.real (qLabel ⁻¹' {0})
    let b := μ.real (qLabel ⁻¹' {1})
    let e := μ.real (qLabel ⁻¹' {3})
    FiniteCappedSamplingCost.physicalDensity μ
      (fun x y => blockAdjacency (qLabel x) (qLabel y)) =
        (1 - a ^ 2 - b ^ 2 - 2 * a * e) / 2 := by
  let a := μ.real (qLabel ⁻¹' {0})
  let b := μ.real (qLabel ⁻¹' {1})
  let u := μ.real (qLabel ⁻¹' {2})
  let e := μ.real (qLabel ⁻¹' {3})
  have hmass : a + b + u + e = 1 := by
    have hi := integral_finite_labels (μ := μ) qLabel hq (fun _ => (1 : ℝ))
    simpa [Fin.sum_univ_succ, a, b, u, e, add_assoc] using hi.symm
  have hmass2 := congrArg (fun z : ℝ => z ^ 2) hmass
  have hi := integral_finite_label_pairs (μ := μ) qLabel hq
    (fun i j => if blockAdjacency i j = true then (1 : ℝ) else 0)
  change (∫ p : Ω × Ω,
    if blockAdjacency (qLabel p.1) (qLabel p.2) = true then (1 : ℝ) else 0
      ∂μ.prod μ) / 2 = (1 - a ^ 2 - b ^ 2 - 2 * a * e) / 2
  rw [hi]
  simp [blockAdjacency, Fin.sum_univ_succ]
  dsimp only [a, b, u, e] at hmass2 ⊢
  nlinarith only [hmass2]
theorem block_physicalObjective (qLabel : Ω → Fin 4) (hq : Measurable qLabel)
    (x : Coefficients) :
    let a := μ.real (qLabel ⁻¹' {0})
    let b := μ.real (qLabel ⁻¹' {1})
    let u := μ.real (qLabel ⁻¹' {2})
    let e := μ.real (qLabel ⁻¹' {3})
    FiniteCappedSamplingCost.physicalObjective μ
      (fun v w => blockCharge x (qLabel v) (qLabel w)) = objective a b u e x := by
  have hi := integral_finite_label_pairs (μ := μ) qLabel hq (blockCharge x)
  change (∫ p : Ω × Ω, blockCharge x (qLabel p.1) (qLabel p.2) ∂μ.prod μ) / 2 = _
  rw [hi, objective_apply]
  simp [blockCharge, Fin.sum_univ_succ]
  ring
end Erdos1017.TwoAtomCountGate
end
end
-- SelectedTwoAtomChargeBox
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
namespace CappedModel
theorem exists_finite_block_fullStationaryClass_of_full_scalar_optimum
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < objective W)
    (label : Ω → ι) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i}))
    (G : ι → ι → Bool) (hGsym : ∀ i j, G i j = G j i) (y₀ y₁ : ι → ι → ℝ)
    (hentry : ∀ᵐ p ∂μ.prod μ,
      W.moment CappedColor.adjacency p =
        (if G (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = y₀ (label p.1) (label p.2))
    (h₁sym : ∀ i j, y₁ i j = y₁ j i)
    (h₁zero : ∀ i j, G i j = false → y₁ i j = 0)
    (h₁full : ∀ n, FiniteArity.FeasibleOrder μ
      (fun a b => G (label a) (label b)) (fun a b => y₁ (label a) (label b)) n)
    (h₁cost : FiniteCappedSamplingCost.physicalObjective μ
      (fun a b => y₁ (label a) (label b)) = objective W) :
    ∃ (V : Model Ω μ) (m : ℝ), FullStationaryClass (density W) (objective W) V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if G (label p.1) (label p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p = y₁ (label p.1) (label p.2)) ∧
      (∀ p, ∀ᵐ z ∂V.kernel p,
        CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z) ∧
      FullStrictGapStructure V m (2 * (objective W - m * density W)) := by
  have hbox := finite_block_charges_mem_Ioc_of_full_scalar_optimum W hW hopt hphysical
    hd hgap label hlabel hpositive G hGsym y₀ y₁ hentry h₁sym h₁zero h₁full h₁cost
  have hbox' : ∀ i j, y₁ i j ∈ Icc (-3 : ℝ) 1 := by
    intro i j
    cases hij : G i j
    · rw [h₁zero i j hij]
      norm_num
    · exact ⟨(hbox i j hij).1.le, (hbox i j hij).2⟩
  obtain ⟨V, hV, hmom, hdV, hcV, hdet⟩ := exists_boxed_finite_block_model
    label hlabel G hGsym y₁ h₁sym h₁zero hbox' h₁full
  have hdW : density W = FiniteCappedSamplingCost.physicalDensity μ
      (fun a b => G (label a) (label b)) := by
    unfold density FiniteCappedSamplingCost.physicalDensity
    congr 1
    exact integral_congr_ae (hentry.mono (fun _ h => h.1))
  have hdVW : density V = density W := hdV.trans hdW.symm
  have hcVW : objective V = objective W := hcV.trans h₁cost
  have hoptV : objective V = FractionalGraph.densityLimit (density V) := by
    rw [hcVW, hdVW]
    exact hopt
  have hdV' : density V ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdVW ▸ hd
  have hgapV : benchmark (density V) < objective V := by
    rw [hdVW, hcVW]
    exact hgap
  obtain ⟨m, hm⟩ := exists_same_model_fullStationaryClass V hV hoptV hdet hdV' hgapV
  have hm' : FullStationaryClass (density W) (objective W) V m := by
    rwa [hdVW, hcVW] at hm
  exact ⟨V, m, hm', hmom, hdet, hm'.strict_gap_structure hd hgap⟩
end CappedModel
namespace TwoAtomCountGate
open CappedModel
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem block_objective_le_full_optimum (W : Model Ω μ)
    (hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W))
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hgraph : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if blockAdjacency (label p.1) (label p.2) = true then 1 else 0)
    (x : Coefficients) (hx : x ∈ feasible) :
    objective (μ.real (label ⁻¹' {0})) (μ.real (label ⁻¹' {1}))
      (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3})) x ≤ CappedModel.objective W := by
  have hpair : Measurable (fun p : Ω × Ω => (label p.1, label p.2)) :=
    (hlabel.comp measurable_fst).prodMk (hlabel.comp measurable_snd)
  have hG : Measurable (fun p : Ω × Ω => blockAdjacency (label p.1) (label p.2)) :=
    (measurable_of_countable (Function.uncurry blockAdjacency)).comp hpair
  have hy : Measurable (fun p : Ω × Ω => blockCharge x (label p.1) (label p.2)) :=
    (measurable_of_countable (Function.uncurry (blockCharge x))).comp hpair
  obtain ⟨hGsym, hysym, hyzero⟩ := block_charge_properties x
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun ij : Fin 4 × Fin 4 => ‖blockCharge x ij.1 ij.2‖)).bddAbove
  have hbound :=
    FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
      (fun a b => blockAdjacency (label a) (label b)) (fun a b => hGsym _ _) hG
      (fun a b => blockCharge x (label a) (label b)) hy B
      (fun p => hB ⟨(label p.1, label p.2), rfl⟩)
      (Eventually.of_forall (fun p => hysym (label p.1) (label p.2)))
      (Eventually.of_forall (fun p hp => hyzero (label p.1) (label p.2) hp))
      (block_full_scalar_tests x hx μ label)
  have hdW : density W = FiniteCappedSamplingCost.physicalDensity μ
      (fun a b => blockAdjacency (label a) (label b)) := by
    unfold density FiniteCappedSamplingCost.physicalDensity
    congr 1
    exact integral_congr_ae hgraph
  rw [← hdW, ← hopt] at hbound
  exact (block_physicalObjective label hlabel x).symm.trans_le hbound
theorem active_block_charges_mem_Ioc (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < CappedModel.objective W)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y₀ : Fin 4 → Fin 4 → ℝ)
    (hentry : ∀ᵐ p ∂μ.prod μ,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = y₀ (label p.1) (label p.2))
    (x : Coefficients) (hx : x ∈ feasible)
    (hcost : objective (μ.real (label ⁻¹' {0})) (μ.real (label ⁻¹' {1}))
      (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3})) x = CappedModel.objective W) :
    ∀ i j, blockAdjacency i j = true → blockCharge x i j ∈ Ioc (-3 : ℝ) 1 := by
  obtain ⟨hGsym, hysym, hyzero⟩ := block_charge_properties x
  apply finite_block_charges_mem_Ioc_of_full_scalar_optimum W hW hopt hphysical hd hgap
    label hlabel hpositive blockAdjacency hGsym y₀ (blockCharge x) hentry hysym hyzero
    (block_full_scalar_tests x hx μ label)
  exact (block_physicalObjective label hlabel x).trans hcost
theorem exists_active_block_fullStationaryClass (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < CappedModel.objective W)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y₀ : Fin 4 → Fin 4 → ℝ)
    (hentry : ∀ᵐ p ∂μ.prod μ,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = y₀ (label p.1) (label p.2))
    (x : Coefficients) (hx : x ∈ feasible)
    (hcost : objective (μ.real (label ⁻¹' {0})) (μ.real (label ⁻¹' {1}))
      (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3})) x = CappedModel.objective W) :
    ∃ (V : Model Ω μ) (m : ℝ),
      FullStationaryClass (density W) (CappedModel.objective W) V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) ∧
      (∀ p, ∀ᵐ z ∂V.kernel p,
        CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z) ∧
      FullStrictGapStructure V m (2 * (CappedModel.objective W - m * density W)) := by
  obtain ⟨hGsym, hysym, hyzero⟩ := block_charge_properties x
  apply exists_finite_block_fullStationaryClass_of_full_scalar_optimum W hW hopt hphysical
    hd hgap label hlabel hpositive blockAdjacency hGsym y₀ (blockCharge x) hentry hysym hyzero
    (block_full_scalar_tests x hx μ label)
  exact (block_physicalObjective label hlabel x).trans hcost
end TwoAtomCountGate
end Erdos1017
end
end
-- SelectedCoveredTwoNeighborChargeBox
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CoveredTwoExteriorNeighbor
open CappedModel VertexClassification
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem block_objective_le_full_optimum (W : Model Ω μ)
    (hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W))
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hgraph : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if blockAdjacency (label p.1) (label p.2) = true then 1 else 0)
    (x : Coefficients) (hx : x ∈ feasible) :
    CoveredTwoExteriorNeighbor.objective (μ.real (label ⁻¹' {0}))
      (μ.real (label ⁻¹' {1})) (μ.real (label ⁻¹' {2}))
      (μ.real (label ⁻¹' {3})) (μ.real (label ⁻¹' {4})) x ≤
        CappedModel.objective W - μ.real (label ⁻¹' {0}) * μ.real (label ⁻¹' {1}) := by
  have hpair : Measurable (fun p : Ω × Ω => (label p.1, label p.2)) :=
    (hlabel.comp measurable_fst).prodMk (hlabel.comp measurable_snd)
  have hG : Measurable (fun p : Ω × Ω => blockAdjacency (label p.1) (label p.2)) :=
    (measurable_of_countable (Function.uncurry blockAdjacency)).comp hpair
  have hy : Measurable (fun p : Ω × Ω => blockCharge x (label p.1) (label p.2)) :=
    (measurable_of_countable (Function.uncurry (blockCharge x))).comp hpair
  obtain ⟨hGsym, hysym, hyzero⟩ := block_properties x
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun ij : Fin 5 × Fin 5 => ‖blockCharge x ij.1 ij.2‖)).bddAbove
  have hbound :=
    FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
      (fun a b => blockAdjacency (label a) (label b)) (fun a b => hGsym _ _) hG
      (fun a b => blockCharge x (label a) (label b)) hy B
      (fun p => hB ⟨(label p.1, label p.2), rfl⟩)
      (Eventually.of_forall (fun p => hysym (label p.1) (label p.2)))
      (Eventually.of_forall (fun p hp => hyzero (label p.1) (label p.2) hp))
      (block_full_scalar_tests x hx μ label)
  have hdW : density W = FiniteCappedSamplingCost.physicalDensity μ
      (fun a b => blockAdjacency (label a) (label b)) := by
    unfold density FiniteCappedSamplingCost.physicalDensity
    congr 1
    exact integral_congr_ae hgraph
  rw [← hdW, ← hopt] at hbound
  have hc := block_physicalObjective (μ := μ) label hlabel x
  rw [hc] at hbound
  linarith only [hbound]
theorem active_block_charges_mem_Ioc (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < CappedModel.objective W)
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y₀ : Fin 5 → Fin 5 → ℝ)
    (hentry : ∀ᵐ p ∂μ.prod μ,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = y₀ (label p.1) (label p.2))
    (x : Coefficients) (hx : x ∈ feasible)
    (hcost : CoveredTwoExteriorNeighbor.objective (μ.real (label ⁻¹' {0}))
      (μ.real (label ⁻¹' {1})) (μ.real (label ⁻¹' {2}))
      (μ.real (label ⁻¹' {3})) (μ.real (label ⁻¹' {4})) x =
        CappedModel.objective W - μ.real (label ⁻¹' {0}) * μ.real (label ⁻¹' {1})) :
    ∀ i j, blockAdjacency i j = true → blockCharge x i j ∈ Ioc (-3 : ℝ) 1 := by
  obtain ⟨hGsym, hysym, hyzero⟩ := block_properties x
  apply finite_block_charges_mem_Ioc_of_full_scalar_optimum W hW hopt hphysical hd hgap
    label hlabel hpositive blockAdjacency hGsym y₀ (blockCharge x) hentry hysym hyzero
    (block_full_scalar_tests x hx μ label)
  have hc := block_physicalObjective (μ := μ) label hlabel x
  exact hc.trans (by linarith only [hcost])
theorem exists_active_block_fullStationaryClass (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < CappedModel.objective W)
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y₀ : Fin 5 → Fin 5 → ℝ)
    (hentry : ∀ᵐ p ∂μ.prod μ,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = y₀ (label p.1) (label p.2))
    (x : Coefficients) (hx : x ∈ feasible)
    (hcost : CoveredTwoExteriorNeighbor.objective (μ.real (label ⁻¹' {0}))
      (μ.real (label ⁻¹' {1})) (μ.real (label ⁻¹' {2}))
      (μ.real (label ⁻¹' {3})) (μ.real (label ⁻¹' {4})) x =
        CappedModel.objective W - μ.real (label ⁻¹' {0}) * μ.real (label ⁻¹' {1})) :
    ∃ (V : Model Ω μ) (m : ℝ),
      FullStationaryClass (density W) (CappedModel.objective W) V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) ∧
      (∀ p, ∀ᵐ z ∂V.kernel p,
        CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z) ∧
      FullStrictGapStructure V m (2 * (CappedModel.objective W - m * density W)) := by
  obtain ⟨hGsym, hysym, hyzero⟩ := block_properties x
  apply exists_finite_block_fullStationaryClass_of_full_scalar_optimum W hW hopt hphysical
    hd hgap label hlabel hpositive blockAdjacency hGsym y₀ (blockCharge x) hentry hysym hyzero
    (block_full_scalar_tests x hx μ label)
  have hc := block_physicalObjective (μ := μ) label hlabel x
  exact hc.trans (by linarith only [hcost])
end Erdos1017.CoveredTwoExteriorNeighbor
end
end
