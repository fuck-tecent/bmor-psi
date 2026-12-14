import Conjectures.Erdos.P1017.Part027

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CompletedAtomicRelationFlow
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.MissingFlow.CompletedAtomicRelation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
def diffuseRelation (Z : Set (Ω × Ω)) (I : ℕ → Set Ω) : Set (Ω × Ω) :=
  Z ∩ ((⋃ i, I i)ᶜ ×ˢ univ)
def density (μ : Measure Ω) (H : Set Ω) (Z : Set (Ω × Ω)) (I : ℕ → Set Ω)
    (q : ℕ → Lp ℝ 2 (μ.restrict H)) : Ω × Ω → ℝ :=
  RestrictedAtomicAssignment.density μ H I q + normalizedDensity μ (diffuseRelation Z I)
variable {H : Set Ω} {Z : Set (Ω × Ω)} {I : ℕ → Set Ω}
  {q : ℕ → Lp ℝ 2 (μ.restrict H)}
private theorem measurableSet_diffuseRelation (hZ : MeasurableSet Z)
    (hI : ∀ i, MeasurableSet (I i)) : MeasurableSet (diffuseRelation Z I) :=
  hZ.inter ((MeasurableSet.iUnion hI).compl.prod MeasurableSet.univ)
omit [IsFiniteMeasure μ] in
private theorem diffuse_columnMass (y : Ω) :
    columnMass μ (diffuseRelation Z I) y =
      NormalizedAtomicFractions.remainderSectionMass μ Z I y := by
  unfold columnMass NormalizedAtomicFractions.remainderSectionMass diffuseRelation
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
  exact and_comm
private theorem diffuse_positiveSources_subset :
    positiveSources μ (diffuseRelation Z I) ⊆ positiveSources μ Z := by
  intro y hy
  have hle : columnMass μ (diffuseRelation Z I) y ≤ columnMass μ Z y :=
    measureReal_mono (fun _ hx => hx.1)
  change 0 < columnMass μ (diffuseRelation Z I) y at hy
  exact lt_of_lt_of_le hy hle
omit [IsFiniteMeasure μ] in
private theorem coordinate_nonneg
    (hq : ReverseAssignment.Feasible (NormalizedAtomicFractions.allowed μ Z I)
      (NormalizedAtomicFractions.remainderSectionMass μ Z I) q) (i : ℕ) :
    ∀ᵐ x ∂μ.restrict H, 0 ≤ q i x :=
  (hq.box i).mono (fun _ hx => hx.1)
private theorem receipt_summable
    (hq : ReverseAssignment.Feasible (NormalizedAtomicFractions.allowed μ Z I)
      (NormalizedAtomicFractions.remainderSectionMass μ Z I) q) :
    Summable (fun i => ∫ x, q i x ∂μ.restrict H) := by
  have hs := hq.mass_summable (a := fun _ => 0) (fun _ => le_rfl) summable_zero
  change Summable (fun i => (0 : ℝ) + ∫ x, q i x ∂μ.restrict H) at hs
  simpa only [zero_add] using hs
private theorem inactive_coordinate
    (hq : ReverseAssignment.Feasible (NormalizedAtomicFractions.allowed μ Z I)
      (NormalizedAtomicFractions.remainderSectionMass μ Z I) q)
    (i : ℕ) (hi : μ (I i) = 0) : (q i : Ω → ℝ) =ᵐ[μ.restrict H] 0 := by
  have hnot (y : Ω) : y ∉ NormalizedAtomicFractions.allowed μ Z I i := by
    have hle : NormalizedAtomicFractions.atomSectionMass μ Z I i y ≤ μ.real (I i) :=
      measureReal_mono inter_subset_left
    have hzero : μ.real (I i) = 0 := by simp only [measureReal_def, hi, ENNReal.toReal_zero]
    exact not_lt_of_ge (hzero ▸ hle)
  filter_upwards [hq.support i] with y hy
  exact hy (hnot y)
private theorem atomic_properties (hH : MeasurableSet H)
    (hI : ∀ i, MeasurableSet (I i))
    (hq : ReverseAssignment.Feasible (NormalizedAtomicFractions.allowed μ Z I)
      (NormalizedAtomicFractions.remainderSectionMass μ Z I) q) :
    (∀ i, Integrable (RestrictedAtomicAssignment.liftFraction H q i) μ ∧
      (∀ᵐ x ∂μ, 0 ≤ RestrictedAtomicAssignment.liftFraction H q i x) ∧
      (∫ x, RestrictedAtomicAssignment.liftFraction H q i x ∂μ) =
        (∫ x, q i x ∂μ.restrict H) ∧
      (μ (I i) = 0 → RestrictedAtomicAssignment.liftFraction H q i =ᵐ[μ] 0)) ∧
      Integrable (RestrictedAtomicAssignment.density μ H I q) (μ.prod μ) ∧
      (∀ᵐ p ∂μ.prod μ, 0 ≤ RestrictedAtomicAssignment.density μ H I q p) ∧
      (∫ p, RestrictedAtomicAssignment.density μ H I q p ∂μ.prod μ) =
        ∑' i, ∫ x, q i x ∂μ.restrict H :=
  RestrictedAtomicAssignment.lift_assignment_properties H hH I hI q
    (coordinate_nonneg hq) (inactive_coordinate hq) (receipt_summable hq)
theorem integrable_nonnegative (hZ : MeasurableSet Z) (hH : MeasurableSet H)
    (hI : ∀ i, MeasurableSet (I i))
    (hq : ReverseAssignment.Feasible (NormalizedAtomicFractions.allowed μ Z I)
      (NormalizedAtomicFractions.remainderSectionMass μ Z I) q) :
    Integrable (density μ H Z I q) (μ.prod μ) ∧
      ∀ᵐ p ∂μ.prod μ, 0 ≤ density μ H Z I q p := by
  have ha := atomic_properties hH hI hq
  have hd := integrable_normalizedDensity (μ := μ) _ (measurableSet_diffuseRelation hZ hI)
  refine ⟨ha.2.1.add hd, ?_⟩
  filter_upwards [ha.2.2.1] with p hp
  exact add_nonneg hp (normalizedDensity_nonneg _ p)
theorem supply_density (hZ : MeasurableSet Z) (hH : MeasurableSet H)
    (hI : ∀ i, MeasurableSet (I i))
    (hsources : ∀ᵐ y ∂μ, y ∈ positiveSources μ Z ↔ y ∈ H)
    (hq : ReverseAssignment.Feasible (NormalizedAtomicFractions.allowed μ Z I)
      (NormalizedAtomicFractions.remainderSectionMass μ Z I) q)
    (hfull : ∀ᵐ y ∂μ.restrict H,
      NormalizedAtomicFractions.remainderSectionMass μ Z I y = 0 →
        HasSum (fun i => q i y) 1)
    (hzeroDiffuse : ∀ᵐ y ∂μ.restrict H,
      NormalizedAtomicFractions.remainderSectionMass μ Z I y ≠ 0 → ∀ i, q i y = 0) :
    supply μ (density μ H Z I q) =ᵐ[μ] H.indicator (fun _ => 1) ∧
      (∫ p, density μ H Z I q p ∂μ.prod μ) = μ.real H := by
  let δ := NormalizedAtomicFractions.remainderSectionMass μ Z I
  have hsource : ∀ᵐ y ∂μ.restrict H,
      HasSum (fun i => q i y) ({y | δ y = 0}.indicator (fun _ => 1) y) := by
    filter_upwards [hfull, hzeroDiffuse] with y hf hz
    by_cases hy : δ y = 0
    · simpa only [indicator_of_mem (show y ∈ {y | δ y = 0} from hy)] using hf hy
    · rw [indicator_of_notMem (show y ∉ {y | δ y = 0} from hy)]
      convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0) using 1
      funext i
      exact hz hy i
  have ha := RestrictedAtomicAssignment.hasSum_supply H hH I hI q
    (coordinate_nonneg hq) (inactive_coordinate hq) (receipt_summable hq) _ hsource
  have hZd := measurableSet_diffuseRelation hZ hI
  have hia := (atomic_properties hH hI hq).2.1
  have hid := integrable_normalizedDensity (μ := μ) _ hZd
  have hs : supply μ (density μ H Z I q) =ᵐ[μ] H.indicator (fun _ => 1) := by
    filter_upwards [ha, hia.prod_left_ae, hid.prod_left_ae, hsources] with y hy hiy hdy hH
    change (∫ x, RestrictedAtomicAssignment.density μ H I q (x, y) +
      normalizedDensity μ (diffuseRelation Z I) (x, y) ∂μ) = _
    rw [integral_add hiy hdy]
    change supply μ (RestrictedAtomicAssignment.density μ H I q) y +
      supply μ (normalizedDensity μ (diffuseRelation Z I)) y = _
    rw [hy.2, supply_normalizedDensity _ hZd]
    by_cases hz : δ y = 0
    · have hn : y ∉ positiveSources μ (diffuseRelation Z I) := by
        change ¬ 0 < columnMass μ (diffuseRelation Z I) y
        rw [diffuse_columnMass]
        exact not_lt_of_ge (le_of_eq hz)
      by_cases hyH : y ∈ H
      · simp only [indicator_of_mem hyH,
          indicator_of_mem (show y ∈ {y | δ y = 0} from hz),
          indicator_of_notMem hn, add_zero]
      · simp only [indicator_of_notMem hyH, indicator_of_notMem hn, add_zero]
    · have hp : y ∈ positiveSources μ (diffuseRelation Z I) := by
        change 0 < columnMass μ (diffuseRelation Z I) y
        rw [diffuse_columnMass]
        exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
      have hyH : y ∈ H := hH.mp (diffuse_positiveSources_subset hp)
      simp only [indicator_of_notMem (show y ∉ {y | δ y = 0} from hz),
        indicator_of_mem hp, indicator_of_mem hyH, zero_add]
  refine ⟨hs, ?_⟩
  rw [← (integral_marginals (integrable_nonnegative hZ hH hI hq).1).2,
    integral_congr_ae hs, integral_indicator hH, setIntegral_const]
  simp
theorem direction_properties (hZ : MeasurableSet Z) (hH : MeasurableSet H)
    (hI : ∀ i, MeasurableSet (I i))
    (hsources : ∀ᵐ y ∂μ, y ∈ positiveSources μ Z ↔ y ∈ H)
    (hq : ReverseAssignment.Feasible (NormalizedAtomicFractions.allowed μ Z I)
      (NormalizedAtomicFractions.remainderSectionMass μ Z I) q)
    (hfull : ∀ᵐ y ∂μ.restrict H,
      NormalizedAtomicFractions.remainderSectionMass μ Z I y = 0 →
        HasSum (fun i => q i y) 1)
    (hzeroDiffuse : ∀ᵐ y ∂μ.restrict H,
      NormalizedAtomicFractions.remainderSectionMass μ Z I y ≠ 0 → ∀ i, q i y = 0) :
    Integrable (direction μ (density μ H Z I q)) μ ∧
      (∫ x, direction μ (density μ H Z I q) x ∂μ) = 0 ∧
      ∀ᵐ x ∂μ, -1 ≤ direction μ (density μ H Z I q) x := by
  have hi := integrable_nonnegative hZ hH hI hq
  refine ⟨integrable_direction hi.1, integral_direction hi.1, direction_ge_neg_one hi.2 ?_⟩
  filter_upwards [(supply_density hZ hH hI hsources hq hfull hzeroDiffuse).1] with x hx
  rw [hx]
  by_cases hmem : x ∈ H
  · simp only [indicator_of_mem hmem, le_refl]
  · simp only [indicator_of_notMem hmem, zero_le_one]
theorem supported_density (hH : MeasurableSet H)
    (hq : ReverseAssignment.Feasible (NormalizedAtomicFractions.allowed μ Z I)
      (NormalizedAtomicFractions.remainderSectionMass μ Z I) q)
    (hrect : ∀ i, ∀ᵐ p ∂μ.prod μ, p.1 ∈ I i →
      p.2 ∈ H ∩ NormalizedAtomicFractions.allowed μ Z I i → p ∈ Z) :
    ∀ᵐ p ∂μ.prod μ, p ∉ Z → density μ H Z I q p = 0 := by
  have ha := RestrictedAtomicAssignment.supported_density H hH I
    (NormalizedAtomicFractions.allowed μ Z I) q Z hq.support hrect
  filter_upwards [ha] with p hp hnot
  have hd : p ∉ diffuseRelation Z I := fun h => hnot h.1
  change RestrictedAtomicAssignment.density μ H I q p +
    normalizedDensity μ (diffuseRelation Z I) p = 0
  rw [hp hnot, normalizedDensity_eq_zero_of_notMem _ p hd, add_zero]
private theorem endpoint_mass_of_supply {Q : Ω × Ω → ℝ} (hH : MeasurableSet H)
    (hQ : Integrable Q (μ.prod μ))
    (hs : supply μ Q =ᵐ[μ] H.indicator (fun _ => 1)) (A : Set Ω) :
    (∫ x in A, (1 + direction μ Q x) ∂μ) =
      μ.real (A \ H) + ∫ x in A, receipt μ Q x ∂μ := by
  have heq : (fun x => 1 + direction μ Q x) =ᵐ[μ.restrict A]
      (fun x => Hᶜ.indicator (fun _ => (1 : ℝ)) x + receipt μ Q x) := by
    filter_upwards [ae_restrict_of_ae hs] with x hx
    by_cases hmem : x ∈ H
    · simp only [direction, hx, indicator_of_mem hmem,
        indicator_of_notMem (show x ∉ Hᶜ from not_not.mpr hmem)]
      ring
    · simp only [direction, hx, indicator_of_notMem hmem,
        indicator_of_mem (show x ∈ Hᶜ from hmem), sub_zero]
  rw [integral_congr_ae heq,
    integral_add ((integrable_const (1 : ℝ)).indicator hH.compl)
      (integrable_marginals hQ).1.integrableOn,
    setIntegral_indicator hH.compl, setIntegral_const]
  simp only [sdiff_eq, smul_eq_mul, mul_one]
theorem endpoint_mass_on_atom (hZ : MeasurableSet Z) (hH : MeasurableSet H)
    (hI : ∀ i, MeasurableSet (I i))
    (hsources : ∀ᵐ y ∂μ, y ∈ positiveSources μ Z ↔ y ∈ H)
    (hq : ReverseAssignment.Feasible (NormalizedAtomicFractions.allowed μ Z I)
      (NormalizedAtomicFractions.remainderSectionMass μ Z I) q)
    (hfull : ∀ᵐ y ∂μ.restrict H,
      NormalizedAtomicFractions.remainderSectionMass μ Z I y = 0 →
        HasSum (fun i => q i y) 1)
    (hzeroDiffuse : ∀ᵐ y ∂μ.restrict H,
      NormalizedAtomicFractions.remainderSectionMass μ Z I y ≠ 0 → ∀ i, q i y = 0)
    (hdisjoint : Pairwise (fun j k => Disjoint (I j) (I k))) (i : ℕ) :
    (∫ x in I i, (1 + direction μ (density μ H Z I q) x) ∂μ) =
      μ.real (I i \ H) + ∫ x, q i x ∂μ.restrict H := by
  have ha := atomic_properties hH hI hq
  have hd := integrable_normalizedDensity (μ := μ) _ (measurableSet_diffuseRelation hZ hI)
  have hr : receipt μ (density μ H Z I q) =ᵐ[μ]
      (fun x => receipt μ (RestrictedAtomicAssignment.density μ H I q) x +
        receipt μ (normalizedDensity μ (diffuseRelation Z I)) x) := by
    filter_upwards [ha.2.1.prod_right_ae, hd.prod_right_ae] with x hax hdx
    exact integral_add hax hdx
  have hdiff (x : Ω) (hx : x ∈ I i) :
      receipt μ (normalizedDensity μ (diffuseRelation Z I)) x = 0 :=
    receipt_normalizedDensity_eq_zero (diffuseRelation Z I) (⋃ j, I j)ᶜ
      (fun _ hp => hp.2.1) x (fun hxR => hxR (mem_iUnion.mpr ⟨i, hx⟩))
  have heq : receipt μ (density μ H Z I q) =ᵐ[μ.restrict (I i)]
      receipt μ (RestrictedAtomicAssignment.density μ H I q) := by
    filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem (hI i)] with x hx hxi
    rw [hx, hdiff x hxi, add_zero]
  rw [endpoint_mass_of_supply hH (integrable_nonnegative hZ hH hI hq).1
    (supply_density hZ hH hI hsources hq hfull hzeroDiffuse).1,
    integral_congr_ae heq]
  change μ.real (I i \ H) +
    (∫ x in I i, receipt μ (AtomicAssignment.density μ I
      (RestrictedAtomicAssignment.liftFraction H q)) x ∂μ) = _
  rw [AtomicAssignment.receipt_mass I hI _ hdisjoint i (ha.1 i).2.2.2,
    (ha.1 i).2.2.1]
end Erdos1017.MissingFlow.CompletedAtomicRelation
end
end
-- SelectedReverseRealization
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
namespace ReverseAssignmentData
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem label_code (A : S.ReverseAssignmentData) (i : ℕ) (r : S.I)
    (hi : A.label i = some r) : A.code r = i := by
  have hr := A.label_eligible i r hi
  have hc : A.label (A.code r) = some r := by
    rw [A.hlabel]
    exact S.reverseAtomLabel_eq_some A.code r hr
  exact (A.label_unique i (A.code r) r hi hc).symm
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem label_at_code (A : S.ReverseAssignmentData) (r : S.I)
    (hr : r ∈ S.eligibleReverseAtom) : A.label (A.code r) = some r := by
  rw [A.hlabel]
  exact S.reverseAtomLabel_eq_some A.code r hr
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem allowed_eq_empty_of_label_none (A : S.ReverseAssignmentData)
    (i : ℕ) (hi : A.label i = none) : A.allowed i = ∅ := by
  rw [A.hallowed]
  simp only [reverseAllowed, hi]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem inactive_coordinate_zero (A : S.ReverseAssignmentData)
    (f : ℕ → Lp ℝ 2 (μ.restrict S.H)) (hf : ReverseAssignment.Feasible A.allowed A.δ f)
    (i : ℕ) (hi : A.label i = none) : (f i : Ω → ℝ) =ᵐ[μ.restrict S.H] 0 := by
  filter_upwards [hf.support i] with x hx
  exact hx (by rw [A.allowed_eq_empty_of_label_none i hi]; exact notMem_empty x)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem inactive_mass_zero (A : S.ReverseAssignmentData)
    (f : ℕ → Lp ℝ 2 (μ.restrict S.H)) (hf : ReverseAssignment.Feasible A.allowed A.δ f)
    (i : ℕ) (hi : A.label i = none) : ReverseAssignment.mass A.a f i = 0 := by
  rw [ReverseAssignment.mass, integral_congr_ae (A.inactive_coordinate_zero f hf i hi)]
  rw [A.ha]
  simp only [reverseAtomMass, hi, Pi.zero_apply, integral_zero, add_zero]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem original_mass_eq_retained_cell (A : S.ReverseAssignmentData) (i : ℕ) :
    A.a i = μ.real (S.reverseAllAtomFiber A.code i \ S.H) := by
  by_cases hi : ∃ r : S.I, A.code r = i
  · obtain ⟨r, hr⟩ := hi
    rw [← hr, S.reverseAllAtomFiber_code]
    by_cases hel : r ∈ S.eligibleReverseAtom
    · have hl := A.label_at_code r hel
      rw [A.ha]
      simp only [reverseAtomMass, hl]
      apply congrArg ENNReal.toReal
      apply measure_congr
      have hnot := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hel
      filter_upwards [hnot] with x hx
      exact ⟨fun h => ⟨h, hx h⟩, And.left⟩
    · have hl : A.label (A.code r) = none := by
        rw [A.hlabel]
        exact S.reverseAtomLabel_eq_none_of_not_eligible A.code r hel
      rw [A.ha]
      simp only [reverseAtomMass, hl]
      have hHigh := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp
        (S.ae_high_of_not_eligibleReverseAtom r hel)
      have hz : μ ({x | S.ρ x = r.val} \ S.H) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hHigh] with x hx hmem
        exact hmem.2 (hx hmem.1)
      exact (congrArg ENNReal.toReal hz).symm
  · have hl : A.label i = none := by
      rw [A.hlabel]
      exact S.reverseAtomLabel_eq_none_of_hole A.code i hi
    rw [A.ha]
    simp only [reverseAtomMass, hl]
    simp [reverseAllAtomFiber, hi]
theorem ae_allowed_iff_raw_cell_mass_pos (A : S.ReverseAssignmentData)
    {d c : ℝ} (hW : FullStationaryClass d c W m) (i : ℕ) :
    ∀ᵐ x ∂μ.restrict S.H,
      x ∈ A.allowed i ↔ 0 < S.reverseCellMass A.code i x := by
  rw [A.hallowed, A.hlabel]
  exact S.ae_reverseAllowed_iff_cellMass_pos hW A.code i
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem all_cells_complement (A : S.ReverseAssignmentData) :
    (⋃ i, S.reverseAllAtomFiber A.code i)ᶜ = S.D := by
  rw [S.reverseAllAtomFiber_union]
  exact S.hDeq.symm
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_raw_diffuse_mass_eq (A : S.ReverseAssignmentData) :
    ∀ᵐ x ∂μ.restrict S.H,
      μ.real {y | y ∈ (⋃ i, S.reverseAllAtomFiber A.code i)ᶜ ∧
        (y, x) ∈ S.reverseAssignmentRelation} = A.δ x := by
  rw [A.all_cells_complement, A.hδ]
  exact S.ae_reverseRawDiffuse_eq_reverseDiffuseSupply
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_raw_remainder_eq (A : S.ReverseAssignmentData) :
    MissingFlow.NormalizedAtomicFractions.remainderSectionMass μ S.reverseAssignmentRelation
      (S.reverseAllAtomFiber A.code) =ᵐ[μ.restrict S.H] A.δ := by
  filter_upwards [A.ae_raw_diffuse_mass_eq] with x hx
  simpa only [MissingFlow.NormalizedAtomicFractions.remainderSectionMass,
    Set.inter_def, Set.mem_ofPred_eq] using hx
theorem raw_feasible (A : S.ReverseAssignmentData) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (f : ℕ → Lp ℝ 2 (μ.restrict S.H)) (hf : ReverseAssignment.Feasible A.allowed A.δ f) :
    ReverseAssignment.Feasible
      (MissingFlow.NormalizedAtomicFractions.allowed μ S.reverseAssignmentRelation
        (S.reverseAllAtomFiber A.code))
      (MissingFlow.NormalizedAtomicFractions.remainderSectionMass μ S.reverseAssignmentRelation
        (S.reverseAllAtomFiber A.code)) f := by
  have hallowed : ∀ i, ∀ᵐ x ∂μ.restrict S.H,
      x ∈ MissingFlow.NormalizedAtomicFractions.allowed μ S.reverseAssignmentRelation
        (S.reverseAllAtomFiber A.code) i ↔ x ∈ A.allowed i := by
    intro i
    filter_upwards [A.ae_allowed_iff_raw_cell_mass_pos hW i] with x hx
    simpa only [MissingFlow.NormalizedAtomicFractions.allowed,
      MissingFlow.NormalizedAtomicFractions.atomSectionMass, reverseCellMass,
      Set.inter_def, Set.mem_ofPred_eq] using hx.symm
  have hδ : ∀ᵐ x ∂μ.restrict S.H,
      MissingFlow.NormalizedAtomicFractions.remainderSectionMass μ S.reverseAssignmentRelation
        (S.reverseAllAtomFiber A.code) x = 0 ↔ A.δ x = 0 :=
    A.ae_raw_remainder_eq.mono (fun _ hx => by rw [hx])
  exact (ReverseAssignment.feasible_congr hallowed hδ).mpr hf
theorem raw_cell_rectangle (A : S.ReverseAssignmentData) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (i : ℕ) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.reverseAllAtomFiber A.code i →
      p.2 ∈ S.H ∩ MissingFlow.NormalizedAtomicFractions.allowed μ S.reverseAssignmentRelation
        (S.reverseAllAtomFiber A.code) i → p ∈ S.reverseAssignmentRelation := by
  have hallowed : ∀ᵐ x ∂μ, x ∈ S.H →
      (x ∈ A.allowed i ↔ 0 < S.reverseCellMass A.code i x) :=
    (ae_restrict_iff' S.hpartition.1).mp (A.ae_allowed_iff_raw_cell_mass_pos hW i)
  cases hi : A.label i with
  | none =>
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hallowed] with p hp _ hy
    have hypos : 0 < S.reverseCellMass A.code i p.2 := hy.2
    have hmem := (hp hy.1).mpr hypos
    rw [A.allowed_eq_empty_of_label_none i hi] at hmem
    exact False.elim (notMem_empty _ hmem)
  | some r =>
    have hcell : S.reverseAllAtomFiber A.code i = {x | S.ρ x = r.val} := by
      rw [← A.label_code i r hi, S.reverseAllAtomFiber_code]
    have hall : A.allowed i = KernelOperator.wholeFiberMissingSet S.ρ r.val := by
      rw [A.hallowed]
      simp only [reverseAllowed, hi]
    filter_upwards [S.ae_reverse_fiber_relation_iff_missing r.val r.property
      (hW.moment_mem.mono (fun _ hp => hp.1)),
      Measure.quasiMeasurePreserving_snd.ae hallowed] with p hp ha hx hy
    have hxr : S.ρ p.1 = r.val := by simpa only [hcell, mem_ofPred_eq] using hx
    have hmem : p.2 ∈ A.allowed i := (ha hy.1).mpr hy.2
    exact (hp hxr hy.1).mpr (hall ▸ hmem)
def completedFlow (A : S.ReverseAssignmentData)
    (f : ℕ → Lp ℝ 2 (μ.restrict S.H)) : Ω × Ω → ℝ :=
  MissingFlow.CompletedAtomicRelation.density μ S.H S.reverseAssignmentRelation
    (S.reverseAllAtomFiber A.code) f
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem raw_completion (A : S.ReverseAssignmentData)
    (f : ℕ → Lp ℝ 2 (μ.restrict S.H))
    (hfull : ∀ᵐ x ∂μ.restrict S.H, A.δ x = 0 → HasSum (fun i => f i x) 1)
    (hzero : ∀ᵐ x ∂μ.restrict S.H, A.δ x ≠ 0 → ∀ i, f i x = 0) :
    (∀ᵐ x ∂μ.restrict S.H,
      MissingFlow.NormalizedAtomicFractions.remainderSectionMass μ S.reverseAssignmentRelation
        (S.reverseAllAtomFiber A.code) x = 0 → HasSum (fun i => f i x) 1) ∧
      ∀ᵐ x ∂μ.restrict S.H,
        MissingFlow.NormalizedAtomicFractions.remainderSectionMass μ S.reverseAssignmentRelation
          (S.reverseAllAtomFiber A.code) x ≠ 0 → ∀ i, f i x = 0 := by
  constructor
  · filter_upwards [A.ae_raw_remainder_eq, hfull] with x hx hf hz
    exact hf (hx ▸ hz)
  · filter_upwards [A.ae_raw_remainder_eq, hzero] with x hx hf hn
    exact hf (fun hz => hn (hx.trans hz))
theorem completedFlow_isFullReverseFlow (A : S.ReverseAssignmentData)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (f : ℕ → Lp ℝ 2 (μ.restrict S.H)) (hf : ReverseAssignment.Feasible A.allowed A.δ f)
    (hfull : ∀ᵐ x ∂μ.restrict S.H, A.δ x = 0 → HasSum (fun i => f i x) 1)
    (hzero : ∀ᵐ x ∂μ.restrict S.H, A.δ x ≠ 0 → ∀ i, f i x = 0) :
    S.IsFullReverseFlow (A.completedFlow f) := by
  have hraw := A.raw_feasible hW f hf
  have hc := A.raw_completion f hfull hzero
  have hR : MeasurableSet S.reverseAssignmentRelation := S.measurable_oriented_relations.2
  have hsources : ∀ᵐ x ∂μ,
      x ∈ MissingFlow.positiveSources μ S.reverseAssignmentRelation ↔ x ∈ S.H :=
    Eventually.of_forall (fun x => by rw [S.reverseAssignment_positiveSources])
  have hprops := MissingFlow.CompletedAtomicRelation.integrable_nonnegative
    hR S.hpartition.1 (S.measurableSet_reverseAllAtomFiber A.code) hraw
  have hsupply := MissingFlow.CompletedAtomicRelation.supply_density hR S.hpartition.1
    (S.measurableSet_reverseAllAtomFiber A.code) hsources hraw hc.1 hc.2
  have hsupport := MissingFlow.CompletedAtomicRelation.supported_density S.hpartition.1
    hraw (A.raw_cell_rectangle hW)
  refine ⟨hprops.1, hprops.2, hsupply.1, ?_⟩
  filter_upwards [hsupport, S.hrelation] with p hp hr hne
  have hRmem : p ∈ S.reverseAssignmentRelation := by
    by_contra hn
    exact hne (hp hn)
  have hclass : p.1 ∈ S.L ∧ p.2 ∈ S.H := by
    rcases hr hRmem.1 with h | h
    · exact False.elim ((not_lt_of_ge h.2.2.le) hRmem.2)
    · exact ⟨h.2.1, h.1⟩
  exact ⟨hRmem.1, hclass⟩
theorem completedFlow_cell_mass (A : S.ReverseAssignmentData)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (f : ℕ → Lp ℝ 2 (μ.restrict S.H)) (hf : ReverseAssignment.Feasible A.allowed A.δ f)
    (hfull : ∀ᵐ x ∂μ.restrict S.H, A.δ x = 0 → HasSum (fun i => f i x) 1)
    (hzero : ∀ᵐ x ∂μ.restrict S.H, A.δ x ≠ 0 → ∀ i, f i x = 0) (i : ℕ) :
    (missingFlowEndpointLaw μ (A.completedFlow f)).real (S.reverseAllAtomFiber A.code i) =
      ReverseAssignment.mass A.a f i := by
  have hq := A.completedFlow_isFullReverseFlow hW f hf hfull hzero
  have hraw := A.raw_feasible hW f hf
  have hc := A.raw_completion f hfull hzero
  have hR : MeasurableSet S.reverseAssignmentRelation := S.measurable_oriented_relations.2
  have hsources : ∀ᵐ x ∂μ,
      x ∈ MissingFlow.positiveSources μ S.reverseAssignmentRelation ↔ x ∈ S.H :=
    Eventually.of_forall (fun x => by rw [S.reverseAssignment_positiveSources])
  rw [missingFlowEndpointLaw, weightedMeasure_real_set _
    (integrableTiltWeight_integrable _ (MissingFlow.integrable_direction hq.integrable) 1)
    (integrableTiltWeight_nonnegative _ (MissingFlow.direction_ge_neg_one hq.nonnegative hq.supply_le_one)
      1 ⟨by norm_num, le_rfl⟩) _ (S.measurableSet_reverseAllAtomFiber A.code i)]
  simp only [integrableTiltWeight, one_mul]
  rw [completedFlow, MissingFlow.CompletedAtomicRelation.endpoint_mass_on_atom hR S.hpartition.1
    (S.measurableSet_reverseAllAtomFiber A.code) hsources hraw hc.1 hc.2
    (S.reverseAllAtomFiber_pairwise A.code) i, ← A.original_mass_eq_retained_cell]
  rfl
theorem completedFlow_classMass (A : S.ReverseAssignmentData)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (f : ℕ → Lp ℝ 2 (μ.restrict S.H)) (hf : ReverseAssignment.Feasible A.allowed A.δ f)
    (hfull : ∀ᵐ x ∂μ.restrict S.H, A.δ x = 0 → HasSum (fun i => f i x) 1)
    (hzero : ∀ᵐ x ∂μ.restrict S.H, A.δ x ≠ 0 → ∀ i, f i x = 0) (r : S.I) :
    S.reverseClassMass (A.completedFlow f) r = ReverseAssignment.mass A.a f (A.code r) := by
  rw [reverseClassMass, S.collapsedPartLabel_fiber, ← S.reverseAllAtomFiber_code A.code r]
  exact A.completedFlow_cell_mass hW f hf hfull hzero (A.code r)
theorem completedFlow_classMass_zero_of_not_eligible (A : S.ReverseAssignmentData)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (f : ℕ → Lp ℝ 2 (μ.restrict S.H)) (hf : ReverseAssignment.Feasible A.allowed A.δ f)
    (hfull : ∀ᵐ x ∂μ.restrict S.H, A.δ x = 0 → HasSum (fun i => f i x) 1)
    (hzero : ∀ᵐ x ∂μ.restrict S.H, A.δ x ≠ 0 → ∀ i, f i x = 0)
    (r : S.I) (hr : r ∉ S.eligibleReverseAtom) : S.reverseClassMass (A.completedFlow f) r = 0 := by
  rw [A.completedFlow_classMass hW f hf hfull hzero r]
  apply A.inactive_mass_zero f hf
  rw [A.hlabel]
  exact S.reverseAtomLabel_eq_none_of_not_eligible A.code r hr
def plateauLabels (A : S.ReverseAssignmentData) (P : Finset ℕ) : Finset S.I :=
  P.filterMap A.label A.label_unique
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem mem_plateauLabels (A : S.ReverseAssignmentData) (P : Finset ℕ) (r : S.I) :
    r ∈ A.plateauLabels P ↔ ∃ i ∈ P, A.label i = some r :=
  Finset.mem_filterMap A.label
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem plateauLabels_eligible (A : S.ReverseAssignmentData) (P : Finset ℕ)
    (r : S.I) (hr : r ∈ A.plateauLabels P) : r ∈ S.eligibleReverseAtom := by
  obtain ⟨i, _, hi⟩ := (A.mem_plateauLabels P r).mp hr
  exact A.label_eligible i r hi
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem plateau_label_ne_none (A : S.ReverseAssignmentData)
    (f : ℕ → Lp ℝ 2 (μ.restrict S.H)) (hf : ReverseAssignment.Feasible A.allowed A.δ f)
    (P : Finset ℕ) (t : ℝ) (ht : 0 < t)
    (hplateau : ∀ i ∈ P, ReverseAssignment.mass A.a f i = t) :
    ∀ i ∈ P, A.label i ≠ none := by
  intro i hi hl
  have hz := A.inactive_mass_zero f hf i hl
  rw [hplateau i hi] at hz
  exact ht.ne' hz
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem plateauLabels_code_image (A : S.ReverseAssignmentData) (P : Finset ℕ)
    (hactive : ∀ i ∈ P, A.label i ≠ none) :
    (A.plateauLabels P).image A.code = P := by
  ext i
  constructor
  · intro hi
    obtain ⟨r, hr, hri⟩ := Finset.mem_image.mp hi
    obtain ⟨j, hj, hlabel⟩ := (A.mem_plateauLabels P r).mp hr
    exact ((A.label_code j r hlabel).symm.trans hri) ▸ hj
  · intro hi
    cases hl : A.label i with
    | none => exact False.elim (hactive i hi hl)
    | some r => exact Finset.mem_image.mpr ⟨r, (A.mem_plateauLabels P r).mpr ⟨i, hi, hl⟩,
        A.label_code i r hl⟩
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem code_mem_iff_plateauLabels (A : S.ReverseAssignmentData) (P : Finset ℕ)
    (hactive : ∀ i ∈ P, A.label i ≠ none) (r : S.I) :
    A.code r ∈ P ↔ r ∈ A.plateauLabels P := by
  constructor
  · intro hr
    have hi : A.code r ∈ (A.plateauLabels P).image A.code :=
      (A.plateauLabels_code_image P hactive).symm ▸ hr
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hi
    exact A.code.injective heq ▸ hu
  · intro hr
    have hi := Finset.mem_image_of_mem A.code hr
    rwa [A.plateauLabels_code_image P hactive] at hi
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem plateauLabels_card (A : S.ReverseAssignmentData) (P : Finset ℕ)
    (hactive : ∀ i ∈ P, A.label i ≠ none) : (A.plateauLabels P).card = P.card := by
  calc
    _ = ((A.plateauLabels P).image A.code).card :=
      (Finset.card_image_of_injective _ A.code.injective).symm
    _ = P.card := congrArg Finset.card (A.plateauLabels_code_image P hactive)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem plateauLabels_original_mass_sum (A : S.ReverseAssignmentData) (P : Finset ℕ)
    (hactive : ∀ i ∈ P, A.label i ≠ none) :
    (∑ i ∈ P, A.a i) = ∑ r ∈ A.plateauLabels P, μ.real {x | S.ρ x = r.val} := by
  calc
    _ = ∑ i ∈ (A.plateauLabels P).image A.code, A.a i :=
      congrArg (fun F : Finset ℕ => ∑ i ∈ F, A.a i) (A.plateauLabels_code_image P hactive).symm
    _ = ∑ r ∈ A.plateauLabels P, A.a (A.code r) :=
      Finset.sum_image (fun _ _ _ _ he => A.code.injective he)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [A.ha]
      simp only [reverseAtomMass, A.label_at_code r (A.plateauLabels_eligible P r hr)]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem mem_allowed_iff (A : S.ReverseAssignmentData) (i : ℕ) (x : Ω) :
    x ∈ A.allowed i ↔ ∃ r : S.I, A.label i = some r ∧
      x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val := by
  rw [A.hallowed]
  cases hi : A.label i <;> simp [reverseAllowed, hi]
end ReverseAssignmentData
def reverseCompulsorySource (S : SelectedHighLowStructure W m) (P : Finset S.I) : Set Ω :=
  S.H ∩ {x | S.reverseDiffuseSupply x = 0 ∧
    (∃ r : S.I, r ∈ S.eligibleReverseAtom ∧ x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val) ∧
    ∀ r : S.I, r ∈ S.eligibleReverseAtom →
      x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val → r ∈ P}
namespace ReverseAssignmentData
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem compulsorySource_eq_original (A : S.ReverseAssignmentData) (P : Finset ℕ) :
    S.H ∩ ReverseAssignment.compulsorySource A.allowed A.δ P =
      S.reverseCompulsorySource (A.plateauLabels P) := by
  ext x
  constructor
  · rintro ⟨hxH, hxδ, hsome, hall⟩
    refine ⟨hxH, ?_, ?_, ?_⟩
    · simpa only [A.hδ] using hxδ
    · obtain ⟨i, hi⟩ := hsome
      obtain ⟨r, hir, hxr⟩ := (A.mem_allowed_iff i x).mp hi
      exact ⟨r, A.label_eligible i r hir, hxr⟩
    · intro r hr hxr
      obtain ⟨i, hi⟩ := A.label_exhaustive r hr
      have hxi : x ∈ A.allowed i := (A.mem_allowed_iff i x).mpr ⟨r, hi, hxr⟩
      exact (A.mem_plateauLabels P r).mpr ⟨i, hall i hxi, hi⟩
  · rintro ⟨hxH, hxδ, hsome, hall⟩
    refine ⟨hxH, ?_, ?_, ?_⟩
    · simpa only [A.hδ] using hxδ
    · obtain ⟨r, hr, hxr⟩ := hsome
      obtain ⟨i, hi⟩ := A.label_exhaustive r hr
      exact ⟨i, (A.mem_allowed_iff i x).mpr ⟨r, hi, hxr⟩⟩
    · intro i hxi
      obtain ⟨r, hi, hxr⟩ := (A.mem_allowed_iff i x).mp hxi
      have hrP := hall r (A.label_eligible i r hi) hxr
      obtain ⟨j, hj, hjr⟩ := (A.mem_plateauLabels P r).mp hrP
      exact (A.label_unique j i r hjr hi) ▸ hj
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_compulsorySource (A : S.ReverseAssignmentData) (P : Finset ℕ) :
    MeasurableSet (S.reverseCompulsorySource (A.plateauLabels P)) := by
  rw [← A.compulsorySource_eq_original]
  exact S.hpartition.1.inter
    (ReverseAssignment.measurableSet_compulsorySource A.hmeasurableAllowed A.hmeasurableδ P)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem compulsorySource_mass (A : S.ReverseAssignmentData) (P : Finset ℕ) :
    (μ.restrict S.H).real (ReverseAssignment.compulsorySource A.allowed A.δ P) =
      μ.real (S.reverseCompulsorySource (A.plateauLabels P)) := by
  rw [← A.compulsorySource_eq_original]
  simp only [measureReal_def]
  rw [Measure.restrict_apply
    (ReverseAssignment.measurableSet_compulsorySource A.hmeasurableAllowed A.hmeasurableδ P),
    Set.inter_comm]
end ReverseAssignmentData
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedReverseRecovery
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
structure ReverseRecovery (S : SelectedHighLowStructure W m) where
  data : S.ReverseAssignmentData
  fractions : ℕ → Lp ℝ 2 (μ.restrict S.H)
  feasible : ReverseAssignment.Feasible data.allowed data.δ fractions
  height : ℝ
  height_pos : 0 < height
  codePlateau : Finset ℕ
  codePlateau_nonempty : codePlateau.Nonempty
  mass_le : ∀ i, ReverseAssignment.mass data.a fractions i ≤ height
  mass_eq_iff : ∀ i, ReverseAssignment.mass data.a fractions i = height ↔ i ∈ codePlateau
  full_atomic : ∀ᵐ x ∂μ.restrict S.H, data.δ x = 0 → HasSum (fun i => fractions i x) 1
  zero_diffuse : ∀ᵐ x ∂μ.restrict S.H, data.δ x ≠ 0 → ∀ i, fractions i x = 0
  full : S.IsFullReverseFlow (data.completedFlow fractions)
  entire_source : ∀ᵐ x ∂μ.restrict S.H,
    (∑ i ∈ codePlateau, fractions i x) =
      (ReverseAssignment.compulsorySource data.allowed data.δ codePlateau).indicator (fun _ => 1) x
  source_balance : (codePlateau.card : ℝ) * height = (∑ i ∈ codePlateau, data.a i) +
    (μ.restrict S.H).real (ReverseAssignment.compulsorySource data.allowed data.δ codePlateau)
namespace ReverseRecovery
variable {S : SelectedHighLowStructure W m}
def flow (R : S.ReverseRecovery) : Ω × Ω → ℝ := R.data.completedFlow R.fractions
def plateau (R : S.ReverseRecovery) : Finset S.I := R.data.plateauLabels R.codePlateau
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem isFullReverseFlow (R : S.ReverseRecovery) : S.IsFullReverseFlow R.flow := R.full
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem active_codePlateau (R : S.ReverseRecovery) :
    ∀ i ∈ R.codePlateau, R.data.label i ≠ none :=
  R.data.plateau_label_ne_none R.fractions R.feasible R.codePlateau R.height R.height_pos
    (fun i hi => (R.mass_eq_iff i).mpr hi)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem plateau_nonempty (R : S.ReverseRecovery) : R.plateau.Nonempty := by
  apply Finset.card_pos.mp
  change 0 < (R.data.plateauLabels R.codePlateau).card
  rw [R.data.plateauLabels_card R.codePlateau R.active_codePlateau]
  exact Finset.card_pos.mpr R.codePlateau_nonempty
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem plateau_eligible (R : S.ReverseRecovery) (r : S.I) (hr : r ∈ R.plateau) :
    r ∈ S.eligibleReverseAtom := R.data.plateauLabels_eligible R.codePlateau r hr
theorem classMass_le (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (r : S.I) : S.reverseClassMass R.flow r ≤ R.height := by
  rw [flow, R.data.completedFlow_classMass hW R.fractions R.feasible R.full_atomic R.zero_diffuse]
  exact R.mass_le (R.data.code r)
theorem classMass_eq_iff (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (r : S.I) :
    S.reverseClassMass R.flow r = R.height ↔ r ∈ R.plateau := by
  rw [flow, R.data.completedFlow_classMass hW R.fractions R.feasible R.full_atomic R.zero_diffuse,
    R.mass_eq_iff]
  exact R.data.code_mem_iff_plateauLabels R.codePlateau R.active_codePlateau r
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_source (R : S.ReverseRecovery) :
    MeasurableSet (S.reverseCompulsorySource R.plateau) :=
  R.data.measurableSet_compulsorySource R.codePlateau
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem original_source_balance (R : S.ReverseRecovery) :
    (R.plateau.card : ℝ) * R.height =
      (∑ r ∈ R.plateau, μ.real {x | S.ρ x = r.val}) + μ.real (S.reverseCompulsorySource R.plateau) := by
  calc
    _ = (R.codePlateau.card : ℝ) * R.height := by
      rw [plateau, R.data.plateauLabels_card R.codePlateau R.active_codePlateau]
    _ = (∑ i ∈ R.codePlateau, R.data.a i) +
        (μ.restrict S.H).real (ReverseAssignment.compulsorySource
          R.data.allowed R.data.δ R.codePlateau) := R.source_balance
    _ = _ := by
      rw [R.data.plateauLabels_original_mass_sum R.codePlateau R.active_codePlateau,
        R.data.compulsorySource_mass R.codePlateau]
      rfl
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem original_entire_source_fractions (R : S.ReverseRecovery) :
    ∀ᵐ x ∂μ,
      (∑ i ∈ R.codePlateau, MissingFlow.RestrictedAtomicAssignment.liftFraction S.H R.fractions i x) =
        (S.reverseCompulsorySource R.plateau).indicator (fun _ => 1) x := by
  have hglobal := (ae_restrict_iff' S.hpartition.1).mp R.entire_source
  filter_upwards [hglobal] with x hx
  rw [plateau, ← R.data.compulsorySource_eq_original]
  by_cases hxH : x ∈ S.H
  · simp only [MissingFlow.RestrictedAtomicAssignment.liftFraction, indicator_of_mem hxH]
    rw [hx hxH]
    by_cases hxC : x ∈ ReverseAssignment.compulsorySource R.data.allowed R.data.δ R.codePlateau
    · simp only [indicator_of_mem hxC, indicator_of_mem (show x ∈ S.H ∩ _ from ⟨hxH, hxC⟩)]
    · simp only [indicator_of_notMem hxC,
        indicator_of_notMem (show x ∉ S.H ∩ _ from fun h => hxC h.2)]
  · simp only [MissingFlow.RestrictedAtomicAssignment.liftFraction, indicator_of_notMem hxH,
      Finset.sum_const_zero, indicator_of_notMem (show x ∉ S.H ∩ _ from fun h => hxH h.1)]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem card_lt_two_div_neg_multiplier (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) : (R.plateau.card : ℝ) < 2 / (-m) :=
  R.isFullReverseFlow.plateau_card_lt_two_div_neg_multiplier hW hd hgap R.plateau R.height
    R.height_pos (R.classMass_le hW) (fun r hr => (R.classMass_eq_iff hW r).mpr hr)
theorem endpoint_credit (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) ∧
      density R.isFullReverseFlow.endpoint < d ∧
      c + KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) / 2 +
          (-m) * (d - density R.isFullReverseFlow.endpoint) ≤ R.height ^ 2 ∧ c < R.height ^ 2 :=
  R.isFullReverseFlow.endpoint_credit hW hd hgap R.height (R.classMass_le hW)
theorem card_le_two_of_neg_multiplier_ge_two_thirds (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hslope : (2 / 3 : ℝ) ≤ -m) : R.plateau.card ≤ 2 :=
  R.isFullReverseFlow.plateau_card_le_two_of_neg_multiplier_ge_two_thirds hW hd hgap
    R.plateau R.height R.height_pos (R.classMass_le hW)
    (fun r hr => (R.classMass_eq_iff hW r).mpr hr) hslope
theorem card_le_two_of_half_lt_neg_multiplier (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hslope : (1 / 2 : ℝ) < -m)
    (hmissing : (1 / 12 : ℝ) < 1 / 2 - d) : R.plateau.card ≤ 2 :=
  R.isFullReverseFlow.plateau_card_le_two_of_half_lt_neg_multiplier hW hd hgap
    R.plateau R.height R.height_pos (R.classMass_le hW)
    (fun r hr => (R.classMass_eq_iff hW r).mpr hr) hslope hmissing
end ReverseRecovery
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem exists_reverseRecovery (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    Nonempty S.ReverseRecovery := by
  obtain ⟨A⟩ := S.exists_reverseAssignmentData hW
  have hpositive := ReverseAssignmentData.exists_positive_mass S A hW hd hgap
  obtain ⟨f, hf, t, ht, P, hP, hbound, hplateau, hfull, hzero, hreceipt, hbalance⟩ :=
    ReverseAssignment.exists_completed_atomic_assignment A.hmeasurableAllowed A.hmeasurableδ
      A.hmassNonneg A.hmassSummable hpositive A.q0 A.feasible
  exact ⟨{
    data := A
    fractions := f
    feasible := hf
    height := t
    height_pos := ht
    codePlateau := P
    codePlateau_nonempty := hP
    mass_le := hbound
    mass_eq_iff := hplateau
    full_atomic := hfull
    zero_diffuse := hzero
    full := A.completedFlow_isFullReverseFlow hW f hf hfull hzero
    entire_source := hreceipt
    source_balance := hbalance
  }⟩
theorem exists_reverseRecovery_with_budget (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∃ R : S.ReverseRecovery, R.plateau.Nonempty ∧
      (R.plateau.card : ℝ) < 2 / (-m) ∧
      MeasurableSet (S.reverseCompulsorySource R.plateau) ∧
      (R.plateau.card : ℝ) * R.height =
        (∑ r ∈ R.plateau, μ.real {x | S.ρ x = r.val}) + μ.real (S.reverseCompulsorySource R.plateau) ∧
      0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) ∧
      density R.isFullReverseFlow.endpoint < d ∧
      c + KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) / 2 +
          (-m) * (d - density R.isFullReverseFlow.endpoint) ≤ R.height ^ 2 ∧ c < R.height ^ 2 ∧
      ((2 / 3 : ℝ) ≤ -m → R.plateau.card ≤ 2) ∧
      ((1 / 2 : ℝ) < -m ∧ (1 / 12 : ℝ) < 1 / 2 - d → R.plateau.card ≤ 2) := by
  obtain ⟨R⟩ := S.exists_reverseRecovery hW hd hgap
  obtain ⟨hE, hdend, hcredit, hlt⟩ := R.endpoint_credit hW hd hgap
  exact ⟨R, R.plateau_nonempty, R.card_lt_two_div_neg_multiplier hW hd hgap,
    R.measurableSet_source, R.original_source_balance, hE, hdend, hcredit, hlt,
    fun hs => R.card_le_two_of_neg_multiplier_ge_two_thirds hW hd hgap hs,
    fun hs => R.card_le_two_of_half_lt_neg_multiplier hW hd hgap hs.1 hs.2⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SharpSelectorTripleCertificate
section
noncomputable section
open scoped BigOperators Classical
namespace Erdos1017.Selector.Sharp
variable {ι : Type*} [Fintype ι]
def tripleSum (p : ι → ℝ) (F : ι → ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then p i * p j * p k * F i j k else 0
private theorem sum_excluding_two (p : ι → ℝ) (hs : ∑ i, p i = 2)
    {i j : ι} (hij : i ≠ j) :
    (∑ k, if i ≠ k ∧ j ≠ k then p k else 0) = 2 - p i - p j := by
  have ht (k : ι) : (if i ≠ k ∧ j ≠ k then p k else 0) =
      p k - (if k = i then p i else 0) - (if k = j then p j else 0) := by
    by_cases hi : k = i
    · subst k
      simp [hij]
    by_cases hj : k = j
    · subst k
      simp [hij, Ne.symm hij]
    simp [hi, hj, Ne.symm hi, Ne.symm hj]
  simp_rw [ht, Finset.sum_sub_distrib]
  simp [hs]
private theorem tripleSum_first_pair (p : ι → ℝ) (hs : ∑ i, p i = 2)
    (K : ι → ι → ℝ) :
    tripleSum p (fun i j _ => K i j) =
      ∑ i, ∑ j, if i ≠ j then p i * p j * K i j * (2 - p i - p j) else 0 := by
  unfold tripleSum
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp [hij]
  · have ht (k : ι) :
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then p i * p j * p k * K i j else 0) =
          (p i * p j * K i j) * (if i ≠ k ∧ j ≠ k then p k else 0) := by
      split_ifs <;> simp_all
      ring
    simp_rw [ht]
    rw [← Finset.mul_sum, sum_excluding_two p hs hij, ite_eq_left hij]
private theorem offDiagonal_zero_rows (p : ι → ℝ) (K : ι → ι → ℝ)
    (hsym : ∀ i j, K i j = K j i) (hrow : ∀ i, ∑ j, p j * K i j = 0) :
    (∑ i, ∑ j, if i ≠ j then p i * p j * K i j * (2 - p i - p j) else 0) =
      -2 * ∑ i, (p i) ^ 2 * (1 - p i) * K i i := by
  have hcol (j : ι) : ∑ i, p i * K i j = 0 := by
    simpa only [hsym] using hrow j
  have hfull : (∑ i, ∑ j, p i * p j * K i j * (2 - p i - p j)) = 0 := by
    have ht (i j : ι) : p i * p j * K i j * (2 - p i - p j) =
        (2 * p i - (p i) ^ 2) * (p j * K i j) - (p j) ^ 2 * (p i * K i j) := by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, mul_zero]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, mul_zero]
    simp
  have ht (i j : ι) : (if i ≠ j then p i * p j * K i j * (2 - p i - p j) else 0) =
      p i * p j * K i j * (2 - p i - p j) -
        (if j = i then 2 * (p i) ^ 2 * (1 - p i) * K i i else 0) := by
    by_cases hij : i = j
    · subst j
      simp
      ring
    · simp [hij, Ne.symm hij]
  simp_rw [ht, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hfull]
  simp_rw [show ∀ i, 2 * (p i) ^ 2 * (1 - p i) * K i i =
    2 * ((p i) ^ 2 * (1 - p i) * K i i) by intro i; ring, ← Finset.mul_sum]
  ring
private theorem tripleSum_permute (p : ι → ℝ) (K : ι → ι → ℝ) :
    tripleSum p (fun i _ k => K i k) = tripleSum p (fun i j _ => K i j) ∧
      tripleSum p (fun _ j k => K j k) = tripleSum p (fun i j _ => K i j) := by
  constructor
  · unfold tripleSum
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases hij : i = j
    · subst j
      simp
    by_cases hik : i = k
    · subst k
      simp
    by_cases hjk : j = k
    · subst k
      simp
    rw [ite_eq_left ⟨hik, hij, Ne.symm hjk⟩, ite_eq_left ⟨hij, hik, hjk⟩]
    ring
  · unfold tripleSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : i = j
    · subst j
      simp
    by_cases hik : i = k
    · subst k
      simp
    by_cases hjk : j = k
    · subst k
      simp
    rw [ite_eq_left ⟨hij, hik, hjk⟩, ite_eq_left ⟨hjk, Ne.symm hij, Ne.symm hik⟩]
    ring
theorem tripleSum_centered_identity (p : ι → ℝ) (hs : ∑ i, p i = 2)
    (K : ι → ι → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hrow : ∀ i, ∑ j, p j * K i j = 0) (L : ℝ) :
    tripleSum p (fun i j k => 3 * L - 3 - 2 * (K i j + K i k + K j k)) =
      (3 * L - 3) * tripleSum p (fun _ _ _ => 1) +
        12 * ∑ i, (p i) ^ 2 * (1 - p i) * K i i := by
  have he : tripleSum p (fun i j k => 3 * L - 3 - 2 * (K i j + K i k + K j k)) =
      (3 * L - 3) * tripleSum p (fun _ _ _ => 1) -
        2 * (tripleSum p (fun i j _ => K i j) + tripleSum p (fun i _ k => K i k) +
          tripleSum p (fun _ j k => K j k)) := by
    unfold tripleSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [he, (tripleSum_permute p K).1, (tripleSum_permute p K).2,
    tripleSum_first_pair p hs K, offDiagonal_zero_rows p K hsym hrow]
  ring
theorem centered_intercept_le_one (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, p i = 2)
    (K : ι → ι → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hrow : ∀ i, ∑ j, p j * K i j = 0)
    (hdiag : ∀ i, 0 < p i → 0 ≤ K i i) (L : ℝ)
    (htest : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      0 < p i → 0 < p j → 0 < p k → 3 * L - 3 - 2 * (K i j + K i k + K j k) ≤ 0)
    (htriple : ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 < p i ∧ 0 < p j ∧ 0 < p k) :
    L ≤ 1 := by
  have hweight (i j k : ι) : 0 ≤ p i * p j * p k :=
    mul_nonneg (mul_nonneg (hp i).1 (hp j).1) (hp k).1
  have hnonneg (i j k : ι) :
      0 ≤ if i ≠ j ∧ i ≠ k ∧ j ≠ k then p i * p j * p k * 1 else 0 := by
    split_ifs
    · simpa only [mul_one] using hweight i j k
    · exact le_rfl
  have hmass : 0 < tripleSum p (fun _ _ _ => 1) := by
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := htriple
    have hterm : 0 < p i * p j * p k * 1 := by positivity
    apply hterm.trans_le
    unfold tripleSum
    calc
      p i * p j * p k * 1 =
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then p i * p j * p k * 1 else 0) := by simp [hij, hik, hjk]
      _ ≤ ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then p i * p j * p k * 1 else 0 :=
        Finset.single_le_sum (fun k _ => hnonneg i j k) (Finset.mem_univ k)
      _ ≤ ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then p i * p j * p k * 1 else 0 :=
        Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun k _ => hnonneg i j k))
          (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hnonneg i j k)))
        (Finset.mem_univ i)
  have hsum : tripleSum p (fun i j k => 3 * L - 3 - 2 * (K i j + K i k + K j k)) ≤ 0 := by
    unfold tripleSum
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    apply Finset.sum_nonpos
    intro k _
    split_ifs with h
    · by_cases hi : 0 < p i
      · by_cases hj : 0 < p j
        · by_cases hk : 0 < p k
          · exact mul_nonpos_of_nonneg_of_nonpos (hweight i j k)
              (htest i j k h.1 h.2.1 h.2.2 hi hj hk)
          · have hk0 : p k = 0 := le_antisymm (le_of_not_gt hk) (hp k).1
            simp [hk0]
        · have hj0 : p j = 0 := le_antisymm (le_of_not_gt hj) (hp j).1
          simp [hj0]
      · have hi0 : p i = 0 := le_antisymm (le_of_not_gt hi) (hp i).1
        simp [hi0]
    · exact le_rfl
  have hdiagSum : 0 ≤ ∑ i, (p i) ^ 2 * (1 - p i) * K i i := by
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : 0 < p i
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hp i).2)) (hdiag i hi)
    · have hi0 : p i = 0 := le_antisymm (le_of_not_gt hi) (hp i).1
      simp [hi0]
  rw [tripleSum_centered_identity p hs K hsym hrow] at hsum
  nlinarith
end Erdos1017.Selector.Sharp
end
end
-- SharpSelectorCenteredMatrix
section
noncomputable section
open scoped BigOperators Classical
namespace Erdos1017.Selector.Sharp
variable {ι : Type*} [Fintype ι]
def matrixRow (C : ι → ι → ℝ) (p : ι → ℝ) (i : ι) : ℝ := ∑ j, C i j * p j
def matrixQuadratic (C : ι → ι → ℝ) (p : ι → ℝ) : ℝ := ∑ i, p i * matrixRow C p i
def centeredMatrix (C : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) : ℝ :=
  -C i j / 2 + (matrixRow C p i + matrixRow C p j) / 4 - matrixQuadratic C p / 8
def centeredDirection (p : ι → ℝ) (i k : ι) : ℝ := (if k = i then 1 else 0) - p k / 2
theorem centeredMatrix_symm (C : ι → ι → ℝ) (hsym : ∀ i j, C i j = C j i)
    (p : ι → ℝ) (i j : ι) : centeredMatrix C p i j = centeredMatrix C p j i := by
  unfold centeredMatrix
  rw [hsym i j]
  ring
theorem centeredMatrix_rows (C : ι → ι → ℝ) (p : ι → ℝ) (hs : ∑ i, p i = 2)
    (i : ι) : ∑ j, p j * centeredMatrix C p i j = 0 := by
  have ht (j : ι) : p j * centeredMatrix C p i j =
      -(C i j * p j) / 2 + (matrixRow C p i / 4 - matrixQuadratic C p / 8) * p j +
        (p j * matrixRow C p j) / 4 := by unfold centeredMatrix; ring
  simp only [ht, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  rw [hs]
  change -(matrixRow C p i) / 2 + (matrixRow C p i / 4 - matrixQuadratic C p / 8) * 2 +
    matrixQuadratic C p / 4 = 0
  ring
theorem centeredDirection_sum (p : ι → ℝ) (hs : ∑ i, p i = 2) (i : ι) :
    ∑ k, centeredDirection p i k = 0 := by
  simp [centeredDirection, Finset.sum_sub_distrib, ← Finset.sum_div, hs]
private theorem centeredDirection_row (C : ι → ι → ℝ) (p : ι → ℝ) (i k : ι) :
    matrixRow C (centeredDirection p i) k = C k i - matrixRow C p k / 2 := by
  simp [matrixRow, centeredDirection, mul_sub, mul_ite, mul_div, Finset.sum_sub_distrib,
    ← Finset.sum_div]
theorem centeredMatrix_diagonal (C : ι → ι → ℝ) (hsym : ∀ i j, C i j = C j i)
    (p : ι → ℝ) (i : ι) :
    centeredMatrix C p i i = -matrixQuadratic C (centeredDirection p i) / 2 := by
  have ht (k : ι) : centeredDirection p i k * matrixRow C (centeredDirection p i) k =
      (if k = i then C i i - matrixRow C p i / 2 else 0) -
        C i k * p k / 2 + (p k * matrixRow C p k) / 4 := by
    rw [centeredDirection_row]
    unfold centeredDirection
    by_cases hk : k = i
    · subst k
      simp only [ite_true]
      ring
    · simp only [hk, ite_false]
      rw [hsym k i]
      ring
  have he : matrixQuadratic C (centeredDirection p i) =
      C i i - matrixRow C p i + matrixQuadratic C p / 4 := by
    unfold matrixQuadratic
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change C i i - matrixRow C p i / 2 - matrixRow C p i / 2 +
      (∑ k, p k * matrixRow C p k) / 4 = _
    ring
  rw [he]
  unfold centeredMatrix
  ring
theorem centeredMatrix_distance (C : ι → ι → ℝ)
    (hdiag : ∀ i, C i i = -(2 / 3 : ℝ)) (p : ι → ℝ) (i j : ι) :
    C i j = centeredMatrix C p i i + centeredMatrix C p j j -
      2 * centeredMatrix C p i j - 2 / 3 := by
  unfold centeredMatrix
  rw [hdiag i, hdiag j]
  ring
theorem matrixQuadratic_add_smul (C : ι → ι → ℝ)
    (hsym : ∀ i j, C i j = C j i) (p z : ι → ℝ) (t : ℝ) :
    matrixQuadratic C (fun i => p i + t * z i) = matrixQuadratic C p +
      2 * t * (∑ i, z i * matrixRow C p i) + t ^ 2 * matrixQuadratic C z := by
  have hcross : (∑ i, ∑ j, p i * (C i j * z j)) = ∑ i, ∑ j, z i * (C i j * p j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
    ring
  have ht (i j : ι) : (p i + t * z i) * (C i j * (p j + t * z j)) =
      p i * (C i j * p j) + t * (p i * (C i j * z j)) +
        t * (z i * (C i j * p j)) + t ^ 2 * (z i * (C i j * z j)) := by ring
  simp only [matrixQuadratic, matrixRow, Finset.mul_sum]
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [← Finset.mul_sum] at hcross
  rw [hcross]
  ring
end Erdos1017.Selector.Sharp
end
end
-- SharpSelectorSliceMaxima
section
noncomputable section
open Set Filter
open scoped BigOperators Classical Topology
namespace Erdos1017.Selector.Sharp
variable {ι : Type*} [Fintype ι]
def quadraticPolynomial (a : ι → ℝ) (C : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  (∑ i, a i * p i) + matrixQuadratic C p / 2
def sumTwoSlice : Set (ι → ℝ) := {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ ∑ i, p i = 2}
theorem exists_sumTwoSlice_max (a : ι → ℝ) (C : ι → ι → ℝ)
    (p : ι → ℝ) (hp : p ∈ sumTwoSlice) :
    ∃ x ∈ sumTwoSlice, IsMaxOn (quadraticPolynomial a C) sumTwoSlice x := by
  have he : (sumTwoSlice : Set (ι → ℝ)) = Icc (fun _ => 0) (fun _ => 1) ∩
      {x | ∑ i, x i = 2} := by
    ext x
    simp only [sumTwoSlice, mem_ofPred_eq, mem_inter_iff, mem_Icc, Pi.le_def]
    exact and_congr_left (fun _ => by simp only [← forall_and])
  have hcompact : IsCompact (sumTwoSlice : Set (ι → ℝ)) := by
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hcont : Continuous (quadraticPolynomial a C) := by
    unfold quadraticPolynomial matrixQuadratic matrixRow
    fun_prop
  exact hcompact.exists_isMaxOn ⟨p, hp⟩ hcont.continuousOn
private theorem quadratic_coefficients_of_local_max {a b : ℝ}
    (h : ∀ᶠ t : ℝ in nhds 0, a * t + b * t ^ 2 ≤ 0) : a = 0 ∧ b ≤ 0 := by
  have hmax : IsLocalMax (fun t : ℝ => a * t + b * t ^ 2) 0 := by
    simpa only [IsLocalMax, IsMaxFilter, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using h
  have hd : HasDerivAt (fun t : ℝ => a * t + b * t ^ 2) a 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_mul a).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul b) using 1 <;> norm_num
    rfl
  have ha := hmax.hasDerivAt_eq_zero hd
  refine ⟨ha, ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
  have ht := hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  rw [ha] at ht
  have hsq : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (by positivity)
  exact nonpos_of_mul_nonpos_right (by simpa [mul_comm] using ht) hsq
theorem eventually_mem_sumTwoSlice (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Ico (0 : ℝ) 1) (hs : ∑ i, p i = 2)
    (z : ι → ℝ) (hz : ∑ i, z i = 0) (hsupport : ∀ i, p i = 0 → z i = 0) :
    ∀ᶠ t : ℝ in nhds 0, (fun i => p i + t * z i) ∈ sumTwoSlice := by
  have hcoord (i : ι) : ∀ᶠ t : ℝ in nhds 0, p i + t * z i ∈ Icc (0 : ℝ) 1 := by
    by_cases hi : p i = 0
    · simp only [hi, hsupport i hi, mul_zero, add_zero]
      exact Eventually.of_forall (fun _ => ⟨le_rfl, zero_le_one⟩)
    · have hpi : 0 < p i := lt_of_le_of_ne (hp i).1 (Ne.symm hi)
      have hc : Continuous (fun t : ℝ => p i + t * z i) := by fun_prop
      have hc' : Tendsto (fun t : ℝ => p i + t * z i) (nhds 0) (nhds (p i)) := by
        simpa using hc.tendsto 0
      have he := hc'.eventually (Ioo_mem_nhds hpi (hp i).2)
      filter_upwards [he] with t ht
      exact ⟨ht.1.le, ht.2.le⟩
  filter_upwards [Filter.eventually_all.mpr hcoord] with t ht
  refine ⟨ht, ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs, hz]
theorem variations_of_sumTwoSlice_max (a : ι → ℝ) (C : ι → ι → ℝ)
    (hC : ∀ i j, C i j = C j i) (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Ico (0 : ℝ) 1) (hs : ∑ i, p i = 2)
    (hmax : IsMaxOn (quadraticPolynomial a C) sumTwoSlice p)
    (z : ι → ℝ) (hz : ∑ i, z i = 0) (hsupport : ∀ i, p i = 0 → z i = 0) :
    (∑ i, z i * (a i + matrixRow C p i)) = 0 ∧ matrixQuadratic C z ≤ 0 := by
  have he : ∀ᶠ t : ℝ in nhds 0,
      (∑ i, z i * (a i + matrixRow C p i)) * t + (matrixQuadratic C z / 2) * t ^ 2 ≤ 0 := by
    filter_upwards [eventually_mem_sumTwoSlice p hp hs z hz hsupport] with t ht
    have hb : quadraticPolynomial a C (fun i => p i + t * z i) ≤ quadraticPolynomial a C p :=
      hmax ht
    have hexpand : quadraticPolynomial a C (fun i => p i + t * z i) =
        quadraticPolynomial a C p + (∑ i, z i * (a i + matrixRow C p i)) * t +
          (matrixQuadratic C z / 2) * t ^ 2 := by
      unfold quadraticPolynomial
      rw [matrixQuadratic_add_smul C hC]
      simp only [mul_add, Finset.sum_add_distrib]
      have hlin : (∑ i, a i * (t * z i)) = t * ∑ i, z i * a i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hlin]
      ring
    rw [hexpand] at hb
    linarith
  obtain ⟨hfirst, hsecond⟩ := quadratic_coefficients_of_local_max he
  exact ⟨hfirst, by linarith⟩
theorem exists_positive_triple (p : ι → ℝ) (hp : ∀ i, p i ∈ Ico (0 : ℝ) 1)
    (hs : ∑ i, p i = 2) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 < p i ∧ 0 < p j ∧ 0 < p k := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra h
    push Not at h
    have hn := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    linarith
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ 0 < p j := by
    by_contra h
    push Not at h
    have he : ∑ k, p k = p i := by
      apply Finset.sum_eq_single i
      · intro k _ hki
        exact le_antisymm (h k hki) (hp k).1
      · simp
    linarith [(hp i).2]
  obtain ⟨k, hki, hkj, hk⟩ : ∃ k, k ≠ i ∧ k ≠ j ∧ 0 < p k := by
    by_contra h
    push Not at h
    have ht (k : ι) : p k = (if k = i then p i else 0) + (if k = j then p j else 0) := by
      by_cases hki : k = i
      · subst k
        simp [Ne.symm hji]
      by_cases hkj : k = j
      · subst k
        simp [hji]
      have hk0 : p k = 0 := le_antisymm (h k hki hkj) (hp k).1
      simp [hki, hkj, hk0]
    have he : ∑ k, p k = p i + p j := by
      calc
        ∑ k, p k = ∑ k, ((if k = i then p i else 0) + (if k = j then p j else 0)) :=
          Finset.sum_congr rfl (fun k _ => ht k)
        _ = _ := by simp [Finset.sum_add_distrib]
    linarith [(hp i).2, (hp j).2]
  exact ⟨i, j, k, Ne.symm hji, Ne.symm hki, Ne.symm hkj, hi, hj, hk⟩
end Erdos1017.Selector.Sharp
end
end
-- SharpSelectorSumTwo
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Erdos1017.Selector.Sharp
variable {n : ℕ}
def excessHessian (D : Dual n) (i j : Fin n) : ℝ := D.beta i j - if i = j then 2 / 3 else 0
private theorem excessHessian_symm (D : Dual n) (i j : Fin n) :
    excessHessian D i j = excessHessian D j i := by
  unfold excessHessian
  rw [D.beta_symm i j]
  by_cases hij : i = j
  · subst j
    rfl
  · simp [hij, Ne.symm hij]
private theorem excessHessian_diag (D : Dual n) (i : Fin n) :
    excessHessian D i i = -(2 / 3 : ℝ) := by simp [excessHessian, D.beta_diag]
private theorem excess_polynomial (D : Dual n) (p : Fin n → ℝ) :
    quadraticPolynomial D.alpha (excessHessian D) p = objective p D - (∑ i, (p i) ^ 2) / 3 := by
  have hrow (i : Fin n) : matrixRow (excessHessian D) p i =
      (∑ j, D.beta i j * p j) - (2 / 3) * p i := by
    simp [matrixRow, excessHessian, sub_mul, ite_mul, Finset.sum_sub_distrib]
  unfold quadraticPolynomial matrixQuadratic
  simp_rw [hrow, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  unfold objective
  have hpair : (∑ i, ∑ j, p i * (D.beta i j * p j)) =
      ∑ i, ∑ j, D.beta i j * (p i * p j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsq : (∑ i, p i * (2 / 3 * p i)) = (2 / 3) * ∑ i, (p i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hpair, hsq]
  ring
private theorem triple_test (D : Dual n) (hD : DualFeasible D)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    D.alpha i + D.alpha j + D.alpha k + D.beta i j + D.beta i k + D.beta j k ≤ 1 := by
  let X : Selection n := fun l => decide (l = i ∨ l = j ∨ l = k)
  have hb (l : Fin n) : bit (X l) =
      (if l = i then 1 else 0) + (if l = j then 1 else 0) + (if l = k then 1 else 0) := by
    by_cases hi : l = i
    · subst l
      simp [X, bit, hij, hik]
    by_cases hj : l = j
    · subst l
      simp [X, bit, Ne.symm hij, hjk]
    by_cases hk : l = k
    · subst l
      simp [X, bit, Ne.symm hik, Ne.symm hjk]
    simp [X, bit, hi, hj, hk]
  have ht := hD X
  unfold quadratic objective at ht
  simp only [hb, mul_add, Finset.sum_add_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, D.beta_diag] at ht
  rw [D.beta_symm j i, D.beta_symm k i, D.beta_symm k j] at ht
  linarith
theorem objective_le_sumTwo (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hs : ∑ i, p i = 2) (D : Dual n) (hD : DualFeasible D) :
    objective p D ≤ (2 + ∑ i, (p i) ^ 2) / 3 := by
  by_contra h
  have hbad : 2 / 3 < quadraticPolynomial D.alpha (excessHessian D) p := by
    rw [excess_polynomial]
    linarith
  obtain ⟨x, hx, hmax⟩ := exists_sumTwoSlice_max D.alpha (excessHessian D) p ⟨hp, hs⟩
  have hxbox : ∀ i, x i ∈ Icc (0 : ℝ) 1 := hx.1
  have hxsum : ∑ i, x i = 2 := hx.2
  have hexcess : 2 / 3 < quadraticPolynomial D.alpha (excessHessian D) x :=
    hbad.trans_le (hmax ⟨hp, hs⟩)
  have hxinterior (i : Fin n) : x i ∈ Ico (0 : ℝ) 1 := by
    refine ⟨(hxbox i).1, ?_⟩
    by_contra hi
    have hxi : x i = 1 := le_antisymm (hxbox i).2 (le_of_not_gt hi)
    have hsq : 1 ≤ ∑ k, (x k) ^ 2 := by
      simpa only [hxi, one_pow] using
        (Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i))
    have hb := Selector.objective_le_one x D hxbox hD
    rw [excess_polynomial] at hexcess
    linarith
  let C := excessHessian D
  let K := centeredMatrix C x
  let lam : ℝ := (∑ i, x i * (D.alpha i + matrixRow C x i)) / 2
  let L : ℝ := lam + 2 / 3 - matrixQuadratic C x / 4
  have hvariation (i : Fin n) (hi : 0 < x i) :
      D.alpha i + matrixRow C x i = lam ∧ 0 ≤ K i i := by
    have hsupport (k : Fin n) (hk : x k = 0) : centeredDirection x i k = 0 := by
      have hki : k ≠ i := by intro he; subst k; linarith
      simp [centeredDirection, hki, hk]
    obtain ⟨hfirst, hsecond⟩ := variations_of_sumTwoSlice_max D.alpha C
      (excessHessian_symm D) x hxinterior hxsum hmax (centeredDirection x i)
      (centeredDirection_sum x hxsum i) hsupport
    have hfirst' : D.alpha i + matrixRow C x i - lam = 0 := by
      dsimp only [lam]
      simpa only [centeredDirection, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        div_mul_eq_mul_div, ← Finset.sum_div] using hfirst
    refine ⟨by linarith, ?_⟩
    dsimp only [K]
    rw [centeredMatrix_diagonal C (excessHessian_symm D)]
    linarith
  have halpha (i : Fin n) (hi : 0 < x i) : D.alpha i = L - 2 * K i i := by
    have hg := (hvariation i hi).1
    dsimp [K, L, centeredMatrix]
    have hdiag : C i i = -(2 / 3 : ℝ) := excessHessian_diag D i
    rw [hdiag]
    linarith
  have hbeta (i j : Fin n) (hij : i ≠ j) :
      D.beta i j = K i i + K j j - 2 * K i j - 2 / 3 := by
    have hdistance := centeredMatrix_distance C (excessHessian_diag D) x i j
    simpa only [C, K, excessHessian, hij, ite_false, sub_zero] using hdistance
  have htests (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hi : 0 < x i) (hj : 0 < x j) (hk : 0 < x k) :
      3 * L - 3 - 2 * (K i j + K i k + K j k) ≤ 0 := by
    have ht := triple_test D hD i j k hij hik hjk
    rw [halpha i hi, halpha j hj, halpha k hk, hbeta i j hij, hbeta i k hik, hbeta j k hjk] at ht
    linarith
  have hL : L ≤ 1 := centered_intercept_le_one x hxbox hxsum K
    (centeredMatrix_symm C (excessHessian_symm D) x)
    (centeredMatrix_rows C x hxsum) (fun i hi => (hvariation i hi).2) L htests
    (exists_positive_triple x hxinterior hxsum)
  have hidentity : quadraticPolynomial D.alpha C x = 2 * L - 4 / 3 := by
    dsimp [quadraticPolynomial, L, lam, matrixQuadratic]
    simp only [mul_add, Finset.sum_add_distrib]
    have hlinear : (∑ i, D.alpha i * x i) = ∑ i, x i * D.alpha i :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hlinear]
    ring
  rw [hidentity] at hexcess
  linarith
theorem value_le_sumTwo (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hs : ∑ i, p i = 2) : value p ≤ (2 + ∑ i, (p i) ^ 2) / 3 := by
  obtain ⟨_, _, _, D, hD, hvalue, _, _⟩ := value_attained p hp
  rw [← hvalue]
  exact objective_le_sumTwo p hp hs D hD.1
end Erdos1017.Selector.Sharp
end
end
-- SelectorPairUnion
section
noncomputable section
namespace Erdos1017.Selector
open scoped BigOperators
private def expect {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x
private theorem expect_add {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) :
    expect w (fun x => f x + g x) = expect w f + expect w g := by
  simp [expect, mul_add, Finset.sum_add_distrib]
private theorem expect_sub {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) :
    expect w (fun x => f x - g x) = expect w f - expect w g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]
private theorem expect_independent {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) :
    expect (fun z : Ω × Ω => w z.1 * w z.2) (fun z => f z.1 * g z.2) =
      expect w f * expect w g := by
  simp only [expect, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring
private theorem bit_or (a b : Bool) : bit (a || b) = bit a + bit b - bit a * bit b := by
  cases a <;> cases b <;> norm_num [bit]
private theorem union_moments {Ω : Type*} [Fintype Ω] {n : ℕ}
    (w : Ω → ℝ) (T : Ω → Selection n) (p : Fin n → ℝ)
    (htotal : expect w (fun _ => 1) = 1)
    (hfirst : ∀ i, expect w (fun x => bit (T x i)) = p i) (i j : Fin n) :
    expect (fun z : Ω × Ω => w z.1 * w z.2)
        (fun z => bit (T z.1 i || T z.2 i)) = 2 * p i - (p i) ^ 2 ∧
      expect (fun z : Ω × Ω => w z.1 * w z.2)
        (fun z => bit (T z.1 i || T z.2 i) * bit (T z.1 j || T z.2 j)) =
        2 * p i * p j + 2 * (1 - p i - p j) *
          expect w (fun x => bit (T x i) * bit (T x j)) +
          (expect w (fun x => bit (T x i) * bit (T x j))) ^ 2 := by
  have heq : ∀ a b c d : ℝ,
      (a + b - a * b) * (c + d - c * d) =
        (a * c) * 1 + 1 * (b * d) + a * d + c * b -
          (a * c) * d - (a * c) * b - a * (b * d) - c * (b * d) + (a * c) * (b * d) := by
    intros
    ring
  have hleft : expect (fun z : Ω × Ω => w z.1 * w z.2)
      (fun z => bit (T z.1 i) * 1) = p i := by
    rw [expect_independent w (fun x => bit (T x i)) (fun _ => 1), htotal, hfirst]
    ring
  have hright : expect (fun z : Ω × Ω => w z.1 * w z.2)
      (fun z => 1 * bit (T z.2 i)) = p i := by
    rw [expect_independent w (fun _ => 1) (fun x => bit (T x i)), htotal, hfirst]
    ring
  constructor
  · simp_rw [bit_or]
    rw [expect_sub, expect_add]
    have hl : expect (fun z : Ω × Ω => w z.1 * w z.2)
        (fun z => bit (T z.1 i)) = p i := by simpa using hleft
    have hr : expect (fun z : Ω × Ω => w z.1 * w z.2)
        (fun z => bit (T z.2 i)) = p i := by simpa using hright
    rw [hl, hr, expect_independent w (fun x => bit (T x i)) (fun x => bit (T x i)), hfirst]
    ring
  · simp_rw [bit_or, heq, expect_add, expect_sub]
    simp_rw [expect_add]
    rw [expect_independent w (fun x => bit (T x i) * bit (T x j)) (fun _ => 1),
      expect_independent w (fun _ => 1) (fun x => bit (T x i) * bit (T x j)),
      expect_independent w (fun x => bit (T x i)) (fun x => bit (T x j)),
      expect_independent w (fun x => bit (T x j)) (fun x => bit (T x i)),
      expect_independent w (fun x => bit (T x i) * bit (T x j)) (fun x => bit (T x j)),
      expect_independent w (fun x => bit (T x i) * bit (T x j)) (fun x => bit (T x i)),
      expect_independent w (fun x => bit (T x i)) (fun x => bit (T x i) * bit (T x j)),
      expect_independent w (fun x => bit (T x j)) (fun x => bit (T x i) * bit (T x j)),
      expect_independent w (fun x => bit (T x i) * bit (T x j)) (fun x => bit (T x i) * bit (T x j)),
      htotal, hfirst, hfirst]
    ring
private theorem union_pair_bound (a b J : ℝ) (ha : 0 ≤ a ∧ a < 1)
    (hb : 0 ≤ b ∧ b < 1) (hJ : 0 ≤ J)
    (hbound : J ≤ a * b / (1 + (1 - a) * (1 - b))) :
    2 * a * b + 2 * (1 - a - b) * J + J ^ 2 ≤ 3 * a * b := by
  let d := 1 + (1 - a) * (1 - b)
  have hd : 0 < d := by
    have : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
    dsimp [d]
    linarith
  have hab : 0 ≤ a * b := mul_nonneg ha.1 hb.1
  have hk : 0 ≤ a * b / d := div_nonneg hab hd.le
  have hconv : J ^ 2 ≤ J * (a * b / d) := by
    nlinarith [mul_nonneg hJ (sub_nonneg.mpr hbound)]
  have hend : 2 * (1 - a - b) * (a * b / d) + (a * b / d) ^ 2 ≤ a * b := by
    have hid : (a * b - (2 * (1 - a - b) * (a * b / d) + (a * b / d) ^ 2)) * d ^ 2 =
        a * b * ((a + b) * (2 - a - b) + a * b + (a * b) ^ 2) := by
      field_simp [ne_of_gt hd]
      dsimp [d]
      ring
    have hn : 0 ≤ a * b * ((a + b) * (2 - a - b) + a * b + (a * b) ^ 2) := by
      apply mul_nonneg hab
      have : 0 ≤ (a + b) * (2 - a - b) := mul_nonneg (by linarith) (by linarith)
      positivity
    nlinarith [sq_pos_of_pos hd]
  by_cases hkzero : a * b / d = 0
  · have : J = 0 := le_antisymm (hbound.trans hkzero.le) hJ
    rw [this]
    nlinarith
  · have hkpos : 0 < a * b / d := lt_of_le_of_ne hk (Ne.symm hkzero)
    have hs : 2 * (1 - a - b) + a * b / d ≤ d := by
      have : a * b / d * d = a * b := div_mul_cancel₀ _ (ne_of_gt hd)
      nlinarith
    have hscale := mul_le_mul_of_nonneg_left hs hJ
    have hlast := mul_le_mul_of_nonneg_right hbound hd.le
    have : a * b / d * d = a * b := div_mul_cancel₀ _ (ne_of_gt hd)
    nlinarith
private def pairSelection {n : ℕ} (z : Fin n × Fin n) : Selection n :=
  fun i => decide (z.1 = i ∨ z.2 = i)
private theorem pair_first {n : ℕ} (w : Fin n × Fin n → ℝ)
    (hdiag : ∀ i, w (i, i) = 0) (i : Fin n) :
    expect w (fun z => bit (pairSelection z i)) =
      (∑ j, w (i, j)) + ∑ j, w (j, i) := by
  classical
  have hterm : ∀ z, w z * bit (pairSelection z i) =
      (if z.1 = i then w z else 0) + (if z.2 = i then w z else 0) := by
    rintro ⟨a, b⟩
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp [pairSelection, bit, ha, hb, hdiag]
  simp_rw [expect, hterm, Finset.sum_add_distrib]
  simp [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp
private theorem pair_second {n : ℕ} (w : Fin n × Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) :
    expect w (fun z => bit (pairSelection z i) * bit (pairSelection z j)) =
      w (i, j) + w (j, i) := by
  classical
  have hterm : ∀ z, w z * (bit (pairSelection z i) * bit (pairSelection z j)) =
      (if z.1 = i then if z.2 = j then w z else 0 else 0) +
        (if z.1 = j then if z.2 = i then w z else 0 else 0) := by
    rintro ⟨a, b⟩
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp_all [pairSelection, bit]
  simp_rw [expect, hterm, Finset.sum_add_distrib]
  simp [Fintype.sum_prod_type]
private def pairWeight {n : ℕ} (p : Fin n → ℝ) (z : Fin n × Fin n) : ℝ :=
  if z.1 = z.2 then 0 else
    (p z.1 / (1 - p z.1)) * p z.2 / ((∑ i, p i / (1 - p i)) + 2)
private theorem interior_law {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i < 1) (hsum : ∑ i, p i = 2) :
    (∀ z, 0 ≤ pairWeight p z) ∧
    expect (pairWeight p) (fun _ => 1) = 1 ∧
    (∀ i, expect (pairWeight p) (fun z => bit (pairSelection z i)) = p i) ∧
    ∀ i j, i ≠ j →
      expect (pairWeight p) (fun z => bit (pairSelection z i) * bit (pairSelection z j)) ≤
        p i * p j / (1 + (1 - p i) * (1 - p j)) := by
  classical
  let r := fun i => p i / (1 - p i)
  let C := (∑ i, r i) + 2
  have hr : ∀ i, 0 ≤ r i := fun i => div_nonneg (hp i).1 (by linarith [(hp i).2])
  have hC : 0 < C := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hr i)
    dsimp [C]
    linarith
  have hden : ∀ i, 1 - p i ≠ 0 := fun i => ne_of_gt (by linarith [(hp i).2])
  have hrow : ∀ i, (∑ j, pairWeight p (i, j)) = r i * (2 - p i) / C := by
    intro i
    have hterm : ∀ j, pairWeight p (i, j) = r i / C * p j - if j = i then r i / C * p i else 0 := by
      intro j
      by_cases h : i = j
      · subst j; simp [pairWeight]
      · simp [pairWeight, h, Ne.symm h, r, C]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    simp [← Finset.mul_sum, hsum]
    ring
  have hcol : ∀ i, (∑ j, pairWeight p (j, i)) = (∑ j, r j) * p i / C - r i * p i / C := by
    intro i
    have hterm : ∀ j, pairWeight p (j, i) = r j * p i / C - if j = i then r i * p i / C else 0 := by
      intro j
      by_cases h : j = i
      · subst j; simp [pairWeight]
      · simp [pairWeight, h, r, C]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    simp [← Finset.sum_div, ← Finset.sum_mul]
  have hfirst : ∀ i, expect (pairWeight p) (fun z => bit (pairSelection z i)) = p i := by
    intro i
    rw [pair_first _ (by intro i; simp [pairWeight]), hrow, hcol]
    rw [← sub_div, ← add_div]
    apply (div_eq_iff (ne_of_gt hC)).mpr
    have hri : r i * (1 - p i) = p i := div_mul_cancel₀ _ (hden i)
    dsimp [C]
    nlinarith
  refine ⟨?_, ?_, hfirst, ?_⟩
  · intro z
    unfold pairWeight
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hr _) (hp _).1) hC.le
  · have hterm : ∀ i, r i * (2 - p i) = p i + r i := by
      intro i
      dsimp [r]
      field_simp [hden i]
      ring
    simp only [expect, mul_one, Fintype.sum_prod_type]
    simp_rw [hrow, ← Finset.sum_div, hterm]
    rw [Finset.sum_add_distrib, hsum]
    dsimp [C]
    apply (div_eq_one_iff_eq (ne_of_gt hC)).mpr
    ring
  · intro i j hij
    rw [pair_second _ i j hij]
    have hrat : ∀ k, p k ≤ r k := by
      intro k
      dsimp [r]
      apply (le_div_iff₀ (by linarith [(hp k).2])).mpr
      nlinarith [(hp k).1]
    have hrest : r i + r j + (2 - p i - p j) ≤ ∑ k, r k := by
      have hnonneg : ∀ k, 0 ≤ r k - p k := fun k => sub_nonneg.mpr (hrat k)
      have htwo := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({i, j} : Finset (Fin n)))
        (fun k _ _ => hnonneg k)
      simp [hij, Finset.sum_sub_distrib, hsum] at htwo
      linarith
    have hbound : (1 - p i) + (1 - p j) + (1 - p i) * (1 - p j) * ((1 - p i) + (1 - p j)) ≤
        C * ((1 - p i) * (1 - p j)) := by
      calc
        _ = (r i + r j + (2 - p i - p j) + 2) * ((1 - p i) * (1 - p j)) := by
          dsimp [r]
          field_simp [hden i, hden j]
          ring
        _ ≤ C * ((1 - p i) * (1 - p j)) := by
          apply mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
          exact mul_nonneg (by linarith [(hp i).2]) (by linarith [(hp j).2])
    have hd : 0 < 1 + (1 - p i) * (1 - p j) := by
      have : 0 ≤ (1 - p i) * (1 - p j) := mul_nonneg (by linarith [(hp i).2]) (by linarith [(hp j).2])
      linarith
    have hc : 0 < (1 - p i) * (1 - p j) := mul_pos (by linarith [(hp i).2]) (by linarith [(hp j).2])
    simp only [pairWeight, hij, Ne.symm hij, ↓reduceIte]
    change r i * p j / C + r j * p i / C ≤ p i * p j / (1 + (1 - p i) * (1 - p j))
    rw [← add_div]
    apply (div_le_div_iff₀ hC hd).mpr
    apply (mul_le_mul_iff_left₀ hc).mp
    have hidentity : ((1 - p i) * (1 - p j)) * ((r i * p j + r j * p i) * (1 + (1 - p i) * (1 - p j))) =
        (p i * p j) * ((1 - p i) + (1 - p j) + (1 - p i) * (1 - p j) * ((1 - p i) + (1 - p j))) := by
      dsimp [r]
      field_simp [hden i, hden j]
      ring
    rw [mul_comm _ ((1 - p i) * (1 - p j)), hidentity]
    calc
      _ ≤ (p i * p j) * (C * ((1 - p i) * (1 - p j))) :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg (hp i).1 (hp j).1)
      _ = _ := by ring
private def boundaryWeight {n : ℕ} (p : Fin n → ℝ) (r : Fin n)
    (z : Fin n × Fin n) : ℝ := if z.1 = r ∧ z.2 ≠ r then p z.2 else 0
private theorem boundary_law {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hsum : ∑ i, p i = 2)
    (r : Fin n) (hr : p r = 1) :
    (∀ z, 0 ≤ boundaryWeight p r z) ∧
    expect (boundaryWeight p r) (fun _ => 1) = 1 ∧
    (∀ i, expect (boundaryWeight p r) (fun z => bit (pairSelection z i)) = p i) ∧
    ∀ i j, i ≠ j →
      2 * p i * p j + 2 * (1 - p i - p j) *
        expect (boundaryWeight p r) (fun z => bit (pairSelection z i) * bit (pairSelection z j)) +
        (expect (boundaryWeight p r) (fun z => bit (pairSelection z i) * bit (pairSelection z j))) ^ 2 ≤
        3 * p i * p j := by
  classical
  have htail : (∑ i, if i = r then 0 else p i) = 1 := by
    have heq : ∀ i, (if i = r then 0 else p i) = p i - if i = r then p r else 0 := by
      intro i
      by_cases h : i = r <;> simp [h]
    simp_rw [heq]
    norm_num [Finset.sum_sub_distrib, hsum, hr]
  have hrow : ∀ i, (∑ j, boundaryWeight p r (i, j)) = if i = r then 1 else 0 := by
    intro i
    by_cases h : i = r
    · subst i
      simpa [boundaryWeight, ite_not] using htail
    · simp [boundaryWeight, h]
  have hcol : ∀ i, (∑ j, boundaryWeight p r (j, i)) = if i = r then 0 else p i := by
    intro i
    by_cases h : i = r <;> simp [boundaryWeight, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    unfold boundaryWeight
    split_ifs
    · exact (hp _).1
    · exact le_rfl
  · simp only [expect, mul_one, Fintype.sum_prod_type]
    simp_rw [hrow]
    simp
  · intro i
    rw [pair_first _ (by intro i; simp [boundaryWeight]), hrow, hcol]
    by_cases h : i = r <;> simp [h, hr]
  · intro i j hij
    rw [pair_second _ i j hij]
    by_cases hi : i = r
    · subst i
      have hj : j ≠ r := Ne.symm hij
      simp [boundaryWeight, hj, hr]
      nlinarith [sq_nonneg (p j), (hp j).1]
    · by_cases hj : j = r
      · subst j
        simp [boundaryWeight, hi, hr]
        nlinarith [sq_nonneg (p i), (hp i).1]
      · simp [boundaryWeight, hi, hj]
        nlinarith [mul_nonneg (hp i).1 (hp j).1]
private theorem exists_union_law {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hsum : ∑ i, p i = 2) :
    ∃ (w : ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
      (U : ((Fin n × Fin n) × (Fin n × Fin n)) → Selection n),
      (∀ z, 0 ≤ w z) ∧ expect w (fun _ => 1) = 1 ∧
      (∀ i, expect w (fun z => bit (U z i)) = 2 * p i - (p i) ^ 2) ∧
      ∀ i j, i ≠ j → expect w (fun z => bit (U z i) * bit (U z j)) ≤ 3 * p i * p j := by
  classical
  have hex : ∃ (w : Fin n × Fin n → ℝ),
      (∀ z, 0 ≤ w z) ∧ expect w (fun _ => 1) = 1 ∧
      (∀ i, expect w (fun z => bit (pairSelection z i)) = p i) ∧
      ∀ i j, i ≠ j →
        2 * p i * p j + 2 * (1 - p i - p j) * expect w (fun z => bit (pairSelection z i) * bit (pairSelection z j)) +
          (expect w (fun z => bit (pairSelection z i) * bit (pairSelection z j))) ^ 2 ≤ 3 * p i * p j := by
    by_cases hunit : ∃ r, p r = 1
    · obtain ⟨r, hr⟩ := hunit
      exact ⟨boundaryWeight p r, boundary_law p hp hsum r hr⟩
    · have hpi : ∀ i, 0 ≤ p i ∧ p i < 1 := by
        intro i
        exact ⟨(hp i).1, lt_of_le_of_ne (hp i).2 (by intro h; exact hunit ⟨i, h⟩)⟩
      obtain ⟨hw, ht, hf, hp2⟩ := interior_law p hpi hsum
      refine ⟨pairWeight p, hw, ht, hf, ?_⟩
      intro i j hij
      apply union_pair_bound (p i) (p j) _ (hpi i) (hpi j) _ (hp2 i j hij)
      exact Finset.sum_nonneg (fun z _ => mul_nonneg (hw z) (by unfold bit; positivity))
  obtain ⟨w, hw, ht, hf, hp2⟩ := hex
  refine ⟨fun z => w z.1 * w z.2,
    fun z i => pairSelection z.1 i || pairSelection z.2 i, ?_, ?_, ?_, ?_⟩
  · intro z
    exact mul_nonneg (hw _) (hw _)
  · have h := expect_independent w (fun _ => 1) (fun _ => 1)
    simpa [ht] using h
  · intro i
    exact (union_moments w pairSelection p ht hf i i).1
  · intro i j hij
    rw [(union_moments w pairSelection p ht hf i j).2]
    exact hp2 i j hij
theorem three_objective_sub_linear_sub_square_le_one {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hsum : ∑ i, p i = 2)
    (D : Dual n) (hD : DualFeasible D)
    (hα : ∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1)
    (hβ : ∀ i j, D.beta i j ≤ 0) :
    3 * objective p D - (∑ i, D.alpha i * p i) - (∑ i, (p i) ^ 2) ≤ 1 := by
  obtain ⟨w, U, hw, ht, hf, hp2⟩ := exists_union_law p hp hsum
  have hupper : expect w (fun z => quadratic D (U z)) ≤ 1 := by
    rw [← ht]
    exact Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hD (U z)) (hw z))
  have hfirst : ∀ i, (∑ z, w z * (D.alpha i * bit (U z i))) = D.alpha i * (2 * p i - (p i) ^ 2) := by
    intro i
    simp_rw [mul_left_comm (w _) (D.alpha i), ← Finset.mul_sum]
    exact congrArg (fun x => D.alpha i * x) (hf i)
  have hpair : ∀ i j, (∑ z, w z * (D.beta i j * (bit (U z i) * bit (U z j)))) =
      D.beta i j * expect w (fun z => bit (U z i) * bit (U z j)) := by
    intro i j
    simp_rw [mul_left_comm (w _) (D.beta i j), ← Finset.mul_sum]
    rfl
  have hidentity : expect w (fun z => quadratic D (U z)) =
      (∑ i, D.alpha i * (2 * p i - (p i) ^ 2)) +
        (∑ i, ∑ j, D.beta i j * expect w (fun z => bit (U z i) * bit (U z j))) / 2 := by
    unfold expect quadratic objective
    simp only [mul_add, mul_div, Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => hfirst i)
    · rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simpa only [expect, Finset.mul_sum] using hpair i j
  have hlinear : 2 * (∑ i, D.alpha i * p i) - (∑ i, (p i) ^ 2) ≤
      ∑ i, D.alpha i * (2 * p i - (p i) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_le_mul_of_nonneg_right (hα i).2 (sq_nonneg (p i))]
  have hquadratic : 3 * (∑ i, ∑ j, D.beta i j * (p i * p j)) ≤
      ∑ i, ∑ j, D.beta i j * expect w (fun z => bit (U z i) * bit (U z j)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j
      simp [D.beta_diag]
    · have h := mul_le_mul_of_nonpos_left (hp2 i j hij) (hβ i j)
      nlinarith
  unfold objective
  linarith
end Erdos1017.Selector
end
end
-- SharpSelectorCountCells
section
noncomputable section
open Set
open scoped BigOperators
namespace Erdos1017.Selector.Sharp
variable {n : ℕ}
theorem objective_scale (p : Fin n → ℝ) (D : Dual n) (r : ℝ) :
    objective (fun i => r * p i) D = r * (∑ i, D.alpha i * p i) +
      r ^ 2 * ((∑ i, ∑ j, D.beta i j * (p i * p j)) / 2) := by
  unfold objective
  have hlin : (∑ i, D.alpha i * (r * p i)) = r * ∑ i, D.alpha i * p i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hquad : (∑ i, ∑ j, D.beta i j * (r * p i * (r * p j))) =
      r ^ 2 * ∑ i, ∑ j, D.beta i j * (p i * p j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hlin, hquad]
  ring
theorem objective_le_middle_countCell (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hS : (∑ i, p i) ∈ Icc (2 : ℝ) 3)
    (D : Dual n) (hD : DualFeasible D)
    (hα : ∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1) (hβ : ∀ i j, D.beta i j ≤ 0) :
    objective p D ≤ (6 * (∑ i, p i) - (∑ i, p i) ^ 2) / 12 + (∑ i, (p i) ^ 2) / 3 := by
  let S : ℝ := ∑ i, p i
  let Q : ℝ := ∑ i, (p i) ^ 2
  let L : ℝ := ∑ i, D.alpha i * p i
  let B : ℝ := (∑ i, ∑ j, D.beta i j * (p i * p j)) / 2
  let r : ℝ := 2 / S
  have hS0 : 0 < S := by dsimp [S]; linarith [hS.1]
  have hr : r ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by norm_num) hS0.le, (div_le_one hS0).mpr hS.1⟩
  have hp' (i : Fin n) : r * p i ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hr.1 (hp i).1, (mul_le_mul_of_nonneg_left (hp i).2 hr.1).trans (by simpa using hr.2)⟩
  have hsum : ∑ i, r * p i = 2 := by
    rw [← Finset.mul_sum]
    change (2 / S) * S = 2
    exact div_mul_cancel₀ 2 hS0.ne'
  have hsq : (∑ i, (r * p i) ^ 2) = r ^ 2 * Q := by
    simp only [mul_pow, ← Finset.mul_sum]
    rfl
  have hlin : (∑ i, D.alpha i * (r * p i)) = r * L := by
    dsimp [L]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hthree := objective_le_sumTwo (fun i => r * p i) hp' hsum D hD
  have hfour := three_objective_sub_linear_sub_square_le_one
    (fun i => r * p i) hp' hsum D hD hα hβ
  rw [objective_scale, hsq] at hthree
  rw [objective_scale, hlin, hsq] at hfour
  change r * L + r ^ 2 * B ≤ (2 + r ^ 2 * Q) / 3 at hthree
  change 3 * (r * L + r ^ 2 * B) - r * L - r ^ 2 * Q ≤ 1 at hfour
  have hw3 : 0 ≤ S * (3 - S) / 2 := by
    have h : S ≤ 3 := hS.2
    positivity
  have hw4 : 0 ≤ S * (S - 2) / 4 := by
    have h : 2 ≤ S := hS.1
    positivity
  have hnonneg := add_nonneg
    (mul_nonneg hw3 (sub_nonneg.mpr hthree)) (mul_nonneg hw4 (sub_nonneg.mpr hfour))
  have hid : S * (3 - S) / 2 * ((2 + r ^ 2 * Q) / 3 - (r * L + r ^ 2 * B)) +
      S * (S - 2) / 4 * (1 - (3 * (r * L + r ^ 2 * B) - r * L - r ^ 2 * Q)) =
      (6 * S - S ^ 2) / 12 + Q / 3 - (L + B) := by
    dsimp [r]
    field_simp
    ring
  rw [hid] at hnonneg
  exact sub_nonneg.mp hnonneg
theorem value_le_middle_countCell (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hS : (∑ i, p i) ∈ Icc (2 : ℝ) 3) :
    value p ≤ (6 * (∑ i, p i) - (∑ i, p i) ^ 2) / 12 + (∑ i, (p i) ^ 2) / 3 := by
  obtain ⟨_, _, _, D, hD, hvalue, hα, hβ⟩ := value_attained p hp
  rw [← hvalue]
  exact objective_le_middle_countCell p hp hS D hD.1 hα hβ
theorem objective_le_large_countCell (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hS : 3 ≤ ∑ i, p i)
    (D : Dual n) (hD : DualFeasible D)
    (hα : ∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1) (hβ : ∀ i j, D.beta i j ≤ 0) :
    objective p D ≤ (∑ i, p i) / 4 + (∑ i, (p i) ^ 2) / (∑ i, p i) := by
  let S : ℝ := ∑ i, p i
  let Q : ℝ := ∑ i, (p i) ^ 2
  let L : ℝ := ∑ i, D.alpha i * p i
  let B : ℝ := (∑ i, ∑ j, D.beta i j * (p i * p j)) / 2
  let r : ℝ := 3 / S
  have hS0 : 0 < S := by dsimp [S]; linarith
  have hr : r ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by norm_num) hS0.le, (div_le_one hS0).mpr hS⟩
  have hp' (i : Fin n) : r * p i ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hr.1 (hp i).1, (mul_le_mul_of_nonneg_left (hp i).2 hr.1).trans (by simpa using hr.2)⟩
  have hsum : ∑ i, r * p i = 3 := by
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ 3 hS0.ne'
  have hB : B ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    exact Finset.sum_nonpos (fun i _ => Finset.sum_nonpos
      (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hβ i j) (mul_nonneg (hp i).1 (hp j).1)))
  have hmiddle := objective_le_middle_countCell (fun i => r * p i) hp'
    (by rw [hsum]; norm_num) D hD hα hβ
  rw [hsum, objective_scale] at hmiddle
  have hsq : (∑ i, (r * p i) ^ 2) = r ^ 2 * Q := by
    simp only [mul_pow, ← Finset.mul_sum]
    rfl
  rw [hsq] at hmiddle
  change r * L + r ^ 2 * B ≤ (6 * 3 - 3 ^ 2) / 12 + r ^ 2 * Q / 3 at hmiddle
  have hscaled := mul_le_mul_of_nonneg_left hmiddle (show 0 ≤ S / 3 by positivity)
  have hnormalize : S / 3 * (r * L + r ^ 2 * B) = L + r * B := by
    dsimp [r]
    field_simp
  have hright : S / 3 * ((6 * 3 - 3 ^ 2) / 12 + r ^ 2 * Q / 3) = S / 4 + Q / S := by
    dsimp [r]
    field_simp
    ring
  rw [hnormalize, hright] at hscaled
  have hpair := mul_nonneg (sub_nonneg.mpr hr.2) (neg_nonneg.mpr hB)
  change L + B ≤ S / 4 + Q / S
  nlinarith
theorem value_le_large_countCell (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hS : 3 ≤ ∑ i, p i) :
    value p ≤ (∑ i, p i) / 4 + (∑ i, (p i) ^ 2) / (∑ i, p i) := by
  obtain ⟨_, _, _, D, hD, hvalue, hα, hβ⟩ := value_attained p hp
  rw [← hvalue]
  exact objective_le_large_countCell p hp hS D hD.1 hα hβ
end Erdos1017.Selector.Sharp
end
end
-- SharpSelectorSmallTotal
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Erdos1017.Selector.Sharp
def appendZeroDual {m : ℕ} (D : Dual m) (n : ℕ) : Dual (m + n) where
  alpha := Fin.addCases D.alpha (fun _ => 0)
  beta := Fin.addCases (fun i => Fin.addCases (D.beta i) (fun _ => 0)) (fun _ _ => 0)
  beta_symm i j := by
    refine Fin.addCases ?_ ?_ i <;> intro i
    · refine Fin.addCases ?_ ?_ j <;> intro j
      · simpa using D.beta_symm i j
      · simp
    · refine Fin.addCases ?_ ?_ j <;> intro j <;> simp
  beta_diag i := by
    refine Fin.addCases ?_ ?_ i <;> intro i
    · simpa using D.beta_diag i
    · simp
theorem appendZeroDual_objective {m : ℕ} (D : Dual m) (n : ℕ) (p : Fin (m + n) → ℝ) :
    objective p (appendZeroDual D n) = objective (fun i => p (Fin.castAdd n i)) D := by
  simp [objective, appendZeroDual, Fin.sum_univ_add]
theorem appendZeroDual_feasible {m : ℕ} (D : Dual m) (hD : DualFeasible D) (n : ℕ) :
    DualFeasible (appendZeroDual D n) := by
  intro X
  rw [quadratic, appendZeroDual_objective]
  exact hD (fun i => X (Fin.castAdd n i))
theorem objective_le_smallTotal_error {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hs : ∑ i, p i ≤ 2)
    (D : Dual m) (hD : DualFeasible D) (n : ℕ) (hn : 0 < n)
    (hfill : 2 - (∑ i, p i) ≤ n) :
    objective p D ≤ (2 + ∑ i, (p i) ^ 2) / 3 + (2 - (∑ i, p i)) ^ 2 / (3 * n) := by
  let s : ℝ := 2 - ∑ i, p i
  let q := DustPaddedCells.target p s n
  have hs0 : 0 ≤ s := sub_nonneg.mpr hs
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hq := DustPaddedCells.target_cube p hp s hs0 n hn hfill
  have hsum : ∑ i, q i = 2 := by
    dsimp [q]
    rw [Fin.sum_univ_add]
    simp only [DustPaddedCells.target_head, DustPaddedCells.target_cell,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ s hnreal.ne']
    dsimp [s]
    ring
  have hsq : (∑ i, (q i) ^ 2) = (∑ i, (p i) ^ 2) + s ^ 2 / n := by
    dsimp [q]
    rw [Fin.sum_univ_add]
    simp only [DustPaddedCells.target_head, DustPaddedCells.target_cell,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  have hb := objective_le_sumTwo q hq hsum (appendZeroDual D n) (appendZeroDual_feasible D hD n)
  rw [appendZeroDual_objective, hsq] at hb
  change objective p D ≤ (2 + (∑ i, (p i) ^ 2)) / 3 + s ^ 2 / (3 * n)
  calc
    objective p D ≤ (2 + ((∑ i, (p i) ^ 2) + s ^ 2 / n)) / 3 := by
      simpa only [q, DustPaddedCells.target_head] using hb
    _ = _ := by ring
theorem objective_le_smallTotal {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hs : ∑ i, p i ≤ 2)
    (D : Dual m) (hD : DualFeasible D) :
    objective p D ≤ (2 + ∑ i, (p i) ^ 2) / 3 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let s : ℝ := 2 - ∑ i, p i
  have hs0 : 0 ≤ s := sub_nonneg.mpr hs
  obtain ⟨n, hn⟩ := exists_nat_gt (max s (s ^ 2 / (3 * ε)))
  have hnreal : (0 : ℝ) < n := hs0.trans_lt ((le_max_left _ _).trans_lt hn)
  have hn0 : 0 < n := by exact_mod_cast hnreal
  have hfill : s ≤ n := (le_max_left _ _).trans hn.le
  have hsmall : s ^ 2 / (3 * n) < ε := by
    have hb := (div_lt_iff₀ (show 0 < 3 * ε by positivity)).mp
      ((le_max_right _ _).trans_lt hn)
    apply (div_lt_iff₀ (show (0 : ℝ) < 3 * n by positivity)).mpr
    nlinarith
  exact (objective_le_smallTotal_error p hp hs D hD n hn0 hfill).trans
    (by change (2 + ∑ i, (p i) ^ 2) / 3 + s ^ 2 / (3 * n) ≤ _; linarith)
theorem value_le_smallTotal {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hs : ∑ i, p i ≤ 2) :
    value p ≤ (2 + ∑ i, (p i) ^ 2) / 3 := by
  obtain ⟨_, _, _, D, hD, hvalue, _, _⟩ := value_attained p hp
  rw [← hvalue]
  exact objective_le_smallTotal p hp hs D hD.1
end Erdos1017.Selector.Sharp
end
end
-- SharpMultipartiteSmallTotal
section
noncomputable section
open Filter Set
open scoped BigOperators
namespace Erdos1017.MultipartiteDust
theorem value_le_sumTwo_add_error {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : 0 ≤ s)
    (hT : (∑ i, p i) + s ≤ 2) (n : ℕ) (hn : 0 < n) (hsn : s ≤ n) :
    value p s ≤ (2 + ∑ i, (p i) ^ 2) / 3 + s ^ 2 / (3 * n) := by
  let q := DustPaddedCells.target p s n
  have hq := DustPaddedCells.target_cube p hp s hs n hn hsn
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ i, q i) = (∑ i, p i) + s := by
    dsimp [q]
    rw [Fin.sum_univ_add]
    simp only [DustPaddedCells.target_head, DustPaddedCells.target_cell,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  have hsquare : (∑ i, (q i) ^ 2) = (∑ i, (p i) ^ 2) + s ^ 2 / n := by
    dsimp [q]
    rw [Fin.sum_univ_add]
    simp only [DustPaddedCells.target_head, DustPaddedCells.target_cell,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  have hcell := (DustPaddedCells.finite_cell_value_error p hp s hs n hn hsn).1
  have hselector := Selector.Sharp.value_le_smallTotal q hq (hsum.trans_le hT)
  rw [hsquare] at hselector
  change 0 ≤ Selector.value q - value p s at hcell
  calc
    value p s ≤ Selector.value q := sub_nonneg.mp hcell
    _ ≤ _ := hselector
    _ = _ := by ring
theorem value_le_sumTwo {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : 0 ≤ s)
    (hT : (∑ i, p i) + s ≤ 2) :
    value p s ≤ (2 + ∑ i, (p i) ^ 2) / 3 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max s (s ^ 2 / (3 * ε)))
  have hnreal : (0 : ℝ) < n := hs.trans_lt ((le_max_left _ _).trans_lt hn)
  have hn0 : 0 < n := by exact_mod_cast hnreal
  have hsn : s ≤ n := (le_max_left _ _).trans hn.le
  have hsmall : s ^ 2 / (3 * (n : ℝ)) < ε := by
    have h := (div_lt_iff₀ (show 0 < 3 * ε by positivity)).mp
      ((le_max_right _ _).trans_lt hn)
    apply (div_lt_iff₀ (show (0 : ℝ) < 3 * n by positivity)).mpr
    nlinarith
  linarith [value_le_sumTwo_add_error p hp s hs hT n hn0 hsn]
end Erdos1017.MultipartiteDust
namespace Erdos1017.MultipartiteCountableDual
theorem value_le_sumTwo (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s) (hT : (∑' i, p i) + s ≤ 2) :
    value p s ≤ (2 + ∑' i, (p i) ^ 2) / 3 := by
  obtain ⟨D, hD, hvalue⟩ := exists_value_eq p (fun i => (hp i).1) hsum s
  rw [hvalue]
  have hsq : Summable (fun i => (p i) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hsum
    intro i
    nlinarith [(hp i).1, (hp i).2]
  apply le_of_tendsto (objective_restrict_tendsto p (fun i => (hp i).1) hsum s hD.1)
  apply Eventually.of_forall
  intro n
  have hprefix : (∑ i : Fin n, p i.val) ≤ ∑' i, p i := by
    simpa only [Fin.sum_univ_eq_sum_range] using
      hsum.sum_le_tsum (Finset.range n) (fun i _ => (hp i).1)
  have hprefixSq : (∑ i : Fin n, (p i.val) ^ 2) ≤ ∑' i, (p i) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (p i) ^ 2) n]
    exact hsq.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg (p i))
  have hv := MultipartiteDust.value_le_sumTwo (fun i : Fin n => p i.val)
    (fun i => hp i.val) s hs (by linarith)
  exact ((MultipartiteDust.objective_le_value (fun i : Fin n => p i.val) s (restrict n D)
    (restrict_mem_feasible hD n)).trans hv).trans (by linarith)
end Erdos1017.MultipartiteCountableDual
end
end
-- SharpMultipartiteCountCells
section
noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1017.MultipartiteDust
private theorem target_moments {m : ℕ} (p : Fin m → ℝ) (s : ℝ) (n : ℕ) (hn : 0 < n) :
    (∑ i, DustPaddedCells.target p s n i) = (∑ i, p i) + s ∧
      (∑ i, (DustPaddedCells.target p s n i) ^ 2) = (∑ i, (p i) ^ 2) + s ^ 2 / n := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  constructor <;> rw [Fin.sum_univ_add] <;>
    simp only [DustPaddedCells.target_head, DustPaddedCells.target_cell,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul] <;> field_simp
theorem value_le_middle_countCell {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : 0 ≤ s)
    (hT : ((∑ i, p i) + s) ∈ Icc (2 : ℝ) 3) :
    value p s ≤ (6 * ((∑ i, p i) + s) - ((∑ i, p i) + s) ^ 2) / 12 +
      (∑ i, (p i) ^ 2) / 3 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max s (s ^ 2 / (3 * ε)))
  have hnreal : (0 : ℝ) < n := hs.trans_lt ((le_max_left _ _).trans_lt hn)
  have hn0 : 0 < n := by exact_mod_cast hnreal
  have hsn : s ≤ n := (le_max_left _ _).trans hn.le
  have hsmall : s ^ 2 / (3 * (n : ℝ)) < ε := by
    have h := (div_lt_iff₀ (show 0 < 3 * ε by positivity)).mp
      ((le_max_right _ _).trans_lt hn)
    apply (div_lt_iff₀ (show (0 : ℝ) < 3 * n by positivity)).mpr
    nlinarith
  have hq := DustPaddedCells.target_cube p hp s hs n hn0 hsn
  have hm := target_moments p s n hn0
  have hb := Selector.Sharp.value_le_middle_countCell (DustPaddedCells.target p s n) hq
    (by rw [hm.1]; exact hT)
  rw [hm.1, hm.2] at hb
  have hcell := (DustPaddedCells.finite_cell_value_error p hp s hs n hn0 hsn).1
  have herr : (s ^ 2 / n) / 3 = s ^ 2 / (3 * (n : ℝ)) := by ring
  rw [add_div, herr] at hb
  linarith
theorem value_le_large_countCell {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : 0 ≤ s)
    (hT : 3 ≤ (∑ i, p i) + s) :
    value p s ≤ ((∑ i, p i) + s) / 4 + (∑ i, (p i) ^ 2) / ((∑ i, p i) + s) := by
  let T : ℝ := (∑ i, p i) + s
  have hT0 : 0 < T := by dsimp [T]; linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max s (s ^ 2 / (T * ε)))
  have hnreal : (0 : ℝ) < n := hs.trans_lt ((le_max_left _ _).trans_lt hn)
  have hn0 : 0 < n := by exact_mod_cast hnreal
  have hsn : s ≤ n := (le_max_left _ _).trans hn.le
  have hsmall : s ^ 2 / ((n : ℝ) * T) < ε := by
    have h := (div_lt_iff₀ (show 0 < T * ε by positivity)).mp
      ((le_max_right _ _).trans_lt hn)
    apply (div_lt_iff₀ (show (0 : ℝ) < n * T by positivity)).mpr
    nlinarith
  have hq := DustPaddedCells.target_cube p hp s hs n hn0 hsn
  have hm := target_moments p s n hn0
  have hb := Selector.Sharp.value_le_large_countCell (DustPaddedCells.target p s n) hq
    (by rw [hm.1]; exact hT)
  rw [hm.1, hm.2] at hb
  have hcell := (DustPaddedCells.finite_cell_value_error p hp s hs n hn0 hsn).1
  have herr : (s ^ 2 / n) / T = s ^ 2 / ((n : ℝ) * T) := by field_simp
  change Selector.value (DustPaddedCells.target p s n) ≤ T / 4 +
    ((∑ i, (p i) ^ 2) + s ^ 2 / n) / T at hb
  rw [add_div (∑ i, (p i) ^ 2) (s ^ 2 / n) T, herr] at hb
  change value p s ≤ T / 4 + (∑ i, (p i) ^ 2) / T + ε
  linarith
end Erdos1017.MultipartiteDust
namespace Erdos1017.MultipartiteCountableDual
private theorem prefix_facts (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hsum : Summable p) (s : ℝ) :
    Tendsto (fun n => (∑ i : Fin n, p i.val) + s) atTop (nhds ((∑' i, p i) + s)) ∧
      ∀ n, (∑ i : Fin n, p i.val) + s ≤ (∑' i, p i) + s ∧
        (∑ i : Fin n, (p i.val) ^ 2) ≤ ∑' i, (p i) ^ 2 := by
  have hsq : Summable (fun i => (p i) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hsum
    intro i
    nlinarith [(hp i).1, (hp i).2]
  constructor
  · have hpLimit : Tendsto (fun n => ∑ i : Fin n, p i.val) atTop (nhds (∑' i, p i)) := by
      simpa only [Fin.sum_univ_eq_sum_range] using hsum.hasSum.tendsto_sum_nat
    exact hpLimit.add_const s
  · intro n
    constructor
    · have h := hsum.sum_le_tsum (Finset.range n) (fun i _ => (hp i).1)
      rw [Fin.sum_univ_eq_sum_range]
      linarith
    · rw [Fin.sum_univ_eq_sum_range (fun i => (p i) ^ 2) n]
      exact hsq.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg (p i))
theorem value_le_middle_countCell (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s) (hT : ((∑' i, p i) + s) ∈ Icc (2 : ℝ) 3) :
    value p s ≤ (6 * ((∑' i, p i) + s) - ((∑' i, p i) + s) ^ 2) / 12 +
      (∑' i, (p i) ^ 2) / 3 := by
  by_cases heq : (∑' i, p i) + s = 2
  · have hb := value_le_sumTwo p hp hsum s hs heq.le
    rw [heq]
    linarith
  have hstrict : 2 < (∑' i, p i) + s := lt_of_le_of_ne hT.1 (Ne.symm heq)
  obtain ⟨D, hD, hvalue⟩ := exists_value_eq p (fun i => (hp i).1) hsum s
  rw [hvalue]
  have hf := prefix_facts p hp hsum s
  have hlimit := (((hf.1.const_mul 6).sub (hf.1.pow 2)).div_const 12).add_const
    ((∑' i, (p i) ^ 2) / 3)
  apply le_of_tendsto_of_tendsto
    (objective_restrict_tendsto p (fun i => (hp i).1) hsum s hD.1) hlimit
  filter_upwards [hf.1.eventually (lt_mem_nhds hstrict)] with n hn
  have hb := MultipartiteDust.value_le_middle_countCell (fun i : Fin n => p i.val)
    (fun i => hp i.val) s hs ⟨hn.le, (hf.2 n).1.trans hT.2⟩
  have ho := MultipartiteDust.objective_le_value (fun i : Fin n => p i.val) s (restrict n D)
    (restrict_mem_feasible hD n)
  linarith [(hf.2 n).2]
theorem value_le_large_countCell (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s) (hT : 3 ≤ (∑' i, p i) + s) :
    value p s ≤ ((∑' i, p i) + s) / 4 + (∑' i, (p i) ^ 2) / ((∑' i, p i) + s) := by
  by_cases heq : (∑' i, p i) + s = 3
  · have hb := value_le_middle_countCell p hp hsum s hs ⟨by linarith, heq.le⟩
    rw [heq] at hb ⊢
    linarith
  have hstrict : 3 < (∑' i, p i) + s := lt_of_le_of_ne hT (Ne.symm heq)
  have hpos : 0 < (∑' i, p i) + s := by linarith
  obtain ⟨D, hD, hvalue⟩ := exists_value_eq p (fun i => (hp i).1) hsum s
  rw [hvalue]
  have hf := prefix_facts p hp hsum s
  have hlimit := (hf.1.div_const 4).add
    ((tendsto_const_nhds (x := (∑' i, (p i) ^ 2))).div hf.1 hpos.ne')
  apply le_of_tendsto_of_tendsto
    (objective_restrict_tendsto p (fun i => (hp i).1) hsum s hD.1) hlimit
  filter_upwards [hf.1.eventually (lt_mem_nhds hstrict)] with n hn
  have hnpos : 0 < (∑ i : Fin n, p i.val) + s := by linarith
  have hb := MultipartiteDust.value_le_large_countCell (fun i : Fin n => p i.val)
    (fun i => hp i.val) s hs hn.le
  have ho := MultipartiteDust.objective_le_value (fun i : Fin n => p i.val) s (restrict n D)
    (restrict_mem_feasible hD n)
  have hdiv := div_le_div_of_nonneg_right (hf.2 n).2 hnpos.le
  change MultipartiteDust.objective (fun i : Fin n => p i.val) s (restrict n D) ≤
    ((∑ i : Fin n, p i.val) + s) / 4 + (∑' i, (p i) ^ 2) / ((∑ i : Fin n, p i.val) + s)
  linarith
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteSharpCountCells
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1017.MultipartiteModelValue
open MultipartiteComponentRealization CappedModel
local instance sharpCellLabelMeasurable : MeasurableSpace Label := ⊤
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem objective_sharp_countCells (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Label) (hq : Measurable q) (ha : 0 < anchor (μ := μ) q)
    (hmax : ∀ i, mass (μ := μ) q (.inl (some i)) ≤ anchor (μ := μ) q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = .inr () then 1 else 0) :
    let A := anchor (μ := μ) q
    let T := (1 - A) / A
    let σ := 1 - 2 * density W - A ^ 2
    0 ≤ σ ∧
      (T ∈ Icc (2 : ℝ) 3 → objective W ≤ A ^ 2 * (6 * T - T ^ 2) / 12 + σ / 3) ∧
      (3 ≤ T → objective W ≤ A ^ 2 * T / 4 + σ / T) := by
  let a := anchor (μ := μ) q
  let T := dust (μ := μ) q + ∑' i, heads (μ := μ) q i
  let Q := ∑' i, (heads (μ := μ) q i) ^ 2
  have hnorm : 1 + T = 1 / a := by
    simpa only [T, add_assoc] using normalized_mass q hq ha
  have hmult : a * (1 + T) = 1 := by rw [hnorm, mul_one_div, div_self ha.ne']
  have hsquare : a ^ 2 * (1 + T) ^ 2 = 1 := by rw [← mul_pow, hmult]; norm_num
  have hdensity : density W = a ^ 2 * (T + (T ^ 2 - Q) / 2) :=
    density_eq_own_profile W q hq ha hmax hsupport
  have htail : a ^ 2 * Q = 1 - 2 * density W - a ^ 2 := by nlinarith
  have hT : T = (1 - a) / a := (eq_div_iff ha.ne').mpr (by nlinarith [hmult])
  change 0 ≤ 1 - 2 * density W - a ^ 2 ∧
    ((1 - a) / a ∈ Icc (2 : ℝ) 3 → objective W ≤
      a ^ 2 * (6 * ((1 - a) / a) - ((1 - a) / a) ^ 2) / 12 +
        (1 - 2 * density W - a ^ 2) / 3) ∧
    (3 ≤ (1 - a) / a → objective W ≤ a ^ 2 * ((1 - a) / a) / 4 +
      (1 - 2 * density W - a ^ 2) / ((1 - a) / a))
  rw [← hT, ← htail]
  have hQ : 0 ≤ Q := tsum_nonneg (fun _ => sq_nonneg _)
  have hvalue := objective_le_own_value W hW q hq ha hmax hsupport
  refine ⟨mul_nonneg (sq_nonneg _) hQ, ?_, ?_⟩
  · intro hmiddle
    have hb := MultipartiteCountableDual.value_le_middle_countCell (heads (μ := μ) q)
      (heads_cube q ha hmax) (heads_summable q hq) (dust (μ := μ) q) (dust_nonneg q ha.le)
      (by simpa only [T, add_comm] using hmiddle)
    have hscaled := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    change a ^ 2 * MultipartiteCountableDual.value (heads (μ := μ) q) (dust (μ := μ) q) ≤
      a ^ 2 * ((6 * ((∑' i, heads (μ := μ) q i) + dust (μ := μ) q) -
        ((∑' i, heads (μ := μ) q i) + dust (μ := μ) q) ^ 2) / 12 + Q / 3) at hscaled
    have he : (∑' i, heads (μ := μ) q i) + dust (μ := μ) q = T := by dsimp [T]; ring
    rw [he] at hscaled
    nlinarith
  · intro hlarge
    have hb := MultipartiteCountableDual.value_le_large_countCell (heads (μ := μ) q)
      (heads_cube q ha hmax) (heads_summable q hq) (dust (μ := μ) q) (dust_nonneg q ha.le)
      (by simpa only [T, add_comm] using hlarge)
    have hscaled := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    have he : (∑' i, heads (μ := μ) q i) + dust (μ := μ) q = T := by dsimp [T]; ring
    rw [he] at hscaled
    calc
      objective W ≤ a ^ 2 * (T / 4 + Q / T) := hvalue.trans hscaled
      _ = _ := by ring
end Erdos1017.MultipartiteModelValue
namespace Erdos1017.MultipartiteClassMasses
open CappedModel MultipartiteComponentRealization
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
local instance sharpCellOptionMeasurable : MeasurableSpace (Option ι) := ⊤
local instance sharpCellLabelMeasurable : MeasurableSpace Label := ⊤
local instance sharpCellDecidableEq : DecidableEq ι := Classical.decEq ι
theorem objective_sharp_countCells (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (i : ι) (hpos : 0 < classMass μ q i) (hmax : ∀ j, classMass μ q j ≤ classMass μ q i) :
    let A := classMass μ q i
    let T := (1 - A) / A
    let σ := 1 - 2 * density W - A ^ 2
    0 ≤ σ ∧
      (T ∈ Icc (2 : ℝ) 3 → objective W ≤ A ^ 2 * (6 * T - T ^ 2) / 12 + σ / 3) ∧
      (3 ≤ T → objective W ≤ A ^ 2 * T / 4 + σ / T) := by
  obtain ⟨q', hq', hanchor, _, ha, hmax', hrel, _⟩ :=
    MultipartiteClassCoding.exists_anchored_coding q hq i hpos hmax
  have hs : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q' p.1 ≠ q' p.2 ∨ q' p.1 = .inr () then 1 else 0 := by
    filter_upwards [hsupport] with p hp
    by_cases he : q p.1 ≠ q p.2 ∨ q p.1 = none
    · have he' := (hrel p.1 p.2).mpr he
      simpa only [he, he', ite_true] using hp
    · have he' : ¬(q' p.1 ≠ q' p.2 ∨ q' p.1 = .inr ()) :=
        fun h => he ((hrel p.1 p.2).mp h)
      simpa only [he, he', ite_false] using hp
  have hb := MultipartiteModelValue.objective_sharp_countCells W hW q' hq' ha hmax' hs
  simpa only [anchor, mass, hanchor, classMass] using hb
theorem objective_le_sharp_smallPart (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (i : ι) (hpos : 0 < classMass μ q i) (ha : classMass μ q i ≤ 1 / 3)
    (hmax : ∀ j, classMass μ q j ≤ classMass μ q i) :
    objective W ≤ min (1 / 9) ((1 - 2 * density W) / 3 + 1 / 27) := by
  let a := classMass μ q i
  let T := (1 - a) / a
  let σ := 1 - 2 * density W - a ^ 2
  have hbounds := objective_sharp_countCells W hW q hq hsupport i hpos hmax
  change 0 ≤ σ ∧ (T ∈ Icc (2 : ℝ) 3 → objective W ≤ a ^ 2 * (6 * T - T ^ 2) / 12 + σ / 3) ∧
    (3 ≤ T → objective W ≤ a ^ 2 * T / 4 + σ / T) at hbounds
  have hT : 2 ≤ T := (le_div_iff₀ hpos).mpr (by dsimp [a]; linarith)
  have hnormalize : a ^ 2 * (1 + T) ^ 2 = 1 := by
    have ha0 : a ≠ 0 := hpos.ne'
    dsimp [T]
    field_simp
    ring
  have hcost := objective_le_class_bound_sq W hW q hq hsupport a hmax
  refine le_min ?_ ?_
  · have hsq : a ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by gcongr
    nlinarith
  · by_cases hmid : T ≤ 3
    · have hb := hbounds.2.1 ⟨hT, hmid⟩
      have hscalar : (6 * T - T ^ 2) / 12 ≤ 1 / 3 + (1 + T) ^ 2 / 27 := by
        have hp := mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ 13 * T - 20 by linarith)
        nlinarith
      have hscaled := mul_le_mul_of_nonneg_left hscalar (sq_nonneg a)
      dsimp only [σ] at hb
      nlinarith
    · have hlarge : 3 ≤ T := (lt_of_not_ge hmid).le
      have hb := hbounds.2.2 hlarge
      have hdiv : σ / T ≤ σ / 3 := div_le_div_of_nonneg_left hbounds.1 (by norm_num) hlarge
      have hscalar : T / 4 ≤ 1 / 3 + (1 + T) ^ 2 / 27 := by
        nlinarith [sq_nonneg (8 * T - 19)]
      have hscaled := mul_le_mul_of_nonneg_left hscalar (sq_nonneg a)
      dsimp only [σ] at hb hdiv
      nlinarith
end Erdos1017.MultipartiteClassMasses
end
end
-- MultipartiteSharpLargePart
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1017.MultipartiteModelValue
open MultipartiteComponentRealization CappedModel
local instance sharpLabelMeasurable : MeasurableSpace Label := ⊤
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem objective_le_third_missing_add_anchor_sq (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Label) (hq : Measurable q) (ha : 1 / 3 ≤ anchor (μ := μ) q)
    (hmax : ∀ i, mass (μ := μ) q (.inl (some i)) ≤ anchor (μ := μ) q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = .inr () then 1 else 0) :
    objective W ≤ (1 - 2 * density W + (anchor (μ := μ) q) ^ 2) / 3 := by
  let a := anchor (μ := μ) q
  have ha0 : 0 < a := by dsimp [a]; linarith
  let T := dust (μ := μ) q + ∑' i, heads (μ := μ) q i
  let Q := ∑' i, (heads (μ := μ) q i) ^ 2
  have hnorm : 1 + T = 1 / a := by
    simpa only [T, add_assoc] using normalized_mass q hq ha0
  have htotal : (∑' i, heads (μ := μ) q i) + dust (μ := μ) q ≤ 2 := by
    have hinv : 1 / a ≤ 3 := (div_le_iff₀ ha0).mpr (by dsimp [a]; linarith)
    dsimp only [T] at hnorm
    linarith
  have hmult : a * (1 + T) = 1 := by rw [hnorm, mul_one_div, div_self ha0.ne']
  have hsquare : a ^ 2 * (1 + T) ^ 2 = 1 := by rw [← mul_pow, hmult]; norm_num
  have hdensity : density W = a ^ 2 * (T + (T ^ 2 - Q) / 2) :=
    density_eq_own_profile W q hq ha0 hmax hsupport
  have htail : a ^ 2 * Q = 1 - 2 * density W - a ^ 2 := by nlinarith
  have hselector := MultipartiteCountableDual.value_le_sumTwo (heads (μ := μ) q)
    (heads_cube q ha0 hmax) (heads_summable q hq) (dust (μ := μ) q)
    (dust_nonneg q ha0.le) htotal
  have hscaled := mul_le_mul_of_nonneg_left hselector (sq_nonneg a)
  have hvalue := objective_le_own_value W hW q hq ha0 hmax hsupport
  change a ^ 2 * MultipartiteCountableDual.value (heads (μ := μ) q) (dust (μ := μ) q) ≤
    a ^ 2 * ((2 + Q) / 3) at hscaled
  change objective W ≤ (1 - 2 * density W + a ^ 2) / 3
  nlinarith
end Erdos1017.MultipartiteModelValue
namespace Erdos1017.MultipartiteClassMasses
open CappedModel MultipartiteComponentRealization
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
local instance sharpOptionMeasurable : MeasurableSpace (Option ι) := ⊤
local instance sharpLabelMeasurable : MeasurableSpace Label := ⊤
local instance sharpDecidableEq : DecidableEq ι := Classical.decEq ι
theorem objective_le_sharp_largePart (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (i : ι) (ha : 1 / 3 ≤ classMass μ q i) (hmax : ∀ j, classMass μ q j ≤ classMass μ q i) :
    objective W ≤ min ((classMass μ q i) ^ 2)
      ((1 - 2 * density W + (classMass μ q i) ^ 2) / 3) := by
  have hpos : 0 < classMass μ q i := by linarith
  obtain ⟨q', hq', hanchor, _, ha', hmax', hrel, _⟩ :=
    MultipartiteClassCoding.exists_anchored_coding q hq i hpos hmax
  have hs : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q' p.1 ≠ q' p.2 ∨ q' p.1 = .inr () then 1 else 0 := by
    filter_upwards [hsupport] with p hp
    by_cases he : q p.1 ≠ q p.2 ∨ q p.1 = none
    · have he' := (hrel p.1 p.2).mpr he
      simpa only [he, he', ite_true] using hp
    · have he' : ¬(q' p.1 ≠ q' p.2 ∨ q' p.1 = .inr ()) :=
        fun h => he ((hrel p.1 p.2).mp h)
      simpa only [he, he', ite_false] using hp
  have hlarge : 1 / 3 ≤ anchor (μ := μ) q' := by
    simpa only [anchor, mass, hanchor, classMass] using ha
  have hb := MultipartiteModelValue.objective_le_third_missing_add_anchor_sq
    W hW q' hq' hlarge hmax' hs
  refine le_min (objective_le_class_bound_sq W hW q hq hsupport (classMass μ q i) hmax) ?_
  simpa only [anchor, mass, hanchor, classMass] using hb
end Erdos1017.MultipartiteClassMasses
end
end
-- FullForwardSharpSelector
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem endpoint_sharp_selector_bounds (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (i : S.I) (hpos : 0 < S.forwardClassMass q i)
    (hmax : ∀ j, S.forwardClassMass q j ≤ S.forwardClassMass q i) :
    let A := S.forwardClassMass q i
    let h := 1 - 2 * density hq.endpoint
    let T := (1 - A) / A
    let σ := h - A ^ 2
    objective hq.endpoint ≤ A ^ 2 ∧ 0 ≤ σ ∧
      (A ≤ 1 / 3 → objective hq.endpoint ≤ min (1 / 9) (h / 3 + 1 / 27)) ∧
      (1 / 3 ≤ A → objective hq.endpoint ≤ (h + A ^ 2) / 3) ∧
      (T ∈ Icc (2 : ℝ) 3 → objective hq.endpoint ≤ A ^ 2 * (6 * T - T ^ 2) / 12 + σ / 3) ∧
      (3 ≤ T → objective hq.endpoint ≤ A ^ 2 * T / 4 + σ / T) := by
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
  have hcells := MultipartiteClassMasses.objective_sharp_countCells hq.endpoint
    (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by filter_upwards [hs] with p hp; split_ifs at hp ⊢ <;> exact hp) i hpos hmax
  refine ⟨hcost, hcells.1, ?_, ?_, hcells.2.1, hcells.2.2⟩
  · intro ha
    exact MultipartiteClassMasses.objective_le_sharp_smallPart hq.endpoint
      (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
      (by filter_upwards [hs] with p hp; split_ifs at hp ⊢ <;> exact hp) i hpos ha hmax
  · intro ha
    exact (MultipartiteClassMasses.objective_le_sharp_largePart hq.endpoint
      (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
      (by filter_upwards [hs] with p hp; split_ifs at hp ⊢ <;> exact hp) i ha hmax).trans
      (min_le_right _ _)
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
end
end
-- SmallFlowRecipientSets
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem exists_positive_subset_measureReal_lt (C₀ : Set Ω)
    (hC₀ : MeasurableSet C₀) (hpos : 0 < μ C₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ C ⊆ C₀, MeasurableSet C ∧ 0 < μ.real C ∧ μ.real C < ε := by
  let a := μ.real C₀
  have ha : 0 < a := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  let t := min (1 / 2 : ℝ) (ε / (2 * a))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let w : Fin 2 → ℝ := ![t, 1 - t]
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i
    · exact ht.le
    · exact sub_nonneg.mpr ht1
  have hsum : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_two]
  obtain ⟨L, hL, hmass⟩ := exists_atomless_class_labels_of_masses
    C₀ hC₀ hpos (by decide : 0 < 2) w hw hsum
  refine ⟨C₀ ∩ L ⁻¹' {0}, inter_subset_left,
    hC₀.inter (hL.measurable (measurableSet_singleton 0)), ?_, ?_⟩
  · rw [hmass]
    exact mul_pos ha ht
  · rw [hmass]
    change a * t < ε
    have hle : a * t ≤ ε / 2 := by
      have h := mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) (ε / (2 * a))) ha.le
      have he : a * (ε / (2 * a)) = ε / 2 := by field_simp
      exact h.trans_eq he
    linarith
theorem exists_positive_subset_mass_add_integral_lt (C₀ : Set Ω)
    (hC₀ : MeasurableSet C₀) (hpos : 0 < μ C₀)
    (f : Ω → ℝ) (hf : Integrable f μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C ⊆ C₀, MeasurableSet C ∧ 0 < μ.real C ∧
      μ.real C + (∫ x in C, f x ∂μ) < ε := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hf.2.ne
    (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε))
  let δ₁ := min δ 1
  have hδ₁ : 0 < δ₁ := lt_min hδ (by simp)
  have hfinite : δ₁ ≠ ∞ := ne_of_lt ((min_le_right δ 1).trans_lt (by simp))
  have hreal : 0 < δ₁.toReal := ENNReal.toReal_pos hδ₁.ne' hfinite
  obtain ⟨C, hCC, hC, hCpos, hCsmall⟩ := exists_positive_subset_measureReal_lt
    C₀ hC₀ hpos (min (ε / 2) δ₁.toReal) (lt_min (half_pos hε) hreal)
  have hμlt : μ C < δ₁ := (ENNReal.toReal_lt_toReal (measure_ne_top μ C) hfinite).mp
    (hCsmall.trans_le (min_le_right _ _))
  have hint : (∫⁻ x in C, ‖f x‖ₑ ∂μ) < ENNReal.ofReal (ε / 2) :=
    hsmall C (hμlt.trans_le (min_le_left _ _))
  have hnorm : ‖∫ x in C, f x ∂μ‖ < ε / 2 := by
    apply (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp
    rw [ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm f).trans_lt hint
  refine ⟨C, hCC, hC, hCpos, ?_⟩
  have hmass : μ.real C < ε / 2 := hCsmall.trans_le (min_le_left _ _)
  rw [Real.norm_eq_abs] at hnorm
  have hle := le_abs_self (∫ x in C, f x ∂μ)
  linarith
theorem exists_positive_small_flow_recipient (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (C₀ : Set Ω)
    (hC₀ : MeasurableSet C₀) (hpos : 0 < μ C₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ C ⊆ C₀, MeasurableSet C ∧ 0 < μ.real C ∧
      μ.real C + (∫ x in C, MissingFlow.receipt μ q x ∂μ) < ε :=
  exists_positive_subset_mass_add_integral_lt C₀ hC₀ hpos (MissingFlow.receipt μ q)
    (MissingFlow.integrable_marginals hq).1 ε hε
end Erdos1017.CappedModel
end
end
