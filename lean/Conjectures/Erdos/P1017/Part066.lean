import Conjectures.Erdos.P1017.Part057

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedUniversalBadTopology
section
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {r p : S.I}
private theorem no_zero_rectangle_at_equal_saturated_score
    (hpair : S.IsSaturatedAtomPair r p)
    {d c t : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (H L : Set Ω) (hH : MeasurableSet H) (hL : MeasurableSet L)
    (hHpos : 0 < μ H) (hLpos : 0 < μ L)
    (hscoreH : ∀ᵐ x ∂μ.restrict H, (r.val + p.val : Lp ℝ 2 μ) x = t)
    (hscoreL : ∀ᵐ x ∂μ.restrict L, (r.val + p.val : Lp ℝ 2 μ) x = t)
    (hzero : ∀ᵐ q ∂(μ.restrict H).prod (μ.restrict L), shiftedKernel W m q.1 q.2 = 0)
    (hdegree : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 L hL⟫ <
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 H hH⟫) : False := by
  have hstrict := hpair.score_increases_across_missing_sets hW hd hgap hell
    H L hH hL hHpos hLpos hzero hdegree
  rw [KernelOperator.normalizedSetL2_inner_eq_of_ae_eq H hH hHpos _ t hscoreH,
    KernelOperator.normalizedSetL2_inner_eq_of_ae_eq L hL hLpos _ t hscoreL] at hstrict
  exact (lt_irrefl t) hstrict
private theorem equal_saturated_score_atom_missing_null
    (hpair : S.IsSaturatedAtomPair r p) (k : S.I)
    {d c t : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (E : Set Ω) (hE : MeasurableSet E)
    (hscore : ∀ᵐ x ∂μ.restrict E, (r.val + p.val : Lp ℝ 2 μ) x = t)
    (hpos : 0 < μ (E ∩ {x | S.ρ x = k.val})) :
    μ (E ∩ KernelOperator.wholeFiberMissingSet S.ρ k.val) = 0 := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let v := wholeRowDegree k.val
  let F := E ∩ {x | S.ρ x = k.val}
  let N := KernelOperator.wholeFiberMissingSet S.ρ k.val
  let T := E ∩ N
  let Llo := T ∩ {x | g x < v}
  let Lhi := T ∩ {x | v < g x}
  have hF : MeasurableSet F := hE.inter (S.hfibers k.val k.property).1
  have hN : MeasurableSet N :=
    KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ k.val
  have hT : MeasurableSet T := hE.inter hN
  have hLlo : MeasurableSet Llo := hT.inter
    (measurableSet_lt (Lp.stronglyMeasurable g).measurable measurable_const)
  have hLhi : MeasurableSet Lhi := hT.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable g).measurable)
  have hscoreF : ∀ᵐ x ∂μ.restrict F, (r.val + p.val : Lp ℝ 2 μ) x = t :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hscore
  have hscoreLo : ∀ᵐ x ∂μ.restrict Llo, (r.val + p.val : Lp ℝ 2 μ) x = t :=
    ae_mono (Measure.restrict_mono (show Llo ⊆ E from fun _ hx => hx.1.1) le_rfl) hscore
  have hscoreHi : ∀ᵐ x ∂μ.restrict Lhi, (r.val + p.val : Lp ℝ 2 μ) x = t :=
    ae_mono (Measure.restrict_mono (show Lhi ⊆ E from fun _ hx => hx.1.1) le_rfl) hscore
  have hdegreeF : ∀ᵐ x ∂μ.restrict F, g x = v :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
      (wholeRowFiber_degree W m S.ρ k.val (S.hfibers k.val k.property).2.2.2)
  have haverageF := KernelOperator.normalizedSetL2_inner_eq_of_ae_eq F hF hpos g v hdegreeF
  have hzeroFull := KernelOperator.ae_zero_fiber_prod_missingSet
    (shiftedKernel W m) S.ρ S.hρ k.val
    ((S.hfibers k.val k.property).2.2.2.rows.mono (fun _ hx => hx.1))
    (shiftedKernel_measurable W m) (hW.moment_mem.mono (fun _ hx => hx.1))
  have hzeroF (L : Set Ω) (hLN : L ⊆ N) :
      ∀ᵐ q ∂(μ.restrict F).prod (μ.restrict L), shiftedKernel W m q.1 q.2 = 0 :=
    ae_mono (Measure.prod_mono (Measure.restrict_mono inter_subset_right le_rfl)
      (Measure.restrict_mono hLN le_rfl)) hzeroFull
  have hLoNull : μ Llo = 0 := by
    by_contra hn
    have hLpos : 0 < μ Llo := pos_iff_ne_zero.mpr hn
    have hlt := KernelOperator.normalizedSetL2_inner_lt_of_ae_lt Llo hLlo hLpos g v
      ((ae_restrict_mem hLlo).mono (fun _ hx => hx.2))
    have hdegree : ⟪g, KernelOperator.normalizedSetL2 Llo hLlo⟫ <
        ⟪g, KernelOperator.normalizedSetL2 F hF⟫ := by rwa [haverageF]
    exact no_zero_rectangle_at_equal_saturated_score hpair hW hd hgap hell
      F Llo hF hLlo hpos hLpos hscoreF hscoreLo
      (hzeroF Llo (fun _ hx => hx.1.2)) hdegree
  have hHiNull : μ Lhi = 0 := by
    by_contra hn
    have hLpos : 0 < μ Lhi := pos_iff_ne_zero.mpr hn
    have hgt := KernelOperator.normalizedSetL2_inner_gt_of_ae_gt Lhi hLhi hLpos g v
      ((ae_restrict_mem hLhi).mono (fun _ hx => hx.2))
    have hdegree : ⟪g, KernelOperator.normalizedSetL2 F hF⟫ <
        ⟪g, KernelOperator.normalizedSetL2 Lhi hLhi⟫ := by rwa [haverageF]
    have hzero : ∀ᵐ q ∂(μ.restrict Lhi).prod (μ.restrict F),
        shiftedKernel W m q.1 q.2 = 0 := by
      filter_upwards [(Measure.measurePreserving_swap
        (μ := μ.restrict Lhi) (ν := μ.restrict F)).quasiMeasurePreserving.ae
          (hzeroF Lhi (fun _ hx => hx.1.2)),
        ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
          (shiftedMoment_symm W m)] with q hz hs
      change shiftedKernel W m q.2 q.1 = 0 at hz
      exact hs.symm.trans hz
    exact no_zero_rectangle_at_equal_saturated_score hpair hW hd hgap hell
      Lhi F hLhi hF hLpos hpos hscoreHi hscoreF hzero hdegree
  have hzeroT := hzeroF T inter_subset_right
  have hne : ∀ᵐ q ∂(μ.restrict F).prod (μ.restrict T), g q.1 ≠ g q.2 := by
    filter_upwards [hzeroT,
      ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) S.hdegreeNe,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hF),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hT)] with q hz hn hx hy
    exact hn ⟨hz, fun he => hy.2.1 (he.symm.trans hx.2)⟩
  obtain ⟨x, _, hxg, hxne⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (hdegreeF.and (Measure.ae_ae_of_ae_prod hne))
  have hcover : ∀ᵐ z ∂μ, z ∈ T → z ∈ Llo ∪ Lhi := by
    apply (ae_restrict_iff' hT).mp
    filter_upwards [hxne, ae_restrict_mem hT] with z hz hTz
    change g x ≠ g z at hz
    have hneq : g z ≠ v := fun he => hz (hxg.trans he.symm)
    exact (lt_or_gt_of_ne hneq).elim (fun h => Or.inl ⟨hTz, h⟩) (fun h => Or.inr ⟨hTz, h⟩)
  have hle := (measure_mono_ae hcover).trans (measure_union_le Llo Lhi)
  rw [hLoNull, hHiNull, zero_add] at hle
  exact le_antisymm hle bot_le
theorem ae_equal_saturated_score_missing_iff_sameAtom
    (hpair : S.IsSaturatedAtomPair r p)
    {d c t : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (E : Set Ω) (hE : MeasurableSet E)
    (hscore : ∀ᵐ x ∂μ.restrict E, (r.val + p.val : Lp ℝ 2 μ) x = t) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ E → q.2 ∈ E →
      (adjacencyKernel W q.1 q.2 = 0 ↔ q ∈ S.sameAtomRelation) := by
  let : Countable S.I := S.hI.to_subtype
  have hatom : ∀ᵐ q ∂μ.prod μ, ∀ k : S.I, q.1 ∈ E → S.ρ q.1 = k.val →
      q.2 ∈ E → q ∉ actualZeroRelation W m S.ρ := by
    apply ae_all_iff.mpr
    intro k
    by_cases hpos : 0 < μ (E ∩ {x | S.ρ x = k.val})
    · have hnull := equal_saturated_score_atom_missing_null hpair k hW hd hgap hell E hE hscore hpos
      have hnot := measure_eq_zero_iff_ae_notMem.mp hnull
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hnot,
        S.ae_kernel_eq_fiber_row k.val k.property] with q hn hk hx hlabel hy hZ
      apply hn
      refine ⟨hy, ?_⟩
      have hne : S.ρ q.2 ≠ k.val := fun he => hZ.2 (hlabel.trans he.symm)
      have hz : k.val q.2 = 0 := (hk hlabel).symm.trans hZ.1
      exact ⟨hne, hz.le⟩
    · have hnull : μ (E ∩ {x | S.ρ x = k.val}) = 0 :=
        le_antisymm (le_of_not_gt hpos) bot_le
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (measure_eq_zero_iff_ae_notMem.mp hnull)] with q hn hx hk _ _
      exact hn ⟨hx, hk⟩
  have hnoZ : ∀ᵐ q ∂μ.prod μ, q.1 ∈ E → q.2 ∈ E →
      q ∉ actualZeroRelation W m S.ρ := by
    filter_upwards [hatom,
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hatom,
      S.hDcomplete, (hW.strict_gap_structure hd hgap).strict_support,
      actualZeroRelation_symm W m S.ρ] with q ha hb hD hs hsym hx hy hZ
    by_cases hxD : q.1 ∈ S.D
    · by_cases hyD : q.2 ∈ S.D
      · have hone := hD hxD hyD
        have hz : shiftedMoment W m q = 0 := hZ.1
        rw [hz] at hs
        simp only [lt_self_iff_false, ↓reduceIte] at hs
        linarith
      · have hat : q.2 ∈ ⋃ k ∈ S.I, {z | S.ρ z = k} := by
          simpa only [S.hDeq, mem_compl_iff, not_not] using hyD
        obtain ⟨k, hk⟩ := mem_iUnion.mp hat
        obtain ⟨hkI, hlabel⟩ := mem_iUnion.mp hk
        exact hb ⟨k, hkI⟩ hy hlabel hx (hsym.mp hZ)
    · have hat : q.1 ∈ ⋃ k ∈ S.I, {z | S.ρ z = k} := by
        simpa only [S.hDeq, mem_compl_iff, not_not] using hxD
      obtain ⟨k, hk⟩ := mem_iUnion.mp hat
      obtain ⟨hkI, hlabel⟩ := mem_iUnion.mp hk
      exact ha ⟨k, hkI⟩ hx hlabel hy hZ
  filter_upwards [hnoZ, S.ae_zero_iff_sameAtom_or_relation hW hd hgap,
    (hW.strict_gap_structure hd hgap).strict_support, hW.moment_mem] with q hn hz hs hm hx hy
  constructor
  · intro hG
    have hM : shiftedKernel W m q.1 q.2 = 0 := by
      apply le_antisymm _ hm.1
      by_contra hnot
      have hpos : 0 < shiftedMoment W m q := lt_of_not_ge hnot
      rw [ite_eq_left hpos] at hs
      change adjacencyKernel W q.1 q.2 = 1 at hs
      linarith
    exact (hz.mp hM).resolve_right (hn hx hy)
  · intro hsame
    have hM : shiftedMoment W m q = 0 := hz.mpr (Or.inl hsame)
    rw [hM] at hs
    simpa only [adjacencyKernel, Prod.mk.eta, lt_self_iff_false, ↓reduceIte] using hs
theorem UniversalPhysicalPrimal.ae_universalUpperE2Bad_missing_iff_sameAtom
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) < 3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ S.universalUpperE2BadRegion r p d c →
      q.2 ∈ S.universalUpperE2BadRegion r p d c →
        (adjacencyKernel W q.1 q.2 = 0 ↔ q ∈ S.sameAtomRelation) := by
  let B := S.universalUpperE2BadRegion r p d c
  have hB : MeasurableSet B := S.measurableSet_universalUpperE2BadRegion r p d c
  have hU : MeasurableSet (S.universalPartnerCommonRegion r p) :=
    S.measurableSet_universalPartnerCommonRegion r p
  have hcommon := P.ae_universalUpperE2Bad_subset_common S r p hpair hW hd hgap hN hA
    hAhalf hell hmargin
  have hpPos := (ae_restrict_iff' hU).mp (S.ae_partner_row_pos_on_universalCommon r p)
  have hscore : ∀ᵐ x ∂μ.restrict B, (r.val + p.val : Lp ℝ 2 μ) x = -2 * m := by
    filter_upwards [P.ae_universalUpperE2Bad_partner_charge S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin, ae_restrict_mem hB,
      ae_restrict_of_ae hcommon, ae_restrict_of_ae hpPos,
      ae_restrict_of_ae (S.ae_universal_row_pos_on_outside r hW hd hgap hN),
      ae_restrict_of_ae (S.ae_universalRootDeficit_eq_shifted_row r hW hd hgap),
      ae_restrict_of_ae (S.ae_universalRootDeficit_eq_shifted_row p hW hd hgap),
      ae_restrict_of_ae (Lp.coeFn_add r.val p.val)] with x hcharge hx hc hp hr heR heP hcoe
    have hxr : S.ρ x ≠ r.val := fun he => hx.1 (Or.inl he)
    have hrpos := hr hxr
    have hppos := hp (hc hx)
    simp only [universalRootDeficit, ite_eq_left hrpos, ite_eq_left hppos, mul_one] at heR heP
    rw [hcoe]
    change r.val x + p.val x = -2 * m
    linarith
  exact ae_equal_saturated_score_missing_iff_sameAtom hpair hW hd hgap hell.2 B hB hscore
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUpperE2UniversalCopyCap
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem ae_prod_restrict_imp (A B : Set Ω)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (P : Ω × Ω → Prop)
    (h : ∀ᵐ q ∂(μ.restrict A).prod (μ.restrict B), P q) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ A → q.2 ∈ B → P q := by
  rw [Measure.prod_restrict] at h
  exact ((ae_restrict_iff' (hA.prod hB)).mp h).mono
    (fun _ hq ha hb => hq ⟨ha, hb⟩)
private theorem missingSection_mass_eq_one_sub_degree (G : Ω → Ω → Bool)
    (hG : Measurable (Function.uncurry G)) (x : Ω) :
    μ.real (missingSection G x) =
      1 - ∫ z, (if G x z = true then (1 : ℝ) else 0) ∂μ := by
  let E := {z | G x z = true}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (hG.comp (measurable_const.prodMk measurable_id)) measurable_const
  have hM : missingSection G x = Eᶜ := by
    ext z
    cases h : G x z <;> simp [missingSection, E, h]
  rw [hM, measureReal_compl hE, probReal_univ]
  have he : E.indicator (fun _ => (1 : ℝ)) =
      fun z => if G x z = true then 1 else 0 := by
    funext z
    simp [Set.indicator, E]
  rw [← he, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
private theorem missing_row_le_mass (G : Ω → Ω → Bool)
    (hG : Measurable (Function.uncurry G)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (hbound : ∀ x y, ‖Y x y‖ ≤ 3)
    (P : Set Ω) (hP : MeasurableSet P) (x y : Ω) (v ell : ℝ)
    (hell : 0 ≤ ell)
    (hrow : ∀ᵐ z ∂μ, G x z = false →
      (z ∈ P → Y y z ≤ ell) ∧ (z ∉ P → Y y z ≤ v)) :
    (∫ z in missingSection G x, Y y z ∂μ) ≤
      v * μ.real (missingSection G x \ P) + ell * μ.real P := by
  let M := missingSection G x
  have hM : MeasurableSet M := measurableSet_missingSection G hG x
  have hMP : MeasurableSet (M \ P) := hM.diff hP
  have hYi : Integrable (Y y) μ := Integrable.of_bound
    (hY.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 3
    (Eventually.of_forall (hbound y))
  have hIM : Integrable ((M \ P).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hMP
  have hIP : Integrable (P.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hP
  have hle : M.indicator (Y y) ≤ᵐ[μ]
      fun z => v * (M \ P).indicator (fun _ => (1 : ℝ)) z +
        ell * P.indicator (fun _ => (1 : ℝ)) z := by
    filter_upwards [hrow] with z hz
    by_cases hm : z ∈ M
    · have hg : G x z = false := hm
      by_cases hp : z ∈ P
      · simpa [Set.indicator, hm, hp] using (hz hg).1 hp
      · simpa [Set.indicator, hm, hp] using (hz hg).2 hp
    · by_cases hp : z ∈ P <;> simp [Set.indicator, hm, hp, hell]
  have hi := integral_mono_ae (hYi.indicator hM)
    ((hIM.const_mul v).add (hIP.const_mul ell)) hle
  change (∫ z, M.indicator (Y y) z ∂μ) ≤
    ∫ z, v * (M \ P).indicator (fun _ => (1 : ℝ)) z +
      ell * P.indicator (fun _ => (1 : ℝ)) z ∂μ at hi
  rw [integral_add (hIM.const_mul v) (hIP.const_mul ell),
    integral_const_mul, integral_const_mul] at hi
  simp only [integral_indicator hM, integral_indicator hMP, integral_indicator hP,
    setIntegral_const, smul_eq_mul, mul_one] at hi
  exact hi
end Erdos1017.IndependentAtomCopy
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m c : ℝ}
private theorem ae_physical_missing_mass_le_of_original_degree_ge
    {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (B : Set Ω) (t : ℝ)
    (hdegree : ∀ᵐ x ∂μ.restrict B, t ≤ ∫ z, adjacencyKernel W x z ∂μ) :
    ∀ᵐ x ∂μ.restrict B,
      μ.real (IndependentAtomCopy.missingSection
        (PhysicalRepresentative.adjacency W m) x) ≤ 1 - t := by
  have hsections := Measure.ae_ae_of_ae_prod
    (PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support)
  filter_upwards [hdegree, ae_restrict_of_ae hsections] with x hx hsec
  have heq : (∫ z, (if PhysicalRepresentative.adjacency W m x z = true
      then (1 : ℝ) else 0) ∂μ) = ∫ z, adjacencyKernel W x z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hsec] with z hz
    exact hz.symm
  rw [IndependentAtomCopy.missingSection_mass_eq_one_sub_degree
    (PhysicalRepresentative.adjacency W m)
    (PhysicalRepresentative.measurable_adjacency W m) x, heq]
  linarith
private theorem ae_physical_missing_same_atom_or_relation
    (S : SelectedHighLowStructure W m) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ q ∂μ.prod μ,
      PhysicalRepresentative.adjacency W m q.1 q.2 = false →
        q ∈ S.sameAtomRelation ∨ q ∈ actualZeroRelation W m S.ρ := by
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  filter_upwards [hW.moment_mem, hs,
    PhysicalRepresentative.adjacency_moment_ae_eq W m hs,
    S.ae_zero_iff_sameAtom_or_relation hW hd hgap]
    with q hmem hsupport hphysical hzero hG
  have hA : adjacencyKernel W q.1 q.2 = 0 := by
    change adjacencyKernel W q.1 q.2 = _ at hphysical
    rw [hphysical, hG]
    norm_num
  have hM : shiftedKernel W m q.1 q.2 = 0 := by
    change shiftedMoment W m q = 0
    change W.moment CappedColor.adjacency q =
      if 0 < shiftedMoment W m q then 1 else 0 at hsupport
    have hn : ¬0 < shiftedMoment W m q := by
      intro hpos
      rw [ite_eq_left hpos] at hsupport
      change W.moment CappedColor.adjacency q = 0 at hA
      linarith
    exact le_antisymm (le_of_not_gt hn) hmem.1
  exact (hzero.mp hM)
private theorem ae_partner_fiber_missing_on_universalHole
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      ∀ᵐ z ∂μ.restrict {z | S.ρ z = p.val},
        PhysicalRepresentative.adjacency W m x z = false := by
  let H := S.universalPartnerHoleRegion r p
  let P := {z | S.ρ z = p.val}
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hP := (S.hfibers p.val p.property).1
  have hprod : ∀ᵐ q ∂(μ.restrict P).prod (μ.restrict H),
      PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
    have hle : (μ.restrict P).prod (μ.restrict H) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [ae_mono hle (S.ae_root_adjacency p hW hd hgap),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hP),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hH)]
      with q hrow hp hh
    by_cases hA : PhysicalRepresentative.adjacency W m q.1 q.2
    · exact False.elim (hh (Or.inr ((hrow hp).mp hA)))
    · exact Bool.eq_false_iff.mpr hA
  have hswap := (Measure.measurePreserving_swap
    (μ := μ.restrict H) (ν := μ.restrict P)).quasiMeasurePreserving.ae hprod
  have hprod' : ∀ᵐ q ∂(μ.restrict H).prod (μ.restrict P),
      PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
    filter_upwards [hswap] with q hq
    change PhysicalRepresentative.adjacency W m q.2 q.1 = false at hq
    simpa [PhysicalRepresentative.adjacency_symm W m q.1 q.2] using hq
  exact Measure.ae_ae_of_ae_prod hprod'
private theorem ae_universalHole_physical_missing_except_partner_le
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      μ.real (IndependentAtomCopy.missingSection
        (PhysicalRepresentative.adjacency W m) x \ {z | S.ρ z = p.val}) ≤
          1 - 2 * S.originalAtomMass r - S.originalAtomMass p := by
  let H := S.universalPartnerHoleRegion r p
  let P := {z | S.ρ z = p.val}
  let G := PhysicalRepresentative.adjacency W m
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hP := (S.hfibers p.val p.property).1
  have hV := ((S.hfibers r.val r.property).1.union hP).compl
  have hdeg : ∀ᵐ x ∂μ.restrict H,
      2 * S.originalAtomMass r ≤ ∫ z, adjacencyKernel W x z ∂μ := by
    apply (ae_restrict_iff' hH).mpr
    filter_upwards [(ae_restrict_iff' hV).mp
      (S.ae_universalPartner_exterior_degree_ge_twice_mass r p hpair hW hd hgap hell hN)]
      with x hx hHx
    exact hx (fun hmem => hHx (Or.inl hmem))
  have hM := ae_physical_missing_mass_le_of_original_degree_ge hW hd hgap H
    (2 * S.originalAtomMass r) hdeg
  have hPM := S.ae_partner_fiber_missing_on_universalHole r p hW hd hgap
  filter_upwards [hM, hPM] with x hx hpx
  let M := IndependentAtomCopy.missingSection G x
  have hMset := IndependentAtomCopy.measurableSet_missingSection G
    (PhysicalRepresentative.measurable_adjacency W m) x
  have heq : μ.real (M ∩ P) = μ.real P := by
    have hAE : (M ∩ P) =ᵐ[μ] P := by
      apply ((ae_restrict_iff' hP).mp hpx).mono
      intro z hz

      exact ⟨fun h => h.2, fun hp => ⟨hz hp, hp⟩⟩
    exact congrArg ENNReal.toReal (measure_congr hAE)
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := M) hP
  rw [heq] at hsplit
  change μ.real M ≤ 1 - 2 * S.originalAtomMass r at hx
  change μ.real (M \ P) ≤ _
  have hPeq : μ.real P = S.originalAtomMass p := rfl
  rw [hPeq] at hsplit
  linarith
private theorem UniversalPhysicalPrimal.ae_universalBad_physical_missing_mass_le
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict (S.universalUpperE2BadRegion r p d c),
      μ.real (IndependentAtomCopy.missingSection
        (PhysicalRepresentative.adjacency W m) x) ≤
          1 - 3 * S.originalAtomMass r + S.originalAtomMass p := by
  have hdegree := P.ae_universalUpperE2Bad_originalDegree_ge S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin
  filter_upwards [ae_physical_missing_mass_le_of_original_degree_ge hW hd hgap
    (S.universalUpperE2BadRegion r p d c)
    (3 * S.originalAtomMass r - S.originalAtomMass p) hdegree] with x hx
  linarith
private theorem universal_copy_cap_scalar {A b γ ell v : ℝ}
    (hA : 1 / 3 < A)
    (hcopy : (6 * A - 2) * v + γ ≤ b * ell)
    (hprice : b * ell - γ ≤ ell * (6 * A - 2)) : v ≤ ell := by
  have hcoef : 0 < 6 * A - 2 := by linarith
  nlinarith
private theorem universal_copy_budget_scalar {A b γ ell v m rh rb j : ℝ}
    (hm : m ≤ 0) (hj : 0 ≤ j)
    (hcopy : A * v + γ - m * j ≤ rh + rb)
    (hrowH : rh ≤ v * (1 - 2 * A - b) + b * ell)
    (hrowB : rb ≤ v * (1 - 3 * A + b)) :
    (6 * A - 2) * v + γ ≤ b * ell := by
  have hnonneg : 0 ≤ -m * j := mul_nonneg (by linarith) hj
  nlinarith
theorem UniversalPhysicalPrimal.ae_universalHole_missing_recipient_class
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerHoleRegion r p →
      PhysicalRepresentative.adjacency W m q.1 q.2 = false →
        S.ρ q.2 = p.val ∨ q ∈ S.sameAtomRelation ∨
          q.2 ∈ S.universalPartnerCommonRegion r p \
            S.universalUpperE2BadRegion r p d c := by
  let H := S.universalPartnerHoleRegion r p
  let B := S.universalUpperE2BadRegion r p d c
  let U := S.universalPartnerCommonRegion r p
  let I := {x | S.ρ x = r.val}
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hI := (S.hfibers r.val r.property).1
  have hHigh := (ae_restrict_iff' hH).mp
    (S.ae_universalPartnerHole_high r p hpair hW hd hgap hell.2)
  have hNeutral := (ae_restrict_iff' hI).mp hN
  have hHL : Disjoint S.H S.L := S.hpartition.2.2.2.2.1
  have hLN : Disjoint S.L S.N := S.hpartition.2.2.2.2.2.2
  filter_upwards [S.ae_physical_missing_same_atom_or_relation hW hd hgap,
    S.hrelation, P.ae_universalUpperE2_hole_bad_join S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support,
    Measure.quasiMeasurePreserving_fst.ae hHigh,
    Measure.quasiMeasurePreserving_snd.ae hHigh,
    Measure.quasiMeasurePreserving_snd.ae hNeutral]
    with q hzero hrel hjoin hphysical hxHigh hzHigh hzNeutral hx hG
  rcases hzero hG with hSame | hZ
  · exact Or.inr (Or.inl hSame)
  have hxS : q.1 ∈ S.H := hxHigh hx
  have hzL : q.2 ∈ S.L := by
    rcases hrel hZ with hcross | hcross
    · exact hcross.2.1
    · exact False.elim ((Set.disjoint_left.mp hHL) hxS hcross.2.1)
  by_cases hzP : S.ρ q.2 = p.val
  · exact Or.inl hzP
  have hzI : S.ρ q.2 ≠ r.val := by
    intro hr
    exact (Set.disjoint_left.mp hLN) hzL (hzNeutral hr)
  have hzH : q.2 ∉ H := by
    intro hh
    exact (Set.disjoint_left.mp hHL) (hzHigh hh) hzL
  have hzB : q.2 ∉ B := by
    intro hb
    have hA : adjacencyKernel W q.1 q.2 = 1 := hjoin hx hb
    change adjacencyKernel W q.1 q.2 = _ at hphysical
    rw [hphysical, hG] at hA
    norm_num at hA
  exact Or.inr (Or.inr ⟨by
    change q.2 ∉ {x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val} ∪ H
    intro h
    rcases h with (h | h) | h
    · exact hzI h
    · exact hzP h
    · exact hzH h, hzB⟩)
theorem UniversalPhysicalPrimal.ae_universalBad_missing_recipient_class
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalUpperE2BadRegion r p d c →
      PhysicalRepresentative.adjacency W m q.1 q.2 = false →
        q ∈ S.sameAtomRelation ∨
          q.2 ∈ S.universalGoodCommonRegion r p d c := by
  let B := S.universalUpperE2BadRegion r p d c
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let I := {z | S.ρ z = r.val}
  have hI := (S.hfibers r.val r.property).1
  have hU := S.measurableSet_universalPartnerCommonRegion r p
  have hbad := P.ae_universalUpperE2Bad_subset_common S r p hpair hW hd hgap hN
    hA hAhalf hell hmargin
  have hPpos := (ae_restrict_iff' hU).mp
    (S.ae_partner_row_pos_on_universalCommon r p)
  have hneutral := (ae_restrict_iff' hI).mp hN
  have hzero := S.ae_physical_missing_same_atom_or_relation hW hd hgap
  have hbadSame := P.ae_universalUpperE2Bad_missing_iff_sameAtom S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin
  have hjoin := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (P.ae_universalUpperE2_hole_bad_join S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hPhysical := PhysicalRepresentative.adjacency_moment_ae_eq W m
    (hW.strict_gap_structure hd hgap).strict_support
  have hroot := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_root_adjacency p hW hd hgap)
  filter_upwards [hzero, hbadSame, hjoin, hPhysical, hroot,
    adjacencyKernel_symm W, S.hrelation,
    Measure.quasiMeasurePreserving_fst.ae hbad,
    Measure.quasiMeasurePreserving_fst.ae hPpos,
    Measure.quasiMeasurePreserving_snd.ae hneutral]
    with q hzero hbadSame hjoin hphysical hroot hsym hrel hbc hpPos hnI hb hG
  have hUq : q.1 ∈ U := hbc hb
  have hnotr : S.ρ q.1 ≠ r.val := fun h => hb.1 (Or.inl h)
  have hnotp : S.ρ q.1 ≠ p.val := fun h => hb.1 (Or.inr h)
  have hNp : q.1 ∈ S.rootNeighborhood p := by
    exact ⟨hnotp, hpPos hUq⟩
  by_cases hzB : q.2 ∈ B
  · have hA : adjacencyKernel W q.1 q.2 = 0 := by
      change adjacencyKernel W q.1 q.2 = _ at hphysical
      rw [hphysical, hG]
      norm_num
    exact Or.inl ((hbadSame hb hzB).mp hA)
  have hzI : S.ρ q.2 ≠ r.val := by
    intro hzr
    rcases hzero hG with hAtom | hZ
    · exact hnotr (hAtom.1.trans hzr)
    · rcases hrel hZ with hcross | hcross
      · exact (Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2) hcross.2.1 (hnI hzr)
      · exact (Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1) hcross.1 (hnI hzr)
  have hzP : S.ρ q.2 ≠ p.val := by
    intro hzp
    have hr := hroot hzp
    change PhysicalRepresentative.adjacency W m q.2 q.1 = true ↔
      q.1 ∈ S.rootNeighborhood p at hr
    have htrue := hr.mpr hNp
    rw [PhysicalRepresentative.adjacency_symm W m] at htrue
    rw [hG] at htrue
    contradiction
  have hzH : q.2 ∉ H := by
    intro hh
    have hj : adjacencyKernel W q.2 q.1 = 1 := hjoin hh hb
    have hA : adjacencyKernel W q.1 q.2 = 0 := by
      change adjacencyKernel W q.1 q.2 = _ at hphysical
      rw [hphysical, hG]
      norm_num
    rw [hsym] at hA
    linarith
  exact Or.inr ⟨by
    change q.2 ∉ {x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val} ∪ H
    intro h
    rcases h with (h | h) | h
    · exact hzI h
    · exact hzP h
    · exact hzH h, hzB⟩
theorem ae_physical_charge_eq_on_sameAtom
    (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ q ∂μ.prod μ, ∀ᵐ z ∂μ,
      (q.1, z) ∈ S.sameAtomRelation →
        PhysicalRepresentative.charge W m q.2 z =
          PhysicalRepresentative.charge W m q.2 q.1 := by
  let Y := PhysicalRepresentative.charge W m
  let : Countable S.I := S.hI.to_subtype
  have hrows : ∀ᵐ q ∂μ.prod μ, ∀ i : S.I,
      S.ρ q.1 = i.val → Y q.2 q.1 = S.rootChargeRow i q.2 := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [S.ae_root_charge i hW hd hgap] with q hq hr
    change PhysicalRepresentative.charge W m q.2 q.1 = S.rootChargeRow i q.2
    rw [PhysicalRepresentative.charge_symm W m q.2 q.1]
    exact hq hr
  have hcolumns : ∀ᵐ q ∂μ.prod μ, ∀ i : S.I,
      ∀ᵐ z ∂μ, S.ρ z = i.val → Y q.2 z = S.rootChargeRow i q.2 := by
    apply ae_all_iff.mpr
    intro i
    have hswapped := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (S.ae_root_charge i hW hd hgap)
    have hcolumns : ∀ᵐ y ∂μ, ∀ᵐ z ∂μ,
        S.ρ z = i.val → Y y z = S.rootChargeRow i y := by
      have hsec := Measure.ae_ae_of_ae_prod hswapped
      filter_upwards [hsec] with y hy
      filter_upwards [hy] with z hz hr
      change S.ρ z = i.val → Y z y = S.rootChargeRow i y at hz
      change PhysicalRepresentative.charge W m y z = S.rootChargeRow i y
      rw [PhysicalRepresentative.charge_symm W m y z]
      exact hz hr
    exact Measure.quasiMeasurePreserving_snd.ae hcolumns
  filter_upwards [hrows, hcolumns] with q hrow hcol
  filter_upwards [(ae_all_iff).mpr hcol] with z hz hsame
  let i : S.I := ⟨S.ρ q.1, hsame.2⟩
  have hx : S.ρ q.1 = i.val := rfl
  have hz' : S.ρ z = i.val := hsame.1.symm
  exact (hz i hz').trans (hrow i hx).symm
theorem UniversalPhysicalPrimal.ae_hole_good_charge_le_endpoint
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂(μ.restrict (S.universalPartnerHoleRegion r p)).prod
      (μ.restrict (S.universalGoodCommonRegion r p d c)),
        chargeKernel W q.1 q.2 ≤
          max (-m - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r -
            (1 + m))) 0 := by
  let H := S.universalPartnerHoleRegion r p
  let Good := S.universalGoodCommonRegion r p d c
  let θ := 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m)
  let Y := PhysicalRepresentative.charge W m
  let G := PhysicalRepresentative.adjacency W m
  have hApos : 0 < S.originalAtomMass r := by linarith
  have hθ : 1 + m < θ := by
    have hh : 2 * (1 + m) <
        3 * (2 * (c - m * d) + m) / S.originalAtomMass r := by
      apply (lt_div_iff₀ hApos).mpr
      nlinarith [hmargin]
    dsimp [θ]
    linarith
  have hHθ := P.ae_universal_upperE2_hole_star_threshold S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin
  have hrestricted : (μ.restrict H).prod (μ.restrict Good) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_mono hrestricted (S.ae_universal_root_triangle r hW hd hgap hN),
    ae_mono hrestricted
      (PhysicalRepresentative.charge_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support),
    Measure.quasiMeasurePreserving_fst.ae hHθ,
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (S.measurableSet_universalPartnerHoleRegion r p)),
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (S.measurableSet_universalGoodCommonRegion r p d c))]
    with q htri hY hxθ hxH hzGood
  have hzθ : θ ≤ S.rootChargeRow r q.2 := by
    apply le_of_not_gt
    intro hh
    exact hzGood.2 ⟨by
      intro hhead
      exact hzGood.1 (Or.inl hhead), hh⟩
  have hxi : S.ρ q.1 ≠ r.val := by
    intro hh
    exact hxH (Or.inl (Or.inl hh))
  have hzi : S.ρ q.2 ≠ r.val := by
    intro hh
    exact hzGood.1 (Or.inl (Or.inl hh))
  by_cases hG : G q.1 q.2 = true
  · have ht := htri hxi hzi hG
    have hbound : chargeKernel W q.1 q.2 ≤ 1 - 2 * θ := by
      rw [hY] at ht
      linarith [hxθ, hzθ]
    exact hbound.trans ((show 1 - 2 * θ ≤ -m - θ by linarith [hθ]).trans
      (le_max_left _ _))
  · have hz := PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2
      (Bool.eq_false_iff.mpr hG)
    rw [← hY, hz]
    exact le_max_right _ _
theorem UniversalPhysicalPrimal.ae_bad_partner_charge_le_multiplier
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂(μ.restrict (S.universalUpperE2BadRegion r p d c)).prod
      (μ.restrict {z | S.ρ z = p.val}),
        PhysicalRepresentative.charge W m q.1 q.2 ≤ -m := by
  let B := S.universalUpperE2BadRegion r p d c
  let F := {z | S.ρ z = p.val}
  have hB := S.measurableSet_universalUpperE2BadRegion r p d c
  have hF := (S.hfibers p.val p.property).1
  have hβ : ∀ᵐ y ∂μ.restrict B, S.rootChargeRow p y ≤ -m := by
    filter_upwards [P.ae_universalUpperE2Bad_partner_charge S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin,
      ae_restrict_mem hB,
      ae_restrict_of_ae (S.ae_universal_row_pos_on_outside r hW hd hgap hN),
      ae_restrict_of_ae (S.ae_universalRootDeficit_eq_shifted_row r hW hd hgap)]
      with y hpair' hy hpos hrow
    have hnotr : S.ρ y ≠ r.val := fun hr => hy.1 (Or.inl hr)
    have hrpos := hpos hnotr
    change 1 - S.rootChargeRow r y =
      1 - r.val y - m * (if 0 < r.val y then 1 else 0) at hrow
    rw [ite_eq_left hrpos] at hrow
    linarith [hpair']
  have hroot := S.ae_root_charge p hW hd hgap
  have hswapped := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    hroot
  have hle : (μ.restrict B).prod (μ.restrict F) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_mono hle hswapped,
    Measure.quasiMeasurePreserving_fst.ae hβ,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hF)]
    with q hr hb hf
  change S.ρ q.2 = p.val →
    PhysicalRepresentative.charge W m q.2 q.1 = S.rootChargeRow p q.1 at hr
  rw [PhysicalRepresentative.charge_symm W m q.1 q.2]
  exact (hr hf).trans_le hb
private theorem UniversalPhysicalPrimal.ae_hole_bad_missing_row_bound
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerHoleRegion r p →
      q.2 ∈ S.universalUpperE2BadRegion r p d c →
      max (-m - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r -
        (1 + m))) 0 < PhysicalRepresentative.charge W m q.1 q.2 →
      ∀ᵐ z ∂μ,
        PhysicalRepresentative.adjacency W m q.1 z = false →
          (S.ρ z = p.val → PhysicalRepresentative.charge W m q.2 z ≤ -m) ∧
          (S.ρ z ≠ p.val → PhysicalRepresentative.charge W m q.2 z ≤
            PhysicalRepresentative.charge W m q.1 q.2) := by
  let H := S.universalPartnerHoleRegion r p
  let B := S.universalUpperE2BadRegion r p d c
  let Good := S.universalGoodCommonRegion r p d c
  let F := {z | S.ρ z = p.val}
  let Y := PhysicalRepresentative.charge W m
  have hB := S.measurableSet_universalUpperE2BadRegion r p d c
  have hGood := S.measurableSet_universalGoodCommonRegion r p d c
  have hF := (S.hfibers p.val p.property).1
  have hBG := IndependentAtomCopy.ae_prod_restrict_imp B Good hB hGood
    (fun v => chargeKernel W v.1 v.2 ≤
      max (-m - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r -
        (1 + m))) 0)
    (P.ae_bad_good_charge_le_endpoint S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hBGphysical : ∀ᵐ v ∂μ.prod μ, v.1 ∈ B → v.2 ∈ Good →
      Y v.1 v.2 ≤ max (-m - (3 * (2 * (c - m * d) + m) /
        S.originalAtomMass r - (1 + m))) 0 := by
    filter_upwards [hBG, PhysicalRepresentative.charge_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support] with v hb he hBv hGv
    change PhysicalRepresentative.charge W m v.1 v.2 ≤ _
    rw [he]
    exact hb hBv hGv
  have hBP := IndependentAtomCopy.ae_prod_restrict_imp B F hB hF
    (fun v => Y v.1 v.2 ≤ -m)
    (P.ae_bad_partner_charge_le_multiplier S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hclass := Measure.ae_ae_of_ae_prod
    (P.ae_universalHole_missing_recipient_class S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hgood := Measure.ae_ae_of_ae_prod hBGphysical
  have hpartner := Measure.ae_ae_of_ae_prod hBP
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hclass,
    Measure.quasiMeasurePreserving_snd.ae hgood,
    Measure.quasiMeasurePreserving_snd.ae hpartner,
    S.ae_physical_charge_eq_on_sameAtom hW hd hgap]
    with q hclass hgood hpartner hsame hqH hqB hlarge
  filter_upwards [hclass, hgood, hpartner, hsame] with z hc hg hp hs hz
  rcases hc hqH hz with hzP | hsameAtom | hzGood
  · exact ⟨fun _ => hp hqB hzP, fun hn => False.elim (hn hzP)⟩
  · exact ⟨fun h => False.elim (by
      have hnotp : S.ρ q.1 ≠ p.val := fun he => hqH (Or.inl (Or.inr he))
      exact hnotp (hsameAtom.1.trans h)), fun _ =>
        (hs hsameAtom).trans_le (le_of_eq (PhysicalRepresentative.charge_symm
          W m q.2 q.1))⟩
  · exact ⟨fun h => False.elim (by
      have hnotp : S.ρ z ≠ p.val := fun he => hzGood.1 (Or.inl (Or.inr he))
      exact hnotp h), fun _ => (hg hqB hzGood).trans hlarge.le⟩
private theorem UniversalPhysicalPrimal.ae_bad_hole_missing_row_bound
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerHoleRegion r p →
      q.2 ∈ S.universalUpperE2BadRegion r p d c →
      max (-m - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r -
        (1 + m))) 0 < PhysicalRepresentative.charge W m q.1 q.2 →
      ∀ᵐ z ∂μ,
        PhysicalRepresentative.adjacency W m q.2 z = false →
          PhysicalRepresentative.charge W m q.1 z ≤
            PhysicalRepresentative.charge W m q.1 q.2 := by
  let H := S.universalPartnerHoleRegion r p
  let B := S.universalUpperE2BadRegion r p d c
  let Good := S.universalGoodCommonRegion r p d c
  let Y := PhysicalRepresentative.charge W m
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hGood := S.measurableSet_universalGoodCommonRegion r p d c
  have hHG := IndependentAtomCopy.ae_prod_restrict_imp H Good hH hGood
    (fun v => chargeKernel W v.1 v.2 ≤
      max (-m - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r -
        (1 + m))) 0)
    (P.ae_hole_good_charge_le_endpoint S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hHGphysical : ∀ᵐ v ∂μ.prod μ, v.1 ∈ H → v.2 ∈ Good →
      Y v.1 v.2 ≤ max (-m - (3 * (2 * (c - m * d) + m) /
        S.originalAtomMass r - (1 + m))) 0 := by
    filter_upwards [hHG, PhysicalRepresentative.charge_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support] with v hb he hHv hGv
    change PhysicalRepresentative.charge W m v.1 v.2 ≤ _
    rw [he]
    exact hb hHv hGv
  have hclass := Measure.ae_ae_of_ae_prod
    (P.ae_universalBad_missing_recipient_class S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hgood := Measure.ae_ae_of_ae_prod hHGphysical
  have hsame :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (S.ae_physical_charge_eq_on_sameAtom hW hd hgap)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hclass,
    Measure.quasiMeasurePreserving_fst.ae hgood, hsame]
    with q hclass hgood hsame hqH hqB hlarge
  filter_upwards [hclass, hgood, hsame] with z hc hg hs hz
  rcases hc hqB hz with hsameAtom | hzGood
  · exact le_of_eq (hs hsameAtom)
  · exact (hg hqH hzGood).trans hlarge.le
private theorem UniversalPhysicalPrimal.ae_hole_bad_charge_le_of_missing_rows
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hprice : S.originalAtomMass p * (-m) - (2 * (c - m * d) + m) ≤
      (-m) * (6 * S.originalAtomMass r - 2))
    (hrowH : ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerHoleRegion r p →
      q.2 ∈ S.universalUpperE2BadRegion r p d c →
      max (-m - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r -
        (1 + m))) 0 < PhysicalRepresentative.charge W m q.1 q.2 →
      ∀ᵐ z ∂μ,
        PhysicalRepresentative.adjacency W m q.1 z = false →
          (S.ρ z = p.val → PhysicalRepresentative.charge W m q.2 z ≤ -m) ∧
          (S.ρ z ≠ p.val →
            PhysicalRepresentative.charge W m q.2 z ≤
              PhysicalRepresentative.charge W m q.1 q.2))
    (hrowB : ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerHoleRegion r p →
      q.2 ∈ S.universalUpperE2BadRegion r p d c →
      max (-m - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r -
        (1 + m))) 0 < PhysicalRepresentative.charge W m q.1 q.2 →
      ∀ᵐ z ∂μ,
        PhysicalRepresentative.adjacency W m q.2 z = false →
          PhysicalRepresentative.charge W m q.1 z ≤
            PhysicalRepresentative.charge W m q.1 q.2) :
    ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerHoleRegion r p →
      q.2 ∈ S.universalUpperE2BadRegion r p d c →
      0 < PhysicalRepresentative.charge W m q.1 q.2 →
        PhysicalRepresentative.charge W m q.1 q.2 ≤ -m := by
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let H := S.universalPartnerHoleRegion r p
  let B := S.universalUpperE2BadRegion r p d c
  let F := {z | S.ρ z = p.val}
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let γ := 2 * (c - m * d) + m
  let ell := -m
  let θ := 3 * γ / A - (1 + m)
  let err := max (ell - θ) 0
  have hell0 : 0 ≤ ell := by dsimp [ell]; linarith [hell.1]
  have hθ : 0 < θ := by
    have hh : 2 * (1 + m) < 3 * γ / A := by
      apply (lt_div_iff₀ (show 0 < A by linarith [hA])).mpr
      nlinarith [hmargin]
    dsimp [θ]
    linarith [hell.2]
  have herr : err ≤ ell := max_le (by linarith [hθ]) hell0
  have hcapH := S.ae_universalHole_physical_missing_except_partner_le r p hpair
    hW hd hgap hell.2 hN
  have hcapB := P.ae_universalBad_physical_missing_mass_le S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin
  have hcopy := S.ae_universal_copy_inequality r hW hd hgap hN
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hB := S.measurableSet_universalUpperE2BadRegion r p d c
  have hF := (S.hfibers p.val p.property).1
  have hG := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hYbound := PhysicalRepresentative.charge_bound W m
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  filter_upwards [hcopy, Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_iff' hH).mp hcapH), Measure.quasiMeasurePreserving_snd.ae
    ((ae_restrict_iff' hB).mp hcapB), hrowH, hrowB]
    with q hcopy hcapH hcapB hrowH hrowB hqH hqB hqpos
  have hnotI : S.ρ q.1 ≠ r.val ∧ S.ρ q.2 ≠ r.val := by
    constructor
    · intro h
      exact hqH (Or.inl (Or.inl h))
    · intro h
      exact hqB.1 (Or.inl h)
  have hc := hcopy hnotI.1 hnotI.2 hqpos
  let v := Y q.1 q.2
  let Mx := IndependentAtomCopy.missingSection G q.1
  let My := IndependentAtomCopy.missingSection G q.2
  by_cases hsmall : v ≤ err
  · exact hsmall.trans herr
  have hlarge : err < v := lt_of_not_ge hsmall
  have hx := IndependentAtomCopy.missing_row_le_mass G hG Y hY hYbound F hF
    q.1 q.2 v ell hell0 (hrowH hqH hqB hlarge)
  have hy : (∫ z in My, Y q.1 z ∂μ) ≤ v * μ.real My := by
    have h := IndependentAtomCopy.missing_row_le_mass G hG Y hY hYbound
      (∅ : Set Ω) MeasurableSet.empty q.2 q.1 v 0 le_rfl
      ((hrowB hqH hqB hlarge).mono (fun z hz hG => by
        constructor
        · intro h; simp at h
        · intro _; exact hz hG))
    simpa [My] using h
  have hj : 0 ≤ μ.real (Mx ∩ My) := measureReal_nonneg
  have hbudget : (6 * A - 2) * v + γ ≤ b * ell := by
    apply universal_copy_budget_scalar hm.le hj
      (show A * v + γ - m * μ.real (Mx ∩ My) ≤
        (∫ z in Mx, Y q.2 z ∂μ) + (∫ z in My, Y q.1 z ∂μ) by
          change A * v + γ - m * μ.real (Mx ∩ My) ≤
            (∫ z in Mx, Y q.2 z ∂μ) +
              (∫ z in My, Y q.1 z ∂μ) at hc
          exact hc)
      (show (∫ z in Mx, Y q.2 z ∂μ) ≤ v * (1 - 2 * A - b) + b * ell by
        have hFmass : μ.real F = b := rfl
        rw [hFmass] at hx
        nlinarith [mul_nonneg hqpos.le (sub_nonneg.mpr
          (show μ.real (Mx \ F) ≤ 1 - 2 * A - b by exact hcapH hqH))])
      (show (∫ z in My, Y q.1 z ∂μ) ≤ v * (1 - 3 * A + b) by
        nlinarith [mul_nonneg hqpos.le (sub_nonneg.mpr
          (show μ.real My ≤ 1 - 3 * A + b by exact hcapB hqB))])
  exact universal_copy_cap_scalar hA hbudget hprice
theorem UniversalPhysicalPrimal.ae_hole_bad_charge_le_multiplier
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hprice : S.originalAtomMass p * (-m) - (2 * (c - m * d) + m) ≤
      (-m) * (6 * S.originalAtomMass r - 2)) :
    ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerHoleRegion r p →
      q.2 ∈ S.universalUpperE2BadRegion r p d c →
      0 < PhysicalRepresentative.charge W m q.1 q.2 →
        PhysicalRepresentative.charge W m q.1 q.2 ≤ -m := by
  exact P.ae_hole_bad_charge_le_of_missing_rows S r p hpair hW hd hgap hN
    hA hAhalf hell hmargin hprice
    (P.ae_hole_bad_missing_row_bound S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
    (P.ae_bad_hole_missing_row_bound S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
theorem UniversalPhysicalPrimal.ae_partner_good_charge_nonpos
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂μ.prod μ,
      S.ρ q.1 = p.val →
      q.2 ∈ S.universalGoodCommonRegion r p d c →
        PhysicalRepresentative.charge W m q.1 q.2 ≤ 0 := by
  let U := S.universalPartnerCommonRegion r p
  let Good := S.universalGoodCommonRegion r p d c
  let θ := 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m)
  have hApos : 0 < S.originalAtomMass r := by linarith
  have hθ : 0 < θ := by
    have hh : 2 * (1 + m) <
        3 * (2 * (c - m * d) + m) / S.originalAtomMass r := by
      apply (lt_div_iff₀ hApos).mpr
      nlinarith [hmargin]
    dsimp [θ]
    linarith [hell.2]
  have hscore := S.ae_universal_saturated_common_score_nonpos r p hpair
    hW hd hgap hN
  have hrow := S.ae_root_charge p hW hd hgap
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hscore, hrow]
    with q hs hr hqp hGood
  have hU : q.2 ∈ U := hGood.1
  have hnotr : S.ρ q.2 ≠ r.val := by
    intro hh
    exact hGood.1 (Or.inl (Or.inl hh))
  have hθz : θ ≤ S.rootChargeRow r q.2 := by
    apply le_of_not_gt
    intro hh
    exact hGood.2 ⟨by
      intro h
      exact hGood.1 (Or.inl h), hh⟩
  have hNp : q.2 ∈ S.rootNeighborhood p :=
    S.common_region_mem_rootNeighborhood r p hU
  have hsum := hs hnotr hNp
  change S.ρ q.1 = p.val →
    PhysicalRepresentative.charge W m q.1 q.2 = S.rootChargeRow p q.2 at hr
  rw [hr hqp]
  linarith
private theorem UniversalPhysicalPrimal.ae_hole_or_good_charge_le_multiplier
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂μ.prod μ,
      (q.1 ∈ S.universalPartnerHoleRegion r p ∨
        q.1 ∈ S.universalGoodCommonRegion r p d c) →
      (q.2 ∈ S.universalPartnerHoleRegion r p ∨
        q.2 ∈ S.universalGoodCommonRegion r p d c) →
        PhysicalRepresentative.charge W m q.1 q.2 ≤ -m := by
  let H := S.universalPartnerHoleRegion r p
  let Good := S.universalGoodCommonRegion r p d c
  let θ := 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m)
  have hApos : 0 < S.originalAtomMass r := by linarith
  have hθ : 1 + m < θ := by
    have hh : 2 * (1 + m) <
        3 * (2 * (c - m * d) + m) / S.originalAtomMass r := by
      apply (lt_div_iff₀ hApos).mpr
      nlinarith [hmargin]
    dsimp [θ]
    linarith
  have hHθ := (ae_restrict_iff'
    (S.measurableSet_universalPartnerHoleRegion r p)).mp
      (P.ae_universal_upperE2_hole_star_threshold S r p hpair
        hW hd hgap hN hA hAhalf hell hmargin)
  have hthreshold : ∀ᵐ x ∂μ,
      (x ∈ H ∨ x ∈ Good) → θ ≤ S.rootChargeRow r x := by
    filter_upwards [hHθ] with x hx hcase
    rcases hcase with hH | hGood
    · exact hx hH
    · apply le_of_not_gt
      intro hh
      have hV : x ∈ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ := by
        intro h
        exact hGood.1 (Or.inl h)
      exact hGood.2 ⟨hV, hh⟩
  filter_upwards [S.ae_universal_root_triangle r hW hd hgap hN,
    Measure.quasiMeasurePreserving_fst.ae hthreshold,
    Measure.quasiMeasurePreserving_snd.ae hthreshold]
    with q htri hx hy hcaseX hcaseY
  have hxr : S.ρ q.1 ≠ r.val := by
    rcases hcaseX with hh | hg
    · exact fun he => hh (Or.inl (Or.inl he))
    · exact fun he => hg.1 (Or.inl (Or.inl he))
  have hyr : S.ρ q.2 ≠ r.val := by
    rcases hcaseY with hh | hg
    · exact fun he => hh (Or.inl (Or.inl he))
    · exact fun he => hg.1 (Or.inl (Or.inl he))
  by_cases hG : PhysicalRepresentative.adjacency W m q.1 q.2 = true
  · have ht := htri hxr hyr hG
    linarith [hx hcaseX, hy hcaseY, hθ, hell.2]
  · have hz := PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2
      (Bool.eq_false_iff.mpr hG)
    rw [hz]
    linarith [hell.1]
private theorem ae_partner_hole_or_partner_charge_zero
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ q ∂μ.prod μ,
      S.ρ q.1 = p.val →
      (S.ρ q.2 = p.val ∨ q.2 ∈ S.universalPartnerHoleRegion r p) →
        PhysicalRepresentative.charge W m q.1 q.2 = 0 := by
  filter_upwards [S.ae_root_adjacency p hW hd hgap] with q hr hqp hcase
  have hnotN : q.2 ∉ S.rootNeighborhood p := by
    rcases hcase with hP | hH
    · exact fun h => h.1 hP
    · exact fun h => hH (Or.inr h)
  have hfalse : PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    exact hnotN ((hr hqp).mp ht)
  exact PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2 hfalse
theorem UniversalPhysicalPrimal.ae_universal_positive_body_le_multiplier
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hprice : S.originalAtomMass p * (-m) - (2 * (c - m * d) + m) ≤
      (-m) * (6 * S.originalAtomMass r - 2)) :
    ∀ᵐ q ∂μ.prod μ,
      IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        {x | S.ρ x = r.val} q.1 q.2 ≤ -m := by
  let H := S.universalPartnerHoleRegion r p
  let B := S.universalUpperE2BadRegion r p d c
  let Good := S.universalGoodCommonRegion r p d c
  let F := {x | S.ρ x = p.val}
  let Y := PhysicalRepresentative.charge W m
  let ell := -m
  let err := max (-m - (3 * (2 * (c - m * d) + m) /
    S.originalAtomMass r - (1 + m))) 0
  have hell0 : 0 ≤ ell := by dsimp [ell]; linarith [hell.1]
  have hApos : 0 < S.originalAtomMass r := by linarith [hA]
  have hθ : 0 < 3 * (2 * (c - m * d) + m) /
      S.originalAtomMass r - (1 + m) := by
    have hh : 2 * (1 + m) <
        3 * (2 * (c - m * d) + m) / S.originalAtomMass r := by
      apply (lt_div_iff₀ hApos).mpr
      nlinarith [hmargin]
    linarith [hell.2]
  have herr : err ≤ ell := by
    dsimp [err, ell]
    exact max_le (by linarith [hθ]) (by linarith [hell.1])
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hB := S.measurableSet_universalUpperE2BadRegion r p d c
  have hGood := S.measurableSet_universalGoodCommonRegion r p d c
  have hF := (S.hfibers p.val p.property).1
  have hYeq := PhysicalRepresentative.charge_ae_eq W m
    (hW.strict_gap_structure hd hgap).strict_support
  have hBBraw := IndependentAtomCopy.ae_prod_restrict_imp B B hB hB
    (fun q => chargeKernel W q.1 q.2 ≤ 0)
    (P.ae_bad_bad_charge_nonpos S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hBB : ∀ᵐ q ∂μ.prod μ, q.1 ∈ B → q.2 ∈ B → Y q.1 q.2 ≤ 0 := by
    filter_upwards [hBBraw, hYeq] with q hr he hqB hzB
    change PhysicalRepresentative.charge W m q.1 q.2 ≤ 0
    rw [he]
    exact hr hqB hzB
  have hBGraw := IndependentAtomCopy.ae_prod_restrict_imp B Good hB hGood
    (fun q => chargeKernel W q.1 q.2 ≤ err)
    (P.ae_bad_good_charge_le_endpoint S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hBG : ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ B → q.2 ∈ Good → Y q.1 q.2 ≤ err := by
    filter_upwards [hBGraw, hYeq] with q hr he hqB hzGood
    change PhysicalRepresentative.charge W m q.1 q.2 ≤ err
    rw [he]
    exact hr hqB hzGood
  have hBP := IndependentAtomCopy.ae_prod_restrict_imp B F hB hF
    (fun q => Y q.1 q.2 ≤ ell)
    (P.ae_bad_partner_charge_le_multiplier S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hHB := P.ae_hole_bad_charge_le_multiplier S r p hpair hW hd hgap hN
    hA hAhalf hell hmargin hprice
  have hGG := P.ae_hole_or_good_charge_le_multiplier S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin
  have hPG := UniversalPhysicalPrimal.ae_partner_good_charge_nonpos S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin
  have hPH := ae_partner_hole_or_partner_charge_zero S r p hW hd hgap
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hBP' := hswap.ae hBP
  have hBG' := hswap.ae hBG
  have hHB' := hswap.ae hHB
  have hPG' := hswap.ae hPG
  have hPH' := hswap.ae hPH
  have hparts (x : Ω) (hxr : S.ρ x ≠ r.val) :
      x ∈ F ∨ x ∈ H ∨ x ∈ B ∨ x ∈ Good := by
    by_cases hxp : x ∈ F
    · exact Or.inl hxp
    by_cases hxH : x ∈ H
    · exact Or.inr (Or.inl hxH)
    have hxU : x ∈ S.universalPartnerCommonRegion r p := by
      change x ∉ {x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val} ∪ H
      intro hh
      rcases hh with (hr | hp) | hH'
      · exact hxr hr
      · exact hxp hp
      · exact hxH hH'
    by_cases hxB : x ∈ B
    · exact Or.inr (Or.inr (Or.inl hxB))
    · exact Or.inr (Or.inr (Or.inr ⟨hxU, hxB⟩))
  filter_upwards [hBB, hBG, hBP, hHB, hGG, hPG, hPH,
    hBP', hBG', hHB', hPG', hPH']
    with q hBB hBG hBP hHB hGG hPG hPH hBP' hBG' hHB' hPG' hPH'
  by_cases hx : S.ρ q.1 ≠ r.val ∧ S.ρ q.2 ≠ r.val
  · have hcap : Y q.1 q.2 ≤ ell := by
      change PhysicalRepresentative.charge W m q.1 q.2 ≤ ell
      rcases hparts q.1 hx.1 with hP1 | hH1 | hB1 | hG1
      · rcases hparts q.2 hx.2 with hP2 | hH2 | hB2 | hG2
        · rw [hPH hP1 (Or.inl hP2)]; exact hell0
        · rw [hPH hP1 (Or.inr hH2)]; exact hell0
        · rw [PhysicalRepresentative.charge_symm W m q.1 q.2]
          exact hBP' hB2 hP1
        · exact (hPG hP1 hG2).trans hell0
      · rcases hparts q.2 hx.2 with hP2 | hH2 | hB2 | hG2
        · have hh := hPH' hP2 (Or.inr hH1)
          change PhysicalRepresentative.charge W m q.2 q.1 = 0 at hh
          rw [PhysicalRepresentative.charge_symm W m q.1 q.2, hh]
          exact hell0
        · exact hGG (Or.inl hH1) (Or.inl hH2)
        · by_cases hpos : 0 < Y q.1 q.2
          · exact hHB hH1 hB2 hpos
          · linarith
        · exact hGG (Or.inl hH1) (Or.inr hG2)
      · rcases hparts q.2 hx.2 with hP2 | hH2 | hB2 | hG2
        · exact hBP hB1 hP2
        · rw [PhysicalRepresentative.charge_symm W m q.1 q.2]
          by_cases hpos : 0 < Y q.2 q.1
          · exact hHB' hH2 hB1 hpos
          · linarith
        · exact (hBB hB1 hB2).trans hell0
        · exact (hBG hB1 hG2).trans herr
      · rcases hparts q.2 hx.2 with hP2 | hH2 | hB2 | hG2
        · rw [PhysicalRepresentative.charge_symm W m q.1 q.2]
          exact (hPG' hP2 hG1).trans hell0
        · exact hGG (Or.inr hG1) (Or.inl hH2)
        · rw [PhysicalRepresentative.charge_symm W m q.1 q.2]
          exact (hBG' hB2 hG1).trans herr
        · exact hGG (Or.inr hG1) (Or.inr hG2)
    dsimp only [IndependentAtomCopy.positiveBody]
    have hx' : q.1 ∉ {x | S.ρ x = r.val} ∧
        q.2 ∉ {x | S.ρ x = r.val} := hx
    rw [ite_eq_left hx']
    exact max_le hcap hell0
  · dsimp only [IndependentAtomCopy.positiveBody]
    have hx' : ¬(q.1 ∉ {x | S.ρ x = r.val} ∧
        q.2 ∉ {x | S.ρ x = r.val}) := hx
    rw [ite_eq_right hx']
    exact hell0
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalPartnerCopy
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integrable_physical_row (x : Ω) :
    Integrable (PhysicalRepresentative.charge W m x) μ :=
  Integrable.of_bound
    ((PhysicalRepresentative.measurable_charge W m).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable 3
    (Eventually.of_forall (PhysicalRepresentative.charge_bound W m x))
theorem ae_partner_missing_row_integral
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ y ∂μ.restrict {y | S.ρ y = p.val}, ∀ᵐ x ∂μ,
      (∫ z in IndependentAtomCopy.missingSection
        (PhysicalRepresentative.adjacency W m) y,
        PhysicalRepresentative.charge W m x z ∂μ) =
      S.originalAtomMass p * S.rootChargeRow p x +
        ∫ z in S.universalPartnerHoleRegion r p,
          PhysicalRepresentative.charge W m x z ∂μ := by
  let I : Set Ω := {z | S.ρ z = p.val}
  let H := S.universalPartnerHoleRegion r p
  let Y := PhysicalRepresentative.charge W m
  let G := PhysicalRepresentative.adjacency W m
  have hI : MeasurableSet I := (S.hfibers p.val p.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hProw := Measure.ae_ae_of_ae_prod (S.ae_root_adjacency p hW hd hgap)
  have hPcharge := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (S.ae_root_charge p hW hd hgap))
  have hRin : ∀ᵐ z ∂μ, S.ρ z = r.val → z ∈ S.rootNeighborhood p := by
    filter_upwards [(ae_restrict_iff' (S.hfibers r.val r.property).1).mp
      hpair.symm.row_on_other] with z hz hr
    exact ⟨fun hp => hpair.1 (Subtype.ext (hr.symm.trans hp)), by
      rw [hz hr]
      linarith [(hW.strict_gap_structure hd hgap).multiplier_neg]⟩
  filter_upwards [ae_restrict_of_ae hProw, ae_restrict_mem hI] with y hy hyI
  filter_upwards [hPcharge] with x hx
  have hsection : ∀ᵐ z ∂μ, G y z = false ↔ z ∈ I ∪ H := by
    filter_upwards [hy, hRin] with z hz hr
    have heq := hz hyI
    have hcomp : z ∉ S.rootNeighborhood p ↔ z ∈ I ∪ H := by
      dsimp only [I, H, universalPartnerHoleRegion]
      have hown : S.ρ z = p.val → z ∉ S.rootNeighborhood p := fun hp h => h.1 hp
      constructor
      · intro hn
        by_cases hp : S.ρ z = p.val
        · exact Or.inl hp
        · exact Or.inr (fun h => h.elim (fun h => h.elim
            (fun hr' => hn (hr hr')) hp) hn)
      · rintro (hp | h)
        · exact hown hp
        · exact fun hn => h (Or.inr hn)
    simpa only [Bool.eq_false_iff] using (not_congr heq).trans hcomp
  have hrowI : (∫ z in I, Y x z ∂μ) = μ.real I * S.rootChargeRow p x := by
    have hc : ∀ᵐ z ∂μ.restrict I, Y x z = S.rootChargeRow p x := by
      filter_upwards [ae_restrict_of_ae hx, ae_restrict_mem hI] with z hz hzI
      dsimp only [Y]
      rw [PhysicalRepresentative.charge_symm W m]
      exact hz hzI
    rw [integral_congr_ae hc, setIntegral_const, smul_eq_mul]
  have hset : IndependentAtomCopy.missingSection G y =ᵐ[μ] I ∪ H :=
    hsection.mono (fun _ hz => hz)
  rw [setIntegral_congr_set hset,
    setIntegral_union (by
      apply disjoint_left.mpr
      intro z hzI hzH
      exact hzH (Or.inl (Or.inr hzI))) hH
      (integrable_physical_row x).integrableOn (integrable_physical_row x).integrableOn,
    hrowI]
  rfl
private theorem UniversalPhysicalPrimal.ae_partner_negative_charge
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict
      (S.universalPartnerCommonRegion r p ∩ {x | S.rootChargeRow r x < 0}),
        S.rootChargeRow p x = -S.rootChargeRow r x := by
  have hApos : 0 < S.originalAtomMass r := by linarith only [hA]
  have htheta : 0 < 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m) := by
    have hm : (2 * (1 + m)) * S.originalAtomMass r <
        3 * (2 * (c - m * d) + m) := by nlinarith only [hmargin]
    have hmul := (lt_div_iff₀ hApos).mpr hm
    linarith only [hmul, hell.2]
  have hBad := (ae_restrict_iff'
    (S.measurableSet_universalUpperE2BadRegion r p d c)).mp
      (P.ae_universalUpperE2Bad_partner_charge S r p hpair hW hd hgap
        hN hA hAhalf hell hmargin)
  apply (ae_restrict_iff'
    ((S.measurableSet_universalPartnerCommonRegion r p).inter
      (measurableSet_lt (S.measurable_rootChargeRow r) measurable_const))).mpr
  filter_upwards [hBad] with x hx hxNeg
  apply hx
  exact ⟨fun h => hxNeg.1 (Or.inl h), hxNeg.2.trans htheta⟩
theorem UniversalPhysicalPrimal.ae_partner_copy_signed_row
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerCommonRegion r p ∩ {x | S.rootChargeRow r x < 0}),
      S.originalAtomMass r * (-S.rootChargeRow r x) + (2 * (c - m * d) + m) ≤
        S.originalAtomMass p * (-S.rootChargeRow r x) +
          (∫ z in S.universalPartnerHoleRegion r p, chargeKernel W x z ∂μ) +
            ∫ z in IndependentAtomCopy.missingSection
              (PhysicalRepresentative.adjacency W m) x, S.rootChargeRow p z ∂μ := by
  have hcopy := Measure.ae_ae_of_ae_prod (S.ae_universal_copy_inequality r hW hd hgap hN)
  have hrow := Measure.ae_ae_of_ae_prod (S.ae_root_charge p hW hd hgap)
  obtain ⟨y, hy, hcy, hry, hmy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers p.val p.property).2.1.ne'
    ((ae_restrict_of_ae hcopy).and
      ((ae_restrict_of_ae hrow).and
        (S.ae_partner_missing_row_integral r p hpair hW hd hgap)))
  have hyn : S.ρ y ≠ r.val := fun he =>
    hpair.1 (Subtype.ext (he.symm.trans hy))
  have hphys := Measure.ae_ae_of_ae_prod
    (PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support)
  filter_upwards [P.ae_partner_negative_charge S r p hpair hW hd hgap
    hN hA hAhalf hell hmargin, ae_restrict_of_ae hcy,
    ae_restrict_of_ae hry, ae_restrict_of_ae hmy, ae_restrict_of_ae hphys,
    ae_restrict_mem ((S.measurableSet_universalPartnerCommonRegion r p).inter
      (measurableSet_lt (S.measurable_rootChargeRow r) measurable_const))]
    with x hpx hcx hrowx hmx hphysx hx
  have hxn : S.ρ x ≠ r.val := fun he => hx.1 (Or.inl (Or.inl he))
  have hyx : PhysicalRepresentative.charge W m y x = -S.rootChargeRow r x :=
    (hrowx hy).trans hpx
  have hpositive : 0 < PhysicalRepresentative.charge W m y x := by
    rw [hyx]
    exact neg_pos.mpr hx.2
  have hc := hcx hyn hxn hpositive
  rw [hyx, hmx, hpx] at hc
  have hremaining : (∫ z in IndependentAtomCopy.missingSection
      (PhysicalRepresentative.adjacency W m) x,
      PhysicalRepresentative.charge W m y z ∂μ) =
        ∫ z in IndependentAtomCopy.missingSection
          (PhysicalRepresentative.adjacency W m) x, S.rootChargeRow p z ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hry] with z hz
    exact hz hy
  have hhole : (∫ z in S.universalPartnerHoleRegion r p,
      PhysicalRepresentative.charge W m x z ∂μ) =
        ∫ z in S.universalPartnerHoleRegion r p, chargeKernel W x z ∂μ :=
    integral_congr_ae (ae_restrict_of_ae hphysx)
  rw [hremaining, hhole] at hc
  have hsign : m * μ.real (IndependentAtomCopy.missingSection
      (PhysicalRepresentative.adjacency W m) y ∩
        IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (hW.strict_gap_structure hd hgap).multiplier_neg.le measureReal_nonneg
  change S.originalAtomMass r * (-S.rootChargeRow r x) +
      (2 * (c - m * d) + m) - m * _ ≤ _ at hc
  linarith only [hc, hsign]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem own_mass_eq_sameAtom_section
    (S : SelectedHighLowStructure W m) (x : Ω) :
    (S.collapsedPartLabel x).elim 0 S.originalAtomMass =
      μ.real {z | (x, z) ∈ S.sameAtomRelation} := by
  have hswap : {z | (x, z) ∈ S.sameAtomRelation} =
      {z | (z, x) ∈ S.sameAtomRelation} := by
    ext z
    change (S.ρ x = S.ρ z ∧ S.ρ x ∈ S.I) ↔
      (S.ρ z = S.ρ x ∧ S.ρ z ∈ S.I)
    constructor <;> rintro ⟨h, hI⟩ <;> exact ⟨h.symm, h ▸ hI⟩
  rw [hswap]
  change (S.collapsedPartLabel x).elim 0 S.originalAtomMass = S.ownIndependentMass x
  by_cases hx : S.ρ x ∈ S.I
  · rw [S.ownIndependentMass_eq_fiber (S.ρ x) hx x rfl]
    simp [collapsedPartLabel, HalfGraphMultipartite.collapsedLabel,
      hx, originalAtomMass]
  · rw [S.ownIndependentMass_eq_zero_of_not_mem x hx]
    simp [collapsedPartLabel, HalfGraphMultipartite.collapsedLabel, hx]
private theorem ae_partner_missing_row_le_own_of_topology
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hcharge : ∀ᵐ x ∂μ.restrict
      (S.universalPartnerCommonRegion r p ∩ {x | S.rootChargeRow r x < 0}),
      S.rootChargeRow p x = -S.rootChargeRow r x)
    (htopology : ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerCommonRegion r p ∩ {x | S.rootChargeRow r x < 0} →
      0 < S.rootChargeRow p q.2 →
        PhysicalRepresentative.adjacency W m q.1 q.2 = false →
          q ∈ S.sameAtomRelation) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerCommonRegion r p ∩ {x | S.rootChargeRow r x < 0}),
      (∫ z in IndependentAtomCopy.missingSection
        (PhysicalRepresentative.adjacency W m) x, S.rootChargeRow p z ∂μ) ≤
          (S.collapsedPartLabel x).elim 0 S.originalAtomMass * (-S.rootChargeRow r x) := by
  have hsame := Measure.ae_ae_of_ae_prod
    (S.ae_universalRootDeficit_eq_on_sameAtom p hW hd hgap)
  have htop := Measure.ae_ae_of_ae_prod htopology
  filter_upwards [hcharge, ae_restrict_of_ae hsame, ae_restrict_of_ae htop,
    ae_restrict_mem ((S.measurableSet_universalPartnerCommonRegion r p).inter
      (measurableSet_lt (S.measurable_rootChargeRow r) measurable_const))]
    with x hpx hs ht hx
  let J : Set Ω := {z | (x, z) ∈ S.sameAtomRelation}
  let M := IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) x
  let dx := -S.rootChargeRow r x
  have hJ : MeasurableSet J := S.measurableSet_sameAtomRelation.preimage
    (measurable_const.prodMk measurable_id)
  have hM : MeasurableSet M := IndependentAtomCopy.measurableSet_missingSection _
    (PhysicalRepresentative.measurable_adjacency W m) x
  have hi : Integrable (S.rootChargeRow p) μ := Integrable.of_bound
    (S.measurable_rootChargeRow p).aestronglyMeasurable 3
    (Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(S.rootChargeRow_mem_Icc p z).1,
        (S.rootChargeRow_mem_Icc p z).2.trans (by norm_num)⟩))
  have hd : 0 ≤ dx := (neg_pos.mpr hx.2).le
  have hpoint : M.indicator (S.rootChargeRow p) ≤ᵐ[μ]
      J.indicator (fun _ => dx) := by
    filter_upwards [hs, ht] with z hz hzt
    by_cases hm : z ∈ M
    · rw [indicator_of_mem hm]
      by_cases hj : z ∈ J
      · rw [indicator_of_mem hj]
        have he := hz hj
        change 1 - S.rootChargeRow p x = 1 - S.rootChargeRow p z at he
        change S.rootChargeRow p z ≤ -S.rootChargeRow r x
        linarith only [he, hpx]
      · rw [indicator_of_notMem hj]
        exact le_of_not_gt (fun hp => hj (hzt hx hp hm))
    · rw [indicator_of_notMem hm]
      exact indicator_nonneg (fun _ _ => hd) z
  have hle := integral_mono_ae (hi.indicator hM) ((integrable_const dx).indicator hJ) hpoint
  rw [integral_indicator hM, integral_indicator hJ, setIntegral_const, smul_eq_mul] at hle
  rw [S.own_mass_eq_sameAtom_section x]
  exact hle
theorem UniversalPhysicalPrimal.ae_partner_missing_row_le_own_of_topology
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (htopology : ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerCommonRegion r p ∩ {x | S.rootChargeRow r x < 0} →
        0 < S.rootChargeRow p q.2 →
          PhysicalRepresentative.adjacency W m q.1 q.2 = false →
            q ∈ S.sameAtomRelation) :
    ∀ᵐ x ∂μ.restrict
      (S.universalPartnerCommonRegion r p ∩ {x | S.rootChargeRow r x < 0}),
      (∫ z in IndependentAtomCopy.missingSection
        (PhysicalRepresentative.adjacency W m) x, S.rootChargeRow p z ∂μ) ≤
          (S.collapsedPartLabel x).elim 0 S.originalAtomMass * (-S.rootChargeRow r x) :=
  S.ae_partner_missing_row_le_own_of_topology r p hW hd hgap
    (P.ae_partner_negative_charge S r p hpair hW hd hgap hN hA hAhalf hell hmargin)
    htopology
private theorem ae_negative_partner_positive_missing_sameAtom_of_bad_topology
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (htopology : ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalUpperE2BadRegion r p d c →
        q.2 ∈ S.universalUpperE2BadRegion r p d c →
          adjacencyKernel W q.1 q.2 = 0 → q ∈ S.sameAtomRelation) :
    ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerCommonRegion r p ∩ {x | S.rootChargeRow r x < 0} →
        0 < S.rootChargeRow p q.2 →
          PhysicalRepresentative.adjacency W m q.1 q.2 = false →
            q ∈ S.sameAtomRelation := by
  have hApos : 0 < S.originalAtomMass r := by linarith only [hA]
  have htheta : 0 < 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m) := by
    have hm : (2 * (1 + m)) * S.originalAtomMass r <
        3 * (2 * (c - m * d) + m) := by nlinarith only [hmargin]
    have hmul := (lt_div_iff₀ hApos).mpr hm
    linarith only [hmul, hell.2]
  have hneutral := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.neutral_atom_physical_adjacency r hW hd hgap hN)
  filter_upwards [htopology, hneutral,
    Measure.quasiMeasurePreserving_snd.ae
      (S.rootChargeRow_zero_off_neighborhood p hW hd hgap),
    Measure.quasiMeasurePreserving_snd.ae
      (S.ae_universal_saturated_common_score_nonpos r p hpair hW hd hgap hN),
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support]
    with q ht hn hz hs ha hx hpositive hmissing
  have hxr : S.ρ q.1 ≠ r.val := fun h => hx.1 (Or.inl (Or.inl h))
  have hzp : q.2 ∈ S.rootNeighborhood p := by
    by_contra h
    exact (ne_of_gt hpositive) (hz h)
  have hzr : S.ρ q.2 ≠ r.val := by
    intro hr
    have hG : PhysicalRepresentative.adjacency W m q.2 q.1 = true := (hn hr).mpr hxr
    rw [PhysicalRepresentative.adjacency_symm W m, hmissing] at hG
    cases hG
  have hscore := hs hzr hzp
  have hznegative : S.rootChargeRow r q.2 < 0 := by linarith only [hscore, hpositive]
  have hxBad : q.1 ∈ S.universalUpperE2BadRegion r p d c :=
    ⟨fun h => hx.1 (Or.inl h), hx.2.trans htheta⟩
  have hzBad : q.2 ∈ S.universalUpperE2BadRegion r p d c :=
    ⟨fun h => h.elim hzr hzp.1, hznegative.trans htheta⟩
  have hzero : adjacencyKernel W q.1 q.2 = 0 := by
    change adjacencyKernel W q.1 q.2 =
      (if PhysicalRepresentative.adjacency W m q.1 q.2 = true then (1 : ℝ) else 0) at ha
    rw [hmissing] at ha
    simpa only [Bool.false_eq_true, ↓reduceIte] using ha
  exact ht hxBad hzBad hzero
theorem UniversalPhysicalPrimal.ae_partner_copy_lower_row
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict
      (S.universalPartnerCommonRegion r p ∩ {x | S.rootChargeRow r x < 0}),
      (S.originalAtomMass r - S.originalAtomMass p -
        (S.collapsedPartLabel x).elim 0 S.originalAtomMass) * (-S.rootChargeRow r x) +
          (2 * (c - m * d) + m) ≤
            ∫ z in S.universalPartnerHoleRegion r p, chargeKernel W x z ∂μ := by
  have hbad := (P.ae_universalUpperE2Bad_missing_iff_sameAtom S r p hpair hW hd hgap
    hN hA hAhalf hell hmargin).mono (fun _ h hx hy hz => (h hx hy).mp hz)
  have htopology := S.ae_negative_partner_positive_missing_sameAtom_of_bad_topology r p
    hpair hW hd hgap hN hA hell hmargin hbad
  filter_upwards [P.ae_partner_copy_signed_row S r p hpair hW hd hgap hN hA hAhalf
    hell hmargin, P.ae_partner_missing_row_le_own_of_topology S r p hpair hW hd hgap
      hN hA hAhalf hell hmargin htopology] with x hcopy hmissing
  nlinarith only [hcopy, hmissing]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalHighJoin
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_partner_row_eq_on_sameAtom_for_high_join
    (S : SelectedHighLowStructure W m) (p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ∀ᵐ q ∂μ.prod μ, q ∈ S.sameAtomRelation → p.val q.1 = p.val q.2 := by
  let : Countable S.I := S.hI.to_subtype
  have hall : ∀ᵐ x ∂μ, ∀ j : S.I,
      S.ρ x = j.val →
        ∃ a : ℝ, p.val x = a ∧
          ∀ᵐ y ∂μ.restrict {y | S.ρ y = j.val}, p.val y = a := by
    apply ae_all_iff.mpr
    intro j
    obtain ⟨a, _, hpa, _, _⟩ := KernelOperator.exists_whole_row_cross_block
      (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ p.val j.val
      (S.hfibers p.val p.property).2.1 (S.hfibers j.val j.property).2.1
      (S.hfibers p.val p.property).2.2.2 (S.hfibers j.val j.property).2.2.2
      (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
      (chargeKernel_measurable W)
      ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm)) hW.moment_mem
    exact ((ae_restrict_iff' (S.hfibers j.val j.property).1).mp hpa).mono
      (fun _ hx hmem => ⟨a, hx hmem, hpa⟩)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall,
    Measure.quasiMeasurePreserving_snd.ae hall] with q hx hy hsame
  let j : S.I := ⟨S.ρ q.1, hsame.2⟩
  obtain ⟨a, hxa, hyae⟩ := hx j rfl
  have hboth : ∀ᵐ z ∂μ, S.ρ z = j.val → p.val z = a :=
    (ae_restrict_iff' (S.hfibers j.val j.property).1).mp hyae
  have hya := hy j hsame.1.symm
  obtain ⟨b, hyb, hybae⟩ := hya
  have hba : a = b := by
    obtain ⟨z, hz, hza, hzb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers j.val j.property).2.1.ne'
      ((ae_restrict_of_ae hboth).and hybae |>.and
        (ae_restrict_mem (S.hfibers j.val j.property).1))
    exact (hza.1 hz).symm.trans hza.2
  rw [hxa, hyb, hba]
theorem ae_universalHole_highGood_join
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerHoleRegion r p →
      q.2 ∈ S.universalHighGoodRegion r p d c →
        adjacencyKernel W q.1 q.2 = 1 := by
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  have hhigh := (ae_restrict_iff' hH).mp
    (S.ae_universalPartnerHole_high r p hpair hW hd hgap hell)
  have hzeroRow := (ae_restrict_iff' hH).mp
    (S.ae_partner_row_zero_on_universalHole r p hW)
  have hposRow := (ae_restrict_iff' hU).mp
    (S.ae_partner_row_pos_on_universalCommon r p)
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hhigh,
    Measure.quasiMeasurePreserving_fst.ae hzeroRow,
    Measure.quasiMeasurePreserving_snd.ae hposRow,
    S.ae_partner_row_eq_on_sameAtom_for_high_join p hW,
    S.ae_zero_iff_sameAtom_or_relation hW hd hgap,
    S.hrelation, hW.moment_mem, hs]
    with q hhigh hzeroRow hposRow hsame hzero hrelation hnonneg hsupport hx hy
  have hxH : q.1 ∈ S.H := hhigh hx
  have hyU : q.2 ∈ U := hy.1.1
  have hyH : q.2 ∈ S.H := hy.2
  have hnotSame : q ∉ S.sameAtomRelation := by
    intro hz
    linarith [hsame hz, hzeroRow hx, hposRow hyU]
  have hnotRelation : q ∉ actualZeroRelation W m S.ρ := by
    intro hz
    rcases hrelation hz with h | h
    · exact (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hyH h.2.1).elim
    · exact (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hxH h.2.1).elim
  have hnotK : shiftedKernel W m q.1 q.2 ≠ 0 := by
    intro hk
    rcases hzero.mp hk with h | h
    · exact hnotSame h
    · exact hnotRelation h
  have hKpos : 0 < shiftedKernel W m q.1 q.2 :=
    lt_of_le_of_ne hnonneg.1 (Ne.symm hnotK)
  change 0 < shiftedMoment W m q at hKpos
  have heq : adjacencyKernel W q.1 q.2 =
      if 0 < shiftedMoment W m q then 1 else 0 := hsupport
  simpa only [ite_eq_left hKpos] using heq
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalBadLowHoles
section
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {r p : S.I}
private theorem no_zero_rectangle_from_score_level_to_sublevel
    (hpair : S.IsSaturatedAtomPair r p)
    {d c t : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (H L : Set Ω) (hH : MeasurableSet H) (hL : MeasurableSet L)
    (hHpos : 0 < μ H) (hLpos : 0 < μ L)
    (hscoreH : ∀ᵐ x ∂μ.restrict H, (r.val + p.val : Lp ℝ 2 μ) x = t)
    (hscoreL : ∀ᵐ x ∂μ.restrict L, (r.val + p.val : Lp ℝ 2 μ) x ≤ t)
    (hzero : ∀ᵐ q ∂(μ.restrict H).prod (μ.restrict L), shiftedKernel W m q.1 q.2 = 0)
    (hdegree : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 L hL⟫ <
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 H hH⟫) : False := by
  have hstrict := hpair.score_increases_across_missing_sets hW hd hgap hell
    H L hH hL hHpos hLpos hzero hdegree
  rw [KernelOperator.normalizedSetL2_inner_eq_of_ae_eq H hH hHpos _ t hscoreH] at hstrict
  have hi : Integrable (fun x => (r.val + p.val : Lp ℝ 2 μ) x) (μ.restrict L) :=
    ((Lp.memLp (r.val + p.val)).integrable (by norm_num)).integrableOn
  have hint := integral_mono_ae hi (integrable_const t) hscoreL
  have hmass : 0 < μ.real L := ENNReal.toReal_pos hLpos.ne' (measure_ne_top μ _)
  rw [setIntegral_const, smul_eq_mul] at hint
  have haverage : ⟪r.val + p.val, KernelOperator.normalizedSetL2 L hL⟫ ≤ t := by
    rw [real_inner_comm, KernelOperator.normalizedSetL2_inner]
    calc
      _ ≤ (μ.real L)⁻¹ * (μ.real L * t) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hmass.le)
      _ = t := by field_simp
  exact (not_lt_of_ge haverage) hstrict
private theorem high_level_atom_low_sublevel_missing_null
    (hpair : S.IsSaturatedAtomPair r p) (k : S.I)
    {d c t : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (E F : Set Ω) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEH : E ⊆ S.H)
    (hscoreE : ∀ᵐ x ∂μ.restrict E, (r.val + p.val : Lp ℝ 2 μ) x = t)
    (hscoreF : ∀ᵐ x ∂μ.restrict F, (r.val + p.val : Lp ℝ 2 μ) x ≤ t)
    (hpos : 0 < μ (E ∩ {x | S.ρ x = k.val})) :
    μ (F ∩ KernelOperator.wholeFiberMissingSet S.ρ k.val) = 0 := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let H := E ∩ {x | S.ρ x = k.val}
  let N := KernelOperator.wholeFiberMissingSet S.ρ k.val
  let L := F ∩ N
  have hH : MeasurableSet H := hE.inter (S.hfibers k.val k.property).1
  have hN : MeasurableSet N :=
    KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ k.val
  have hL : MeasurableSet L := hF.inter hN
  by_contra hn
  have hLpos : 0 < μ L := pos_iff_ne_zero.mpr hn
  have hzero : ∀ᵐ q ∂(μ.restrict H).prod (μ.restrict L),
      shiftedKernel W m q.1 q.2 = 0 :=
    ae_mono (Measure.prod_mono (Measure.restrict_mono inter_subset_right le_rfl)
      (Measure.restrict_mono inter_subset_right le_rfl))
      (KernelOperator.ae_zero_fiber_prod_missingSet (shiftedKernel W m) S.ρ S.hρ k.val
        ((S.hfibers k.val k.property).2.2.2.rows.mono (fun _ hx => hx.1))
        (shiftedKernel_measurable W m) (hW.moment_mem.mono (fun _ hx => hx.1)))
  have hdegreeH : ∀ᵐ x ∂μ.restrict H, g x = wholeRowDegree k.val :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
      (wholeRowFiber_degree W m S.ρ k.val (S.hfibers k.val k.property).2.2.2)
  have horder : ∀ᵐ q ∂(μ.restrict H).prod (μ.restrict L), g q.2 < g q.1 := by
    filter_upwards [hzero,
      ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) S.hrelation,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hH),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hL)] with q hz hr hx hy
    have hZ : q ∈ actualZeroRelation W m S.ρ :=
      ⟨hz, fun he => hy.2.1 (he.symm.trans hx.2)⟩
    rcases hr hZ with h | h
    · exact h.2.2
    · exact (disjoint_left.mp S.hpartition.2.2.2.2.1 (hEH hx.1) h.2.1).elim
  obtain ⟨x, _, hxg, hxl⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (hdegreeH.and (Measure.ae_ae_of_ae_prod horder))
  have hdegreeL : ∀ᵐ z ∂μ.restrict L, g z < wholeRowDegree k.val :=
    hxl.mono (fun _ hz => hz.trans_eq hxg)
  have haverageH := KernelOperator.normalizedSetL2_inner_eq_of_ae_eq H hH hpos g _ hdegreeH
  have haverageL := KernelOperator.normalizedSetL2_inner_lt_of_ae_lt L hL hLpos g _ hdegreeL
  have hdegree : ⟪g, KernelOperator.normalizedSetL2 L hL⟫ <
      ⟪g, KernelOperator.normalizedSetL2 H hH⟫ := by rwa [haverageH]
  exact no_zero_rectangle_from_score_level_to_sublevel hpair hW hd hgap hell
    H L hH hL hpos hLpos
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hscoreE)
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hscoreF) hzero hdegree
private theorem low_sublevel_atom_high_level_missing_null
    (hpair : S.IsSaturatedAtomPair r p) (k : S.I)
    {d c t : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (E F : Set Ω) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEH : E ⊆ S.H)
    (hscoreE : ∀ᵐ x ∂μ.restrict E, (r.val + p.val : Lp ℝ 2 μ) x = t)
    (hscoreF : ∀ᵐ x ∂μ.restrict F, (r.val + p.val : Lp ℝ 2 μ) x ≤ t)
    (hpos : 0 < μ (F ∩ {x | S.ρ x = k.val})) :
    μ (E ∩ KernelOperator.wholeFiberMissingSet S.ρ k.val) = 0 := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let N := KernelOperator.wholeFiberMissingSet S.ρ k.val
  let H := E ∩ N
  let L := F ∩ {x | S.ρ x = k.val}
  have hN : MeasurableSet N :=
    KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ k.val
  have hH : MeasurableSet H := hE.inter hN
  have hL : MeasurableSet L := hF.inter (S.hfibers k.val k.property).1
  by_contra hn
  have hHpos : 0 < μ H := pos_iff_ne_zero.mpr hn
  have hzeroLH : ∀ᵐ q ∂(μ.restrict L).prod (μ.restrict H),
      shiftedKernel W m q.1 q.2 = 0 :=
    ae_mono (Measure.prod_mono (Measure.restrict_mono inter_subset_right le_rfl)
      (Measure.restrict_mono inter_subset_right le_rfl))
      (KernelOperator.ae_zero_fiber_prod_missingSet (shiftedKernel W m) S.ρ S.hρ k.val
        ((S.hfibers k.val k.property).2.2.2.rows.mono (fun _ hx => hx.1))
        (shiftedKernel_measurable W m) (hW.moment_mem.mono (fun _ hx => hx.1)))
  have hzero : ∀ᵐ q ∂(μ.restrict H).prod (μ.restrict L),
      shiftedKernel W m q.1 q.2 = 0 := by
    filter_upwards [(Measure.measurePreserving_swap
      (μ := μ.restrict H) (ν := μ.restrict L)).quasiMeasurePreserving.ae hzeroLH,
      ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        (shiftedMoment_symm W m)] with q hz hs
    change shiftedKernel W m q.2 q.1 = 0 at hz
    exact hs.symm.trans hz
  have hdegreeL : ∀ᵐ x ∂μ.restrict L, g x = wholeRowDegree k.val :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
      (wholeRowFiber_degree W m S.ρ k.val (S.hfibers k.val k.property).2.2.2)
  have horder : ∀ᵐ q ∂(μ.restrict H).prod (μ.restrict L), g q.2 < g q.1 := by
    filter_upwards [hzero,
      ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) S.hrelation,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hH),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hL)] with q hz hr hx hy
    have hZ : q ∈ actualZeroRelation W m S.ρ :=
      ⟨hz, fun he => hx.2.1 (he.trans hy.2)⟩
    rcases hr hZ with h | h
    · exact h.2.2
    · exact (disjoint_left.mp S.hpartition.2.2.2.2.1 (hEH hx.1) h.2.1).elim
  have horderSwap := (Measure.measurePreserving_swap
    (μ := μ.restrict L) (ν := μ.restrict H)).quasiMeasurePreserving.ae horder
  obtain ⟨y, _, hyg, hyh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (hdegreeL.and (Measure.ae_ae_of_ae_prod horderSwap))
  have hdegreeH : ∀ᵐ x ∂μ.restrict H, wholeRowDegree k.val < g x :=
    hyh.mono (fun _ hx => hyg ▸ hx)
  have haverageL := KernelOperator.normalizedSetL2_inner_eq_of_ae_eq L hL hpos g _ hdegreeL
  have haverageH := KernelOperator.normalizedSetL2_inner_gt_of_ae_gt H hH hHpos g _ hdegreeH
  have hdegree : ⟪g, KernelOperator.normalizedSetL2 L hL⟫ <
      ⟪g, KernelOperator.normalizedSetL2 H hH⟫ := by rwa [haverageL]
  exact no_zero_rectangle_from_score_level_to_sublevel hpair hW hd hgap hell
    H L hH hL hHpos hpos
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hscoreE)
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hscoreF) hzero hdegree
private theorem ae_high_level_low_sublevel_no_zero_relation
    (hpair : S.IsSaturatedAtomPair r p)
    {d c t : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (E F : Set Ω) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEH : E ⊆ S.H)
    (hscoreE : ∀ᵐ x ∂μ.restrict E, (r.val + p.val : Lp ℝ 2 μ) x = t)
    (hscoreF : ∀ᵐ x ∂μ.restrict F, (r.val + p.val : Lp ℝ 2 μ) x ≤ t) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ E → q.2 ∈ F → q ∉ actualZeroRelation W m S.ρ := by
  let : Countable S.I := S.hI.to_subtype
  have hatomH : ∀ᵐ q ∂μ.prod μ, ∀ k : S.I,
      q.1 ∈ E → S.ρ q.1 = k.val → q.2 ∈ F → q ∉ actualZeroRelation W m S.ρ := by
    apply ae_all_iff.mpr
    intro k
    by_cases hpos : 0 < μ (E ∩ {x | S.ρ x = k.val})
    · have hnull := high_level_atom_low_sublevel_missing_null hpair k hW hd hgap
        hell E F hE hF hEH hscoreE hscoreF hpos
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (measure_eq_zero_iff_ae_notMem.mp hnull),
        S.ae_kernel_eq_fiber_row k.val k.property] with q hn hk hx hlabel hy hZ
      exact hn ⟨hy, ⟨fun he => hZ.2 (hlabel.trans he.symm),
        le_of_eq ((hk hlabel).symm.trans hZ.1)⟩⟩
    · have hnull : μ (E ∩ {x | S.ρ x = k.val}) = 0 :=
        le_antisymm (le_of_not_gt hpos) bot_le
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (measure_eq_zero_iff_ae_notMem.mp hnull)] with q hn hx hk _ _
      exact hn ⟨hx, hk⟩
  have hatomL : ∀ᵐ q ∂μ.prod μ, ∀ k : S.I,
      q.1 ∈ E → q.2 ∈ F → S.ρ q.2 = k.val → q ∉ actualZeroRelation W m S.ρ := by
    apply ae_all_iff.mpr
    intro k
    by_cases hpos : 0 < μ (F ∩ {x | S.ρ x = k.val})
    · have hnull := low_sublevel_atom_high_level_missing_null hpair k hW hd hgap
        hell E F hE hF hEH hscoreE hscoreF hpos
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (measure_eq_zero_iff_ae_notMem.mp hnull),
        (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
          (S.ae_kernel_eq_fiber_row k.val k.property), shiftedMoment_symm W m]
        with q hn hk hs hx hy hlabel hZ
      have hz : k.val q.1 = 0 := (hk hlabel).symm.trans (hs.trans hZ.1)
      exact hn ⟨hx, ⟨fun he => hZ.2 (he.trans hlabel.symm), hz.le⟩⟩
    · have hnull : μ (F ∩ {x | S.ρ x = k.val}) = 0 :=
        le_antisymm (le_of_not_gt hpos) bot_le
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (measure_eq_zero_iff_ae_notMem.mp hnull)] with q hn _ hy hk _
      exact hn ⟨hy, hk⟩
  filter_upwards [hatomH, hatomL, S.hDcomplete,
    (hW.strict_gap_structure hd hgap).strict_support] with q ha hb hD hs hx hy hZ
  by_cases hxD : q.1 ∈ S.D
  · by_cases hyD : q.2 ∈ S.D
    · have hone := hD hxD hyD
      have hz : shiftedMoment W m q = 0 := hZ.1
      rw [hz] at hs
      simp only [lt_self_iff_false, ↓reduceIte] at hs
      linarith only [hone, hs]
    · have hat : q.2 ∈ ⋃ k ∈ S.I, {z | S.ρ z = k} := by
        simpa only [S.hDeq, mem_compl_iff, not_not] using hyD
      obtain ⟨k, hk⟩ := mem_iUnion.mp hat
      obtain ⟨hkI, hlabel⟩ := mem_iUnion.mp hk
      exact hb ⟨k, hkI⟩ hx hy hlabel hZ
  · have hat : q.1 ∈ ⋃ k ∈ S.I, {z | S.ρ z = k} := by
      simpa only [S.hDeq, mem_compl_iff, not_not] using hxD
    obtain ⟨k, hk⟩ := mem_iUnion.mp hat
    obtain ⟨hkI, hlabel⟩ := mem_iUnion.mp hk
    exact ha ⟨k, hkI⟩ hx hlabel hy hZ
private theorem UniversalPhysicalPrimal.ae_bad_shifted_score
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict (S.universalUpperE2BadRegion r p d c),
      (r.val + p.val : Lp ℝ 2 μ) x = -2 * m := by
  have hcommon := P.ae_universalUpperE2Bad_subset_common S r p hpair hW hd hgap hN
    hA hAhalf hell hmargin
  have hpPos := (ae_restrict_iff' (S.measurableSet_universalPartnerCommonRegion r p)).mp
    (S.ae_partner_row_pos_on_universalCommon r p)
  filter_upwards [P.ae_universalUpperE2Bad_partner_charge S r p hpair hW hd hgap hN
    hA hAhalf hell hmargin,
    ae_restrict_mem (S.measurableSet_universalUpperE2BadRegion r p d c),
    ae_restrict_of_ae hcommon, ae_restrict_of_ae hpPos,
    ae_restrict_of_ae (S.ae_universal_row_pos_on_outside r hW hd hgap hN),
    ae_restrict_of_ae (S.ae_universalRootDeficit_eq_shifted_row r hW hd hgap),
    ae_restrict_of_ae (S.ae_universalRootDeficit_eq_shifted_row p hW hd hgap),
    ae_restrict_of_ae (Lp.coeFn_add r.val p.val)] with x hcharge hx hc hp hr heR heP hcoe
  have hxr : S.ρ x ≠ r.val := fun he => hx.1 (Or.inl he)
  have hrpos := hr hxr
  have hppos := hp (hc hx)
  simp only [universalRootDeficit, ite_eq_left hrpos, ite_eq_left hppos, mul_one] at heR heP
  rw [hcoe]
  change r.val x + p.val x = -2 * m
  linarith only [hcharge, heR, heP]
theorem UniversalPhysicalPrimal.ae_bad_high_low_join
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ S.universalUpperE2BadRegion r p d c →
      q.1 ∈ S.H → q.2 ∈ S.L → q ∉ S.sameAtomRelation →
        adjacencyKernel W q.1 q.2 = 1 := by
  let B := S.universalUpperE2BadRegion r p d c
  let E := B ∩ S.H
  let F := S.L ∩ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ
  have hE : MeasurableSet E :=
    (S.measurableSet_universalUpperE2BadRegion r p d c).inter S.hpartition.1
  have hF : MeasurableSet F := S.hpartition.2.1.inter
    (((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).compl)
  have hscoreE : ∀ᵐ x ∂μ.restrict E, (r.val + p.val : Lp ℝ 2 μ) x = -2 * m :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl)
      (P.ae_bad_shifted_score S r p hpair hW hd hgap hN hA hAhalf hell hmargin)
  have hscoreF : ∀ᵐ x ∂μ.restrict F, (r.val + p.val : Lp ℝ 2 μ) x ≤ -2 * m := by
    filter_upwards [ae_restrict_mem hF,
      ae_restrict_of_ae (hpair.ae_score_le_neg_two_m_of_not_high hW hd hgap hell.2),
      ae_restrict_of_ae (Lp.coeFn_add r.val p.val)] with x hx hs hcoe
    rw [hcoe]
    exact hs (fun hh => disjoint_left.mp S.hpartition.2.2.2.2.1 hh hx.1)
      (fun h => hx.2 (Or.inl h)) (fun h => hx.2 (Or.inr h))
  have hnoZ := ae_high_level_low_sublevel_no_zero_relation hpair hW hd hgap hell.2
    E F hE hF inter_subset_right hscoreE hscoreF
  have hcommon := P.ae_universalUpperE2Bad_subset_common S r p hpair hW hd hgap hN
    hA hAhalf hell hmargin
  have hppos := (ae_restrict_iff' (S.measurableSet_universalPartnerCommonRegion r p)).mp
    (S.ae_partner_row_pos_on_universalCommon r p)
  have hneutral := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hN
  filter_upwards [hnoZ, S.ae_zero_iff_sameAtom_or_relation hW hd hgap,
    (hW.strict_gap_structure hd hgap).strict_support, hW.moment_mem,
    Measure.quasiMeasurePreserving_fst.ae hcommon,
    Measure.quasiMeasurePreserving_fst.ae hppos,
    Measure.quasiMeasurePreserving_snd.ae hneutral,
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (S.ae_kernel_eq_fiber_row p.val p.property), shiftedMoment_symm W m]
    with q hn hz hs hm hc hp hNq hrow hsym hx hh hl hnotSame
  have hnotZ : q ∉ actualZeroRelation W m S.ρ := by
    intro hZ
    by_cases hyr : S.ρ q.2 = r.val
    · exact disjoint_left.mp S.hpartition.2.2.2.2.2.2 hl (hNq hyr)
    by_cases hyp : S.ρ q.2 = p.val
    · have hzero : p.val q.1 = 0 := (hrow hyp).symm.trans (hsym.trans hZ.1)
      exact (ne_of_gt (hp (hc hx))) hzero
    exact hn ⟨hx, hh⟩ ⟨hl, fun h => h.elim hyr hyp⟩ hZ
  have hnotK : shiftedKernel W m q.1 q.2 ≠ 0 := fun h =>
    (hz.mp h).elim hnotSame hnotZ
  have hpos : 0 < shiftedMoment W m q := lt_of_le_of_ne hm.1 (Ne.symm hnotK)
  change adjacencyKernel W q.1 q.2 = (if 0 < shiftedMoment W m q then 1 else 0) at hs
  simpa only [ite_eq_left hpos] using hs
theorem UniversalPhysicalPrimal.ae_bad_outside_own_missing_high_good
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ S.universalUpperE2BadRegion r p d c →
      PhysicalRepresentative.adjacency W m q.1 q.2 = false → q ∉ S.sameAtomRelation →
        q.2 ∈ (S.universalPartnerCommonRegion r p \ S.universalUpperE2BadRegion r p d c) ∩
          S.H := by
  have hbadSame := P.ae_universalUpperE2Bad_missing_iff_sameAtom S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin
  have hlowJoin := P.ae_bad_high_low_join S r p hpair hW hd hgap hN hA hAhalf hell hmargin
  have hcommon := P.ae_universalUpperE2Bad_subset_common S r p hpair hW hd hgap hN
    hA hAhalf hell hmargin
  have hppos := (ae_restrict_iff' (S.measurableSet_universalPartnerCommonRegion r p)).mp
    (S.ae_partner_row_pos_on_universalCommon r p)
  have hroot := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.neutral_atom_physical_adjacency r hW hd hgap hN)
  have hpartner := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_root_adjacency p hW hd hgap)
  have hholeJoin := (Measure.measurePreserving_swap
    (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (P.ae_universalUpperE2_hole_bad_join S r p hpair hW hd hgap hN
        hA hAhalf hell hmargin)
  filter_upwards [hbadSame, hlowJoin, hroot, hpartner, hholeJoin,
    Measure.quasiMeasurePreserving_fst.ae hcommon,
    Measure.quasiMeasurePreserving_fst.ae hppos,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support,
    (hW.strict_gap_structure hd hgap).strict_support, hW.moment_mem,
    S.ae_zero_iff_sameAtom_or_relation hW hd hgap, S.hrelation, adjacencyKernel_symm W]
    with q hbad hlow hr hp hH hc hpp ha hs hm hz hrel hsym hx hmissing hnotSame
  have hAdj : adjacencyKernel W q.1 q.2 = 0 := by
    change adjacencyKernel W q.1 q.2 = _ at ha
    rw [ha, hmissing]
    norm_num
  have hK : shiftedKernel W m q.1 q.2 = 0 := by
    apply le_antisymm _ hm.1
    exact le_of_not_gt (fun hpos => by
      have hone : adjacencyKernel W q.1 q.2 = 1 := by
        change adjacencyKernel W q.1 q.2 = (if 0 < shiftedMoment W m q then 1 else 0) at hs
        simpa only [ite_eq_left hpos] using hs
      linarith only [hAdj, hone])
  have hZ : q ∈ actualZeroRelation W m S.ρ := (hz.mp hK).resolve_left hnotSame
  have hHigh : q.2 ∈ S.H := by
    rcases hrel hZ with h | h
    · have hone := hlow hx h.1 h.2.1 hnotSame
      exact False.elim (by linarith only [hAdj, hone])
    · exact h.1
  have hnotBad : q.2 ∉ S.universalUpperE2BadRegion r p d c :=
    fun h => hnotSame ((hbad hx h).mp hAdj)
  have hnotRoot : S.ρ q.2 ≠ r.val := by
    intro h
    have hxr : S.ρ q.1 ≠ r.val := fun h => hx.1 (Or.inl h)
    have ht : PhysicalRepresentative.adjacency W m q.2 q.1 = true := (hr h).mpr hxr
    rw [PhysicalRepresentative.adjacency_symm W m, hmissing] at ht
    cases ht
  have hnotPartner : S.ρ q.2 ≠ p.val := by
    intro h
    have hNp : q.1 ∈ S.rootNeighborhood p :=
      ⟨fun h => hx.1 (Or.inr h), hpp (hc hx)⟩
    have ht : PhysicalRepresentative.adjacency W m q.2 q.1 = true := (hp h).mpr hNp
    rw [PhysicalRepresentative.adjacency_symm W m, hmissing] at ht
    cases ht
  have hnotHole : q.2 ∉ S.universalPartnerHoleRegion r p := by
    intro h
    have hone : adjacencyKernel W q.2 q.1 = 1 := hH h hx
    rw [hsym] at hAdj
    linarith only [hAdj, hone]
  refine ⟨⟨?_, hnotBad⟩, hHigh⟩
  intro h
  rcases h with (h | h) | h
  · exact hnotRoot h
  · exact hnotPartner h
  · exact hnotHole h
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
