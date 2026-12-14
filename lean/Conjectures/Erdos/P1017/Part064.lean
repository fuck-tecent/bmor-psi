import Conjectures.Erdos.P1017.Part063

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedMiddleSaturatedPrivateStars
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
def middleSaturatedPrivateHighRegion (S : SelectedHighLowStructure W m)
    (i p : S.I) : Set Ω :=
  S.H ∩ (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
    S.rootNeighborhood p)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_middleSaturatedPrivateHighRegion
    (S : SelectedHighLowStructure W m) (i p : S.I) :
    MeasurableSet (S.middleSaturatedPrivateHighRegion i p) :=
  S.hpartition.1.inter (((S.hfibers i.val i.property).1.union
    (S.hfibers p.val p.property).1).compl.diff (S.measurableSet_rootNeighborhood p))
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem middleSaturatedPrivateHighRegion_subset_exterior
    (S : SelectedHighLowStructure W m) (i p : S.I) :
    S.middleSaturatedPrivateHighRegion i p ⊆
      (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
        S.rootNeighborhood p) :=
  Set.inter_subset_right
theorem ae_middleSaturatedPrivateHighRegion_iff
    (S : SelectedHighLowStructure W m) (i p u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1)
    (hpair : S.IsSaturatedAtomPair p u) :
    ∀ᵐ x ∂μ, x ∈ S.middleSaturatedPrivateHighRegion i p ↔
      x ∈ S.H ∧ x ∉ S.rootNeighborhood p ∧ S.ρ x ≠ i.val := by
  have hnull := hpair.high_head_null hW hd hgap hell
  have hae : ∀ᵐ x ∂μ, x ∉ {x | S.ρ x = p.val} ∩ S.H :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hae] with x hx
  simp only [middleSaturatedPrivateHighRegion, Set.mem_inter_iff,
    Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union,
    Set.mem_ofPred_eq, not_or, not_and] at hx ⊢
  tauto
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_private_peak_joins_middleSaturatedHighRegion
    (S : SelectedHighLowStructure W m) (i p : S.I)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      z.2 ∈ S.middleSaturatedPrivateHighRegion i p →
        adjacencyKernel W z.1 z.2 = 1 := by
  filter_upwards [hprivate] with z hz hi hK
  have hnot : ¬(S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val) := by
    simpa only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq] using hK.2.1
  rw [hz hi, ite_eq_right hnot]
theorem ae_private_peak_physical_join_middleSaturatedHighRegion
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      z.2 ∈ S.middleSaturatedPrivateHighRegion i p →
        PhysicalRepresentative.adjacency W m z.1 z.2 = true := by
  have hstrict := (hW.strict_gap_structure hd hgap).strict_support
  filter_upwards [S.ae_private_peak_joins_middleSaturatedHighRegion i p hprivate,
    PhysicalRepresentative.adjacency_moment_ae_eq W m hstrict]
    with z hj hp hi hK
  have h := hj hi hK
  change W.moment CappedColor.adjacency z = 1 at h
  rw [hp] at h
  cases hb : PhysicalRepresentative.adjacency W m z.1 z.2 <;> simp [hb] at h ⊢
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem middleSaturatedPrivateHighRegion_atom
    (S : SelectedHighLowStructure W m) (i p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    j ≠ i ∧ j ≠ p ∧
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.H) ∧
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
        x ∈ KernelOperator.wholeFiberMissingSet S.ρ p.val) := by
  let K := S.middleSaturatedPrivateHighRegion i p
  let J := {x | S.ρ x = j.val}
  have hJ : MeasurableSet J := (S.hfibers j.val j.property).1
  have hji : j ≠ i := by
    intro he
    have hempty : K ∩ J = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hx.1.2.1 (Or.inl (hx.2.trans (congrArg Subtype.val he)))
    rw [hempty, measure_empty] at hpos
    exact (lt_irrefl 0) hpos
  have hjp : j ≠ p := by
    intro he
    have hempty : K ∩ J = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hx.1.2.1 (Or.inr (hx.2.trans (congrArg Subtype.val he)))
    rw [hempty, measure_empty] at hpos
    exact (lt_irrefl 0) hpos
  have hhigh : ∀ᵐ x ∂μ.restrict J, x ∈ S.H :=
    S.high_fiber_of_positive_high_subset j (K ∩ J) hpos
      (fun _ hx => hx.1.1) (fun _ hx => hx.2)
  rcases S.ae_fiber_missing_or_not j p hW with hmissing | hjoined
  · exact ⟨hji, hjp, hhigh, hmissing⟩
  · have hjoined' := (ae_restrict_iff' hJ).mp hjoined
    obtain ⟨x, hx, hnot⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hpos.ne' (ae_restrict_of_ae hjoined')
    have hxK : x ∈ K := hx.1
    have hxJ : x ∈ J := hx.2
    have hxp : S.ρ x ≠ p.val := by
      intro he
      exact hjp (Subtype.ext (hxJ.symm.trans he))
    have hrow : p.val x ≤ 0 := not_lt.mp (fun h => hxK.2.2 ⟨hxp, h⟩)
    exact False.elim (hnot hxJ ⟨hxp, hrow⟩)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_middleSaturatedPrivateHighRegion_partner_fiber_missing
    (S : SelectedHighLowStructure W m) (i p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    ∀ᵐ x ∂μ, S.ρ x = p.val →
      x ∈ KernelOperator.wholeFiberMissingSet S.ρ j.val := by
  let J := {x | S.ρ x = j.val}
  obtain ⟨_, hjp, _, hmissing⟩ :=
    S.middleSaturatedPrivateHighRegion_atom i p j hW hpos
  have hJ : MeasurableSet J := (S.hfibers j.val j.property).1
  have hpositive : 0 < μ (J ∩ {x | p.val x ≤ 0}) := by
    have hsub : ∀ᵐ x ∂μ, x ∈ S.middleSaturatedPrivateHighRegion i p ∩ J →
        x ∈ J ∩ {x | p.val x ≤ 0} := by
      have h := (ae_restrict_iff' hJ).mp hmissing
      filter_upwards [h] with x hx hK
      exact ⟨hK.2, (hx hK.2).2⟩
    exact lt_of_lt_of_le hpos (measure_mono_ae hsub)
  have hcross := KernelOperator.whole_row_cross_block_zero_of_positive_nonpositive
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ
    p.val j.val
    (S.hfibers p.val p.property).2.1 (S.hfibers j.val j.property).2.1
    (S.hfibers p.val p.property).2.2.2 (S.hfibers j.val j.property).2.2.2
    (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
    (chargeKernel_measurable W)
    ((shiftedMoment_symm W m).mono (fun q hq => hq.symm)) hW.moment_mem
    hJ hpositive
  have h := (ae_restrict_iff' (S.hfibers p.val p.property).1).mp hcross.2.1
  filter_upwards [h] with x hx hxp
  have hxzero : j.val x = 0 := hx hxp
  refine ⟨?_, by simp [hxzero]⟩
  intro hsame
  exact hjp (Subtype.ext (hsame.symm.trans hxp))
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem middleSaturatedPrivateHighRegion_partner_mass_le_missing
    (S : SelectedHighLowStructure W m) (i p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    S.originalAtomMass p ≤
      μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
  let P := {x | S.ρ x = p.val}
  have hsub := S.ae_middleSaturatedPrivateHighRegion_partner_fiber_missing
    i p j hW hpos
  change μ.real P ≤ μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val)
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem middleSaturatedPrivateHighRegion_missing_mass_eq
    (S : SelectedHighLowStructure W m) (i p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) =
      S.originalAtomMass p + μ.real (S.atomExtraHole j p) := by
  let M := KernelOperator.wholeFiberMissingSet S.ρ j.val
  let P := {x | S.ρ x = p.val}
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hsub := S.ae_middleSaturatedPrivateHighRegion_partner_fiber_missing
    i p j hW hpos
  have hMP : μ.real (M ∩ P) = μ.real P := by
    apply measureReal_congr
    filter_upwards [hsub] with x hx
    exact ⟨fun h => h.2, fun h => ⟨hx h, h⟩⟩
  have hdiff : M \ P = S.atomExtraHole j p := by
    ext x
    change (S.ρ x ≠ j.val ∧ j.val x ≤ 0) ∧ S.ρ x ≠ p.val ↔
      x ∉ S.rootNeighborhood j ∧ x ∉
        ({x | S.ρ x = j.val} ∪ {x | S.ρ x = p.val})
    constructor
    · rintro ⟨⟨hj, hzero⟩, hp⟩
      exact ⟨fun h => not_lt_of_ge hzero h.2, fun h => h.elim hj hp⟩
    · rintro ⟨hN, hJP⟩
      have hj : S.ρ x ≠ j.val := fun h => hJP (Or.inl h)
      have hp : S.ρ x ≠ p.val := fun h => hJP (Or.inr h)
      exact ⟨⟨hj, le_of_not_gt (fun h => hN ⟨hj, h⟩)⟩, hp⟩
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := M) hP
  rw [hMP, hdiff] at hsplit
  change μ.real P + μ.real (S.atomExtraHole j p) = μ.real M at hsplit
  simpa only [originalAtomMass] using hsplit.symm
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_middleSaturatedPrivateHighRegion_atom_off_head
    (S : SelectedHighLowStructure W m) (i p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      x ∉ S.rootNeighborhood p := by
  have hmissing := (S.middleSaturatedPrivateHighRegion_atom i p j hW hpos).2.2.2
  filter_upwards [hmissing] with x hx hN
  exact not_lt_of_ge hx.2 hN.2
theorem middleSaturatedPrivateHighRegion_atom_sharp_budget
    (S : SelectedHighLowStructure W m) (i p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hell : 2 / 3 ≤ -m)
    (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    2 * (c - m * d) + m + (-m - 2 / 3) *
      (S.originalAtomMass j +
        μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val)) ^ 2 ≤
      (-1 + 8 * S.originalAtomMass i -
        (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 := by
  obtain ⟨hji, _, hhigh, _⟩ := S.middleSaturatedPrivateHighRegion_atom i p j hW hpos
  exact S.middle_high_atom_closed_missing_sq_bound i j hji hW hd hgap hpeak
    hnonlow hhigh hA hell
theorem middleSaturatedPrivateHighRegion_atom_insertion_sq_cap
    (S : SelectedHighLowStructure W m) (i p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hell : 2 / 3 ≤ -m)
    (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    2 * (c - m * d) + m + (-m - 2 / 3) *
      (S.originalAtomMass j + S.originalAtomMass p +
        μ.real (S.atomExtraHole j p)) ^ 2 ≤
      (-1 + 8 * S.originalAtomMass i -
        (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 := by
  have h := S.middleSaturatedPrivateHighRegion_atom_sharp_budget i p j
    hW hd hgap hpeak hnonlow hA hell hpos
  rw [S.middleSaturatedPrivateHighRegion_missing_mass_eq i p j hW hpos] at h
  convert h using 1; ring
theorem middleSaturatedPrivate_pair_square_sharp_budget
    (S : SelectedHighLowStructure W m) (i p u : S.I)
    (hip : i ≠ p) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair p u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hell : 2 / 3 ≤ -m) :
    2 * (c - m * d) + m + (-m - 2 / 3) *
      ((S.originalAtomMass p) ^ 2 + (S.originalAtomMass u) ^ 2) ≤
      (-1 + 8 * S.originalAtomMass i -
        (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 := by
  let _ : Countable S.I := S.hI.to_subtype
  have hfinite := Summable.sum_le_tsum (s := {i, p, u})
    (fun k _ => sq_nonneg (S.originalAtomMass k)) S.originalAtomMass_sq_summable
  have hnot : i ∉ ({p, u} : Finset S.I) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ⟨hip, hiu⟩
  have hQ : (S.originalAtomMass i) ^ 2 + (S.originalAtomMass p) ^ 2 +
      (S.originalAtomMass u) ^ 2 ≤ ∑' k, (S.originalAtomMass k) ^ 2 := by
    simpa only [Finset.sum_insert hnot, Finset.sum_pair hpair.1, add_assoc] using hfinite
  have hcoef : 0 ≤ -m - 2 / 3 := sub_nonneg.mpr hell
  have hQscaled := mul_le_mul_of_nonneg_left hQ hcoef
  have hjoint := S.middle_original_total_square_sharp_gap_bound i hW hd hgap
    hpeak hnonlow hA hell
  nlinarith only [hQscaled, hjoint]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem rootNeighborhood_atom_missing_partition
    (S : SelectedHighLowStructure W m) (j : S.I) :
    μ.real (S.rootNeighborhood j) + S.originalAtomMass j +
      μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) = 1 := by
  let N := S.rootNeighborhood j
  let J := {x | S.ρ x = j.val}
  have hJ : MeasurableSet J := (S.hfibers j.val j.property).1
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood j
  have hNJ : Nᶜ ∩ J = J := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff]
    exact ⟨fun h => h.2, fun h => ⟨fun hn => hn.1 h, h⟩⟩
  have hmissing : Nᶜ \ J = KernelOperator.wholeFiberMissingSet S.ρ j.val := by
    ext x
    change (¬(S.ρ x ≠ j.val ∧ 0 < j.val x) ∧ S.ρ x ≠ j.val) ↔
      (S.ρ x ≠ j.val ∧ j.val x ≤ 0)
    constructor
    · rintro ⟨hn, hj⟩
      exact ⟨hj, le_of_not_gt (fun hp => hn ⟨hj, hp⟩)⟩
    · rintro ⟨hj, hp⟩
      exact ⟨fun hn => not_lt_of_ge hp hn.2, hj⟩
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := Nᶜ) hJ
  rw [hNJ, hmissing, measureReal_compl hN, probReal_univ] at hsplit
  change μ.real J + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) =
    1 - μ.real N at hsplit
  dsimp only [originalAtomMass]
  linarith
private theorem atom_rootChargeRow_integral_eq
    (S : SelectedHighLowStructure W m) (j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    (∫ y, S.rootChargeRow j y ∂μ) =
      2 * (c - m * d) + m * μ.real (S.rootNeighborhood j) := by
  let J : Set Ω := {x | S.ρ x = j.val}
  have hJpos : 0 < μ J := (S.hfibers j.val j.property).2.1
  have hrows : ∀ᵐ x ∂μ.restrict J,
      chargeKernel W x =ᵐ[μ]
        fun y => j.val y + m * (if 0 < j.val y then 1 else 0) :=
    (S.hfibers j.val j.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hs := hW.strict_gap_structure hd hgap
  have hpair : ∀ᵐ z ∂μ.prod μ, z.1 ∈ J →
      PhysicalRepresentative.charge W m z.1 z.2 = S.rootChargeRow j z.2 ∧
      PhysicalRepresentative.charge W m z.1 z.2 = chargeKernel W z.1 z.2 := by
    filter_upwards [S.ae_root_charge j hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with z hz hc hJz
    exact ⟨hz hJz, hc⟩
  obtain ⟨x, hxJ, hxrows, hxsection⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hJpos.ne'
      (hrows.and (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)))
  have hrow : ∀ᵐ y ∂μ, S.rootChargeRow j y =
      j.val y + m * (if 0 < j.val y then 1 else 0) := by
    filter_upwards [hxrows, hxsection] with y hy hp
    exact (hp hxJ).1.symm.trans ((hp hxJ).2.trans hy)
  have hN := S.measurableSet_rootNeighborhood j
  have hrow' : ∀ᵐ y ∂μ, S.rootChargeRow j y =
      j.val y + m * (S.rootNeighborhood j).indicator (fun _ => (1 : ℝ)) y := by
    filter_upwards [hrow, S.ae_rootNeighborhood_iff j] with y hy hiff
    rw [hy]
    by_cases h : y ∈ S.rootNeighborhood j
    · simp [h, hiff.mp h]
    · have hn : ¬0 < j.val y := fun hp => h (hiff.mpr hp)
      simp [h, hn]
  have hjint : Integrable (j.val : Ω → ℝ) μ :=
    (Lp.memLp j.val).integrable (by norm_num)
  rw [integral_congr_ae hrow', integral_add hjint
    (((integrable_const (1 : ℝ)).indicator hN).const_mul m),
    integral_const_mul, integral_indicator hN, setIntegral_const, smul_eq_mul,
    mul_one, S.row_integral_of_stationary j hW]
private theorem atom_rootChargeRow_integral_eq_closed_missing
    (S : SelectedHighLowStructure W m) (j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    (∫ y, S.rootChargeRow j y ∂μ) =
      2 * (c - m * d) + m + (-m) *
        (S.originalAtomMass j +
          μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val)) := by
  have hrow := S.atom_rootChargeRow_integral_eq j hW hd hgap
  have hpartition := S.rootNeighborhood_atom_missing_partition j
  have hscaled := congrArg (fun t : ℝ => m * t) hpartition
  nlinarith only [hrow, hscaled]
theorem middleSaturatedPrivate_atomRow_normalized
    (S : SelectedHighLowStructure W m) (j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    (∫ y, S.atomRow j y ∂μ) / S.originalAtomMass j =
      2 * (c - m * d) + m + (-m) *
        (S.originalAtomMass j +
          μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val)) := by
  let a := S.originalAtomMass j
  have ha : 0 < a :=
    ENNReal.toReal_pos (S.hfibers j.val j.property).2.1.ne' (measure_ne_top μ _)
  have ha' : 0 < (μ {x | S.ρ x = j.val}).toReal := by
    simpa only [a, originalAtomMass, measureReal_def] using ha
  have hrow (y : Ω) : S.atomRow j y = a * S.rootChargeRow j y := by
    simp only [atomRow, rootChargeRow, ProbabilityTheory.cond, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_inv, a, originalAtomMass, measureReal_def]
    rw [← mul_assoc, mul_inv_cancel₀ ha'.ne', one_mul]
  have hint : (∫ y, S.atomRow j y ∂μ) =
      a * (∫ y, S.rootChargeRow j y ∂μ) := by
    simp_rw [hrow]
    rw [integral_const_mul]
  apply (div_eq_iff ha.ne').mpr
  rw [hint, S.atom_rootChargeRow_integral_eq_closed_missing j hW hd hgap]
  ring
theorem middleSaturatedPrivateHighRegion_atomRow_normalized
    (S : SelectedHighLowStructure W m) (i p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    (∫ y, S.atomRow j y ∂μ) / S.originalAtomMass j =
      2 * (c - m * d) + m + (-m) *
        (S.originalAtomMass j + S.originalAtomMass p +
          μ.real (S.atomExtraHole j p)) := by
  rw [S.middleSaturatedPrivate_atomRow_normalized j hW hd hgap,
    S.middleSaturatedPrivateHighRegion_missing_mass_eq i p j hW hpos]
  ring
theorem PrivatePhysicalPrimal.positiveRootExcess_eq_rootExcess
    {i p : S.I} {d c : ℝ} (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H) :
    P.positiveRootExcess = P.rootExcess := by
  have htwo := P.orderRootLeaves_two_first_eq_zero hW hd hgap hell hhigh
  have hnull := PhysicalPrimal.order_two_root_event_null (P.laws 2)
    {x | S.ρ x = i.val} (S.hfibers i.val i.property).1 htwo
  have heq : {v : Fin 2 → Ω | ∃ j, S.ρ (v j) = i.val} =
      {v | ∃ j, v j ∈ {x | S.ρ x = i.val}} := by
    ext v
    simp
  rw [P.positiveRootExcess_eq, measureReal_def]
  change P.rootExcess +
    ((P.laws 2) {v : Fin 2 → Ω | ∃ j, S.ρ (v j) = i.val}).toReal = P.rootExcess
  rw [heq, hnull,
    ENNReal.toReal_zero, add_zero]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem PrivatePhysicalPrimal.rootDeficit_eq_saturated_formula
    {i p : S.I} {c : ℝ} (P : S.PrivatePhysicalPrimal i p c) :
    μ.real {x | S.ρ x = i.val} ^ 2 -
        (∑ n ∈ Finset.range (P.orderCap + 1),
          (P.laws n).real (firstRootEvent S i n)) =
      (μ.real {x | S.ρ x = i.val} *
        (3 * μ.real {x | S.ρ x = i.val} +
          μ.real {x | S.ρ x = p.val} - 1) + P.rootExcess) / 2 := by
  let M := ∑ n ∈ Finset.range (P.orderCap + 1),
    (P.laws n).real (firstRootEvent S i n)
  have hcount := P.first_root_count
  have hL := P.rootExcess_eq_sum
  have hML : (∑ n ∈ Finset.range (P.orderCap + 1),
      ((n : ℝ) - 1) * (P.laws n).real (firstRootEvent S i n)) =
      P.rootExcess + 2 * M := by
    rw [hL]
    simp only [M, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  nlinarith only [hcount, hML]
theorem PrivatePhysicalPrimal.failed_insertion_highRegion_atom
    {i p : S.I} {d c : ℝ} (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (j : S.I)
    (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    (μ.real {x | S.ρ x = i.val} - μ.real {x | S.ρ x = j.val}) *
        (2 * (c - m * d) + m + (-m) *
          (S.originalAtomMass j + S.originalAtomMass p +
            μ.real (S.atomExtraHole j p))) -
        μ.real {x | S.ρ x = i.val} * μ.real (S.atomExtraHole j p) - P.rootExcess ≤
      ((μ.real {x | S.ρ x = i.val} *
            (3 * μ.real {x | S.ρ x = i.val} +
              μ.real {x | S.ρ x = p.val} - 1) + P.rootExcess) / 2 +
          μ.real {x | S.ρ x = i.val} * μ.real (S.atomExtraHole j p)) *
        ((∫ x in {x | S.ρ x = j.val}, S.rootChargeRow i x ∂μ) /
          μ.real {x | S.ρ x = j.val}) := by
  obtain ⟨hji, hjp, _, _⟩ := S.middleSaturatedPrivateHighRegion_atom i p j hW hpos
  have hJP := S.ae_middleSaturatedPrivateHighRegion_atom_off_head i p j hW hpos
  have h := P.failed_insertion_atom_normalized hW hd hgap hell.le
    hprivate j hji hjp hJP
  have hZ : (∫ y, S.atomRow j y ∂μ) / μ.real {x | S.ρ x = j.val} =
      2 * (c - m * d) + m + (-m) *
        (S.originalAtomMass j + S.originalAtomMass p +
          μ.real (S.atomExtraHole j p)) := by
    simpa only [originalAtomMass] using
      (S.middleSaturatedPrivateHighRegion_atomRow_normalized i p j hW hd hgap hpos)
  rw [hZ, P.positiveRootExcess_eq_rootExcess hW hd hgap hell hhigh] at h
  rw [P.rootDeficit_eq_saturated_formula] at h
  exact h
theorem middleSaturatedPrivate_atomStar_eq_atomicCharge
    (S : SelectedHighLowStructure W m) (i j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    ((∫ x in {x | S.ρ x = j.val}, S.rootChargeRow i x ∂μ) /
        S.originalAtomMass j) =
      S.coveredCountableBoundaryCoefficient (Sum.inl i) (Sum.inl j) := by
  have hconst := S.ae_atomic_rootChargeRow i j hW hd hgap
  have ha : 0 < S.originalAtomMass j :=
    ENNReal.toReal_pos (S.hfibers j.val j.property).2.1.ne' (measure_ne_top μ _)
  have hint : (∫ x in {x | S.ρ x = j.val}, S.rootChargeRow i x ∂μ) =
      S.originalAtomMass j *
        S.coveredCountableBoundaryCoefficient (Sum.inl i) (Sum.inl j) := by
    rw [integral_congr_ae hconst, setIntegral_const, smul_eq_mul]
    rfl
  rw [hint, mul_div_cancel_left₀ _ ha.ne']
theorem ae_middleSaturatedPrivate_atom_missing_mass
    (S : SelectedHighLowStructure W m) (j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      μ.real {y | PhysicalRepresentative.adjacency W m x y = false} =
        S.originalAtomMass j +
          μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
  let N := S.rootNeighborhood j
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood j
  have hrow := Measure.ae_ae_of_ae_prod (S.ae_root_adjacency j hW hd hgap)
  filter_upwards [ae_restrict_of_ae hrow,
    ae_restrict_mem (S.hfibers j.val j.property).1] with x hx hJ
  have heq : {y | PhysicalRepresentative.adjacency W m x y = false} =ᵐ[μ] Nᶜ := by
    filter_upwards [hx] with y hy
    have h := hy hJ
    cases hb : PhysicalRepresentative.adjacency W m x y <;>
      simp_all [N, Set.mem_compl_iff]
  rw [measureReal_congr heq, measureReal_compl hN, probReal_univ]
  have hpart := S.rootNeighborhood_atom_missing_partition j
  linarith
theorem ae_middleSaturatedPrivateHighRegion_atom_forbidden_mass
    (S : SelectedHighLowStructure W m) (i p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x) =
        S.originalAtomMass j +
          μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
  have hJP := S.ae_middleSaturatedPrivateHighRegion_atom_off_head i p j hW hpos
  have hmissing := ae_restrict_of_ae (s := {x | S.ρ x = j.val})
    (S.ae_missing_mass_eq_second_add_diffuseExtraHole p hW hd hgap)
  have hclosed := S.ae_middleSaturatedPrivate_atom_missing_mass j hW hd hgap
  filter_upwards [hJP, hmissing, hclosed] with x hxP hxM hxC
  exact (hxM hxP).symm.trans hxC
theorem PrivatePhysicalPrimal.ae_failed_insertion_highRegion
    {i p : S.I} {d c : ℝ} (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ, x ∈ S.middleSaturatedPrivateHighRegion i p →
      ((μ.real {y | S.ρ y = i.val} *
            (3 * μ.real {y | S.ρ y = i.val} +
              μ.real {y | S.ρ y = p.val} - 1) + P.rootExcess) / 2 +
          μ.real {y | S.ρ y = i.val} * μ.real (S.diffuseExtraHole p x)) *
          S.rootChargeRow i x ≥
        μ.real {y | S.ρ y = i.val} *
          (2 * (c - m * d) + m + (-m) *
            (μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x))) -
          μ.real {y | S.ρ y = i.val} * μ.real (S.diffuseExtraHole p x) -
          P.rootExcess := by
  have h := P.failed_insertion_diffuse hW hd hgap hell.le hprivate
  rw [P.positiveRootExcess_eq_rootExcess hW hd hgap hell hhigh,
    P.rootDeficit_eq_saturated_formula] at h
  filter_upwards [h] with x hx hK
  exact hx (fun hi => hK.2.1 (Or.inl hi))
    (fun hp => hK.2.1 (Or.inr hp)) hK.2.2
theorem ae_middleSaturatedPrivate_atom_forbidden_radius
    (S : SelectedHighLowStructure W m) (i p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hell : 2 / 3 < -m) (T : ℝ) (hT : 0 ≤ T)
    (hTcap : (-m - 2 / 3) * T ^ 2 =
      (-1 + 8 * S.originalAtomMass i -
        (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 -
          (2 * (c - m * d) + m))
    (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x) ≤ T := by
  have hcap := S.middleSaturatedPrivateHighRegion_atom_sharp_budget i p j
    hW hd hgap hpeak hnonlow hA hell.le hpos
  have hforbid := S.ae_middleSaturatedPrivateHighRegion_atom_forbidden_mass
    i p j hW hd hgap hpos
  filter_upwards [hforbid] with x hx
  have hw : 0 ≤ μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x) := add_nonneg (measureReal_nonneg) (measureReal_nonneg)
  rw [← hx] at hcap
  by_contra hn
  have hsq : T ^ 2 <
      (μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x)) ^ 2 := by
    nlinarith only [hT, hw, lt_of_not_ge hn]
  have hcoef : 0 < -m - 2 / 3 := by linarith only [hell]
  have hmul := mul_lt_mul_of_pos_left hsq hcoef
  linarith only [hcap, hTcap, hmul]
theorem ae_middleSaturatedPrivate_dust_forbidden_radius
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hell : 2 / 3 < -m) (T : ℝ)
    (hT : 0 ≤ T) (hTA : T < S.originalAtomMass i)
    (hTcap : (-m - 2 / 3) * T ^ 2 =
      (-1 + 8 * S.originalAtomMass i -
        (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 -
          (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.middleSaturatedPrivateHighRegion i p →
      μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x) ≤ T := by
  let A := S.originalAtomMass i
  let D := (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6
  let γ := 2 * (c - m * d) + m
  have hcoef : 0 < -m - 2 / 3 := by linarith only [hell]
  have hdust : ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.H → S.outsideSectionMass x ≤ T := by
    have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∈ S.D → x ∈ S.H →
        S.outsideSectionMass x ≤ T + (A - T) / ((n : ℝ) + 2) := by
      rw [ae_all_iff]
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hstep : 0 < (A - T) / ((n : ℝ) + 2) :=
        div_pos (by linarith only [hTA]) hn
      have hstepA : (A - T) / ((n : ℝ) + 2) ≤ A - T := by
        rw [div_le_iff₀ hn]
        nlinarith only [hTA, hn, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hRpos : 0 < T + (A - T) / ((n : ℝ) + 2) := by
        linarith only [hT, hstep]
      have hmargin : D < γ + (-m - 2 / 3) *
          (T + (A - T) / ((n : ℝ) + 2)) ^ 2 := by
        have hsq : T ^ 2 < (T + (A - T) / ((n : ℝ) + 2)) ^ 2 := by
          nlinarith only [hT, hstep]
        have hmul := mul_lt_mul_of_pos_left hsq hcoef
        change (-m - 2 / 3) * T ^ 2 = D - γ at hTcap
        linarith only [hTcap, hmul]
      exact S.ae_middle_diffuse_high_outside_le i hW hd hgap hpeak hnonlow
        hA hell.le hRpos (by linarith only [hstepA]) hmargin
    filter_upwards [hall] with x hx hxD hxH
    by_contra hlt
    have hδ : 0 < S.outsideSectionMass x - T := by
      linarith only [lt_of_not_ge hlt]
    obtain ⟨n, hn⟩ := exists_nat_gt ((A - T) / (S.outsideSectionMass x - T))
    have hbound := hx n hxD hxH
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlarge : A - T < (S.outsideSectionMass x - T) * ((n : ℝ) + 2) := by
      rw [div_lt_iff₀ hδ] at hn
      nlinarith only [hn, hδ]
    have hsmall : (A - T) / ((n : ℝ) + 2) < S.outsideSectionMass x - T := by
      rw [div_lt_iff₀ hn2]
      exact hlarge
    linarith only [hbound, hsmall]
  have hrows := S.ae_diffuse_missing_row_le_outside hW hd hgap
  have hmass := S.ae_missing_row_eq_second_add_diffuseExtraHole p hW hd hgap
  filter_upwards [hdust, hrows, hmass] with x hxD hxR hxM hxS hxK
  have hxH : x ∈ S.H := hxK.1
  have hxN : x ∉ S.rootNeighborhood p := hxK.2.2
  linarith only [hxD hxS hxH, hxR hxS, hxM hxN]
theorem ae_middleSaturatedPrivate_forbidden_radius
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hell : 2 / 3 < -m) (T : ℝ)
    (hT : 0 ≤ T) (hTA : T < S.originalAtomMass i)
    (hTcap : (-m - 2 / 3) * T ^ 2 =
      (-1 + 8 * S.originalAtomMass i -
        (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 -
          (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ, x ∈ S.middleSaturatedPrivateHighRegion i p →
      μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x) ≤ T := by
  let _ : Countable S.I := S.hI.to_subtype
  have hatoms : ∀ᵐ x ∂μ, ∀ j : S.I,
      x ∈ S.middleSaturatedPrivateHighRegion i p → S.ρ x = j.val →
        μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x) ≤ T := by
    rw [ae_all_iff]
    intro j
    by_cases hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
        {x | S.ρ x = j.val})
    · have hbound := (ae_restrict_iff' (S.hfibers j.val j.property).1).mp
        (S.ae_middleSaturatedPrivate_atom_forbidden_radius i p j hW hd hgap
          hpeak hnonlow hA hell T hT hTcap hpos)
      exact hbound.mono (fun _ hx _ hJ => hx hJ)
    · have hz : μ (S.middleSaturatedPrivateHighRegion i p ∩
          {x | S.ρ x = j.val}) = 0 :=
        le_antisymm (le_of_not_gt hpos) zero_le
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx hK hJ
      exact False.elim (hx ⟨hK, hJ⟩)
  have hdust := S.ae_middleSaturatedPrivate_dust_forbidden_radius i p hW hd hgap
    hpeak hnonlow hA hell T hT hTA hTcap
  filter_upwards [hatoms, hdust] with x hx hd hK
  by_cases hxD : x ∈ S.D
  · exact hd hxD hK
  · have hx' : x ∈ ⋃ r ∈ S.I, {y | S.ρ y = r} := by
      simpa only [S.hDeq, mem_compl_iff, not_not] using hxD
    obtain ⟨r, hr⟩ := mem_iUnion.mp hx'
    obtain ⟨hrI, hxr⟩ := mem_iUnion.mp hr
    exact hx ⟨r, hrI⟩ hK hxr
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddlePrivateSoleSourceExposure
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
private theorem sole_source_surplus_lt {q : ℝ}
    (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5)) :
    (1 - LowerE2Scalar.missingMass q) / 2 -
      3 * Benchmark.twoHeadValue ((q + 2) / 3) < 7 / 1000 := by
  have hq0 : 0 ≤ q := by linarith only [hq.1]
  have hR := LowerE2Scalar.denominator_pos hq0
  let u := 1 / 5 - q
  have hu : u ∈ Icc (0 : ℝ) (1 / 50) := by dsimp only [u]; constructor <;> linarith [hq.1, hq.2]
  have h2 := pow_le_pow_left₀ hu.1 hu.2 2
  have h3 := pow_le_pow_left₀ hu.1 hu.2 3
  have h4 := pow_le_pow_left₀ hu.1 hu.2 4
  have hid : 56 * LowerE2Scalar.denominator q ^ 2 +
      1000 * LowerE2Scalar.pairNumerator q =
      8376 / 625 + 2877216 / 125 * u - 81504 / 25 * u ^ 2 -
        264144 / 5 * u ^ 3 - 4944 * u ^ 4 := by
    dsimp only [u, LowerE2Scalar.denominator, LowerE2Scalar.pairNumerator]
    ring
  have hpoly : 0 < 56 * LowerE2Scalar.denominator q ^ 2 +
      1000 * LowerE2Scalar.pairNumerator q := by nlinarith only [hid, h2, h3, h4, hu.1]
  have hfloor : -(2 * LowerE2Scalar.pairFloor q) < 7 / 1000 := by
    unfold LowerE2Scalar.pairFloor
    rw [neg_lt, mul_div_assoc', lt_div_iff₀ (by positivity)]
    linarith only [hpoly]
  linarith only [hfloor, LowerE2Scalar.pairFloor_eq_twoHeadValue hq0]
theorem PrivatePhysicalPrimal.middle_sole_source_count_data
    {S : SelectedHighLowStructure W m} {i p : S.I} (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hnull : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} = 0) :
    0 ≤ P.positiveRootExcess ∧ P.positiveRootExcess < 7 / 3000 ∧
      2 * (S.originalAtomMass i ^ 2 -
        ∑ n ∈ Finset.range (P.orderCap + 1),
          (P.laws n).real (PrivatePhysicalPrimal.firstRootEvent S i n)) =
        S.originalAtomMass i * (3 * S.originalAtomMass i + S.originalAtomMass p - 1) +
          P.positiveRootExcess := by
  have hL : P.positiveRootExcess = P.rootExcess := by
    rw [P.positiveRootExcess_eq, P.laws_two_eq_zero hnull]
    simp only [measureReal_def, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, add_zero]
  rw [hL]
  have hbound := P.rootExcess_le hW hd hgap hnull
  have hsurplus := sole_source_surplus_lt hq
  rw [← hdq, ← hvalue] at hsurplus
  refine ⟨hbound.1, by linarith only [hbound.2, hsurplus, hgap], ?_⟩
  have hcount := P.first_root_count
  rw [P.rootExcess_eq_sum]
  have heq : (∑ n ∈ Finset.range (P.orderCap + 1),
      ((n : ℝ) - 1) * (P.laws n).real (PrivatePhysicalPrimal.firstRootEvent S i n)) =
      (∑ n ∈ Finset.range (P.orderCap + 1),
        ((n : ℝ) - 3) * (P.laws n).real (PrivatePhysicalPrimal.firstRootEvent S i n)) +
      2 * ∑ n ∈ Finset.range (P.orderCap + 1),
        (P.laws n).real (PrivatePhysicalPrimal.firstRootEvent S i n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  dsimp only [originalAtomMass]
  linarith only [hcount, heq]
theorem PrivatePhysicalPrimal.middle_sole_source_atom_charge_pos
    {S : SelectedHighLowStructure W m} {i p : S.I} (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hm : m = -LowerE2Scalar.multiplier q)
    (hgamma : LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m)
    (hnull : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} = 0)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hA : S.originalAtomMass i ∈ Icc (61 / 200 : ℝ) (1 / 3))
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (j : S.I) (hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩
      {x | S.ρ x = j.val})) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, 0 < S.rootChargeRow i x := by
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  have hell9 : 9 / 11 ≤ -m := by rw [hneg]; exact MiddlePrivateSoleSourceScalar.multiplier_ge hq
  have hell83 : -m < 83 / 100 := by rw [hneg]; exact MiddlePrivateUnsaturatedScalar.multiplier_lt hq
  have hnonlow := hhigh.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
  obtain ⟨hji, hjp, _, _⟩ := S.middleSaturatedPrivateHighRegion_atom i p j hW hpos
  have hfailed := P.failed_insertion_atom_normalized hW hd hgap (by linarith) hprivate j hji hjp
    (S.ae_middleSaturatedPrivateHighRegion_atom_off_head i p j hW hpos)
  have hrow := S.middleSaturatedPrivateHighRegion_atomRow_normalized i p j hW hd hgap hpos
  have hbudget := S.middleSaturatedPrivateHighRegion_atom_sharp_budget i p j hW hd hgap
    hpeak hnonlow ⟨by linarith only [hA.1], hA.2⟩ (by linarith) hpos
  have hsmall : S.originalAtomMass j +
      μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) < 13 / 100 := by
    apply MiddleUnsaturatedJoinedScalar.sharp_radius_lt hq
      ⟨by linarith only [hA.1], hA.2⟩ hgamma
    rw [← hneg]
    linarith only [hbudget]
  rw [S.middleSaturatedPrivateHighRegion_missing_mass_eq i p j hW hpos] at hsmall
  let beta := S.coveredCountableBoundaryCoefficient (Sum.inl i) (Sum.inl j)
  have hconst : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, S.rootChargeRow i x = beta :=
    S.ae_atomic_rootChargeRow i j hW hd hgap
  have ha : 0 < S.originalAtomMass j :=
    ENNReal.toReal_pos (S.hfibers j.val j.property).2.1.ne' (measure_ne_top μ _)
  have havg : (∫ x in {x | S.ρ x = j.val}, S.rootChargeRow i x ∂μ) /
      S.originalAtomMass j = beta := by
    rw [integral_congr_ae hconst, setIntegral_const, smul_eq_mul]
    change S.originalAtomMass j * beta / S.originalAtomMass j = beta
    exact mul_div_cancel_left₀ _ ha.ne'
  have hbeta : m ≤ beta := by
    obtain ⟨x, _, hx, hb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers j.val j.property).2.1.ne'
      (hconst.and (ae_restrict_of_ae (S.ae_rootChargeRow_ge i hW hd hgap
        (by linarith))))
    rwa [hx] at hb
  have hbetapos : 0 < beta := by
    by_contra hn
    obtain ⟨hL0, hL, hcount⟩ := P.middle_sole_source_count_data hW hd hgap hq hdq hvalue hnull
    have hmargin := MiddlePrivateSoleSourceScalar.failed_insertion_margin hA.1 hA.2
      ((MiddlePrivateUnsaturatedScalar.gapFloor_gt hq).trans hgamma) hell9 hell83
      ha.le (show 0 ≤ S.originalAtomMass p from measureReal_nonneg)
      (show 0 ≤ μ.real (S.atomExtraHole j p) from measureReal_nonneg)
      (show S.originalAtomMass j + S.originalAtomMass p + μ.real (S.atomExtraHole j p) ≤ 1 / 4
        by linarith only [hsmall]) hL0 hL hcount (by simpa using hbeta) (le_of_not_gt hn)
    change (S.originalAtomMass i - S.originalAtomMass j) * _ -
      S.originalAtomMass i * μ.real (S.atomExtraHole j p) - P.positiveRootExcess ≤ _ at hfailed
    dsimp only [originalAtomMass] at hfailed hrow havg hmargin
    rw [hrow, havg] at hfailed
    linarith only [hfailed, hmargin]
  exact hconst.mono (fun _ hx => hx.symm ▸ hbetapos)
theorem middle_sole_source_diffuse_missing_le_quarter
    (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5))
    (hm : m = -LowerE2Scalar.multiplier q)
    (hgamma : LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hA : S.originalAtomMass i ∈ Icc (61 / 200 : ℝ) (1 / 3)) :
    ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.H → (∫ y, 1 - adjacencyKernel W x y ∂μ) ≤ 1 / 4 := by
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  have hell : 2 / 3 ≤ -m := by
    rw [hneg]
    linarith only [MiddlePrivateSoleSourceScalar.multiplier_ge hq]
  have hnonlow := hhigh.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
  have hmargin : (-1 + 8 * S.originalAtomMass i -
      (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 <
      2 * (c - m * d) + m + (-m - 2 / 3) * (1 / 4) ^ 2 := by
    by_contra hn
    have hsmall := MiddleUnsaturatedJoinedScalar.sharp_radius_lt (T := 1 / 4) hq
      ⟨by linarith only [hA.1], hA.2⟩ hgamma (by
        rw [← hneg]
        linarith only [le_of_not_gt hn])
    norm_num at hsmall
  have hcap := S.ae_middle_diffuse_high_outside_le i hW hd hgap hpeak hnonlow
    ⟨by linarith only [hA.1], hA.2⟩ hell (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith only [hA.1]) hmargin
  filter_upwards [hcap, S.ae_diffuse_missing_row_le_outside hW hd hgap] with x hc hr hxD hxH
  exact (hr hxD).trans (hc hxD hxH)
private theorem sole_source_root_charge_shifted
    (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, S.rootChargeRow i x =
      i.val x + m * (if 0 < i.val x then 1 else 0) := by
  have hrows : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      chargeKernel W x =ᵐ[μ]
        fun y => i.val y + m * (if 0 < i.val y then 1 else 0) :=
    (S.hfibers i.val i.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hpair : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      PhysicalRepresentative.charge W m z.1 z.2 = S.rootChargeRow i z.2 ∧
      PhysicalRepresentative.charge W m z.1 z.2 = chargeKernel W z.1 z.2 := by
    filter_upwards [S.ae_root_charge i hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support]
      with z hr hy hi
    exact ⟨hr hi, hy⟩
  obtain ⟨x, hx, hrow, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers i.val i.property).2.1.ne'
    (hrows.and (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)))
  filter_upwards [hrow, hsection] with y hy hp
  exact (hp hx).1.symm.trans ((hp hx).2.trans hy)
private theorem sole_source_exposure_of_positive_charge
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (hcharge : ∀ᵐ x ∂μ.restrict (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p), 0 < S.rootChargeRow i x) :
    (-m) * μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p) <
      ∫ x in (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
        S.rootNeighborhood p), (i.val : Ω → ℝ) x ∂μ := by
  let K := ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p
  have hK : MeasurableSet K := ((S.hfibers i.val i.property).1.union
    (S.hfibers p.val p.property).1).compl.diff (S.measurableSet_rootNeighborhood p)
  have hk : 0 < μ K := S.private_hole_measure_pos i p hip hW hd hgap hprivate
  have hgt : ∀ᵐ x ∂μ.restrict K, -m < i.val x := by
    filter_upwards [hcharge, ae_restrict_mem hK,
      ae_restrict_of_ae (S.sole_source_root_charge_shifted i hW hd hgap),
      ae_restrict_of_ae (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate),
      ae_restrict_of_ae (S.ae_rootNeighborhood_iff i)] with x hc hx hr hN hpos
    have hni : S.ρ x ≠ i.val := fun he => hx.1 (Or.inl he)
    have hnp : S.ρ x ≠ p.val := fun he => hx.1 (Or.inr he)
    have hi : 0 < i.val x := hpos.mp (hN.mpr ⟨hni, hnp⟩)
    rw [ite_eq_left hi, mul_one] at hr
    linarith only [hc, hr]
  have hi : Integrable (fun x => (i.val : Ω → ℝ) x) (μ.restrict K) :=
    ((Lp.memLp i.val).integrable (by norm_num)).restrict
  have hpositive : 0 < ∫ x in K, (i.val x - (-m)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (hgt.mono (fun _ hx => sub_nonneg.mpr hx.le)) (hi.sub (integrable_const _))]
    have hs : Function.support (fun x => i.val x - (-m)) =ᵐ[μ.restrict K] Set.univ := by
      filter_upwards [hgt] with x hx

      simp only [Function.mem_support, mem_univ, iff_true]
      exact (sub_pos.mpr hx).ne'
    rw [measure_congr hs]
    simpa only [Measure.restrict_apply_univ] using hk
  rw [integral_sub hi (integrable_const _), integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul] at hpositive
  change (-m) * μ.real K < ∫ x in K, (i.val : Ω → ℝ) x ∂μ
  linarith only [hpositive]
private theorem sole_source_charge_pos_of_dust
    {S : SelectedHighLowStructure W m} {i p : S.I} (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hm : m = -LowerE2Scalar.multiplier q)
    (hgamma : LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m)
    (hnull : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} = 0)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hA : S.originalAtomMass i ∈ Icc (61 / 200 : ℝ) (1 / 3))
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (hdust : ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.middleSaturatedPrivateHighRegion i p →
      0 < S.rootChargeRow i x) :
    ∀ᵐ x ∂μ.restrict (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p), 0 < S.rootChargeRow i x := by
  let _ : Countable S.I := S.hI.to_subtype
  let K := ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p
  have hatoms : ∀ᵐ x ∂μ, ∀ j : S.I, x ∈ S.middleSaturatedPrivateHighRegion i p →
      S.ρ x = j.val → 0 < S.rootChargeRow i x := by
    rw [ae_all_iff]
    intro j
    by_cases hpos : 0 < μ (S.middleSaturatedPrivateHighRegion i p ∩ {x | S.ρ x = j.val})
    · have hj := (ae_restrict_iff' (S.hfibers j.val j.property).1).mp
        (P.middle_sole_source_atom_charge_pos hW hd hgap hq hdq hvalue hm hgamma hnull
          hpeak hhigh hA hprivate j hpos)
      exact hj.mono (fun _ hx _ he => hx he)
    · have hz : μ (S.middleSaturatedPrivateHighRegion i p ∩ {x | S.ρ x = j.val}) = 0 :=
        le_antisymm (le_of_not_gt hpos) zero_le
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx hK hj
      exact False.elim (hx ⟨hK, hj⟩)
  have hK : MeasurableSet K := ((S.hfibers i.val i.property).1.union
    (S.hfibers p.val p.property).1).compl.diff (S.measurableSet_rootNeighborhood p)
  filter_upwards [S.ae_private_hole_high i p P.distinct_roots hW hd hgap hhigh hprivate,
    ae_restrict_mem hK, ae_restrict_of_ae hatoms, ae_restrict_of_ae hdust] with x hxH hxK hx hd
  have hxRegion : x ∈ S.middleSaturatedPrivateHighRegion i p := ⟨hxH, hxK⟩
  by_cases hxD : x ∈ S.D
  · exact hd hxD hxRegion
  · have hx' : x ∈ ⋃ r ∈ S.I, {y | S.ρ y = r} := by
      simpa only [S.hDeq, mem_compl_iff, not_not] using hxD
    obtain ⟨r, hr⟩ := mem_iUnion.mp hx'
    obtain ⟨hrI, hxr⟩ := mem_iUnion.mp hr
    exact hx ⟨r, hrI⟩ hxRegion hxr
private theorem sole_source_diffuse_charge_pos
    {S : SelectedHighLowStructure W m} {i p : S.I} (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hm : m = -LowerE2Scalar.multiplier q)
    (hgamma : LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m)
    (hnull : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} = 0)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hA : S.originalAtomMass i ∈ Icc (61 / 200 : ℝ) (1 / 3))
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.middleSaturatedPrivateHighRegion i p →
      0 < S.rootChargeRow i x := by
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  have hell9 : 9 / 11 ≤ -m := by rw [hneg]; exact MiddlePrivateSoleSourceScalar.multiplier_ge hq
  have hell83 : -m < 83 / 100 := by rw [hneg]; exact MiddlePrivateUnsaturatedScalar.multiplier_lt hq
  obtain ⟨hL0, hL, hcount⟩ := P.middle_sole_source_count_data hW hd hgap hq hdq hvalue hnull
  filter_upwards [P.failed_insertion_diffuse hW hd hgap (by linarith) hprivate,
    S.ae_missing_row_eq_second_add_diffuseExtraHole p hW hd hgap,
    S.middle_sole_source_diffuse_missing_le_quarter i hW hd hgap hq hm hgamma hpeak hhigh hA,
    S.ae_rootChargeRow_ge i hW hd hgap (by linarith)] with x hf he hc hb hxD hxK
  have hxi : S.ρ x ≠ i.val := fun hi => hxK.2.1 (Or.inl hi)
  have hxp : S.ρ x ≠ p.val := fun hp => hxK.2.1 (Or.inr hp)
  have hw : S.originalAtomMass p + μ.real (S.diffuseExtraHole p x) ≤ 1 / 4 := by
    change μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x) ≤ 1 / 4
    rw [← he hxK.2.2]
    exact hc hxD hxK.1
  have hfailed := hf hxi hxp hxK.2.2
  by_contra hn
  have hmargin := MiddlePrivateSoleSourceScalar.failed_insertion_margin (a := 0) hA.1 hA.2
    ((MiddlePrivateUnsaturatedScalar.gapFloor_gt hq).trans hgamma) hell9 hell83
    le_rfl (show 0 ≤ S.originalAtomMass p from measureReal_nonneg)
    (show 0 ≤ μ.real (S.diffuseExtraHole p x) from measureReal_nonneg)
    (by simpa only [zero_add] using hw) hL0 hL hcount (by simpa using hb) (le_of_not_gt hn)
  dsimp only [originalAtomMass] at hmargin
  simp only [sub_zero, zero_add] at hmargin
  linarith only [hfailed, hmargin]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem middle_private_sole_source_exposure (S : SelectedHighLowStructure W m)
    (i p : S.I) (hip : i ≠ p) (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} = 0)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hsrc : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.reverseCompulsorySource {p})
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    (-m) * μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p) <
      ∫ x in (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
        S.rootNeighborhood p), (i.val : Ω → ℝ) x ∂μ := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, _, hgamma⟩ := hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  obtain ⟨hcut, hA, hthird, _⟩ := S.middle_private_peak_bounds hW hq hdq hvalue hderiv
    hgap hglobal hnull i p hip hpeak hprivate
  have hqclosed : q ∈ Icc (187 / 1000 : ℝ) (1 / 5) := ⟨hcut.le, hq.2.le⟩
  have hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H :=
    hsrc.mono (fun _ hx => hx.1)
  obtain ⟨P⟩ := S.exists_private_physical_primal i p hip hW hd hgap hprivate
  have hdust := sole_source_diffuse_charge_pos P hW hd hgap hqclosed hdq hvalue hm hgamma
    hnull hpeak hhigh ⟨hA.le, hthird.le⟩ hprivate
  have hcharge := sole_source_charge_pos_of_dust P hW hd hgap hqclosed hdq hvalue hm hgamma
    hnull hpeak hhigh ⟨hA.le, hthird.le⟩ hprivate hdust
  exact S.sole_source_exposure_of_positive_charge i p hip hW hd hgap hprivate hcharge
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleUnsaturatedExclusion
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c q : ℝ}
theorem no_middle_unsaturated_contact (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} = 0) : False := by
  obtain ⟨_, _, _, p, i, _, hip, hpeak, _, _, hsrc, hprivate, _, hreverse⟩ :=
    S.exists_middle_unsaturated_sole_source_residual hW hq hdq hvalue hderiv hgap hglobal hnull
  have hexposure := S.middle_private_sole_source_exposure i p hip hW hq hdq hvalue hderiv
    hgap hglobal hnull hpeak hsrc hprivate
  exact (not_lt_of_ge hreverse) hexposure
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalMiddleSmallParameter
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.LowerE2Scalar
theorem universal_middle_small_parameter_ratio {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) (7 / 50)) :
    9 * q / (2 * denominator q) ≤ 1575 / 4999 ∧ (1575 / 4999 : ℝ) < 8 / 25 := by
  refine ⟨?_, by norm_num⟩
  apply (div_le_iff₀ (mul_pos (by norm_num) (denominator_pos hq.1))).mpr
  have hproduct := mul_nonneg (sub_nonneg.mpr hq.2)
    (show (0 : ℝ) ≤ 50 / 7 - q by linarith only [hq.2])
  unfold denominator
  nlinarith only [hproduct]
end Erdos1017.LowerE2Scalar
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
private theorem partner_universal_of_empty_holes (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hnull : μ (S.universalPartnerHoleRegion r p) = 0) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = p.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = p.val then 0 else 1 := by
  have hnotH : ∀ᵐ x ∂μ, x ∉ S.universalPartnerHoleRegion r p :=
    compl_mem_ae_iff.mpr hnull
  have hSAT := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hpair.symm.row_on_other
  have hmneg := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hsets : ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood p ↔ S.ρ x ≠ p.val := by
    filter_upwards [hnotH, hSAT] with x hn hs
    constructor
    · exact fun h => h.1
    · intro hxp
      by_cases hxr : S.ρ x = r.val
      · exact ⟨hxp, by rw [hs hxr]; linarith only [hmneg]⟩
      · by_contra hnot
        exact hn (by
          intro hh
          rcases hh with (hh | hh) | hh
          · exact hxr hh
          · exact hxp hh
          · exact hnot hh)
  filter_upwards [S.ae_root_adjacency p hW hd hgap,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support,
    Measure.quasiMeasurePreserving_snd.ae hsets] with z hz ha hs hzp
  change adjacencyKernel W z.1 z.2 =
    (if PhysicalRepresentative.adjacency W m z.1 z.2 = true then 1 else 0) at ha
  by_cases hy : S.ρ z.2 = p.val
  · have hf : PhysicalRepresentative.adjacency W m z.1 z.2 = false :=
      Bool.eq_false_iff.mpr (fun he => (hs.mp ((hz hzp).mp he)) hy)
    simpa only [hf, Bool.false_eq_true, ite_false, hy, ite_true] using ha
  · have ht := (hz hzp).mpr (hs.mpr hy)
    simpa only [ht, ite_true, hy, ite_false] using ha
theorem no_universal_middle_small_parameter_saturated_peak
    (S : SelectedHighLowStructure W m) (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioc (0 : ℝ) (7 / 50))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = r.val then 0 else 1) : False := by
  have hq' : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨hq.1, by linarith only [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ Benchmark.e2_density_mem hq'
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_gamma_floor hq' hdq hgap hglobal
  by_cases hnull : μ (S.universalPartnerHoleRegion r p) = 0
  · exact hpair.not_both_universal_e2 hW hq' hdq hgap hglobal huniv
      (S.partner_universal_of_empty_holes r p hpair hW hd hgap hnull)
  have hholes : 0 < μ (S.universalPartnerHoleRegion r p) := bot_lt_iff_ne_bot.mpr hnull
  have hlower := S.saturated_ratio_ge_eight_twentyFifths r p hpair hW hd hgap hell.2 hN hpeak hholes
  have hdelta : 0 < 1 + m := by linarith only [hell.2]
  have hdef : 1 - m - 4 * (c - m * d) <
      (1 + m) * (9 * q / (2 * LowerE2Scalar.denominator q)) := by
    have href := LowerE2Scalar.deficit_eq_gap_mul_ratio hq.1.le
    rw [show LowerE2Scalar.multiplier q = -m by linarith only [hm]] at href
    nlinarith only [href, hgamma]
  have hupper : (1 - m - 4 * (c - m * d)) / (1 + m) <
      9 * q / (2 * LowerE2Scalar.denominator q) :=
    (div_lt_iff₀ hdelta).mpr (by nlinarith only [hdef])
  obtain ⟨hcap, hstrict⟩ := LowerE2Scalar.universal_middle_small_parameter_ratio ⟨hq.1.le, hq.2⟩
  linarith only [hlower, hupper, hcap, hstrict]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- MiddleE2UniversalParameterGuards
section
noncomputable section
open Set
namespace Erdos1017.LowerE2Scalar
def universalPeakGapFloor (q : ℝ) : ℝ :=
  9 * q ^ 2 * (1 - q ^ 2) / (4 * denominator q ^ 2)
private theorem universalPeakGapFloor_hasDerivAt {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt universalPeakGapFloor
      (9 * q * (1 - 3 * q ^ 2 - 7 * q ^ 3) / (2 * denominator q ^ 3)) q := by
  have hi := hasDerivAt_id q
  have hn := (((hi.pow 2).const_mul 9).mul ((hasDerivAt_const q 1).sub (hi.pow 2)))
  have hR := ((hasDerivAt_const q 1).add (hi.const_mul 7)).add (hi.pow 2)
  have hd := (hR.pow 2).const_mul 4
  have hne := (denominator_pos hq).ne'
  convert hn.div hd (mul_ne_zero (by norm_num) (pow_ne_zero 2 hne)) using 1
  · ext x
    dsimp [universalPeakGapFloor, denominator]
  · dsimp [denominator]
    field_simp
    ring
theorem universalPeakGapFloor_strictMonoOn :
    StrictMonoOn universalPeakGapFloor (Icc (0 : ℝ) (1 / 5)) := by
  have hc : ContinuousOn universalPeakGapFloor (Icc (0 : ℝ) (1 / 5)) := by
    intro q hq
    exact (universalPeakGapFloor_hasDerivAt hq.1).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  intro q hq
  have hq' : q ∈ Ioo (0 : ℝ) (1 / 5) := by simpa only [interior_Icc] using hq
  have h2 := pow_le_pow_left₀ hq'.1.le hq'.2.le 2
  have h3 := pow_le_pow_left₀ hq'.1.le hq'.2.le 3
  have hpoly : 0 < 1 - 3 * q ^ 2 - 7 * q ^ 3 := by nlinarith only [h2, h3]
  rw [(universalPeakGapFloor_hasDerivAt hq'.1.le).deriv]
  exact div_pos (mul_pos (mul_pos (by norm_num) hq'.1) hpoly)
    (mul_pos (by norm_num) (pow_pos (denominator_pos hq'.1.le) 3))
theorem universal_ratio_monotoneOn_middle :
    MonotoneOn (fun q : ℝ => 9 * q / (2 * denominator q)) (Icc (0 : ℝ) (1 / 5)) := by
  intro q hq r hr hqr
  apply (div_le_div_iff₀ (mul_pos (by norm_num) (denominator_pos hq.1))
    (mul_pos (by norm_num) (denominator_pos hr.1))).mpr
  have hqrprod := mul_le_mul hq.2 hr.2 hr.1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hpositive := mul_nonneg (sub_nonneg.mpr hqr)
    (show 0 ≤ 1 - q * r by nlinarith only [hqrprod])
  unfold denominator
  nlinarith only [hpositive]
theorem universalPeakGapFloor_eq_benchmark {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    universalPeakGapFloor q =
      2 * Erdos1017.benchmark ((1 - missingMass q) / 2) - missingMass q := by
  rw [Benchmark.benchmark_e2_q hq]
  have he := gapFloor_eq_twoHeadValue hq.1.le
  have hR := (denominator_pos hq.1.le).ne'
  have hq2 : 2 + q ≠ 0 := by linarith only [hq.1]
  have htwo : 2 * Benchmark.twoHeadValue ((q + 2) / 3) =
      gapFloor q + multiplier q * missingMass q := by linarith only [he]
  rw [htwo]
  unfold universalPeakGapFloor gapFloor multiplier missingMass
  field_simp [hR, hq2]
  unfold denominator
  ring
theorem multiplier_gap_ge_parameter {q : ℝ} (hq : 0 ≤ q) :
    multiplier q * q ≤ 1 - multiplier q := by
  have hden : 0 < 2 + q := by linarith only [hq]
  have hid : 1 - multiplier q - multiplier q * q = q ^ 2 / (2 + q) := by
    unfold multiplier
    field_simp
    ring
  have hpos := div_nonneg (sq_nonneg q) hden.le
  linarith only [hid, hpos]
end Erdos1017.LowerE2Scalar
end
end
-- MiddleE2UniversalLowParameterScalar
section
noncomputable section
open Set
namespace Erdos1017.MiddleE2UniversalLowParameter
open LowerE2Scalar
private theorem selector_numerator_pos {q : ℝ}
    (hq : q ∈ Icc (7 / 50 : ℝ) (1 / 5)) :
    0 < -196 + 1372 * q + 1227 * q ^ 2 + 424 * q ^ 3 - 235 * q ^ 4 := by
  have hq0 : 0 ≤ q := by linarith only [hq.1]
  have h2 : (7 / 50 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq.1 2
  have h3 : (7 / 50 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq.1 3
  have h4 : q ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hq0 hq.2 4
  norm_num at h2 h3 h4
  linarith only [hq.1, h2, h3, h4]
theorem selector_margin {q A : ℝ} (hq : q ∈ Icc (7 / 50 : ℝ) (1 / 5)) :
    (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 <
      gapFloor q + (multiplier q - 2 / 3) * (1 / 5) ^ 2 := by
  have hq0 : 0 ≤ q := by linarith only [hq.1]
  have hR := denominator_pos hq0
  have hq2 : q + 2 ≠ 0 := by linarith only [hq.1]
  have hq26 : q + 26 ≠ 0 := by linarith only [hq.1]
  have hid : (gapFloor q + (multiplier q - 2 / 3) * (1 / 5) ^ 2 -
      (2 + 5 * q) / (2 * (q + 26))) *
        (150 * denominator q * (q + 2) * (q + 26)) =
      -196 + 1372 * q + 1227 * q ^ 2 + 424 * q ^ 3 - 235 * q ^ 4 := by
    unfold gapFloor multiplier
    field_simp
    unfold denominator
    ring
  have hpoly := selector_numerator_pos hq
  rw [← hid] at hpoly
  have hden : 0 < 150 * denominator q * (q + 2) * (q + 26) := by positivity
  have hmargin := sub_pos.mp ((mul_pos_iff_of_pos_right hden).mp hpoly)
  have hquad : ((2 + 5 * q) / (2 * (q + 26)) -
      (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6) *
        (6 * (q + 26) * (q + 2)) = ((q + 26) * A - 4 * (q + 2)) ^ 2 := by
    unfold multiplier
    field_simp
    ring
  have hsquare := sq_nonneg ((q + 26) * A - 4 * (q + 2))
  rw [← hquad] at hsquare
  have hquadDen : 0 < 6 * (q + 26) * (q + 2) := by positivity
  have hbound := sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hquadDen).mp hsquare)
  exact hbound.trans_lt hmargin
theorem closed_missing_lt_fifth {q A gamma t : ℝ}
    (hq : q ∈ Icc (7 / 50 : ℝ) (1 / 5)) (hgamma : gapFloor q < gamma)
    (hbudget : gamma + (multiplier q - 2 / 3) * t ^ 2 ≤
      (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6) : t < 1 / 5 := by
  have hmargin := selector_margin (A := A) hq
  have hcoef : 0 < multiplier q - 2 / 3 := by
    unfold multiplier
    rw [sub_pos, lt_div_iff₀ (by linarith only [hq.1])]
    linarith only [hq.2]
  have hscaled : (multiplier q - 2 / 3) * t ^ 2 <
      (multiplier q - 2 / 3) * (1 / 5) ^ 2 := by
    linarith only [hmargin, hgamma, hbudget]
  have hsquare := (mul_lt_mul_iff_right₀ hcoef).mp hscaled
  nlinarith only [hsquare]
theorem first_polynomial_neg {x C p : ℝ}
    (hx : 0 ≤ x) (hC : 0 ≤ C) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 3) :
    let N := 2 / 15 + x
    let w := N + C
    C * (p ^ 2 - w ^ 2) - (w ^ 2 - x * p) * (p + N - C) < 0 := by
  let N := 2 / 15 + x
  let w := N + C
  have hN : 2 / 15 ≤ N := by dsimp only [N]; linarith only [hx]
  have hN0 : 0 < N := by linarith only [hN]
  have hxp := mul_le_mul_of_nonneg_left hp hx
  have hbase : 0 < N ^ 2 - x * p := by
    dsimp only [N]
    nlinarith only [hxp, sq_nonneg (x - 1 / 30)]
  have hpSquare := mul_nonneg hp0 (sub_nonneg.mpr hp)
  have hmin := mul_nonneg hp0
    (show 0 ≤ x + 2 * N - 4 / 15 by dsimp only [N]; linarith only [hx])
  have hpScaled := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 15)
  have hNSquare : (2 / 15 : ℝ) ^ 2 ≤ N ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hN 2
  have hcoefficient : p ^ 2 - x * p - 2 * N * p - 2 * N ^ 2 < 0 := by
    nlinarith only [hpSquare, hmin, hpScaled, hNSquare]
  have hpn : 0 < p + N := by linarith only [hp0, hN0]
  have hfirst := mul_pos hpn hbase
  have hsecond := mul_nonpos_of_nonneg_of_nonpos hC hcoefficient.le
  have hthird := mul_nonneg (sq_nonneg C) hpn.le
  change C * (p ^ 2 - w ^ 2) - (w ^ 2 - x * p) * (p + N - C) < 0
  have hid : C * (p ^ 2 - w ^ 2) - (w ^ 2 - x * p) * (p + N - C) =
      -(p + N) * (N ^ 2 - x * p) +
        C * (p ^ 2 - x * p - 2 * N * p - 2 * N ^ 2) - C ^ 2 * (p + N) := by
    dsimp only [w]
    ring
  rw [hid]
  linarith only [hfirst, hsecond, hthird]
end Erdos1017.MiddleE2UniversalLowParameter
end
end
-- UniversalIntegratedDeficitFloor
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.UniversalDeficit
theorem complete_part_lower_of_integrated_rows
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (D a : Ω → ℝ) (hD : Integrable D ν) {δ C : ℝ} (hδ : 0 < δ)
    (hrows : ∀ᵐ x ∂ν, 0 ≤ D x ∧ a x ≤ C ∧
      δ * (ν.real univ - a x) ≤
        (ν.real univ - 2 * a x) * D x + ∫ y, D y ∂ν) :
    δ * min (ν.real univ / 2) (ν.real univ - C) ≤ ∫ y, D y ∂ν := by
  by_cases hhalf : ∀ᵐ x ∂ν, δ / 2 ≤ D x
  · have h := integral_mono_ae (integrable_const (δ / 2)) hD hhalf
    simp only [integral_const, smul_eq_mul] at h
    have hh := mul_le_mul_of_nonneg_left
      (min_le_left (ν.real univ / 2) (ν.real univ - C)) hδ.le
    linarith
  · have hex : ∃ x, (0 ≤ D x ∧ a x ≤ C ∧
        δ * (ν.real univ - a x) ≤
          (ν.real univ - 2 * a x) * D x + ∫ y, D y ∂ν) ∧ ¬ δ / 2 ≤ D x := by
      by_contra hn
      push Not at hn
      exact hhalf (hrows.mono hn)
    obtain ⟨x, hx, hl⟩ := hex
    have hlt : D x < δ / 2 := lt_of_not_ge hl
    by_cases ha : a x ≤ ν.real univ / 2
    · have hp := mul_le_mul_of_nonneg_left hlt.le (by linarith : 0 ≤ ν.real univ - 2 * a x)
      have hm := mul_le_mul_of_nonneg_left
        (min_le_left (ν.real univ / 2) (ν.real univ - C)) hδ.le
      nlinarith only [hx.2.2, hp, hm]
    · have hp := mul_nonpos_of_nonpos_of_nonneg
        (by linarith : ν.real univ - 2 * a x ≤ 0) hx.1
      have hc := mul_le_mul_of_nonneg_left hx.2.1 hδ.le
      have hm := mul_le_mul_of_nonneg_left
        (min_le_right (ν.real univ / 2) (ν.real univ - C)) hδ.le
      nlinarith only [hx.2.2, hp, hc, hm]
theorem floor_domain {η C p δ D : ℝ} (hδ : 0 < δ)
    (hmin : δ * min (η / 2) (η - C) ≤ D) (hcap : D ≤ δ * p)
    (hN : 0 < η - C - p) : η / 2 ≤ p ∧ C < η / 2 := by
  have hle : min (η / 2) (η - C) ≤ p :=
    (mul_le_mul_iff_right₀ hδ).mp (hmin.trans hcap)
  have hp : η / 2 ≤ p := by
    by_contra hn
    have hm : p < min (η / 2) (η - C) := lt_min (lt_of_not_ge hn) (by linarith)
    exact (not_lt_of_ge hle) hm
  exact ⟨hp, by linarith⟩
theorem uniform_atomic_floor {η C p δ D a DH : ℝ}
    (hδ : 0 < δ) (hp : η / 2 ≤ p) (hC : C < η / 2) (ha : a ≤ C)
    (hrow : δ * (η - a) ≤ (η - 2 * a) * D + DH)
    (hcap : DH ≤ δ * p) : δ * (η - C - p) / (η - 2 * C) ≤ D := by
  have hden : 0 < η - 2 * C := by linarith
  have haden : 0 < η - 2 * a := by linarith
  apply (div_le_iff₀ hden).mpr
  have hscaled := mul_le_mul_of_nonneg_left
    (show δ * (η - a - p) ≤ (η - 2 * a) * D by linarith) hden.le
  have hmono := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2 * p - η by linarith)
  have hm := mul_nonneg hδ.le hmono
  have hprod : (η - 2 * a) * (δ * (η - C - p) - D * (η - 2 * C)) ≤ 0 := by
    nlinarith only [hscaled, hm]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod haden)
theorem three_polynomials {A b η u y h C δ DH Q T L : ℝ}
    (hδ : 0 < δ) (hmass : A + b + η + u = 1) (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (hp : η / 2 ≤ y - u) (_hC : C < η / 2)
    (hN : 0 < η - C - (y - u)) (hcoef : 0 ≤ η + u - A)
    (hcap : DH ≤ δ * (y - u))
    (hfloor : δ * Q * (η - C - (y - u)) / (η - 2 * C) ≤ T)
    (hjoint : δ * (η ^ 2 - Q + L) + 2 * T ≤ η * (δ * (y - u)) + (η + u - A) * DH)
    (hQC : Q ≤ C * η) (hQh : Q ≤ h - A ^ 2 - b ^ 2 - 2 * b * η) :
    0 ≤ h - A ^ 2 - b ^ 2 - 2 * b * η ∧
      0 ≤ (2 * (y - u) - η) * C * η -
        ((1 - A - b - y) ^ 2 - (y - A) * (y - u)) * (η - 2 * C) ∧
      0 ≤ (2 * (y - u) - η) * (h - A ^ 2 - b ^ 2 - 2 * b * η) -
        ((1 - A - b - y) ^ 2 - (y - A) * (y - u)) * (η - 2 * C) := by
  have hden : 0 < η - 2 * C := by linarith
  have hz : 0 ≤ 2 * (y - u) - η := by linarith
  have hfloor' := (div_le_iff₀ hden).mp hfloor
  have hc := mul_le_mul_of_nonneg_left hcap hcoef
  have hupper : δ * (η ^ 2 - Q + L) + 2 * T ≤
      η * (δ * (y - u)) + (η + u - A) * (δ * (y - u)) := by linarith only [hjoint, hc]
  have hj := mul_le_mul_of_nonneg_left hupper hden.le
  have heq : (1 - A - b - y) ^ 2 - (y - A) * (y - u) = η ^ 2 - (2 * η + u - A) * (y - u) := by
    have he : 1 - A - b - y = η - (y - u) := by linarith only [hmass]
    rw [he]
    ring
  have hpaid : δ * (((1 - A - b - y) ^ 2 - (y - A) * (y - u) + L) * (η - 2 * C) -
      (2 * (y - u) - η) * Q) ≤ 0 := by
    rw [heq]
    nlinarith only [hj, hfloor']
  have hbase := nonpos_of_mul_nonpos_right hpaid hδ
  have hdrop := mul_nonneg hL hden.le
  have hfirst := mul_le_mul_of_nonneg_left hQC hz
  have hsecond := mul_le_mul_of_nonneg_left hQh hz
  exact ⟨hQ.trans hQh, by nlinarith only [hbase, hdrop, hfirst],
    by nlinarith only [hbase, hdrop, hsecond]⟩
end Erdos1017.UniversalDeficit
end
end
-- SelectedUniversalIntegratedDeficitFloor
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem measurable_adjacency : Measurable (fun q : Ω × Ω =>
    adjacencyKernel W q.1 q.2) :=
  (W.stronglyMeasurable_moment
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem missing_kernel_integrable (E F : Set Ω) :
    Integrable (fun q : Ω × Ω => 1 - adjacencyKernel W q.1 q.2)
      ((μ.restrict E).prod (μ.restrict F)) := by
  apply Integrable.of_bound
    (measurable_const.sub (measurable_adjacency (W := W))).aestronglyMeasurable 1
  exact Eventually.of_forall (fun q => by
    have h := adjacency_moment_mem W q
    change 0 ≤ adjacencyKernel W q.1 q.2 ∧ adjacencyKernel W q.1 q.2 ≤ 1 at h
    change ‖1 - adjacencyKernel W q.1 q.2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.2)]
    linarith only [h.1])
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem missing_section_integrable (E F : Set Ω) :
    IntegrableOn (fun x => ∫ y in F, 1 - adjacencyKernel W x y ∂μ) E μ :=
  (missing_kernel_integrable E F).integral_prod_left
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem missing_deficit_integrable (S : SelectedHighLowStructure W m)
    (r : S.I) (E F : Set Ω) :
    IntegrableOn (fun x => (∫ y in F, 1 - adjacencyKernel W x y ∂μ) *
      S.universalRootDeficit r x) E μ := by
  have hb : ∀ᵐ x ∂μ.restrict E, ‖S.universalRootDeficit r x‖ ≤ 4 :=
    Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (S.universalRootDeficit_mem_Icc r x).1]
      exact (S.universalRootDeficit_mem_Icc r x).2)
  simpa only [mul_comm, IntegrableOn] using Integrable.bdd_mul
    (missing_section_integrable (W := W) E F)
    (S.measurable_universalRootDeficit r).aestronglyMeasurable hb
theorem ae_universalPartnerHole_integrated_triangle
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      (1 + m) * (μ.real (S.universalPartnerHoleRegion r p) -
        S.universalPartnerHoleMissingMass r p x) ≤
      (μ.real (S.universalPartnerHoleRegion r p) -
        2 * S.universalPartnerHoleMissingMass r p x) * S.universalRootDeficit r x +
        ∫ y in S.universalPartnerHoleRegion r p, S.universalRootDeficit r y ∂μ := by
  let H := S.universalPartnerHoleRegion r p
  let D := S.universalRootDeficit r
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hpairs := S.ae_universal_deficit_triangle r hW hd hgap
    (S.neutral_atom_adjacency r hW hd hgap hN)
  have hs := Measure.ae_ae_of_ae_prod (hpairs.and hW.moment_mem)
  filter_upwards [ae_restrict_of_ae hs,
    S.ae_universalPartnerHole_missing_deficit_eq_mass_mul r p hpair hW hd hgap hell,
    ae_restrict_mem hH] with x hx hmissing hxH
  let f : Ω → ℝ := fun y => 1 - adjacencyKernel W x y
  have hf : IntegrableOn f H μ := by
    apply Integrable.of_bound
      ((measurable_const.sub (measurable_adjacency (W := W))).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    exact Eventually.of_forall (fun y => by
      have h := adjacency_moment_mem W (x, y)
      change 0 ≤ adjacencyKernel W x y ∧ adjacencyKernel W x y ≤ 1 at h
      change ‖1 - adjacencyKernel W x y‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.2)]
      linarith only [h.1])
  have hD : IntegrableOn D H μ := (S.integrable_universalRootDeficit r).integrableOn
  have hfD : IntegrableOn (fun y => f y * D y) H μ := by
    have hi := Integrable.bdd_mul hf
      (S.measurable_universalRootDeficit r).aestronglyMeasurable (c := 4)
    apply (by simpa only [mul_comm] using hi)
    exact Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (S.universalRootDeficit_mem_Icc r y).1]
      exact (S.universalRootDeficit_mem_Icc r y).2)
  have hi := integral_mono_ae ((integrable_const (1 + m)).sub (hf.const_mul (1 + m)))
    ((((integrable_const (D x)).add hD).sub (hf.const_mul (D x))).sub hfD) (by
      filter_upwards [ae_restrict_of_ae hx, ae_restrict_mem hH] with y hy hyH
      have ht := hy.1 (fun hh => hxH (Or.inl (Or.inl hh)))
        (fun hh => hyH (Or.inl (Or.inl hh)))
      have hk := hy.2
      change 0 ≤ shiftedKernel W m x y ∧ shiftedKernel W m x y ≤ 4 at hk
      have he : shiftedKernel W m x y = chargeKernel W x y - m * adjacencyKernel W x y :=
        shiftedMoment_eq W m (x, y)
      dsimp only [Pi.sub_apply, Pi.add_apply, f, D]
      nlinarith only [ht, hk.1, he])
  simp only [Pi.sub_apply, Pi.add_apply] at hi
  have he₁ := integral_sub
    (((integrable_const (D x)).add hD).sub (hf.const_mul (D x))) hfD
  have he₂ := integral_sub ((integrable_const (D x)).add hD) (hf.const_mul (D x))
  have he₃ := integral_add (integrable_const (D x)) hD
  simp only [Pi.sub_apply, Pi.add_apply] at he₁ he₂ he₃
  rw [integral_sub (integrable_const _) (hf.const_mul _), integral_const_mul,
    he₁, he₂, he₃, integral_const_mul] at hi
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hi
  change (∫ y in H, f y * D y ∂μ) =
    S.universalPartnerHoleMissingMass r p x * D x at hmissing
  rw [hmissing] at hi
  change μ.real H * (1 + m) - (1 + m) * (∫ y in H, f y ∂μ) ≤
    μ.real H * D x + (∫ y in H, D y ∂μ) - D x * (∫ y in H, f y ∂μ) -
      (∫ y in H, f y ∂μ) * D x at hi
  change (1 + m) * (μ.real H - ∫ y in H, f y ∂μ) ≤
    (μ.real H - 2 * (∫ y in H, f y ∂μ)) * D x + ∫ y in H, D y ∂μ
  nlinarith only [hi]
theorem ae_universalPartnerHole_missing_mass_le
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c C : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hC : 0 ≤ C)
    (hparts : ∀ j : S.I, (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      x ∈ S.universalPartnerHoleRegion r p) → S.originalAtomMass j ≤ C) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x ≤ C := by
  filter_upwards [S.ae_universalPartnerHole_atom_of_missing_mass_pos
    r p hpair hW hd hgap hell] with x hx
  by_cases hpos : 0 < S.universalPartnerHoleMissingMass r p x
  · obtain ⟨j, _, hj, he, _⟩ := hx hpos
    rw [he]
    exact hparts j hj
  · exact (le_of_not_gt hpos).trans hC
theorem ae_universalPartnerHole_dust_missing_mass_zero
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.ρ x ∉ S.I → S.universalPartnerHoleMissingMass r p x = 0 := by
  filter_upwards [S.ae_universalPartnerHole_atom_of_missing_mass_pos
    r p hpair hW hd hgap hell] with x hx hdust
  apply le_antisymm _ (S.universalPartnerHoleMissingMass_nonneg r p x)
  by_contra hn
  obtain ⟨j, hj, _, _, _⟩ := hx (lt_of_not_ge hn)
  exact hdust (hj ▸ j.property)
theorem universal_integrated_atomic_deficit_floor
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c C y : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hy : (1 - m - 4 * (c - m * d)) / (1 + m) ≤ y) (hC : 0 ≤ C)
    (hparts : ∀ j : S.I, (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      x ∈ S.universalPartnerHoleRegion r p) → S.originalAtomMass j ≤ C)
    (hremain : 0 < μ.real (S.universalPartnerHoleRegion r p) - C -
      (y - μ.real (S.universalPartnerCommonRegion r p))) :
    let H := S.universalPartnerHoleRegion r p
    let η := μ.real H
    let P := y - μ.real (S.universalPartnerCommonRegion r p)
    let Q := ∫ x in H, S.universalPartnerHoleMissingMass r p x ∂μ
    let T := ∫ x in H, S.universalPartnerHoleMissingMass r p x *
      S.universalRootDeficit r x ∂μ
    η / 2 ≤ P ∧ C < η / 2 ∧ (1 + m) * Q * (η - C - P) / (η - 2 * C) ≤ T := by
  dsimp only
  let H := S.universalPartnerHoleRegion r p
  let D := S.universalRootDeficit r
  let a := S.universalPartnerHoleMissingMass r p
  let P := y - μ.real (S.universalPartnerCommonRegion r p)
  have hδ : 0 < 1 + m := by linarith only [hell]
  have hDH : IntegrableOn D H μ := (S.integrable_universalRootDeficit r).integrableOn
  have hcap : (∫ x in H, D x ∂μ) ≤ (1 + m) * P := by
    have hy' := (div_le_iff₀ hδ).mp hy
    have hh := S.universalPartnerHole_deficit_cap r p hpair hW hd hgap hN
    change (∫ x in H, D x ∂μ) ≤ _ at hh
    dsimp only [P]
    nlinarith only [hy', hh]
  have hrows := S.ae_universalPartnerHole_integrated_triangle r p hpair hW hd hgap hell hN
  have hacap := S.ae_universalPartnerHole_missing_mass_le r p hpair hW hd hgap hell hC hparts
  have hlower := UniversalDeficit.complete_part_lower_of_integrated_rows
    (ν := μ.restrict H) D a hDH hδ (hrows.and hacap |>.mono fun x hx =>
      ⟨(S.universalRootDeficit_mem_Icc r x).1, hx.2, by
        simpa only [measureReal_restrict_apply_univ] using hx.1⟩)
  rw [measureReal_restrict_apply_univ] at hlower
  obtain ⟨hhalf, hCstrict⟩ := UniversalDeficit.floor_domain hδ hlower hcap hremain
  refine ⟨hhalf, hCstrict, ?_⟩
  have hpoint : ∀ᵐ x ∂μ.restrict H,
      (1 + m) * (μ.real H - C - P) / (μ.real H - 2 * C) * a x ≤ a x * D x := by
    filter_upwards [hrows, hacap] with x hx hax
    have hf := UniversalDeficit.uniform_atomic_floor hδ hhalf hCstrict hax hx hcap
    have ha := S.universalPartnerHoleMissingMass_nonneg r p x
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hf ha
  have hi := integral_mono_ae
    ((missing_section_integrable (W := W) H H).const_mul _)
    (S.missing_deficit_integrable r H H) hpoint
  rw [integral_const_mul] at hi
  change (1 + m) * (∫ x in H, a x ∂μ) * (μ.real H - C - P) / (μ.real H - 2 * C) ≤
    ∫ x in H, a x * D x ∂μ
  change (1 + m) * (μ.real H - C - P) / (μ.real H - 2 * C) * (∫ x in H, a x ∂μ) ≤
    ∫ x in H, a x * D x ∂μ at hi
  convert hi using 1; ring
theorem universal_integrated_deficit_joint
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c y : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hy : (1 - m - 4 * (c - m * d)) / (1 + m) ≤ y) :
    let H := S.universalPartnerHoleRegion r p
    let U := S.universalPartnerCommonRegion r p
    let η := μ.real H
    let D := S.universalRootDeficit r
    let a := S.universalPartnerHoleMissingMass r p
    let k := S.universalPartnerCommonMissingMass r p
    (1 + m) * (η ^ 2 - (∫ x in H, a x ∂μ) + (∫ x in H, k x ∂μ)) +
      2 * (∫ x in H, a x * D x ∂μ) ≤
        η * ((1 + m) * (y - μ.real U)) +
          (η + μ.real U - S.originalAtomMass r) * (∫ x in H, D x ∂μ) := by
  dsimp only
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let D := S.universalRootDeficit r
  let a := S.universalPartnerHoleMissingMass r p
  let k := S.universalPartnerCommonMissingMass r p
  let η := μ.real H
  have hδ : 0 < 1 + m := by linarith only [hell]
  have hy' := (div_le_iff₀ hδ).mp hy
  have hrows := S.ae_universalPartnerHole_deficit_row r p hpair hW hd hgap hell hN
  have hfloor := S.ae_universalPartnerHole_commonMissing_pos_deficit_gt
    r p hpair hW hd hgap hell hN
  have hpoint : ∀ᵐ x ∂μ.restrict H,
      (1 + m) * (η - a x + k x) + 2 * (a x * D x) ≤
        (1 + m) * (y - μ.real U) + (η + μ.real U - S.originalAtomMass r) * D x := by
    filter_upwards [hrows, hfloor] with x hx hk
    have hB := S.universalPartnerCommonMissingDeficit_ge_floor r p hpair hW hd hgap hell hN x
    have hk0 := S.universalPartnerCommonMissingMass_nonneg r p x
    have hkd : (1 + m) * k x ≤ k x * D x := by
      by_cases hpos : 0 < k x
      · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hk hpos).le hpos.le
      · have he : k x = 0 := le_antisymm (le_of_not_gt hpos) hk0
        simp [he]
    change (η + μ.real U - S.originalAtomMass r - 2 * a x - k x) * D x ≥ _ at hx
    change (1 + m) * k x ≤ _ at hB
    nlinarith only [hx, hB, hkd, hy']
  have ha : IntegrableOn a H μ := missing_section_integrable H H
  have hk : IntegrableOn k H μ := missing_section_integrable H U
  have hD : IntegrableOn D H μ := (S.integrable_universalRootDeficit r).integrableOn
  have haD : IntegrableOn (fun x => a x * D x) H μ := S.missing_deficit_integrable r H H
  have hi := integral_mono_ae
    ((((integrable_const η).sub ha).add hk).const_mul (1 + m) |>.add (haD.const_mul 2))
    ((integrable_const ((1 + m) * (y - μ.real U))).add
      (hD.const_mul (η + μ.real U - S.originalAtomMass r))) hpoint
  have he₁ := integral_add
    (((integrable_const η).sub ha).add hk |>.const_mul (1 + m)) (haD.const_mul 2)
  have he₂ := integral_add ((integrable_const η).sub ha) hk
  have he₃ := integral_sub (integrable_const η) ha
  have he₄ := integral_add (integrable_const ((1 + m) * (y - μ.real U)))
    (hD.const_mul (η + μ.real U - S.originalAtomMass r))
  simp only [Pi.add_apply, Pi.sub_apply] at hi he₁ he₂ he₃ he₄
  rw [he₁, he₄, integral_const_mul, integral_const_mul, integral_const_mul, he₂, he₃] at hi
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hi
  change (1 + m) * (η ^ 2 - (∫ x in H, a x ∂μ) + (∫ x in H, k x ∂μ)) +
    2 * (∫ x in H, a x * D x ∂μ) ≤
      η * ((1 + m) * (y - μ.real U)) + (η + μ.real U - S.originalAtomMass r) * (∫ x in H, D x ∂μ)
  simp only [integral_const_mul] at hi
  change (1 + m) * (η * η - (∫ x in H, a x ∂μ) + (∫ x in H, k x ∂μ)) +
    2 * (∫ x in H, a x * D x ∂μ) ≤ (1 + m) * (η * (y - μ.real U)) +
      (η + μ.real U - S.originalAtomMass r) * (∫ x in H, D x ∂μ) at hi
  nlinarith only [hi]
theorem universalPartnerHole_square_le_missing_residual
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    (∫ x in S.universalPartnerHoleRegion r p,
      S.universalPartnerHoleMissingMass r p x ∂μ) ≤
      1 - 2 * d - (S.originalAtomMass r) ^ 2 - (S.originalAtomMass p) ^ 2 -
        2 * S.originalAtomMass p * μ.real (S.universalPartnerHoleRegion r p) := by
  let H := S.universalPartnerHoleRegion r p
  let O := ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ
  let M : Ω × Ω → ℝ := fun q => 1 - if PhysicalRepresentative.adjacency W m q.1 q.2
    then 1 else 0
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hO : MeasurableSet O := ((S.hfibers r.val r.property).1.union
    (S.hfibers p.val p.property).1).compl
  have hsub : H ⊆ O := fun x hx hh => hx (Or.inl hh)
  have hMint : Integrable M (μ.prod μ) := by
    apply Integrable.of_bound
      (measurable_const.sub ((measurable_of_countable (fun b : Bool =>
        if b then (1 : ℝ) else 0)).comp
          (PhysicalRepresentative.measurable_adjacency W m))).aestronglyMeasurable 1
    exact Eventually.of_forall (fun q => by
      change ‖1 - if PhysicalRepresentative.adjacency W m q.1 q.2 then (1 : ℝ) else 0‖ ≤ 1
      split_ifs <;> norm_num)
  have hbound : (∫ q, M q ∂(μ.restrict H).prod (μ.restrict H)) ≤
      ∫ q, M q ∂(μ.restrict O).prod (μ.restrict O) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    apply setIntegral_mono_set hMint.integrableOn
      (Eventually.of_forall (fun q => by dsimp only [M]; split_ifs <;> norm_num))
    exact Eventually.of_forall (fun q hq => ⟨hsub hq.1, hsub hq.2⟩)
  have hmoment : (∫ x in H, S.universalPartnerHoleMissingMass r p x ∂μ) =
      ∫ q, M q ∂(μ.restrict H).prod (μ.restrict H) := by
    change (∫ x in H, ∫ y in H, 1 - adjacencyKernel W x y ∂μ ∂μ) = _
    rw [← integral_prod _ (missing_kernel_integrable H H)]
    apply integral_congr_ae
    filter_upwards [(Measure.absolutelyContinuous_restrict.prod
      Measure.absolutelyContinuous_restrict).ae_le
        (PhysicalRepresentative.adjacency_moment_ae_eq W m
          (hW.strict_gap_structure hd hgap).strict_support)] with q hq
    change adjacencyKernel W q.1 q.2 = _ at hq
    dsimp only [M]
    rw [hq]
  have htotal := (S.empty_sat_deleted_partner_inventory r p hpair hW hd hgap hN).2.2.1
  rw [hmoment]
  exact hbound.trans_eq htotal
theorem universal_deficit_three_polynomials
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c C y h : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hy : (1 - m - 4 * (c - m * d)) / (1 + m) ≤ y) (hh : 1 - 2 * d ≤ h) (hC : 0 ≤ C)
    (hparts : ∀ j : S.I, (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      x ∈ S.universalPartnerHoleRegion r p) → S.originalAtomMass j ≤ C)
    (hremain : 0 < μ.real (S.universalPartnerHoleRegion r p) - C -
      (y - μ.real (S.universalPartnerCommonRegion r p)))
    (hcoef : 0 ≤ μ.real (S.universalPartnerHoleRegion r p) +
      μ.real (S.universalPartnerCommonRegion r p) - S.originalAtomMass r) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let η := μ.real (S.universalPartnerHoleRegion r p)
    let u := μ.real (S.universalPartnerCommonRegion r p)
    let Q₀ := h - A ^ 2 - b ^ 2 - 2 * b * η
    let z := 2 * (y - u) - η
    let w := 1 - A - b - y
    let x := y - A
    0 ≤ Q₀ ∧ 0 ≤ z * C * η - (w ^ 2 - x * (y - u)) * (η - 2 * C) ∧
      0 ≤ z * Q₀ - (w ^ 2 - x * (y - u)) * (η - 2 * C) := by
  dsimp only
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let D := S.universalRootDeficit r
  let a := S.universalPartnerHoleMissingMass r p
  let k := S.universalPartnerCommonMissingMass r p
  have hδ : 0 < 1 + m := by linarith only [hell]
  have hcap : (∫ x in H, D x ∂μ) ≤ (1 + m) * (y - μ.real U) := by
    have hy' := (div_le_iff₀ hδ).mp hy
    have hh' := S.universalPartnerHole_deficit_cap r p hpair hW hd hgap hN
    change (∫ x in H, D x ∂μ) ≤ _ at hh'
    nlinarith only [hy', hh']
  obtain ⟨hhalf, hCstrict, hfloor⟩ := S.universal_integrated_atomic_deficit_floor
    r p hpair hW hd hgap hell hN hy hC hparts hremain
  have hQC : (∫ x in H, a x ∂μ) ≤ C * μ.real H := by
    have hbound := integral_mono_ae (missing_section_integrable (W := W) H H)
      (integrable_const C)
      (S.ae_universalPartnerHole_missing_mass_le r p hpair hW hd hgap hell hC hparts)
    change (∫ x in H, a x ∂μ) ≤ ∫ x in H, C ∂μ at hbound
    simpa only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      using hbound
  have hQh : (∫ x in H, a x ∂μ) ≤
      h - (S.originalAtomMass r) ^ 2 - (S.originalAtomMass p) ^ 2 -
        2 * S.originalAtomMass p * μ.real H := by
    have hbound := S.universalPartnerHole_square_le_missing_residual r p hpair hW hd hgap hN
    change (∫ x in H, a x ∂μ) ≤ _ at hbound
    linarith only [hbound, hh]
  exact UniversalDeficit.three_polynomials hδ (S.universalPartner_regions_mass r p hpair.1)
    (integral_nonneg (fun x => S.universalPartnerHoleMissingMass_nonneg r p x))
    (integral_nonneg (fun x => S.universalPartnerCommonMissingMass_nonneg r p x))
    hhalf hCstrict hremain hcoef hcap hfloor
    (S.universal_integrated_deficit_joint r p hpair hW hd hgap hell hN hy) hQC hQh
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalMiddleLowParameter
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
private theorem low_parameter_partner_universal_of_empty_holes (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hnull : μ (S.universalPartnerHoleRegion r p) = 0) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = p.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = p.val then 0 else 1 := by
  have hnotH : ∀ᵐ x ∂μ, x ∉ S.universalPartnerHoleRegion r p :=
    compl_mem_ae_iff.mpr hnull
  have hSAT := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hpair.symm.row_on_other
  have hmneg := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hsets : ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood p ↔ S.ρ x ≠ p.val := by
    filter_upwards [hnotH, hSAT] with x hn hs
    constructor
    · exact fun h => h.1
    · intro hxp
      by_cases hxr : S.ρ x = r.val
      · exact ⟨hxp, by rw [hs hxr]; linarith only [hmneg]⟩
      · by_contra hnot
        exact hn (by
          intro hh
          rcases hh with (hh | hh) | hh
          · exact hxr hh
          · exact hxp hh
          · exact hnot hh)
  filter_upwards [S.ae_root_adjacency p hW hd hgap,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support,
    Measure.quasiMeasurePreserving_snd.ae hsets] with z hz ha hs hzp
  change adjacencyKernel W z.1 z.2 =
    (if PhysicalRepresentative.adjacency W m z.1 z.2 = true then 1 else 0) at ha
  by_cases hy : S.ρ z.2 = p.val
  · have hf : PhysicalRepresentative.adjacency W m z.1 z.2 = false :=
      Bool.eq_false_iff.mpr (fun he => (hs.mp ((hz hzp).mp he)) hy)
    simpa only [hf, Bool.false_eq_true, ite_false, hy, ite_true] using ha
  · have ht := (hz hzp).mpr (hs.mpr hy)
    simpa only [ht, ite_true, hy, ite_false] using ha
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem low_parameter_hole_partner_mass_le_outside
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hW : FullStationaryClass d c W m) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.originalAtomMass p ≤ S.outsideSectionMass x := by
  filter_upwards [S.ae_partner_row_zero_on_universalHole r p hW,
    ae_restrict_of_ae (S.ae_atomMass_le_outsideSectionMass_on_missing hW p),
    ae_restrict_mem (S.measurableSet_universalPartnerHoleRegion r p)] with x hx hb hxH
  apply hb
  exact ⟨fun he => hxH (Or.inl (Or.inr he)), by rw [hx]⟩
theorem no_universal_middle_low_parameter_saturated_peak
    (S : SelectedHighLowStructure W m) (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Icc (7 / 50 : ℝ) (157 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = r.val then 0 else 1) : False := by
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let eta := μ.real (S.universalPartnerHoleRegion r p)
  let u := μ.real (S.universalPartnerCommonRegion r p)
  let ybar : ℝ := 1 / 3
  let C := 1 / 5 - b
  let x := ybar - A
  let P := ybar - u
  let N := 2 / 15 + x
  let w := N + C
  have hqCoarse : q ∈ Icc (7 / 50 : ℝ) (1 / 5) :=
    ⟨hq.1, by linarith only [hq.2]⟩
  have hq' : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨by linarith only [hq.1], hqCoarse.2⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ Benchmark.e2_density_mem hq'
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_gamma_floor hq' hdq hgap hglobal
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  have hell23 : 2 / 3 ≤ -m := by
    rw [hneg]
    unfold LowerE2Scalar.multiplier
    rw [le_div_iff₀ (by linarith only [hq.1])]
    linarith only [hq.2]
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  have hnonlow : ∀ᵐ v ∂μ.restrict {v | S.ρ v = r.val}, v ∉ S.L :=
    hN.mono (fun _ hv hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hv)
  have hholes : 0 < μ (S.universalPartnerHoleRegion r p) := by
    apply bot_lt_iff_ne_bot.mpr
    intro hnull
    exact hpair.not_both_universal_e2 hW hq' hdq hgap hglobal huniv
      (S.low_parameter_partner_universal_of_empty_holes r p hpair hW hd hgap hnull)
  have hdelta : 0 < 1 + m := by linarith only [hell.2]
  have hdef : 1 - m - 4 * (c - m * d) <
      (1 + m) * (9 * q / (2 * LowerE2Scalar.denominator q)) := by
    have href := LowerE2Scalar.deficit_eq_gap_mul_ratio hq'.1.le
    rw [← hneg] at href
    nlinarith only [href, hgamma]
  have hyupper : (1 - m - 4 * (c - m * d)) / (1 + m) <
      9 * q / (2 * LowerE2Scalar.denominator q) :=
    (div_lt_iff₀ hdelta).mpr (by nlinarith only [hdef])
  have hratio : 9 * q / (2 * LowerE2Scalar.denominator q) ≤ ybar := by
    have hh := LowerE2Scalar.universal_ratio_monotoneOn_middle
      ⟨hq'.1.le, hqCoarse.2⟩
      (by norm_num : (157 / 1000 : ℝ) ∈ Icc (0 : ℝ) (1 / 5)) hq.2
    norm_num [LowerE2Scalar.denominator] at hh
    dsimp only [ybar, LowerE2Scalar.denominator]
    linarith only [hh]
  have hy : (1 - m - 4 * (c - m * d)) / (1 + m) ≤ ybar := hyupper.le.trans hratio
  have hAy := S.universal_atom_mass_le_saturated_deficit_ratio
    r p hpair hW hd hgap hell.2 hN hholes
  have hsmallHead : S.originalAtomMass r ≤ 1 / 3 := hAy.trans hy
  obtain ⟨hDelta, i, hquarter, _, hi, _, _, _, _⟩ :=
    S.exists_original_forward_quarter_peak hW ⟨by linarith only [hq.1], hqCoarse.2⟩
      hdq hgap hglobal
  have hir : i = r := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  have hA : S.originalAtomMass r ∈ Icc (1 / 4 : ℝ) (1 / 3) :=
    ⟨by simpa only [hir] using hquarter.le, hsmallHead⟩
  have hatomic : ∀ j : S.I, j ≠ r →
      (∀ᵐ v ∂μ.restrict {v | S.ρ v = j.val}, v ∈ S.H) →
      S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) < 1 / 5 := by
    intro j hjr hjH
    have hbudget := S.middle_high_atom_closed_missing_sq_bound
      r j hjr hW hd hgap hpeak hnonlow hjH hA hell23
    rw [hneg] at hbudget
    exact MiddleE2UniversalLowParameter.closed_missing_lt_fifth hqCoarse hgamma hbudget
  have hmargin := MiddleE2UniversalLowParameter.selector_margin (A := A) hqCoarse
  rw [← hneg] at hmargin
  have hdiffuse := S.ae_middle_diffuse_high_outside_le r hW hd hgap hpeak hnonlow hA
    hell23 (R := 1 / 5) (by norm_num) (by linarith only [hA.1])
    (by dsimp only [A] at hmargin; linarith only [hmargin, hgamma])
  have hrecipients := S.ae_nonpeak_high_outside_le hW r (1 / 5)
    (fun j hjr hjH => (hatomic j hjr hjH).le) hdiffuse
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hHhigh := S.ae_universalPartnerHole_high r p hpair hW hd hgap hell.2
  have hsections : ∀ᵐ v ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.outsideSectionMass v ≤ 1 / 5 := by
    filter_upwards [ae_restrict_of_ae hrecipients, hHhigh, ae_restrict_mem hH]
      with v hv hvH hvHole
    exact hv hvH (fun he => hvHole (Or.inl (Or.inl he)))
  have hbOutside := S.low_parameter_hole_partner_mass_le_outside r p hW
  have hbcap : b ≤ 1 / 5 := by
    obtain ⟨v, _, hvb, hvcap⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hholes.ne' (hbOutside.and hsections)
    exact hvb.trans hvcap
  have hC : 0 ≤ C := sub_nonneg.mpr hbcap
  have hparts : ∀ j : S.I, (∀ᵐ v ∂μ.restrict {v | S.ρ v = j.val},
      v ∈ S.universalPartnerHoleRegion r p) → S.originalAtomMass j ≤ C := by
    intro j hwhole
    have hIj := S.hfibers j.val j.property
    obtain ⟨v, hvj, hvHole⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIj.2.1.ne' hwhole
    have hjr : j ≠ r := fun he => hvHole (Or.inl (Or.inl
      (hvj.trans (congrArg Subtype.val he))))
    have hjH : ∀ᵐ v ∂μ.restrict {v | S.ρ v = j.val}, v ∈ S.H := by
      have hg := (ae_restrict_iff' hH).mp hHhigh
      filter_upwards [hwhole, ae_restrict_of_ae hg] with v hv hh
      exact hh hv
    have hclosed := hatomic j hjr hjH
    have houtside := S.ae_outsideSectionMass_eq_missingRegion_on_fiber hW j j.property
    have hbGlobal := (ae_restrict_iff' hH).mp hbOutside
    obtain ⟨v, _, hvHole, hvb, hvEq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hIj.2.1.ne' (hwhole.and ((ae_restrict_of_ae hbGlobal).and houtside))
    have hbmissing : b ≤ μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
      rw [← hvEq]
      exact hvb hvHole
    dsimp only [C]
    linarith only [hclosed, hbmissing]
  have hmass := S.universalPartner_regions_mass r p hpair.1
  change A + b + eta + u = 1 at hmass
  have hu : 0 ≤ u := measureReal_nonneg
  have heta : 0 ≤ eta := measureReal_nonneg
  have hremain : 0 < eta - C - (ybar - u) := by
    dsimp only [C, ybar]
    change A ≤ 1 / 3 at hsmallHead
    linarith only [hmass, hsmallHead]
  have hcoef : 0 ≤ eta + u - A := by
    change A ≤ 1 / 3 at hsmallHead
    linarith only [hmass, hsmallHead, hbcap]
  obtain ⟨hhalf, _, _⟩ := S.universal_integrated_atomic_deficit_floor
    r p hpair hW hd hgap hell.2 hN hy hC hparts hremain
  change eta / 2 ≤ P at hhalf
  have hp0 : 0 ≤ P := by linarith only [heta, hhalf]
  have hp : P ≤ 1 / 3 := by dsimp only [P, ybar]; linarith only [hu]
  have hx : 0 ≤ x := by
    dsimp only [x, ybar]
    linarith only [hsmallHead]
  have hpolys := S.universal_deficit_three_polynomials
    r p hpair hW hd hgap hell.2 hN hy le_rfl hC hparts hremain hcoef
  have hfirst := hpolys.2.1
  change 0 ≤ (2 * P - eta) * C * eta -
    ((1 - A - b - ybar) ^ 2 - x * P) * (eta - 2 * C) at hfirst
  have hw : w = 1 - A - b - ybar := by dsimp only [w, N, x, C, ybar]; ring
  have hetaEq : P + w = eta := by rw [hw]; dsimp only [P]; linarith only [hmass]
  have hfactor : eta - 2 * C = P + N - C := by rw [← hetaEq]; dsimp only [w]; ring
  have hprod : (2 * P - eta) * C * eta = C * (P ^ 2 - w ^ 2) := by
    rw [← hetaEq]
    ring
  rw [← hw, hfactor, hprod] at hfirst
  have hnegative := MiddleE2UniversalLowParameter.first_polynomial_neg hx hC hp0 hp
  change C * (P ^ 2 - w ^ 2) - (w ^ 2 - x * P) * (P + N - C) < 0 at hnegative
  exact (not_lt_of_ge hfirst) hnegative
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalMiddleSmallHead
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
private theorem small_head_partner_universal_of_empty_holes (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hnull : μ (S.universalPartnerHoleRegion r p) = 0) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = p.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = p.val then 0 else 1 := by
  have hnotH : ∀ᵐ x ∂μ, x ∉ S.universalPartnerHoleRegion r p :=
    compl_mem_ae_iff.mpr hnull
  have hSAT := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hpair.symm.row_on_other
  have hmneg := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hsets : ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood p ↔ S.ρ x ≠ p.val := by
    filter_upwards [hnotH, hSAT] with x hn hs
    constructor
    · exact fun h => h.1
    · intro hxp
      by_cases hxr : S.ρ x = r.val
      · exact ⟨hxp, by rw [hs hxr]; linarith only [hmneg]⟩
      · by_contra hnot
        exact hn (by
          intro hh
          rcases hh with (hh | hh) | hh
          · exact hxr hh
          · exact hxp hh
          · exact hnot hh)
  filter_upwards [S.ae_root_adjacency p hW hd hgap,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support,
    Measure.quasiMeasurePreserving_snd.ae hsets] with z hz ha hs hzp
  change adjacencyKernel W z.1 z.2 =
    (if PhysicalRepresentative.adjacency W m z.1 z.2 = true then 1 else 0) at ha
  by_cases hy : S.ρ z.2 = p.val
  · have hf : PhysicalRepresentative.adjacency W m z.1 z.2 = false :=
      Bool.eq_false_iff.mpr (fun he => (hs.mp ((hz hzp).mp he)) hy)
    simpa only [hf, Bool.false_eq_true, ite_false, hy, ite_true] using ha
  · have ht := (hz hzp).mpr (hs.mpr hy)
    simpa only [ht, ite_true, hy, ite_false] using ha
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem small_head_hole_partner_mass_le_outside
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hW : FullStationaryClass d c W m) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.originalAtomMass p ≤ S.outsideSectionMass x := by
  filter_upwards [S.ae_partner_row_zero_on_universalHole r p hW,
    ae_restrict_of_ae (S.ae_atomMass_le_outsideSectionMass_on_missing hW p),
    ae_restrict_mem (S.measurableSet_universalPartnerHoleRegion r p)] with x hx hb hxH
  apply hb
  exact ⟨fun he => hxH (Or.inl (Or.inr he)), by rw [hx]⟩
theorem no_universal_middle_small_head_saturated_peak
    (S : SelectedHighLowStructure W m) (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Icc (157 / 1000 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = r.val then 0 else 1)
    (hsmallHead : S.originalAtomMass r ≤ 1 / 3) : False := by
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let eta := μ.real (S.universalPartnerHoleRegion r p)
  let u := μ.real (S.universalPartnerCommonRegion r p)
  let ybar : ℝ := 369 / 1000
  let C := 4 / 25 - b
  let x := ybar - A
  let P := ybar - u
  let N := 51 / 500 + x
  let w := N + C
  have hq' : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨by linarith only [hq.1], hq.2⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ Benchmark.e2_density_mem hq'
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_gamma_floor hq' hdq hgap hglobal
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  have hell23 : 2 / 3 ≤ -m := by
    rw [hneg]
    unfold LowerE2Scalar.multiplier
    rw [le_div_iff₀ (by linarith only [hq.1])]
    linarith only [hq.2]
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  have hnonlow : ∀ᵐ v ∂μ.restrict {v | S.ρ v = r.val}, v ∉ S.L :=
    hN.mono (fun _ hv hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hv)
  obtain ⟨hDelta, i, hquarter, _, hi, _, _, _, _⟩ :=
    S.exists_original_forward_quarter_peak hW ⟨by linarith only [hq.1], hq.2⟩
      hdq hgap hglobal
  have hir : i = r := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  have hA : S.originalAtomMass r ∈ Icc (1 / 4 : ℝ) (1 / 3) :=
    ⟨by simpa only [hir] using hquarter.le, hsmallHead⟩
  have hholes : 0 < μ (S.universalPartnerHoleRegion r p) := by
    apply bot_lt_iff_ne_bot.mpr
    intro hnull
    exact hpair.not_both_universal_e2 hW hq' hdq hgap hglobal huniv
      (S.small_head_partner_universal_of_empty_holes r p hpair hW hd hgap hnull)
  have hatomic : ∀ j : S.I, j ≠ r →
      (∀ᵐ v ∂μ.restrict {v | S.ρ v = j.val}, v ∈ S.H) →
      S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) < 4 / 25 := by
    intro j hjr hjH
    have hbudget := S.middle_high_atom_closed_missing_sq_bound
      r j hjr hW hd hgap hpeak hnonlow hjH hA hell23
    rw [hneg] at hbudget
    exact MiddleE2UniversalSmallHead.closed_missing_lt_four_twentyfifths hq hgamma hbudget
  have hmargin := MiddleE2UniversalSmallHead.selector_margin (A := A) hq
  rw [← hneg] at hmargin
  have hdiffuse := S.ae_middle_diffuse_high_outside_le r hW hd hgap hpeak hnonlow hA
    hell23 (R := 4 / 25) (by norm_num) (by linarith only [hA.1])
    (by dsimp only [A] at hmargin; linarith only [hmargin, hgamma])
  have hrecipients := S.ae_nonpeak_high_outside_le hW r (4 / 25)
    (fun j hjr hjH => (hatomic j hjr hjH).le) hdiffuse
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hHhigh := S.ae_universalPartnerHole_high r p hpair hW hd hgap hell.2
  have hsections : ∀ᵐ v ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.outsideSectionMass v ≤ 4 / 25 := by
    filter_upwards [ae_restrict_of_ae hrecipients, hHhigh, ae_restrict_mem hH]
      with v hv hvH hvHole
    exact hv hvH (fun he => hvHole (Or.inl (Or.inl he)))
  have hbOutside := S.small_head_hole_partner_mass_le_outside r p hW
  have hbcap : b ≤ 4 / 25 := by
    obtain ⟨v, _, hvb, hvcap⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hholes.ne' (hbOutside.and hsections)
    exact hvb.trans hvcap
  have hC : 0 ≤ C := sub_nonneg.mpr hbcap
  have hparts : ∀ j : S.I, (∀ᵐ v ∂μ.restrict {v | S.ρ v = j.val},
      v ∈ S.universalPartnerHoleRegion r p) → S.originalAtomMass j ≤ C := by
    intro j hwhole
    have hIj := S.hfibers j.val j.property
    obtain ⟨v, hvj, hvHole⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIj.2.1.ne' hwhole
    have hjr : j ≠ r := fun he => hvHole (Or.inl (Or.inl
      (hvj.trans (congrArg Subtype.val he))))
    have hjH : ∀ᵐ v ∂μ.restrict {v | S.ρ v = j.val}, v ∈ S.H := by
      have hg := (ae_restrict_iff' hH).mp hHhigh
      filter_upwards [hwhole, ae_restrict_of_ae hg] with v hv hh
      exact hh hv
    have hclosed := hatomic j hjr hjH
    have houtside := S.ae_outsideSectionMass_eq_missingRegion_on_fiber hW j j.property
    have hbGlobal := (ae_restrict_iff' hH).mp hbOutside
    obtain ⟨v, _, hvHole, hvb, hvEq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hIj.2.1.ne' (hwhole.and ((ae_restrict_of_ae hbGlobal).and houtside))
    have hbmissing : b ≤ μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
      rw [← hvEq]
      exact hvb hvHole
    dsimp only [C]
    linarith only [hclosed, hbmissing]
  have hdelta : 0 < 1 + m := by linarith only [hell.2]
  have hdef : 1 - m - 4 * (c - m * d) <
      (1 + m) * (9 * q / (2 * LowerE2Scalar.denominator q)) := by
    have href := LowerE2Scalar.deficit_eq_gap_mul_ratio hq'.1.le
    rw [← hneg] at href
    nlinarith only [href, hgamma]
  have hyupper : (1 - m - 4 * (c - m * d)) / (1 + m) <
      9 * q / (2 * LowerE2Scalar.denominator q) :=
    (div_lt_iff₀ hdelta).mpr (by nlinarith only [hdef])
  have hratio : 9 * q / (2 * LowerE2Scalar.denominator q) ≤ ybar := by
    have hh := LowerE2Scalar.universal_ratio_monotoneOn_middle
      ⟨hq'.1.le, hq.2⟩ (by norm_num : (1 / 5 : ℝ) ∈ Icc (0 : ℝ) (1 / 5)) hq.2
    norm_num [LowerE2Scalar.denominator] at hh
    dsimp only [ybar, LowerE2Scalar.denominator]
    linarith only [hh]
  have hy : (1 - m - 4 * (c - m * d)) / (1 + m) ≤ ybar := hyupper.le.trans hratio
  have hmass := S.universalPartner_regions_mass r p hpair.1
  change A + b + eta + u = 1 at hmass
  have hu : 0 ≤ u := measureReal_nonneg
  have heta : 0 ≤ eta := measureReal_nonneg
  have hremain : 0 < eta - C - (ybar - u) := by
    dsimp only [C, ybar]
    change A ≤ 1 / 3 at hsmallHead
    linarith only [hmass, hsmallHead]
  have hcoef : 0 ≤ eta + u - A := by
    change A ≤ 1 / 3 at hsmallHead
    linarith only [hmass, hsmallHead, hbcap]
  obtain ⟨hhalf, _, _⟩ := S.universal_integrated_atomic_deficit_floor
    r p hpair hW hd hgap hell.2 hN hy hC hparts hremain
  change eta / 2 ≤ P at hhalf
  have hp0 : 0 ≤ P := by linarith only [heta, hhalf]
  have hp : P ≤ 369 / 1000 := by dsimp only [P, ybar]; linarith only [hu]
  have hx : 107 / 3000 ≤ x := by
    dsimp only [x, ybar]
    linarith only [hsmallHead]
  have hpolys := S.universal_deficit_three_polynomials
    r p hpair hW hd hgap hell.2 hN hy le_rfl hC hparts hremain hcoef
  have hfirst := hpolys.2.1
  change 0 ≤ (2 * P - eta) * C * eta -
    ((1 - A - b - ybar) ^ 2 - x * P) * (eta - 2 * C) at hfirst
  have hw : w = 1 - A - b - ybar := by dsimp only [w, N, x, C, ybar]; ring
  have hetaEq : P + w = eta := by rw [hw]; dsimp only [P]; linarith only [hmass]
  have hfactor : eta - 2 * C = P + N - C := by rw [← hetaEq]; dsimp only [w]; ring
  have hprod : (2 * P - eta) * C * eta = C * (P ^ 2 - w ^ 2) := by
    rw [← hetaEq]
    ring
  rw [← hw, hfactor, hprod] at hfirst
  have hnegative := MiddleE2UniversalSmallHead.first_polynomial_neg hx hC hp0 hp
  change C * (P ^ 2 - w ^ 2) - (w ^ 2 - x * P) * (P + N - C) < 0 at hnegative
  exact (not_lt_of_ge hfirst) hnegative
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalE2SmallHead
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
theorem no_universal_e2_small_head_saturated_peak
    (S : SelectedHighLowStructure W m) (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = r.val then 0 else 1)
    (hsmallHead : S.originalAtomMass r ≤ 1 / 3) : False := by
  by_cases hsmall : q ≤ 7 / 50
  · exact S.no_universal_middle_small_parameter_saturated_peak r p hpair hW
      ⟨hq.1, hsmall⟩ hdq hgap hglobal hpeak huniv
  by_cases hlow : q ≤ 157 / 1000
  · exact S.no_universal_middle_low_parameter_saturated_peak r p hpair hW
      ⟨(lt_of_not_ge hsmall).le, hlow⟩ hdq hgap hglobal hpeak huniv
  · exact S.no_universal_middle_small_head_saturated_peak r p hpair hW
      ⟨(lt_of_not_ge hlow).le, hq.2⟩ hdq hgap hglobal hpeak huniv hsmallHead
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleSaturatedDichotomy
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [StandardBorelSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m q : ℝ}
theorem exists_middle_saturated_dichotomy (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    ∃ i : S.I, S.IsCommonForwardPeak d c i ∧
      ((∃ p : S.I, S.IsSaturatedAtomPair i p ∧
        1 / 3 < S.originalAtomMass i ∧
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.N) ∧
        ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val → adjacencyKernel W z.1 z.2 =
          if S.ρ z.2 = i.val then 0 else 1) ∨
      ∃ p u : S.I, S.IsSaturatedAtomPair p u ∧ i ≠ p ∧ i ≠ u ∧
        19 / 160 < q ∧ S.originalAtomMass i ∈ Ioo (1 / 4 : ℝ) (1 / 3) ∧
        S.originalAtomMass i ≤ (1 - m - 2 * (2 * (c - m * d))) / (1 + m) ∧
        (1 - m - 2 * (2 * (c - m * d))) / (1 + m) < MiddleE2OffPair.ratioCap q ∧
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H) ∧
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.reverseCompulsorySource {p}) ∧
        ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val → adjacencyKernel W z.1 z.2 =
          if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hqclosed : q ∈ Icc (1 / 10 : ℝ) (1 / 5) := ⟨hq.1.le, hq.2.le⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  have hell := (hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal).2.1.2
  have hsat : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} ≠ 0 := by
    intro hnull
    exact S.no_middle_unsaturated_contact hW hq hdq hvalue hderiv hgap hglobal hnull
  obtain ⟨r, u, hpair⟩ := S.exists_saturated_atom_pair_of_positive_mass hW hd hgap hell
    (ENNReal.toReal_pos hsat (measure_ne_top _ _))
  obtain ⟨_, i, _, hside, hpeak, _, _, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  refine ⟨i, hpeak, ?_⟩
  by_cases hhead : i = r ∨ i = u
  · obtain ⟨p, hip⟩ : ∃ p : S.I, S.IsSaturatedAtomPair i p := by
      rcases hhead with hir | hiu
      · exact ⟨u, hir ▸ hpair⟩
      · exact ⟨r, hiu ▸ hpair.symm⟩
    have hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.N := by
      rcases hside with hH | hN
      · have hnotH : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.H := by
          filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
            (hip.high_head_null hW hd hgap hell)),
            ae_restrict_mem (S.hfibers i.val i.property).1] with x hx hi hHx
          exact hx ⟨hi, hHx⟩
        obtain ⟨x, _, hxH, hxnot⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
          (S.hfibers i.val i.property).2.1.ne' (hH.and hnotH)
        exact False.elim (hxnot hxH)
      · exact hN
    have huniv := S.neutral_atom_adjacency i hW hd hgap hN
    have hlarge : 1 / 3 < S.originalAtomMass i := by
      by_contra hn
      exact S.no_universal_e2_small_head_saturated_peak i p hip hW
        ⟨hq'.1, hq.2.le⟩ hdq hgap hglobal hpeak huniv (le_of_not_gt hn)
    exact Or.inl ⟨p, hip, hlarge, hN, huniv⟩
  · push Not at hhead
    obtain ⟨hir, hiu⟩ := hhead
    have hcut : 19 / 160 < q := by
      by_contra hn
      rcases S.middle_e2_common_peak_mem_saturated_pair i r u hpair hW
          ⟨hq.1.le, le_of_not_gt hn⟩ hdq hvalue hderiv hgap hglobal hpeak with hr | hu
      · exact hir hr
      · exact hiu hu
    have hthird := S.middle_e2_off_pair_peak_lt_third i r u hir hiu hpair hW hq
      hdq hvalue hderiv hgap hglobal hpeak
    have hratio := S.middle_e2_off_pair_peak_bounds i r u hir hiu hpair hW hqclosed
      hdq hvalue hderiv hgap hglobal hpeak
    obtain ⟨p, hp, hsource, hprivate⟩ := S.middle_e2_off_pair_private_row i r u hir hiu
      hpair hW hq hdq hvalue hderiv hgap hglobal hpeak
    have hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H :=
      hsource.mono (fun _ hx => hx.1)
    have hquarter := S.middle_e2_high_common_peak_quarter i hW hqclosed hdq hgap
      hglobal hpeak hhigh
    apply Or.inr
    rcases hp with hpr | hpu
    · subst p
      exact ⟨r, u, hpair, hir, hiu, hcut, ⟨hquarter, hthird⟩, hratio.1, hratio.2,
        hhigh, hsource, hprivate⟩
    · subst p
      exact ⟨u, r, hpair.symm, hiu, hir, hcut, ⟨hquarter, hthird⟩, hratio.1, hratio.2,
        hhigh, hsource, hprivate⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
