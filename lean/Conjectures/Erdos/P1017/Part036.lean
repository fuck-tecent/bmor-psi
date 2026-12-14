import Conjectures.Erdos.P1017.Part035

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CliqueStarVariation
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CliqueStarVariation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem ae_neighborhood_integral_le_cover
    (G : Ω → Ω → ℝ) (hG : Measurable (Function.uncurry G))
    (hbound : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 ∈ Icc (0 : ℝ) 1)
    (P N Z : Set Ω) (hN : MeasurableSet N)
    (hZ : MeasurableSet Z)
    (hcover : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ N → p.2 ∉ Z → G p.1 p.2 = 0) :
    ∀ᵐ x ∂μ, x ∈ P → (∫ z in N, G x z ∂μ) ≤ μ.real Z := by
  filter_upwards [Measure.ae_ae_of_ae_prod hbound,
    Measure.ae_ae_of_ae_prod hcover] with x hb hc hx
  have hg : Integrable (G x) μ := Integrable.of_bound
    (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (hb.mono (fun z hz => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hz.1], hz.2⟩))
  have hi : Integrable (Z.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hZ
  have hle : ∀ᵐ z ∂μ, N.indicator (G x) z ≤ Z.indicator (fun _ => (1 : ℝ)) z := by
    filter_upwards [hb, hc] with z hb hc
    by_cases hn : z ∈ N
    · by_cases hz : z ∈ Z
      · simpa [hn, hz] using hb.2
      · simp [hn, hz, hc hx hn hz]
    · by_cases hz : z ∈ Z <;> simp [hn, hz]
  have h := integral_mono_ae (hg.indicator hN) hi hle
  simpa only [integral_indicator hN, integral_indicator hZ, setIntegral_const,
    smul_eq_mul, mul_one] using h
theorem private_mass_lt_third {A s t a α : ℝ}
    (hcover : A ≤ s - A + (1 - 2 * t))
    (hbalance : a + s + α = t) (ha : 0 < a) (hα : 0 ≤ α)
    (ht : 1 / 3 < t) : A < 1 / 3 := by
  linarith
end Erdos1017.CliqueStarVariation
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_original_root_adjacency
    (S : SelectedHighLowStructure W m) (k : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → adjacencyKernel W p.1 p.2 =
      if p.2 ∈ S.rootNeighborhood k then 1 else 0 := by
  filter_upwards [S.ae_root_adjacency k hW hd hgap,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support] with p hr hG hi
  change W.moment CappedColor.adjacency p = _
  rw [hG]
  by_cases hn : p.2 ∈ S.rootNeighborhood k
  · simp only [(hr hi).mpr hn, hn, ite_true]
  · have hne : PhysicalRepresentative.adjacency W m p.1 p.2 ≠ true :=
      fun he => hn ((hr hi).mp he)
    simp [hne, hn]
theorem ae_rootNeighborhood_on_constant_block
    (S : SelectedHighLowStructure W m) (k r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (b : Bool)
    (hblock : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = if b = true then 1 else 0) :
    ∀ᵐ x ∂μ, S.ρ x = r.val → (x ∈ S.rootNeighborhood k ↔ b = true) := by
  have hpair : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      (p.2 ∈ S.rootNeighborhood k ↔ b = true) := by
    filter_upwards [S.ae_original_root_adjacency k hW hd hgap, hblock] with p hr hb hk hu
    have he := (hr hk).symm.trans (hb hk hu)
    cases b <;> by_cases hn : p.2 ∈ S.rootNeighborhood k <;> simp_all
  have hrows := ae_restrict_of_ae (s := {x | S.ρ x = k.val})
    (Measure.ae_ae_of_ae_prod hpair)
  obtain ⟨x, _, hx, hm⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers k.val k.property).2.1.ne'
    (hrows.and (ae_restrict_mem (S.hfibers k.val k.property).1))
  exact hx.mono (fun y hy => hy hm)
theorem ae_rootChargeRow_on_constant_block
    (S : SelectedHighLowStructure W m) (k u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (b : ℝ)
    (hblock : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = u.val →
      chargeKernel W p.1 p.2 = b) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, S.rootChargeRow k x = b := by
  have hpair : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = u.val →
      S.rootChargeRow k p.2 = b := by
    filter_upwards [S.ae_root_charge k hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support,
      hblock] with p hr hY hb hk hu
    exact (hr hk).symm.trans (hY.trans (hb hk hu))
  obtain ⟨x, _, hx, hm⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers k.val k.property).2.1.ne'
    ((ae_restrict_of_ae (s := {x | S.ρ x = k.val})
      (Measure.ae_ae_of_ae_prod hpair)).and
        (ae_restrict_mem (S.hfibers k.val k.property).1))
  filter_upwards [ae_restrict_of_ae hx,
    ae_restrict_mem (S.hfibers u.val u.property).1] with y hy hu
  exact hy hm hu
theorem ae_rootChargeRow_lt_one_of_not_saturated
    (S : SelectedHighLowStructure W m) (k u : S.I) (hku : k ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hnot : ¬S.IsSaturatedAtomPair k u) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, S.rootChargeRow k x < 1 := by
  obtain ⟨q, _, _, _, hc⟩ := KernelOperator.exists_whole_row_cross_block
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ k.val u.val
    (S.hfibers k.val k.property).2.1 (S.hfibers u.val u.property).2.1
    (S.hfibers k.val k.property).2.2.2 (S.hfibers u.val u.property).2.2.2
    (shiftedKernel_measurable W m)
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).aestronglyMeasurable
    (W.stronglyMeasurable_moment
      CappedColor.continuous_charge.measurable.stronglyMeasurable).aestronglyMeasurable
    ((shiftedMoment_symm W m).mono (fun _ hx => hx.symm)) hW.moment_mem
  let b := q + m * (if 0 < q then 1 else 0)
  have hb : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = u.val →
      chargeKernel W p.1 p.2 = b := by
    rw [Measure.prod_restrict] at hc
    have h := (ae_restrict_iff' ((S.hfibers k.val k.property).1.prod
      (S.hfibers u.val u.property).1)).mp hc
    exact h.mono (fun _ hp hk hu => (hp ⟨hk, hu⟩).2.2)
  have he := S.ae_rootChargeRow_on_constant_block k u hW hd hgap b hb
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers u.val u.property).2.1.ne' he
  have hble : b ≤ 1 := hx ▸ (S.rootChargeRow_mem_Icc k x).2
  have hbne : b ≠ 1 := by
    intro hb1
    apply hnot
    exact ⟨hku, hb.mono (fun _ hp hk hu => (hp hk hu).trans hb1)⟩
  exact he.mono (fun _ hx => hx ▸ lt_of_le_of_ne hble hbne)
theorem root_mass_le_cover_of_unsaturated_head
    (S : SelectedHighLowStructure W m) (k : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (P Z : Set Ω) (hP : MeasurableSet P) (hPpos : 0 < μ P) (hZ : MeasurableSet Z)
    (hjoined : ∀ᵐ x ∂μ.restrict P, x ∈ S.rootNeighborhood k)
    (hslack : ∀ᵐ x ∂μ.restrict P, S.rootChargeRow k x < 1)
    (hcover : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ S.rootNeighborhood k →
      p.2 ∉ Z → adjacencyKernel W p.1 p.2 = 0) :
    μ.real {x | S.ρ x = k.val} ≤ μ.real Z := by
  have hG : Measurable (Function.uncurry (adjacencyKernel W)) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable
  have hb : ∀ᵐ p ∂μ.prod μ, adjacencyKernel W p.1 p.2 ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall (fun p => adjacency_moment_mem W p)
  have hupper := CliqueStarVariation.ae_neighborhood_integral_le_cover
    (adjacencyKernel W) hG hb P (S.rootNeighborhood k) Z
    (S.measurableSet_rootNeighborhood k) hZ hcover
  have hgood : ∀ᵐ x ∂μ.restrict P,
      μ.real {z | S.ρ z = k.val} ≤ μ.real Z := by
    filter_upwards [hjoined, hslack,
      ae_restrict_of_ae (S.ae_original_root_degree_ge_mass k hW hd hgap),
      ae_restrict_of_ae hupper, ae_restrict_mem hP] with x hn hs hl hu hx
    exact (hl hn hs).trans (hu hx)
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hPpos.ne' hgood
  exact hx
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedZeroBodyAtomFloor
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
private theorem ae_atom_physical_independent (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = r.val →
      PhysicalRepresentative.adjacency W m p.1 p.2 = false := by
  have hi := (S.hfibers r.val r.property).2.2.1
  rw [Measure.prod_restrict] at hi
  have hi' := (ae_restrict_iff' ((S.hfibers r.val r.property).1.prod
    (S.hfibers r.val r.property).1)).mp hi
  filter_upwards [hi', PhysicalRepresentative.adjacency_moment_ae_eq W m
    (hW.strict_gap_structure hd hgap).strict_support] with p hp he hx hy
  have hz := hp ⟨hx, hy⟩
  change W.moment CappedColor.adjacency p = 0 at hz
  rw [hz] at he
  cases hA : PhysicalRepresentative.adjacency W m p.1 p.2
  · rfl
  · simp only [hA, ite_true] at he
    norm_num at he
theorem not_ae_rootChargeRow_le_of_zero_body
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ¬(∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, S.rootChargeRow r x ≤ -m) := by
  classical
  intro hle
  have hs := hW.strict_gap_structure hd hgap
  let R := {x | S.ρ x = r.val}
  let D := {x | S.ρ x = u.val}
  have hD : MeasurableSet D := (S.hfibers u.val u.property).1
  have hdisj : Disjoint R D := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hru (Subtype.ext (hx.symm.trans hy))
  have hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R →
      PhysicalRepresentative.charge W m p.1 p.2 ≤ 0 := by
    filter_upwards [S.zero_body_ae_charge_nonpositive r hzero,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hb he hx hy
    rw [he]
    exact hb hx hy
  have hle' : ∀ᵐ x ∂μ, x ∈ D → S.rootChargeRow r x ≤ -m :=
    (ae_restrict_iff' hD).mp hle
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_root_charge r hW hd hgap)
  have hstar : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ R →
      PhysicalRepresentative.charge W m p.1 p.2 ≤ -m := by
    filter_upwards [hswap, Measure.quasiMeasurePreserving_fst.ae hle'] with p hp hl hx hy
    have he : PhysicalRepresentative.charge W m p.2 p.1 = S.rootChargeRow r p.1 := hp hy
    rw [PhysicalRepresentative.charge_symm, he]
    exact hl hx
  have hcap := FiniteArity.feasibleOrder_complete_of_single_root μ
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.charge W m)
    (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.charge_symm W m)
    R D hdisj (-m) (neg_nonneg.mpr hs.multiplier_neg.le)
    (S.ae_atom_physical_independent r hW hd hgap)
    (S.ae_atom_physical_independent u hW hd hgap) hbody hstar
    (PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic)
  obtain ⟨v, hL, hQ⟩ := hW.exists_transverse_positive_direction hd hgap
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hmass := ZeroCompletion.missingMass_eq_zero_of_full_optimum W hopt m
    (2 * (c - m * d)) hW.multiplier_mem hs.strict_support hW.stationary
    v hL hQ D hD (fun n _ => hcap n)
  have hcomplete := ZeroCompletion.ae_complete_of_missingMass_eq_zero W m D hD
    hs.strict_support hmass
  have hind := (S.hfibers u.val u.property).2.2.1
  rw [Measure.prod_restrict] at hind
  have hind' := (ae_restrict_iff' (hD.prod hD)).mp hind
  have hfalse : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → False := by
    filter_upwards [hcomplete, hind'] with p hc hi hx hy
    have he := hc hx hy
    have hz := hi ⟨hx, hy⟩
    change W.moment CappedColor.adjacency p = 0 at hz
    linarith
  obtain ⟨x, hx, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers u.val u.property).2.1.ne' (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hfalse))
  obtain ⟨y, hy, hxy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers u.val u.property).2.1.ne' (ae_restrict_of_ae hrow)
  exact hxy hx hy
theorem ae_rootChargeRow_gt_of_zero_body
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, -m < S.rootChargeRow r x := by
  obtain ⟨q, _, _, _, hc⟩ := KernelOperator.exists_whole_row_cross_block
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ r.val u.val
    (S.hfibers r.val r.property).2.1 (S.hfibers u.val u.property).2.1
    (S.hfibers r.val r.property).2.2.2 (S.hfibers u.val u.property).2.2.2
    (shiftedKernel_measurable W m)
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).aestronglyMeasurable
    (W.stronglyMeasurable_moment
      CappedColor.continuous_charge.measurable.stronglyMeasurable).aestronglyMeasurable
    ((shiftedMoment_symm W m).mono (fun _ hx => hx.symm)) hW.moment_mem
  let b := q + m * (if 0 < q then 1 else 0)
  have hb : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = u.val →
      chargeKernel W p.1 p.2 = b := by
    rw [Measure.prod_restrict] at hc
    have h := (ae_restrict_iff' ((S.hfibers r.val r.property).1.prod
      (S.hfibers u.val u.property).1)).mp hc
    exact h.mono (fun _ hp hr hu => (hp ⟨hr, hu⟩).2.2)
  have he := S.ae_rootChargeRow_on_constant_block r u hW hd hgap b hb
  have hblt : -m < b := by
    by_contra hnot
    apply S.not_ae_rootChargeRow_le_of_zero_body r u hru hW hd hgap hzero
    exact he.mono (fun _ hx => hx ▸ le_of_not_gt hnot)
  exact he.mono (fun _ hx => hx ▸ hblt)
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ae_saturated_head_atom_adjacency_zero_of_zero_body
    (S : SelectedHighLowStructure W m) (r a u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = a.val → S.ρ p.2 = u.val →
      adjacencyKernel W p.1 p.2 = 0 := by
  have hs := hW.strict_gap_structure hd hgap
  have hstar := S.ae_rootChargeRow_gt_of_zero_body r u hru hW hd hgap hzero
  have hstar' := (ae_restrict_iff' (S.hfibers u.val u.property).1).mp hstar
  filter_upwards [S.ae_saturated_head_charge_cancel_of_zero_body r a hW hd hgap hN hpair hzero,
    Measure.quasiMeasurePreserving_snd.ae hstar', hs.strict_support] with p hc ht hg ha hu
  have hur : S.ρ p.2 ≠ r.val := fun he => hru (Subtype.ext (he.symm.trans hu))
  change W.moment CappedColor.adjacency p = 0
  by_cases hpos : 0 < shiftedMoment W m p
  · have hG : adjacencyKernel W p.1 p.2 = 1 := by
      change W.moment CappedColor.adjacency p = 1
      simpa [hpos] using hg
    have he := hc ha hur hG
    have hgt := ht hu
    rw [shiftedMoment_eq] at hpos
    change W.moment CappedColor.adjacency p = 1 at hG
    change W.moment CappedColor.charge p + S.rootChargeRow r p.2 = 0 at he
    rw [hG] at hpos
    linarith
  · simpa [hpos] using hg
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedZeroBodyRows
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_rootChargeRow_mass_lower_of_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ x ∂μ, S.ρ x ≠ r.val →
      2 * (c - m * d) + m ≤ μ.real {y | S.ρ y = r.val} * S.rootChargeRow r x := by
  have hs := hW.strict_gap_structure hd hgap
  let R := {x | S.ρ x = r.val}
  have hR : MeasurableSet R := (S.hfibers r.val r.property).1
  have hYint : Integrable (fun p : Ω × Ω => chargeKernel W p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (chargeKernel_measurable W) 3 (chargeKernel_bound W)
  have hGint : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (adjacencyKernel_measurable W) 1 (adjacencyKernel_bound W)
  have hroot : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → chargeKernel W p.1 p.2 = S.rootChargeRow r p.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hr he hx
    exact he.symm.trans (hr hx)
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hroot
  have hcolumn : ∀ᵐ p ∂μ.prod μ, S.ρ p.2 = r.val → chargeKernel W p.1 p.2 = S.rootChargeRow r p.1 := by
    filter_upwards [hswap, chargeKernel_symm W] with p hp he hx
    exact he.trans (hp hx)
  filter_upwards [hW.stationary, hYint.prod_right_ae, hGint.prod_right_ae,
    Measure.ae_ae_of_ae_prod (S.zero_body_ae_charge_nonpositive r hzero),
    Measure.ae_ae_of_ae_prod hcolumn] with x hstat hYx hGx hbody hcol hx
  have hGle : (∫ y, adjacencyKernel W x y ∂μ) ≤ 1 := by
    have h := integral_mono_ae hGx (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun y => (adjacency_moment_mem W (x, y)).2))
    simpa using h
  have hMeq : (fun y => shiftedKernel W m x y) =
      fun y => chargeKernel W x y - m * adjacencyKernel W x y := by
    funext y
    exact shiftedMoment_eq W m (x, y)
  rw [hMeq, integral_sub hYx (hGx.const_mul m), integral_const_mul] at hstat
  have hmul := mul_le_mul_of_nonpos_left hGle hs.multiplier_neg.le
  have hlower : 2 * (c - m * d) + m ≤ ∫ y, chargeKernel W x y ∂μ := by
    nlinarith
  have hbound : ∀ᵐ y ∂μ, chargeKernel W x y ≤ R.indicator (fun _ => S.rootChargeRow r x) y := by
    filter_upwards [hbody, hcol] with y hb hc
    by_cases hy : y ∈ R
    · simpa only [indicator_of_mem hy] using (hc hy).le
    · simpa only [indicator_of_notMem hy] using hb hx hy
  have hupper := integral_mono_ae hYx ((integrable_const (S.rootChargeRow r x)).indicator hR) hbound
  rw [integral_indicator hR, setIntegral_const, smul_eq_mul] at hupper
  exact hlower.trans hupper
theorem ae_rootChargeRow_pos_of_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ x ∂μ, S.ρ x ≠ r.val → 0 < S.rootChargeRow r x := by
  have hs := hW.strict_gap_structure hd hgap
  filter_upwards [S.ae_rootChargeRow_mass_lower_of_zero_body r hW hd hgap hzero] with x hx hr
  have hp := lt_of_lt_of_le hs.gamma_pos (hx hr)
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (le_of_not_gt hn))) hp
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CancelingEdgeExtension
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos1017.FiniteArity
theorem pairCharge_le_filter_of_canceling_leaves {α : Type*} [DecidableEq α]
    (U : Finset α) (Y : α → α → ℝ) (i j : α) (hi : i ∈ U) (hj : j ∈ U)
    (hij : i ≠ j) (E : Set α) [DecidablePred (· ∈ E)]
    (hiE : i ∉ E) (hjE : j ∉ E)
    (hsym : ∀ a b, Y a b = Y b a)
    (hcancel : ∀ k ∈ U, k ∈ E → Y i k + Y j k = 0)
    (hbody : ∀ k ∈ U, k ∈ E → ∀ b ∈ U, b ≠ i → b ≠ j → Y k b ≤ 0) :
    pairCharge U Y ≤ pairCharge (U.filter (· ∉ E)) Y := by
  let w (a : α) : ℝ := if a ∈ E then Y i a else 0
  let Z (a b : α) : ℝ := (if a ∈ E ∨ b ∈ E then 0 else Y a b) +
    (if a = i then w b else 0) + (if b = i then w a else 0) -
    (if a = j then w b else 0) - (if b = j then w a else 0)
  have hZsym (a b : α) : Z a b = Z b a := by
    have hbase : (if a ∈ E ∨ b ∈ E then 0 else Y a b) =
        (if b ∈ E ∨ a ∈ E then 0 else Y b a) := by
      by_cases ha : a ∈ E <;> by_cases hb : b ∈ E <;> simp [ha, hb, hsym a b]
    unfold Z
    rw [hbase]
    ring
  have hrow (a : α) (ha : a ∈ U) (haE : a ∈ E) (b : α) (hb : b ∈ U) :
      Y a b ≤ Z a b := by
    have hai : a ≠ i := fun he => hiE (he ▸ haE)
    have haj : a ≠ j := fun he => hjE (he ▸ haE)
    by_cases hbi : b = i
    · subst b
      simp [Z, haE, hai, haj, hij, w, hsym a i]
    · by_cases hbj : b = j
      · subst b
        have hc := hcancel a ha haE
        simp [Z, haE, hai, haj, hij.symm, w, hsym a j]
        linarith
      · have h := hbody a ha haE b hb hbi hbj
        simpa [Z, haE, hai, haj, hbi, hbj] using h
  have hbound : ∀ a ∈ U, ∀ b ∈ U, Y a b ≤ Z a b := by
    intro a ha b hb
    by_cases haE : a ∈ E
    · exact hrow a ha haE b hb
    · by_cases hbE : b ∈ E
      · rw [hsym a b, hZsym a b]
        exact hrow b hb hbE a ha
      · simp [Z, haE, hbE, w]
  have hsum : pairCharge U Z = pairCharge (U.filter (· ∉ E)) Y := by
    unfold pairCharge crossSum
    have hbase : (∑ a ∈ U, ∑ b ∈ U, if a ∈ E ∨ b ∈ E then 0 else Y a b) =
        ∑ a ∈ U.filter (· ∉ E), ∑ b ∈ U.filter (· ∉ E), Y a b := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases haE : a ∈ E <;> simp [haE]
    simp only [Z, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', hi, hj, ite_true]
    rw [hbase]
    ring
  rw [← hsum]
  unfold pairCharge crossSum
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => hbound a ha b hb)))
    (by norm_num)
abbrev extensionPair {Ω : Type*} (J E : Set Ω) (x y : Ω) : Prop :=
  (x ∈ J ∧ y ∈ E) ∨ (y ∈ J ∧ x ∈ E)
def extensionAdjacency {Ω : Type*} (A : Ω → Ω → Bool) (J E : Set Ω)
    [DecidablePred (· ∈ J)] [DecidablePred (· ∈ E)] (x y : Ω) : Bool :=
  if extensionPair J E x y then true else A x y
def extensionCharge {Ω : Type*} (Y : Ω → Ω → ℝ) (s : Ω → ℝ) (J E : Set Ω)
    [DecidablePred (· ∈ J)] [DecidablePred (· ∈ E)] (x y : Ω) : ℝ :=
  if extensionPair J E x y then -(E.indicator s x + E.indicator s y) else Y x y
theorem measurableSet_extensionPair {Ω : Type*} [MeasurableSpace Ω]
    (J E : Set Ω) (hJ : MeasurableSet J) (hE : MeasurableSet E) :
    MeasurableSet {p : Ω × Ω | extensionPair J E p.1 p.2} :=
  ((hJ.preimage measurable_fst).inter (hE.preimage measurable_snd)).union
    ((hJ.preimage measurable_snd).inter (hE.preimage measurable_fst))
theorem measurable_extensionAdjacency {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (J E : Set Ω) [DecidablePred (· ∈ J)] [DecidablePred (· ∈ E)]
    (hJ : MeasurableSet J) (hE : MeasurableSet E) :
    Measurable (Function.uncurry (extensionAdjacency A J E)) :=
  measurable_const.ite (measurableSet_extensionPair J E hJ hE) hA
theorem measurable_extensionCharge {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (s : Ω → ℝ) (hs : Measurable s)
    (J E : Set Ω) [DecidablePred (· ∈ J)] [DecidablePred (· ∈ E)]
    (hJ : MeasurableSet J) (hE : MeasurableSet E) :
    Measurable (Function.uncurry (extensionCharge Y s J E)) :=
  (((hs.indicator hE).comp measurable_fst).add
    ((hs.indicator hE).comp measurable_snd)).neg.ite
      (measurableSet_extensionPair J E hJ hE) hY
theorem extensionAdjacency_symm {Ω : Type*} (A : Ω → Ω → Bool)
    (hA : ∀ x y, A x y = A y x)
    (J E : Set Ω) [DecidablePred (· ∈ J)] [DecidablePred (· ∈ E)] (x y : Ω) :
    extensionAdjacency A J E x y = extensionAdjacency A J E y x := by
  simp only [extensionAdjacency, extensionPair, or_comm, hA x y]
theorem extensionCharge_symm {Ω : Type*} (Y : Ω → Ω → ℝ) (s : Ω → ℝ)
    (hY : ∀ x y, Y x y = Y y x)
    (J E : Set Ω) [DecidablePred (· ∈ J)] [DecidablePred (· ∈ E)] (x y : Ω) :
    extensionCharge Y s J E x y = extensionCharge Y s J E y x := by
  simp only [extensionCharge, extensionPair, or_comm, add_comm, hY x y]
theorem extensionCharge_mem_Icc {Ω : Type*} (Y : Ω → Ω → ℝ) (s : Ω → ℝ)
    (hY : ∀ x y, Y x y ∈ Icc (-3 : ℝ) 1) (hs : ∀ x, s x ∈ Icc (0 : ℝ) 1)
    (J E : Set Ω) [DecidablePred (· ∈ J)] [DecidablePred (· ∈ E)]
    (hJE : Disjoint J E) (x y : Ω) : extensionCharge Y s J E x y ∈ Icc (-3 : ℝ) 1 := by
  unfold extensionCharge
  split_ifs with hp
  · rcases hp with hp | hp
    · have hx : x ∉ E := fun hx => Set.disjoint_left.mp hJE hp.1 hx
      simp only [indicator_of_notMem hx, indicator_of_mem hp.2, zero_add]
      constructor <;> linarith [(hs y).1, (hs y).2]
    · have hy : y ∉ E := fun hy => Set.disjoint_left.mp hJE hp.1 hy
      simp only [indicator_of_mem hp.2, indicator_of_notMem hy, add_zero]
      constructor <;> linarith [(hs x).1, (hs x).2]
  · exact hY x y
theorem extensionCharge_zero_of_nonedge {Ω : Type*}
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (s : Ω → ℝ)
    (hzero : ∀ x y, A x y = false → Y x y = 0)
    (J E : Set Ω) [DecidablePred (· ∈ J)] [DecidablePred (· ∈ E)] (x y : Ω)
    (h : extensionAdjacency A J E x y = false) : extensionCharge Y s J E x y = 0 := by
  unfold extensionAdjacency at h
  unfold extensionCharge
  split_ifs at h ⊢ with hp
  exact hzero x y h
theorem feasibleOrder_extension_of_single_root
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (s : Ω → ℝ)
    (hYsym : ∀ x y, Y x y = Y y x)
    (R J E : Set Ω) [DecidablePred (· ∈ J)] [DecidablePred (· ∈ E)]
    (hRJ : Disjoint R J) (hRE : Disjoint R E) (hJE : Disjoint J E)
    (hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → Y p.1 p.2 ≤ 0)
    (hstar : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ E → Y p.1 p.2 = s p.2)
    (hs : ∀ᵐ x ∂μ, x ∈ E → 0 ≤ s x)
    (hfull : ∀ n, FeasibleOrder μ A Y n) (n : ℕ) :
    FeasibleOrder μ (extensionAdjacency A J E) (extensionCharge Y s J E) n := by
  classical
  have hpairs := ae_all_pairs μ n _ (hroot.and (hbody.and hstar))
  have hpoints : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), ∀ i, v i ∈ E → 0 ≤ s (v i) := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hs
  have hsub := ae_all_subtuples μ n n
    (fun _ v => TupleClique A v → tupleCharge Y v ≤ 1) (fun r _ => hfull r)
  filter_upwards [hpairs, hpoints, hsub] with v hp hs hv hclique
  let Z := extensionCharge Y s J E
  let z (i j : Fin n) : ℝ := if i = j then 0 else Z (v i) (v j)
  have hRnotJ {x : Ω} (hx : x ∈ R) : x ∉ J := fun hy => Set.disjoint_left.mp hRJ hx hy
  have hRnotE {x : Ω} (hx : x ∈ R) : x ∉ E := fun hy => Set.disjoint_left.mp hRE hx hy
  have hJnotE {x : Ω} (hx : x ∈ J) : x ∉ E := fun hy => Set.disjoint_left.mp hJE hx hy
  have hZsym (x y : Ω) : Z x y = Z y x := by
    simp only [Z, extensionCharge, extensionPair, or_comm, add_comm, hYsym x y]
  have hzsym (i j : Fin n) : z i j = z j i := by
    by_cases hij : i = j
    · simp [z, hij]
    · simp [z, hij, Ne.symm hij, hZsym]
  have hnonpos {i j : Fin n} (hi : v i ∉ R) (hj : v j ∉ R) : z i j ≤ 0 := by
    by_cases hij : i = j
    · simp [z, hij]
    · dsimp only [z, Z]
      rw [ite_eq_right hij]
      unfold extensionCharge
      split_ifs
      · apply neg_nonpos.mpr
        have h₁ : 0 ≤ E.indicator s (v i) := by
          by_cases hiE : v i ∈ E
          · simpa [hiE] using hs i hiE
          · simp [hiE]
        have h₂ : 0 ≤ E.indicator s (v j) := by
          by_cases hjE : v j ∈ E
          · simpa [hjE] using hs j hjE
          · simp [hjE]
        exact add_nonneg h₁ h₂
      · exact (hp i j hij).2.1 hi hj
  have holdTest (T : Finset (Fin n))
      (hnot : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬extensionPair J E (v i) (v j)) :
      pairCharge T z ≤ 1 := by
    let e := (T.orderEmbOfFin rfl).toEmbedding
    have he (i : Fin T.card) : e i ∈ T := T.orderEmbOfFin_mem rfl i
    have hn : T.card ≤ n := by simpa using Finset.card_le_univ T
    have hold : TupleClique A (fun i => v (e i)) := by
      intro i j hij
      have heij : e i ≠ e j := fun h => hij (e.injective h)
      have h := hclique (e i) (e j) heij
      simpa only [extensionAdjacency, ite_eq_right (hnot (e i) (he i) (e j) (he j) heij)] using h
    have ht := hv T.card hn e hold
    rw [tupleCharge_subtuple, Finset.map_orderEmbOfFin_univ T rfl] at ht
    convert ht using 1
    unfold pairCharge crossSum
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i = j
    · simp [z, hij]
    · simp only [z, hij, ite_false, Z, extensionCharge, ite_eq_right (hnot i hi j hj hij)]
  by_cases hR : ∃ i, v i ∈ R
  · obtain ⟨i, hi⟩ := hR
    have hrootUnique {k : Fin n} (hk : v k ∈ R) : k = i := by
      by_contra hki
      have hold := (hp k i hki).1 hk hi
      have hnew := hclique k i hki
      have hnot : ¬extensionPair J E (v k) (v i) := by
        simp [extensionPair, hRnotJ hk, hRnotJ hi]
      simp only [extensionAdjacency, ite_eq_right hnot, hold] at hnew
      contradiction
    by_cases hJ : ∃ j, v j ∈ J
    · obtain ⟨j, hj⟩ := hJ
      have hij : i ≠ j := fun he => hRnotJ hi (he ▸ hj)
      have hle := pairCharge_le_filter_of_canceling_leaves Finset.univ z i j
        (Finset.mem_univ _) (Finset.mem_univ _) hij (v ⁻¹' E)
        (hRnotE hi) (hJnotE hj) hzsym
      have hc : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∈ v ⁻¹' E → z i k + z j k = 0 := by
        intro k _ hk
        change v k ∈ E at hk
        have hik : i ≠ k := fun he => hRnotE hi (he ▸ hk)
        have hjk : j ≠ k := fun he => hJnotE hj (he ▸ hk)
        have hr := (hp i k hik).2.2 hi hk
        simp [z, Z, extensionCharge, extensionPair, hik, hjk, hRnotJ hi,
          hRnotE hi, hJnotE hj, hj, hk, hr]
      have hb : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∈ v ⁻¹' E →
          ∀ b ∈ (Finset.univ : Finset (Fin n)), b ≠ i → b ≠ j → z k b ≤ 0 := by
        intro k _ hk b _ hbi _
        apply hnonpos
        · exact fun hkR => hRnotE hkR hk
        · exact fun hbR => hbi (hrootUnique hbR)
      change pairCharge Finset.univ z ≤ 1
      apply (hle hc hb).trans
      apply holdTest
      intro a ha b hb _
      have haE := (Finset.mem_filter.mp ha).2
      have hbE := (Finset.mem_filter.mp hb).2
      simp only [mem_preimage] at haE hbE
      simp [extensionPair, haE, hbE]
    · change pairCharge Finset.univ z ≤ 1
      apply holdTest
      intro a _ b _ _
      have haJ : v a ∉ J := fun h => hJ ⟨a, h⟩
      have hbJ : v b ∉ J := fun h => hJ ⟨b, h⟩
      simp [extensionPair, haJ, hbJ]
  · have hle : pairCharge Finset.univ z ≤ 0 := by
      unfold pairCharge crossSum
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      apply Finset.sum_nonpos
      intro i _
      apply Finset.sum_nonpos
      intro j _
      exact hnonpos (fun h => hR ⟨i, h⟩) (fun h => hR ⟨j, h⟩)
    exact hle.trans (by norm_num)
end Erdos1017.FiniteArity
end
end
-- RectangleTransfer
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.NeighborhoodExchange
def rectangle {Ω : Type*} (J E : Set Ω) (s : Ω → ℝ) (x y : Ω) : ℝ :=
  J.indicator (fun _ => 1) x * E.indicator s y +
    E.indicator s x * J.indicator (fun _ => 1) y
theorem rectangle_eq_ite {Ω : Type*} (J E : Set Ω) (hJE : Disjoint J E)
    (s : Ω → ℝ) (x y : Ω) : rectangle J E s x y =
      if FiniteArity.extensionPair J E x y then E.indicator s x + E.indicator s y else 0 := by
  have hx : ¬(x ∈ J ∧ x ∈ E) := fun h => Set.disjoint_left.mp hJE h.1 h.2
  have hy : ¬(y ∈ J ∧ y ∈ E) := fun h => Set.disjoint_left.mp hJE h.1 h.2
  by_cases hxJ : x ∈ J <;> by_cases hxE : x ∈ E <;>
    by_cases hyJ : y ∈ J <;> by_cases hyE : y ∈ E <;>
    simp_all [rectangle, FiniteArity.extensionPair]
theorem rectangle_one_eq_ite {Ω : Type*} (J E : Set Ω) (hJE : Disjoint J E)
    (x y : Ω) : rectangle J E (fun _ => 1) x y =
      if FiniteArity.extensionPair J E x y then 1 else 0 := by
  rw [rectangle_eq_ite J E hJE]
  split_ifs with h
  · rcases h with h | h
    · have hx : x ∉ E := fun hx => Set.disjoint_left.mp hJE h.1 hx
      simp [hx, h.2]
    · have hy : y ∉ E := fun hy => Set.disjoint_left.mp hJE h.1 hy
      simp [hy, h.2]
  · rfl
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
theorem integrable_rectangle (J E : Set Ω) (hJ : MeasurableSet J) (hE : MeasurableSet E)
    (s : Ω → ℝ) (hs : Integrable s μ) :
    Integrable (Function.uncurry (rectangle J E s)) (μ.prod μ) := by
  have hJint : Integrable (J.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hJ
  have hEint := hs.indicator hE
  exact (hJint.mul_prod hEint).add (hEint.mul_prod hJint)
theorem integral_rectangle_row (J E : Set Ω) (hJ : MeasurableSet J) (hE : MeasurableSet E)
    (s : Ω → ℝ) (hs : Integrable s μ) (x : Ω) :
    (∫ y, rectangle J E s x y ∂μ) =
      J.indicator (fun _ => 1) x * (∫ y in E, s y ∂μ) + E.indicator s x * μ.real J := by
  unfold rectangle
  rw [integral_add ((hs.indicator hE).const_mul _) (((integrable_const (1 : ℝ)).indicator hJ).const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator hE, integral_indicator hJ]
  simp only [setIntegral_const, smul_eq_mul, mul_one]
theorem integral_rectangle (J E : Set Ω) (hJ : MeasurableSet J) (hE : MeasurableSet E)
    (s : Ω → ℝ) (hs : Integrable s μ) :
    (∫ p, rectangle J E s p.1 p.2 ∂μ.prod μ) = 2 * μ.real J * (∫ y in E, s y ∂μ) := by
  have hJint : Integrable (J.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hJ
  have hEint := hs.indicator hE
  unfold rectangle
  rw [integral_add (hJint.mul_prod hEint) (hEint.mul_prod hJint), integral_prod_mul,
    integral_prod_mul, integral_indicator hE, integral_indicator hJ]
  simp only [setIntegral_const, smul_eq_mul, mul_one]
  ring
end Erdos1017.NeighborhoodExchange
end
end
-- NeutralNeighborhoodExchange
section
noncomputable section
open MeasureTheory Set Filter
open Erdos1017.FiniteArity Erdos1017.NeighborhoodExchange
open scoped Classical
namespace Erdos1017.CappedModel.NeighborhoodExchange
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem exists_model
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (hAsym : ∀ x y, A x y = A y x)
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (hYsym : ∀ x y, Y x y = Y y x) (hYbox : ∀ x y, Y x y ∈ Icc (-3 : ℝ) 1)
    (hYzero : ∀ x y, A x y = false → Y x y = 0)
    (s : Ω → ℝ) (hs : Measurable s) (hsbox : ∀ x, s x ∈ Icc (0 : ℝ) 1)
    (R J E K : Set Ω) (hJ : MeasurableSet J) (hE : MeasurableSet E) (hK : MeasurableSet K)
    (hRJ : Disjoint R J) (hRE : Disjoint R E) (hJE : Disjoint J E)
    (hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → Y p.1 p.2 ≤ 0)
    (hstar : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ E → Y p.1 p.2 = s p.2)
    (hfull : ∀ n, FeasibleOrder μ A Y n) :
    ∃ V : Model Ω μ, FullFeasible V ∧
      (∀ p, V.moment CappedColor.adjacency p =
        if extensionPair K E p.1 p.2 then 0 else
          if extensionAdjacency A J E p.1 p.2 = true then 1 else 0) ∧
      ∀ p, V.moment CappedColor.charge p =
        if extensionPair K E p.1 p.2 then 0 else extensionCharge Y s J E p.1 p.2 := by
  classical
  let P : Ω × Ω → unitInterval := fun p =>
    if extensionAdjacency A J E p.1 p.2 = true then 1 else 0
  let Z : Ω × Ω → Icc (-3 : ℝ) 1 := fun p =>
    ⟨extensionCharge Y s J E p.1 p.2, extensionCharge_mem_Icc Y s hYbox hsbox J E hJE p.1 p.2⟩
  have hP : Measurable P := measurable_const.ite
    ((measurable_extensionAdjacency A hA J E hJ hE) (measurableSet_singleton true)) measurable_const
  have hZ : Measurable Z := (measurable_extensionCharge Y hY s hs J E hJ hE).subtype_mk
  have hPsym : ∀ᵐ p ∂μ.prod μ, P p.swap = P p := Eventually.of_forall (fun p => by
    simp only [P, Prod.swap, extensionAdjacency_symm A hAsym J E p.2 p.1])
  have hZsym : ∀ᵐ p ∂μ.prod μ, Z p.swap = Z p := Eventually.of_forall (fun p =>
    Subtype.ext (extensionCharge_symm Y s hYsym J E p.2 p.1))
  let U := ScalarModel.model P Z hP hZ hPsym hZsym
  have hU : FullFeasible U := by
    apply ScalarModel.fullFeasible_model P Z hP hZ hPsym hZsym (extensionAdjacency A J E)
    · exact Eventually.of_forall (fun p hp => by simp [P, hp])
    · intro n _
      exact feasibleOrder_extension_of_single_root μ A Y s hYsym R J E hRJ hRE hJE
        hroot hbody hstar (Eventually.of_forall (fun x _ => (hsbox x).1)) hfull n
  have hUA (p : Ω × Ω) : U.moment CappedColor.adjacency p =
      if extensionAdjacency A J E p.1 p.2 = true then 1 else 0 := by
    rw [ScalarModel.adjacency_moment]
    dsimp only [P]
    split_ifs <;> rfl
  have hUY (p : Ω × Ω) : U.moment CappedColor.charge p = extensionCharge Y s J E p.1 p.2 := by
    rw [ScalarModel.charge_moment]
    by_cases hp : extensionAdjacency A J E p.1 p.2 = true
    · simp [P, Z, hp]
    · have hz := extensionCharge_zero_of_nonedge A Y s hYzero J E p.1 p.2
        (Bool.eq_false_iff.mpr hp)
      simp only [Z, hz, mul_zero]
  let T := {p : Ω × Ω | extensionPair K E p.1 p.2}
  have hT : MeasurableSet T := measurableSet_extensionPair K E hK hE
  have hTsym : ∀ᵐ p ∂μ.prod μ, p.swap ∈ T ↔ p ∈ T := Eventually.of_forall (fun p => by
    simp only [T, extensionPair, mem_ofPred_eq, Prod.swap]
    exact or_comm)
  let V := maskedThin U 1 T hT hTsym
  refine ⟨V, (fun r => feasible_maskedThin U (hU r) 1 T hT hTsym), ?_, ?_⟩
  · intro p
    rw [moment_maskedThin U 1 T hT hTsym p CappedColor.adjacency
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable
      CappedColor.adjacency_absent 1 (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2)]
    simp [hUA, T]
  · intro p
    rw [moment_maskedThin U 1 T hT hTsym p CappedColor.charge
      CappedColor.continuous_charge.measurable.stronglyMeasurable
      CappedColor.charge_absent 3 (fun c => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
          (CappedColor.charge_mem c).2.trans (by norm_num)⟩)]
    simp [hUY, T]
omit [MeasurableSpace Ω] in
theorem adjacency_exchange_formula
    (A : Ω → Ω → Bool) (J K E : Set Ω) (hJE : Disjoint J E) (hKE : Disjoint K E)
    (x y : Ω)
    (hJ : extensionPair J E x y → A x y = false)
    (hK : extensionPair K E x y → A x y = true) :
    (if extensionPair K E x y then (0 : ℝ) else
      if extensionAdjacency A J E x y = true then 1 else 0) =
    (if A x y = true then 1 else 0) + rectangle J E (fun _ => 1) x y -
      rectangle K E (fun _ => 1) x y := by
  rw [rectangle_one_eq_ite J E hJE, rectangle_one_eq_ite K E hKE]
  by_cases hJp : extensionPair J E x y
  · by_cases hKp : extensionPair K E x y
    · have := (hJ hJp).symm.trans (hK hKp)
      contradiction
    · simp [extensionAdjacency, hJp, hKp, hJ hJp]
  · by_cases hKp : extensionPair K E x y
    · simp [hJp, hKp, hK hKp]
    · simp [extensionAdjacency, hJp, hKp]
omit [MeasurableSpace Ω] in
theorem charge_exchange_formula
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (s : Ω → ℝ)
    (J K E : Set Ω) (hJE : Disjoint J E) (hKE : Disjoint K E)
    (x y : Ω) (hzero : A x y = false → Y x y = 0)
    (hJ : extensionPair J E x y → A x y = false)
    (hK : extensionPair K E x y → A x y = true ∧ Y x y = -(E.indicator s x + E.indicator s y)) :
    (if extensionPair K E x y then (0 : ℝ) else extensionCharge Y s J E x y) =
      Y x y - rectangle J E s x y + rectangle K E s x y := by
  rw [rectangle_eq_ite J E hJE, rectangle_eq_ite K E hKE]
  by_cases hJp : extensionPair J E x y
  · by_cases hKp : extensionPair K E x y
    · have := (hJ hJp).symm.trans (hK hKp).1
      contradiction
    · simp [extensionCharge, hJp, hKp, hzero (hJ hJp)]
  · by_cases hKp : extensionPair K E x y
    · simp [hJp, hKp, (hK hKp).2]
    · simp [extensionCharge, hJp, hKp]
theorem integral_eq_of_equal_mass_rectangles
    (F H : Ω × Ω → ℝ) (hF : Integrable F (μ.prod μ))
    (J K E : Set Ω) (hJ : MeasurableSet J) (hK : MeasurableSet K) (hE : MeasurableSet E)
    (s : Ω → ℝ) (hs : Integrable s μ) (hmass : μ.real J = μ.real K)
    (hH : ∀ᵐ p ∂μ.prod μ, H p = F p + rectangle J E s p.1 p.2 - rectangle K E s p.1 p.2) :
    (∫ p, H p ∂μ.prod μ) = ∫ p, F p ∂μ.prod μ := by
  rw [integral_congr_ae hH, integral_sub (f := fun p => F p + rectangle J E s p.1 p.2)
    (g := fun p => rectangle K E s p.1 p.2) (hF.add (integrable_rectangle J E hJ hE s hs))
    (integrable_rectangle K E hK hE s hs), integral_add (f := F) (g := fun p => rectangle J E s p.1 p.2)
      hF (integrable_rectangle J E hJ hE s hs),
    integral_rectangle J E hJ hE s hs, integral_rectangle K E hK hE s hs, hmass]
  ring
theorem row_eq_of_equal_mass_rectangles
    (F H : Ω × Ω → ℝ) (hF : Integrable F (μ.prod μ))
    (J K E : Set Ω) (hJ : MeasurableSet J) (hK : MeasurableSet K) (hE : MeasurableSet E)
    (s : Ω → ℝ) (hs : Integrable s μ) (hmass : μ.real J = μ.real K)
    (hH : ∀ᵐ p ∂μ.prod μ, H p = F p + rectangle J E s p.1 p.2 - rectangle K E s p.1 p.2) :
    ∀ᵐ x ∂μ, (∫ y, H (x, y) ∂μ) = (∫ y, F (x, y) ∂μ) +
      (J.indicator (fun _ => 1) x - K.indicator (fun _ => 1) x) * (∫ y in E, s y ∂μ) := by
  have hJint := integrable_rectangle J E hJ hE s hs
  have hKint := integrable_rectangle K E hK hE s hs
  filter_upwards [Measure.ae_ae_of_ae_prod hH, hF.prod_right_ae,
    hJint.prod_right_ae, hKint.prod_right_ae] with x hx hFx hJx hKx
  rw [integral_congr_ae hx, integral_sub (f := fun y => F (x, y) + rectangle J E s x y)
    (g := fun y => rectangle K E s x y) (hFx.add hJx) hKx,
    integral_add (f := fun y => F (x, y)) (g := fun y => rectangle J E s x y) hFx hJx,
    integral_rectangle_row J E hJ hE s hs, integral_rectangle_row K E hK hE s hs, hmass]
  ring
theorem exists_neutral_model
    (W : Model Ω μ)
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (hAsym : ∀ x y, A x y = A y x)
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (hYsym : ∀ x y, Y x y = Y y x) (hYbox : ∀ x y, Y x y ∈ Icc (-3 : ℝ) 1)
    (hYzero : ∀ x y, A x y = false → Y x y = 0)
    (hWmom : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      (if A p.1 p.2 = true then 1 else 0) ∧ W.moment CappedColor.charge p = Y p.1 p.2)
    (s : Ω → ℝ) (hs : Measurable s) (hsbox : ∀ x, s x ∈ Icc (0 : ℝ) 1)
    (R J E K : Set Ω) (hJ : MeasurableSet J) (hE : MeasurableSet E) (hK : MeasurableSet K)
    (hRJ : Disjoint R J) (hRE : Disjoint R E) (hJE : Disjoint J E) (hKE : Disjoint K E)
    (hmass : μ.real J = μ.real K)
    (hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → Y p.1 p.2 ≤ 0)
    (hstar : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ E → Y p.1 p.2 = s p.2)
    (hJrect : ∀ᵐ p ∂μ.prod μ, extensionPair J E p.1 p.2 → A p.1 p.2 = false)
    (hKrect : ∀ᵐ p ∂μ.prod μ, extensionPair K E p.1 p.2 →
      A p.1 p.2 = true ∧ Y p.1 p.2 = -(E.indicator s p.1 + E.indicator s p.2))
    (hfull : ∀ n, FeasibleOrder μ A Y n) :
    ∃ V : Model Ω μ, FullFeasible V ∧ density V = density W ∧ objective V = objective W ∧
      ∀ᵐ x ∂μ,
        (∫ y, adjacencyKernel V x y ∂μ) = (∫ y, adjacencyKernel W x y ∂μ) +
          (J.indicator (fun _ => 1) x - K.indicator (fun _ => 1) x) * μ.real E ∧
        (∫ y, chargeKernel V x y ∂μ) = (∫ y, chargeKernel W x y ∂μ) -
          (J.indicator (fun _ => 1) x - K.indicator (fun _ => 1) x) * (∫ y in E, s y ∂μ) := by
  obtain ⟨V, hV, hVA, hVY⟩ := exists_model A hA hAsym Y hY hYsym hYbox hYzero
    s hs hsbox R J E K hJ hE hK hRJ hRE hJE hroot hbody hstar hfull
  let G : Ω × Ω → ℝ := fun p => if A p.1 p.2 = true then 1 else 0
  have hG : Integrable G (μ.prod μ) := Integrable.of_bound
    (measurable_const.ite (hA (measurableSet_singleton true)) measurable_const).aestronglyMeasurable
    1 (Eventually.of_forall (fun p => by dsimp only [G]; split_ifs <;> norm_num))
  have hYint : Integrable (Function.uncurry Y) (μ.prod μ) := Integrable.of_bound
    hY.aestronglyMeasurable 3 (Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(hYbox p.1 p.2).1, (hYbox p.1 p.2).2.trans (by norm_num)⟩))
  have hsint : Integrable s μ := Integrable.of_bound hs.aestronglyMeasurable 1
    (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hsbox x).1]
      exact (hsbox x).2))
  have hGA : ∀ᵐ p ∂μ.prod μ, V.moment CappedColor.adjacency p =
      G p + rectangle J E (fun _ => 1) p.1 p.2 - rectangle K E (fun _ => 1) p.1 p.2 := by
    filter_upwards [hJrect, hKrect] with p hj hk
    rw [hVA]
    exact adjacency_exchange_formula A J K E hJE hKE p.1 p.2 hj (fun h => (hk h).1)
  have hYC : ∀ᵐ p ∂μ.prod μ, V.moment CappedColor.charge p =
      Y p.1 p.2 + rectangle K E s p.1 p.2 - rectangle J E s p.1 p.2 := by
    filter_upwards [hJrect, hKrect] with p hj hk
    rw [hVY, charge_exchange_formula A Y s J K E hJE hKE p.1 p.2 (hYzero p.1 p.2) hj hk]
    ring
  have hGint := integral_eq_of_equal_mass_rectangles G _ hG J K E hJ hK hE
    (fun _ => 1) (integrable_const 1) hmass hGA
  have hCint := integral_eq_of_equal_mass_rectangles (Function.uncurry Y) _ hYint K J E hK hJ hE
    s hsint hmass.symm hYC
  have hGrows := row_eq_of_equal_mass_rectangles G _ hG J K E hJ hK hE
    (fun _ => 1) (integrable_const 1) hmass hGA
  have hCrows := row_eq_of_equal_mass_rectangles (Function.uncurry Y) _ hYint K J E hK hJ hE
    s hsint hmass.symm hYC
  refine ⟨V, hV, ?_, ?_, ?_⟩
  · unfold density
    rw [hGint, integral_congr_ae (hWmom.mono (fun _ h => h.1))]
  · unfold objective
    rw [hCint, integral_congr_ae (hWmom.mono (fun _ h => h.2))]
    rfl
  · filter_upwards [hGrows, hCrows, Measure.ae_ae_of_ae_prod hWmom] with x hg hc hw
    have hgOld := integral_congr_ae (hw.mono (fun _ h => h.1))
    have hcOld := integral_congr_ae (hw.mono (fun _ h => h.2))
    constructor
    · change (∫ y, V.moment CappedColor.adjacency (x, y) ∂μ) = _
      rw [hg]
      change _ = (∫ y, W.moment CappedColor.adjacency (x, y) ∂μ) + _
      rw [hgOld]
      simp only [G, setIntegral_const, smul_eq_mul, mul_one]
    · change (∫ y, V.moment CappedColor.charge (x, y) ∂μ) = _
      rw [hc]
      change _ = (∫ y, W.moment CappedColor.charge (x, y) ∂μ) - _
      rw [hcOld]
      dsimp only [Function.uncurry]
      ring
end Erdos1017.CappedModel.NeighborhoodExchange
end
end
-- RetainedRowStationarity
section
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem full_stationary_of_two_retained_degree_values
    (W : Model Ω μ) (hfull : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (U V : Set Ω) (hU : 0 < μ U) (hV : 0 < μ V)
    (gU gV m ν : ℝ) (hne : gU ≠ gV)
    (hrowsU : ∀ᵐ x ∂μ.restrict U,
      (∫ y, adjacencyKernel W x y ∂μ) = gU ∧ (∫ y, chargeKernel W x y ∂μ) = ν + m * gU)
    (hrowsV : ∀ᵐ x ∂μ.restrict V,
      (∫ y, adjacencyKernel W x y ∂μ) = gV ∧ (∫ y, chargeKernel W x y ∂μ) = ν + m * gV) :
    ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν := by
  have hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0 := by
    intro hz
    obtain ⟨b, hb⟩ := (Variation.kernel_weightFirstVariation_eq_zero_iff
      (adjacencyKernel W) (by norm_num) (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W)).mp hz
    obtain ⟨x, _, hx, hxU⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hU.ne'
      ((ae_restrict_of_ae hb).and hrowsU)
    obtain ⟨y, _, hy, hyV⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hV.ne'
      ((ae_restrict_of_ae hb).and hrowsV)
    exact hne (hxU.1.symm.trans (hx.trans (hy.symm.trans hyV.1)))
  obtain ⟨n, a, _, heigen, _, _⟩ := exists_full_regular_multiplier W hfull hopt hregular
  have hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W n x y ∂μ) = a := by
    apply KernelOperator.stationary_of_constant_one_eigenvector _ (by positivity)
      (shiftedKernel_measurable W n) (shiftedKernel_bound W n) a
    change shiftedOperator W n (Lp.const 2 μ (1 : ℝ)) = _
    rwa [shiftedOperator_eq]
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (adjacencyKernel_measurable W) 1 (adjacencyKernel_bound W)
  have hY : Integrable (fun p : Ω × Ω => chargeKernel W p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (chargeKernel_measurable W) 3 (chargeKernel_bound W)
  have hexpand : ∀ᵐ x ∂μ, (∫ y, chargeKernel W x y ∂μ) - n * (∫ y, adjacencyKernel W x y ∂μ) = a := by
    filter_upwards [hrow, hG.prod_right_ae, hY.prod_right_ae] with x hx hg hy
    have he : (fun y => shiftedKernel W n x y) =
        fun y => chargeKernel W x y - n * adjacencyKernel W x y := by
      funext y
      exact shiftedMoment_eq W n (x, y)
    rwa [he, integral_sub hy (hg.const_mul n), integral_const_mul] at hx
  obtain ⟨x, _, hx, hxU⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hU.ne'
    ((ae_restrict_of_ae hexpand).and hrowsU)
  obtain ⟨y, _, hy, hyV⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hV.ne'
    ((ae_restrict_of_ae hexpand).and hrowsV)
  rw [hxU.1, hxU.2] at hx
  rw [hyV.1, hyV.2] at hy
  have heq : (m - n) * (gU - gV) = 0 := by nlinarith
  have hnm : n = m := by
    have hmn := (mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr hne)
    linarith
  have ha : a = ν := by rw [hnm] at hx; linarith
  simpa only [hnm, ha] using hrow
end Erdos1017.CappedModel
end
end
-- SelectedZeroBodyTopology
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [MeasurableEq Ω] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem exists_piece_and_positive_remainder
    (T : Set Ω) (hT : MeasurableSet T) (hpos : 0 < μ T)
    (ε : ℝ) (hε : 0 < ε) (hεT : ε < μ.real T) :
    ∃ K U : Set Ω, K ⊆ T ∧ U ⊆ T ∧ MeasurableSet K ∧ MeasurableSet U ∧
      Disjoint K U ∧ μ.real K = ε ∧ 0 < μ K ∧ 0 < μ U := by
  let a := μ.real T
  have ha : 0 < a := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  let t := ε / a
  have ht : 0 < t := div_pos hε ha
  have ht1 : t < 1 := (div_lt_one ha).mpr hεT
  let w : Fin 2 → ℝ := ![t, 1 - t]
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i
    · exact ht.le
    · exact sub_nonneg.mpr ht1.le
  have hsum : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_two]
  obtain ⟨L, hL, hmass⟩ := exists_atomless_class_labels_of_masses T hT hpos
    (by decide : 0 < 2) w hw hsum
  let K := T ∩ L ⁻¹' {0}
  let U := T ∩ L ⁻¹' {1}
  have hKmass : μ.real K = ε := by
    rw [hmass]
    change a * (ε / a) = ε
    field_simp
  have hUmass : 0 < μ.real U := by
    rw [hmass]
    exact mul_pos ha (sub_pos.mpr ht1)
  refine ⟨K, U, inter_subset_left, inter_subset_left,
    hT.inter (hL.measurable (measurableSet_singleton 0)),
    hT.inter (hL.measurable (measurableSet_singleton 1)), ?_, hKmass, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    have h0 : L x = 0 := hx.2
    have h1 : L x = 1 := hy.2
    have hf : (0 : Fin 2) = 1 := h0.symm.trans h1
    norm_num at hf
  · by_contra hn
    have hz : μ K = 0 := le_antisymm (le_of_not_gt hn) bot_le
    have he : μ.real K = 0 := by simp [Measure.real, hz]
    linarith
  · by_contra hn
    have hz : μ U = 0 := le_antisymm (le_of_not_gt hn) bot_le
    have he : μ.real U = 0 := by simp [Measure.real, hz]
    linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_fiber_moment_rows
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val},
      (∫ y, adjacencyKernel W x y ∂μ) = wholeRowDegree r.val ∧
      (∫ y, chargeKernel W x y ∂μ) = 2 * (c - m * d) + m * wholeRowDegree r.val := by
  have hY : Integrable (fun p : Ω × Ω => chargeKernel W p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (chargeKernel_measurable W) 3 (chargeKernel_bound W)
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (adjacencyKernel_measurable W) 1 (adjacencyKernel_bound W)
  filter_upwards [(S.hfibers r.val r.property).2.2.2.rows,
    ae_restrict_of_ae hW.stationary, ae_restrict_of_ae hY.prod_right_ae,
    ae_restrict_of_ae hG.prod_right_ae] with x hx hstat hy hg
  have hdeg : (∫ y, adjacencyKernel W x y ∂μ) = wholeRowDegree r.val :=
    integral_congr_ae hx.2.1
  refine ⟨hdeg, ?_⟩
  have he : (fun y => shiftedKernel W m x y) =
      fun y => chargeKernel W x y - m * adjacencyKernel W x y := by
    funext y
    exact shiftedMoment_eq W m (x, y)
  rw [he, integral_sub hy (hg.const_mul m), integral_const_mul, hdeg] at hstat
  linarith
private theorem degree_ne_of_missing_fibers
    (S : SelectedHighLowStructure W m) (a u : S.I) (hau : a ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = a.val → S.ρ p.2 = u.val →
      adjacencyKernel W p.1 p.2 = 0) : wholeRowDegree a.val ≠ wholeRowDegree u.val := by
  let A := {x | S.ρ x = a.val}
  let U := {x | S.ρ x = u.val}
  have hA : MeasurableSet A := (S.hfibers a.val a.property).1
  have hU : MeasurableSet U := (S.hfibers u.val u.property).1
  have hG0 : ∀ᵐ p ∂(μ.restrict A).prod (μ.restrict U), adjacencyKernel W p.1 p.2 = 0 := by
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' (hA.prod hU)).mpr
    exact hzero.mono (fun _ h hp => h hp.1 hp.2)
  have hM0 := shiftedKernel_zero_of_adjacency_zero W m hW.moment_mem
    (hW.strict_gap_structure hd hgap).strict_support A U hG0
  have hle : (μ.restrict A).prod (μ.restrict U) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hgood : ∀ᵐ p ∂(μ.restrict A).prod (μ.restrict U), wholeRowDegree a.val ≠ wholeRowDegree u.val := by
    filter_upwards [hM0, ae_mono hle S.hdegreeNe,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hA),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hU),
      Measure.quasiMeasurePreserving_fst.ae (wholeRowFiber_degree W m S.ρ a.val
        (S.hfibers a.val a.property).2.2.2),
      Measure.quasiMeasurePreserving_snd.ae (wholeRowFiber_degree W m S.ρ u.val
        (S.hfibers u.val u.property).2.2.2)] with p hm hn ha hu hda hdu
    have hz : p ∈ actualZeroRelation W m S.ρ :=
      ⟨hm, fun he => hau (Subtype.ext (ha.symm.trans (he.trans hu)))⟩
    simpa only [hda, hdu] using hn hz
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers a.val a.property).2.1.ne' (Measure.ae_ae_of_ae_prod hgood)
  obtain ⟨y, _, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers u.val u.property).2.1.ne' hx
  exact hy
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
private theorem no_positive_exchange_region
    (S : SelectedHighLowStructure W m) (r a u : S.I) (hru : r ≠ u) (hau : a ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (E : Set Ω) (hE : MeasurableSet E) (hED : E ⊆ S.D)
    (hEA : E ⊆ S.rootNeighborhood a) (hEU : E ⊆ (S.rootNeighborhood u)ᶜ)
    (hEpos : 0 < μ E) : False := by
  let R := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = a.val}
  let Q := {x | S.ρ x = u.val}
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let s (x : Ω) := max 0 (S.rootChargeRow r x)
  have hP : MeasurableSet P := (S.hfibers a.val a.property).1
  have hQ : MeasurableSet Q := (S.hfibers u.val u.property).1
  have hPpos : 0 < μ P := (S.hfibers a.val a.property).2.1
  have hQpos : 0 < μ Q := (S.hfibers u.val u.property).2.1
  have hPQ : Disjoint P Q := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hau (Subtype.ext (hx.symm.trans hy))
  have hRE : Disjoint R E := Set.disjoint_left.mpr (fun x hx hy =>
    S.row_ne_atom_of_mem_diffuse x (hED hy) r hx)
  have hPE : Disjoint P E := Set.disjoint_left.mpr (fun x hx hy =>
    S.row_ne_atom_of_mem_diffuse x (hED hy) a hx)
  have hQE : Disjoint Q E := Set.disjoint_left.mpr (fun x hx hy =>
    S.row_ne_atom_of_mem_diffuse x (hED hy) u hx)
  have hRQ : Disjoint R Q := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hru (Subtype.ext (hx.symm.trans hy))
  have hs : Measurable s := measurable_const.max (S.measurable_rootChargeRow r)
  have hsbox (x : Ω) : s x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (S.rootChargeRow_mem_Icc r x).2⟩
  have hseq : ∀ᵐ x ∂μ, x ∈ E → s x = S.rootChargeRow r x := by
    filter_upwards [S.ae_rootChargeRow_pos_of_zero_body r hW hd hgap hzero] with x hx hxE
    exact max_eq_right (hx (S.row_ne_atom_of_mem_diffuse x (hED hxE) r)).le
  let ε := min (μ.real P) (μ.real Q) / 2
  have hpReal : 0 < μ.real P := ENNReal.toReal_pos hPpos.ne' (measure_ne_top _ _)
  have hqReal : 0 < μ.real Q := ENNReal.toReal_pos hQpos.ne' (measure_ne_top _ _)
  have hε : 0 < ε := div_pos (lt_min hpReal hqReal) (by norm_num)
  have hεP : ε < μ.real P := by dsimp only [ε]; linarith [min_le_left (μ.real P) (μ.real Q)]
  have hεQ : ε < μ.real Q := by dsimp only [ε]; linarith [min_le_right (μ.real P) (μ.real Q)]
  obtain ⟨K, P', hKP, hP'P, hK, hP', hKP', hKmass, hKpos, hP'pos⟩ :=
    exists_piece_and_positive_remainder P hP hPpos ε hε hεP
  obtain ⟨J, Q', hJQ, hQ'Q, hJ, hQ', hJQ', hJmass, _, hQ'pos⟩ :=
    exists_piece_and_positive_remainder Q hQ hQpos ε hε hεQ
  have hRJ : Disjoint R J := hRQ.mono_right hJQ
  have hJE : Disjoint J E := hQE.mono_left hJQ
  have hKE : Disjoint K E := hPE.mono_left hKP
  have hgapData := hW.strict_gap_structure hd hgap
  have hWmom : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      (if G p.1 p.2 = true then 1 else 0) ∧ W.moment CappedColor.charge p = Y p.1 p.2 := by
    filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m hgapData.strict_support,
      PhysicalRepresentative.charge_ae_eq W m hgapData.strict_support] with p hg hy
    exact ⟨hg, hy.symm⟩
  have hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → G p.1 p.2 = false := by
    filter_upwards [S.neutral_atom_physical_adjacency r hW hd hgap hN] with p hp hx hy
    apply Bool.eq_false_iff.mpr
    intro he
    exact (hp hx).mp he hy
  have hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → Y p.1 p.2 ≤ 0 := by
    filter_upwards [S.zero_body_ae_charge_nonpositive r hzero,
      PhysicalRepresentative.charge_ae_eq W m hgapData.strict_support] with p hp he hx hy
    change PhysicalRepresentative.charge W m p.1 p.2 ≤ 0
    rw [he]
    exact hp hx hy
  have hstar : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ E → Y p.1 p.2 = s p.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      Measure.quasiMeasurePreserving_snd.ae hseq] with p hp he hx hy
    exact (hp hx).trans (he hy).symm
  have hQr : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Q → p.2 ∈ E → G p.1 p.2 = false := by
    filter_upwards [S.ae_root_adjacency u hW hd hgap] with p hp hx hy
    apply Bool.eq_false_iff.mpr
    intro he
    exact hEU hy ((hp hx).mp he)
  have hPr : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ E →
      G p.1 p.2 = true ∧ Y p.1 p.2 = -s p.2 ∧ s p.2 + m < 0 := by
    filter_upwards [S.ae_root_adjacency a hW hd hgap,
      S.ae_saturated_head_charge_cancel_of_zero_body r a hW hd hgap hN hpair hzero,
      hWmom, hgapData.strict_support, Measure.quasiMeasurePreserving_snd.ae hseq]
      with p hp hc hm hsupport he hx hy
    have hG : G p.1 p.2 = true := (hp hx).mpr (hEA hy)
    have hGold : adjacencyKernel W p.1 p.2 = 1 := by
      change W.moment CappedColor.adjacency p = 1
      simpa only [hG, ite_true] using hm.1
    have hcan := hc hx (S.row_ne_atom_of_mem_diffuse p.2 (hED hy) r) hGold
    have hYold : chargeKernel W p.1 p.2 = Y p.1 p.2 := hm.2
    have hY : Y p.1 p.2 = -s p.2 := by
      rw [hYold, ← he hy] at hcan
      linarith
    refine ⟨hG, hY, ?_⟩
    have hpos : 0 < shiftedMoment W m p := by
      by_contra hn
      rw [ite_eq_right hn] at hsupport
      change W.moment CappedColor.adjacency p = 1 at hGold
      linarith
    rw [shiftedMoment_eq] at hpos
    change W.moment CappedColor.adjacency p = 1 at hGold
    rw [hGold, hm.2, hY] at hpos
    linarith
  have hsStrict : ∀ᵐ x ∂μ.restrict E, s x + m < 0 := by
    obtain ⟨x, hx, hr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hPpos.ne'
      (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hPr))
    filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem hE] with y hy hyE
    exact (hy hx hyE).2.2
  have hJrect : ∀ᵐ p ∂μ.prod μ, FiniteArity.extensionPair J E p.1 p.2 → G p.1 p.2 = false := by
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hQr
    filter_upwards [hQr, hswap] with p hp hq hrect
    rcases hrect with h | h
    · exact hp (hJQ h.1) h.2
    · dsimp only [G]
      rw [PhysicalRepresentative.adjacency_symm]
      exact hq (hJQ h.1) h.2
  have hKrect : ∀ᵐ p ∂μ.prod μ, FiniteArity.extensionPair K E p.1 p.2 →
      G p.1 p.2 = true ∧ Y p.1 p.2 = -(E.indicator s p.1 + E.indicator s p.2) := by
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hPr
    filter_upwards [hPr, hswap] with p hp hq hrect
    rcases hrect with h | h
    · have hxE : p.1 ∉ E := fun hx => Set.disjoint_left.mp hKE h.1 hx
      obtain ⟨hg, hy, _⟩ := hp (hKP h.1) h.2
      exact ⟨hg, by simpa only [indicator_of_notMem hxE, indicator_of_mem h.2, zero_add] using hy⟩
    · have hyE : p.2 ∉ E := fun hy => Set.disjoint_left.mp hKE h.1 hy
      obtain ⟨hg, hy, _⟩ := hq (hKP h.1) h.2
      constructor
      · dsimp only [G]
        rw [PhysicalRepresentative.adjacency_symm]
        exact hg
      · dsimp only [Y]
        rw [PhysicalRepresentative.charge_symm]
        simpa only [Y, Prod.swap, indicator_of_mem h.2, indicator_of_notMem hyE, add_zero] using hy
  obtain ⟨V, hV, hdV, hcV, hVrows⟩ := NeighborhoodExchange.exists_neutral_model W
    G (PhysicalRepresentative.measurable_adjacency W m) (PhysicalRepresentative.adjacency_symm W m)
    Y (PhysicalRepresentative.measurable_charge W m) (PhysicalRepresentative.charge_symm W m)
    (PhysicalRepresentative.charge_mem_Icc W m) (PhysicalRepresentative.charge_zero_of_nonedge W m)
    hWmom s hs hsbox R J E K hJ hE hK hRJ hRE hJE hKE (hJmass.trans hKmass.symm)
    hroot hbody hstar hJrect hKrect
    (PhysicalRepresentative.full_feasible W hW.full m hgapData.strict_support hW.deterministic)
  have hgNe := S.degree_ne_of_missing_fibers a u hau hW hd hgap
    (S.ae_saturated_head_atom_adjacency_zero_of_zero_body r a u hru hW hd hgap hN hpair hzero)
  have hopt : objective V = FractionalGraph.densityLimit (density V) := by
    rw [hcV, hdV, hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hPU : ∀ᵐ x ∂μ.restrict P',
      (∫ y, adjacencyKernel V x y ∂μ) = wholeRowDegree a.val ∧
      (∫ y, chargeKernel V x y ∂μ) = 2 * (c - m * d) + m * wholeRowDegree a.val := by
    filter_upwards [ae_restrict_of_ae hVrows,
      ae_mono (Measure.restrict_mono hP'P le_rfl) (S.ae_fiber_moment_rows a hW),
      ae_restrict_mem hP'] with x hv ho hx
    have hxK : x ∉ K := fun hk => Set.disjoint_left.mp hKP' hk hx
    have hxJ : x ∉ J := fun hj => Set.disjoint_left.mp hPQ (hP'P hx) (hJQ hj)
    simpa only [indicator_of_notMem hxK, indicator_of_notMem hxJ, sub_self, zero_mul, add_zero, sub_zero, ho.1, ho.2] using hv
  have hQU : ∀ᵐ x ∂μ.restrict Q',
      (∫ y, adjacencyKernel V x y ∂μ) = wholeRowDegree u.val ∧
      (∫ y, chargeKernel V x y ∂μ) = 2 * (c - m * d) + m * wholeRowDegree u.val := by
    filter_upwards [ae_restrict_of_ae hVrows,
      ae_mono (Measure.restrict_mono hQ'Q le_rfl) (S.ae_fiber_moment_rows u hW),
      ae_restrict_mem hQ'] with x hv ho hx
    have hxJ : x ∉ J := fun hj => Set.disjoint_left.mp hJQ' hj hx
    have hxK : x ∉ K := fun hk => Set.disjoint_left.mp hPQ (hKP hk) (hQ'Q hx)
    simpa only [indicator_of_notMem hxK, indicator_of_notMem hxJ, sub_self, zero_mul, add_zero, sub_zero, ho.1, ho.2] using hv
  have hVstat := full_stationary_of_two_retained_degree_values V hV hopt P' Q' hP'pos hQ'pos
    (wholeRowDegree a.val) (wholeRowDegree u.val) m (2 * (c - m * d)) hgNe hPU hQU
  have hVG : Integrable (fun p : Ω × Ω => adjacencyKernel V p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (adjacencyKernel_measurable V) 1 (adjacencyKernel_bound V)
  have hVY : Integrable (fun p : Ω × Ω => chargeKernel V p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (chargeKernel_measurable V) 3 (chargeKernel_bound V)
  have hKold : ∀ᵐ x ∂μ.restrict K,
      (∫ y, adjacencyKernel W x y ∂μ) = wholeRowDegree a.val ∧
      (∫ y, chargeKernel W x y ∂μ) = 2 * (c - m * d) + m * wholeRowDegree a.val :=
    ae_mono (Measure.restrict_mono hKP le_rfl) (S.ae_fiber_moment_rows a hW)
  obtain ⟨x, hxK, hxStat, hxRows, hxOld, hxG, hxY⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hKpos.ne'
    ((ae_restrict_of_ae hVstat).and ((ae_restrict_of_ae hVrows).and
      (hKold.and ((ae_restrict_of_ae hVG.prod_right_ae).and (ae_restrict_of_ae hVY.prod_right_ae)))))
  have hxJ : x ∉ J := fun hj => Set.disjoint_left.mp hPQ (hKP hxK) (hJQ hj)
  simp only [indicator_of_notMem hxJ, indicator_of_mem hxK] at hxRows
  have hMeq : (fun y => shiftedKernel V m x y) =
      fun y => chargeKernel V x y - m * adjacencyKernel V x y := by
    funext y
    exact shiftedMoment_eq V m (x, y)
  rw [hMeq, integral_sub hxY (hxG.const_mul m), integral_const_mul, hxRows.1, hxRows.2,
    hxOld.1, hxOld.2] at hxStat
  have heq : (∫ y in E, s y ∂μ) + m * μ.real E = 0 := by nlinarith
  have hsint : Integrable s μ := Integrable.of_bound hs.aestronglyMeasurable 1
    (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hsbox x).1]
      exact (hsbox x).2))
  have hfint : Integrable (fun x => -(s x + m)) (μ.restrict E) :=
    (hsint.integrableOn.add (integrable_const m)).neg
  have hfnonneg : ∀ᵐ x ∂μ.restrict E, 0 ≤ -(s x + m) := hsStrict.mono (fun _ h => by linarith)
  have hfzero : (∫ x in E, -(s x + m) ∂μ) = 0 := by
    rw [integral_neg, integral_add hsint.integrableOn (integrable_const m),
      setIntegral_const, smul_eq_mul]
    nlinarith [heq]
  have hfae := (integral_eq_zero_iff_of_nonneg_ae hfnonneg hfint).mp hfzero
  obtain ⟨y, _, hy, hy0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hEpos.ne' (hsStrict.and hfae)
  change -(s y + m) = 0 at hy0
  linarith
theorem measure_diffuse_saturated_neighbor_gap_eq_zero
    (S : SelectedHighLowStructure W m) (r a u : S.I) (hru : r ≠ u) (hau : a ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    μ {x | x ∈ S.D ∧ x ∈ S.rootNeighborhood a ∧ x ∉ S.rootNeighborhood u} = 0 := by
  by_contra hn
  let E := {x | x ∈ S.D ∧ x ∈ S.rootNeighborhood a ∧ x ∉ S.rootNeighborhood u}
  have hE : MeasurableSet E := S.hD.inter
    ((S.measurableSet_rootNeighborhood a).inter (S.measurableSet_rootNeighborhood u).compl)
  exact S.no_positive_exchange_region r a u hru hau hW hd hgap hN hpair hzero E hE
    (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2) (pos_iff_ne_zero.mpr hn)
theorem ae_atom_sees_diffuse_saturated_neighbors_of_zero_body
    (S : SelectedHighLowStructure W m) (r a u : S.I) (hru : r ≠ u) (hau : a ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → p.2 ∈ S.D → p.2 ∈ S.rootNeighborhood a →
      adjacencyKernel W p.1 p.2 = 1 := by
  have hnull := S.measure_diffuse_saturated_neighbor_gap_eq_zero r a u hru hau hW hd hgap hN hpair hzero
  have hgood : ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.rootNeighborhood a → x ∈ S.rootNeighborhood u := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hnull] with x hx hD hA
    by_contra hU
    exact hx ⟨hD, hA, hU⟩
  filter_upwards [S.ae_root_adjacency u hW hd hgap,
    Measure.quasiMeasurePreserving_snd.ae hgood,
    PhysicalRepresentative.adjacency_moment_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support]
    with p hu hg hm hpU hpD hpA
  have he := (hu hpU).mpr (hg hpD hpA)
  change W.moment CappedColor.adjacency p = 1
  simpa only [he, ite_true] using hm
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredTopology
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
private theorem ae_atom_outside_saturated_neighborhood
    (S : SelectedHighLowStructure W m) (r a u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ x ∂μ, S.ρ x = u.val → x ∉ S.rootNeighborhood a := by
  have hblock := S.ae_saturated_head_atom_adjacency_zero_of_zero_body
    r a u hru hW hd hgap hN hpair hzero
  have hn := S.ae_rootNeighborhood_on_constant_block a u hW hd hgap false
    (by simpa using hblock)
  simpa using hn
theorem ae_exterior_atoms_adjacent_of_zero_body
    (S : SelectedHighLowStructure W m) (r a u v : S.I)
    (hru : r ≠ u) (hau : a ≠ u) (hrv : r ≠ v) (hav : a ≠ v) (huv : u ≠ v)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → S.ρ p.2 = v.val →
      adjacencyKernel W p.1 p.2 = 1 := by
  have hu := S.ae_atom_outside_saturated_neighborhood r a u hru hW hd hgap hN hpair hzero
  have hv := S.ae_atom_outside_saturated_neighborhood r a v hrv hW hd hgap hN hpair hzero
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae hv,
    S.ae_missing_neighborhood_complete_mod_rows a hW hd hgap] with p hx hy hc hxU hyV
  apply hc
  · exact fun he => hau (Subtype.ext (he.symm.trans hxU))
  · exact fun he => hav (Subtype.ext (he.symm.trans hyV))
  · exact hx hxU
  · exact hy hyV
  · exact fun he => huv (Subtype.ext (hxU.symm.trans (he.trans hyV)))
theorem ae_exterior_atom_sees_diffuse_of_zero_body
    (S : SelectedHighLowStructure W m) (r a u : S.I) (hru : r ≠ u) (hau : a ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → p.2 ∈ S.D →
      adjacencyKernel W p.1 p.2 = 1 := by
  have hu := S.ae_atom_outside_saturated_neighborhood r a u hru hW hd hgap hN hpair hzero
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    S.ae_missing_neighborhood_complete_mod_rows a hW hd hgap,
    S.ae_atom_sees_diffuse_saturated_neighbors_of_zero_body
      r a u hru hau hW hd hgap hN hpair hzero] with p hx hc he hxU hyD
  by_cases hyA : p.2 ∈ S.rootNeighborhood a
  · exact he hxU hyD hyA
  · apply hc
    · exact fun hf => hau (Subtype.ext (hf.symm.trans hxU))
    · exact S.row_ne_atom_of_mem_diffuse p.2 hyD a
    · exact hx hxU
    · exact hyA
    · exact fun hf => S.row_ne_atom_of_mem_diffuse p.2 hyD u (hf.symm.trans hxU)
theorem ae_all_exterior_adjacency_of_zero_body
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, ∀ u : S.I, r ≠ u → a ≠ u → S.ρ p.1 = u.val →
      (p.2 ∈ S.D → adjacencyKernel W p.1 p.2 = 1) ∧
      (∀ v : S.I, r ≠ v → a ≠ v → u ≠ v → S.ρ p.2 = v.val →
        adjacencyKernel W p.1 p.2 = 1) := by
  let : Countable S.I := S.hI.to_subtype
  apply ae_all_iff.mpr
  intro u
  by_cases hru : r = u
  · exact Filter.Eventually.of_forall (by simp [hru])
  by_cases hau : a = u
  · exact Filter.Eventually.of_forall (by simp [hau])
  have hblocks : ∀ᵐ p ∂μ.prod μ, ∀ v : S.I, r ≠ v → a ≠ v → u ≠ v →
      S.ρ p.1 = u.val → S.ρ p.2 = v.val → adjacencyKernel W p.1 p.2 = 1 := by
    apply ae_all_iff.mpr
    intro v
    by_cases hrv : r = v
    · exact Filter.Eventually.of_forall (by simp [hrv])
    by_cases hav : a = v
    · exact Filter.Eventually.of_forall (by simp [hav])
    by_cases huv : u = v
    · exact Filter.Eventually.of_forall (by simp [huv])
    exact (S.ae_exterior_atoms_adjacent_of_zero_body r a u v hru hau hrv hav huv
      hW hd hgap hN hpair hzero).mono (fun _ h _ _ _ => h)
  filter_upwards [hblocks,
    S.ae_exterior_atom_sees_diffuse_of_zero_body r a u hru hau hW hd hgap hN hpair hzero]
    with p hb hdif _ _ hu
  exact ⟨hdif hu, fun v hrv hav huv hv => hb v hrv hav huv hu hv⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedZeroBodyUniversal
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_root_universal_of_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔ S.ρ p.2 ≠ r.val) := by
  filter_upwards [S.ae_root_charge r hW hd hgap, S.ae_root_adjacency r hW hd hgap,
    Measure.quasiMeasurePreserving_snd.ae
      (S.ae_rootChargeRow_pos_of_zero_body r hW hd hgap hzero)] with p hy ha hs hx
  constructor
  · exact fun he => ((ha hx).mp he).1
  · intro hne
    by_contra hn
    have hz := PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2
      (Bool.eq_false_iff.mpr hn)
    have hp := hs hne
    rw [← hy hx, hz] at hp
    exact (lt_irrefl 0) hp
theorem root_neutral_of_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N := by
  have hnone : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → p ∉ actualZeroRelation W m S.ρ := by
    filter_upwards [S.ae_root_universal_of_zero_body r hW hd hgap hzero,
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support,
      (hW.strict_gap_structure hd hgap).strict_support] with p hu hg hs hx hz
    have hne : S.ρ p.2 ≠ r.val := fun he => hz.2 (hx.trans he.symm)
    have ha := (hu hx).mpr hne
    have hG : W.moment CappedColor.adjacency p = 1 := by simpa [ha] using hg
    have hM : shiftedMoment W m p = 0 := hz.1
    rw [hM] at hs
    norm_num [hG] at hs
  have hboth : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      p ∉ actualZeroRelation W m S.ρ ∧ p.swap ∉ actualZeroRelation W m S.ρ := by
    filter_upwards [hnone, actualZeroRelation_symm W m S.ρ] with p hn hs hx
    exact ⟨hn hx, fun he => hn hx (hs.mpr he)⟩
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hboth),
    ae_restrict_mem (S.hfibers r.val r.property).1] with x hx hr
  let Z := actualZeroRelation W m S.ρ
  let g := fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x
  have hright : OrderedZeroRelation.rightNeighborMass μ Z g x = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hx] with y hy
    exact fun he => (hy hr).1 he.1
  have hleft : OrderedZeroRelation.leftNeighborMass μ Z g x = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hx] with y hy
    exact fun he => (hy hr).2 he.1
  rw [S.hN]
  change x ∉ OrderedZeroRelation.highClass μ Z g ∪ OrderedZeroRelation.lowClass μ Z g
  simp only [OrderedZeroRelation.highClass, OrderedZeroRelation.lowClass,
    OrderedZeroRelation.leftSide, OrderedZeroRelation.rightSide, mem_union,
    Set.mem_sdiff, mem_ofPred_eq, hright, hleft, lt_irrefl, false_and, or_self, not_false_eq_true]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_rooted_primal_of_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∃ P : S.UniversalPhysicalPrimal r c,
      (∀ n, ∀ᵐ v ∂P.laws n, ∃! i, S.ρ (v i) = r.val) ∧
      ∀ n, PhysicalRootReplacement.noRootLaw (P.laws n) {x | S.ρ x = r.val} = 0 := by
  exact S.exists_zero_body_rooted_primal r hW hd hgap
    (S.root_neutral_of_zero_body r hW hd hgap hzero) hzero
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredPartition
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredLabel (S : SelectedHighLowStructure W m) (a : S.I) (x : Ω) : S.I ⊕ Bool :=
  if h : S.ρ x ∈ S.I then Sum.inl ⟨S.ρ x, h⟩
  else Sum.inr (decide (x ∈ S.rootNeighborhood a))
def coveredGraph (S : SelectedHighLowStructure W m) (r a : S.I) :
    S.I ⊕ Bool → S.I ⊕ Bool → Bool
  | Sum.inl u, Sum.inl v => decide (u ≠ v ∧ (u ≠ a ∨ v = r) ∧ (v ≠ a ∨ u = r))
  | Sum.inl u, Sum.inr b => decide (u ≠ a ∨ b = true)
  | Sum.inr b, Sum.inl u => decide (u ≠ a ∨ b = true)
  | Sum.inr _, Sum.inr _ => true
theorem coveredGraph_symm (S : SelectedHighLowStructure W m) (r a : S.I)
    (i j : S.I ⊕ Bool) : S.coveredGraph r a i j = S.coveredGraph r a j i := by
  cases i with
  | inl u =>
    cases j with
    | inl v => simp only [coveredGraph]; congr 1; exact propext (by simp only [ne_comm, and_comm])
    | inr b => rfl
  | inr b => cases j <;> rfl
theorem coveredLabel_eq_inl_iff (S : SelectedHighLowStructure W m) (a u : S.I) (x : Ω) :
    S.coveredLabel a x = Sum.inl u ↔ S.ρ x = u.val := by
  by_cases hx : S.ρ x ∈ S.I
  · simp only [coveredLabel, hx, ↓reduceDIte, Sum.inl.injEq, Subtype.ext_iff]
  · simp only [coveredLabel, hx, ↓reduceDIte, reduceCtorEq, false_iff]
    exact fun he => hx (he.symm ▸ u.property)
theorem coveredLabel_eq_inr_iff (S : SelectedHighLowStructure W m) (a : S.I)
    (x : Ω) (b : Bool) : S.coveredLabel a x = Sum.inr b ↔
      x ∈ S.D ∧ decide (x ∈ S.rootNeighborhood a) = b := by
  have hD : x ∈ S.D ↔ S.ρ x ∉ S.I := by
    rw [S.hDeq]
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h hi; exact h ⟨S.ρ x, hi, rfl⟩
    · rintro h ⟨u, hu, he⟩; exact h (he ▸ hu)
  by_cases hx : S.ρ x ∈ S.I <;> simp [coveredLabel, hx, hD]
theorem coveredLabel_fiber_inl (S : SelectedHighLowStructure W m) (a u : S.I) :
    (S.coveredLabel a) ⁻¹' {Sum.inl u} = {x | S.ρ x = u.val} := by
  ext x
  exact S.coveredLabel_eq_inl_iff a u x
theorem coveredLabel_fiber_true (S : SelectedHighLowStructure W m) (a : S.I) :
    (S.coveredLabel a) ⁻¹' {Sum.inr true} = S.D ∩ S.rootNeighborhood a := by
  ext x
  simpa only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_inter_iff] using
    S.coveredLabel_eq_inr_iff a x true
theorem coveredLabel_fiber_false (S : SelectedHighLowStructure W m) (a : S.I) :
    (S.coveredLabel a) ⁻¹' {Sum.inr false} = S.D \ S.rootNeighborhood a := by
  ext x
  simpa only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, Set.mem_sdiff] using
    S.coveredLabel_eq_inr_iff a x false
theorem measurable_coveredLabel (S : SelectedHighLowStructure W m) (a : S.I) :
    @Measurable Ω (S.I ⊕ Bool) _ ⊤ (S.coveredLabel a) := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  let s := {x | S.ρ x ∈ S.I}
  have hs : MeasurableSet s := S.hρ.measurable S.hI.measurableSet
  have hr : Measurable (fun x : s => (Sum.inl (⟨S.ρ x, x.property⟩ : S.I) : S.I ⊕ Bool)) :=
    (measurable_of_countable (Sum.inl : S.I → S.I ⊕ Bool)).comp
      ((S.hρ.measurable.comp measurable_subtype_coe).subtype_mk)
  have hb : Measurable (fun x : Ω => decide (x ∈ S.rootNeighborhood a)) :=
    measurable_to_bool (by
      convert S.measurableSet_rootNeighborhood a using 1
      ext x
      simp)
  have hd : Measurable (fun x : (sᶜ : Set Ω) =>
      (Sum.inr (decide ((x : Ω) ∈ S.rootNeighborhood a)) : S.I ⊕ Bool)) :=
    (measurable_of_countable (Sum.inr : Bool → S.I ⊕ Bool)).comp (hb.comp measurable_subtype_coe)
  convert hr.dite hd hs using 1
  funext x
  by_cases hx : S.ρ x ∈ S.I <;> simp [coveredLabel, s, hx]
theorem coveredLabel_fibers_positive (S : SelectedHighLowStructure W m) (a : S.I)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (i : S.I ⊕ Bool) :
    0 < μ ((S.coveredLabel a) ⁻¹' {i}) := by
  cases i with
  | inl u => rw [S.coveredLabel_fiber_inl]; exact (S.hfibers u.val u.property).2.1
  | inr b =>
    cases b
    · rwa [S.coveredLabel_fiber_false]
    · rwa [S.coveredLabel_fiber_true]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ae_covered_atom_blocks (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, ∀ u v : S.I, S.ρ p.1 = u.val → S.ρ p.2 = v.val →
      adjacencyKernel W p.1 p.2 =
        if S.coveredGraph r a (Sum.inl u) (Sum.inl v) = true then 1 else 0 := by
  let : Countable S.I := S.hI.to_subtype
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hN := S.root_neutral_of_zero_body r hW hd hgap hzero
  have hsame := HalfGraphMultipartite.ae_sameAtom_adjacency_zero
    (adjacencyKernel W) S.ρ S.hρ.measurable S.I S.hI
    (fun u hu => (S.hfibers u hu).2.2.1)
  have hroot : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      adjacencyKernel W p.1 p.2 = 1 := by
    filter_upwards [S.ae_root_universal_of_zero_body r hW hd hgap hzero,
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support] with p hr hg hx hy
    simpa [adjacencyKernel, (hr hx).mpr hy] using hg
  have hroots := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hroot
  apply ae_all_iff.mpr
  intro u
  apply ae_all_iff.mpr
  intro v
  by_cases huv : u = v
  · filter_upwards [hsame] with p hp hx hy
    have hz := hp ⟨u.val, u.property, hx, huv ▸ hy⟩
    simpa [coveredGraph, huv] using hz
  by_cases hur : u = r
  · filter_upwards [hroot] with p hp hx hy
    have hn : S.ρ p.2 ≠ r.val := fun he => huv (hur.trans (Subtype.ext (he.symm.trans hy)))
    have he := hp (hx.trans (congrArg Subtype.val hur)) hn
    simpa [coveredGraph, hur, hpair.1, Ne.symm hpair.1, show r ≠ v from hur ▸ huv] using he
  by_cases hvr : v = r
  · filter_upwards [hroots, adjacencyKernel_symm W] with p hp hs hx hy
    have hn : S.ρ p.1 ≠ r.val := fun he => hur (Subtype.ext (hx.symm.trans he))
    have he := hs.trans (hp (hy.trans (congrArg Subtype.val hvr)) hn)
    simpa [coveredGraph, hvr, hpair.1, Ne.symm hpair.1, hur] using he
  by_cases hua : u = a
  · have hz := S.ae_saturated_head_atom_adjacency_zero_of_zero_body
      r a v (Ne.symm hvr) hW hd hgap hN hpair hzero
    filter_upwards [hz] with p hp hx hy
    have he := hp (hx.trans (congrArg Subtype.val hua)) hy
    simpa [coveredGraph, hua, hvr] using he
  by_cases hva : v = a
  · have hz := S.ae_saturated_head_atom_adjacency_zero_of_zero_body
      r a u (Ne.symm hur) hW hd hgap hN hpair hzero
    have hzs := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hz
    filter_upwards [hzs, adjacencyKernel_symm W] with p hp hs hx hy
    have he := hs.trans (hp (hy.trans (congrArg Subtype.val hva)) hx)
    simpa [coveredGraph, hva, hur] using he
  filter_upwards [S.ae_exterior_atoms_adjacent_of_zero_body r a u v
    (Ne.symm hur) (Ne.symm hua) (Ne.symm hvr) (Ne.symm hva) huv hW hd hgap hN hpair hzero]
    with p hp hx hy
  simpa [coveredGraph, huv, hua, hva] using hp hx hy
theorem ae_covered_atom_diffuse_blocks (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, ∀ u : S.I, S.ρ p.1 = u.val → p.2 ∈ S.D →
      adjacencyKernel W p.1 p.2 = if u ≠ a ∨ p.2 ∈ S.rootNeighborhood a then 1 else 0 := by
  let : Countable S.I := S.hI.to_subtype
  have hN := S.root_neutral_of_zero_body r hW hd hgap hzero
  apply ae_all_iff.mpr
  intro u
  by_cases hua : u = a
  · filter_upwards [S.ae_original_root_adjacency a hW hd hgap] with p hp hx _
    simpa [hua] using hp (hx.trans (congrArg Subtype.val hua))
  by_cases hur : u = r
  · filter_upwards [S.ae_root_universal_of_zero_body r hW hd hgap hzero,
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support] with p hp hg hx hy
    have he := (hp (hx.trans (congrArg Subtype.val hur))).mpr
      (S.row_ne_atom_of_mem_diffuse p.2 hy r)
    simpa [adjacencyKernel, hua, he] using hg
  filter_upwards [S.ae_exterior_atom_sees_diffuse_of_zero_body
    r a u (Ne.symm hur) (Ne.symm hua) hW hd hgap hN hpair hzero] with p hp hx hy
  simpa [hua] using hp hx hy
theorem ae_covered_graph (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, adjacencyKernel W p.1 p.2 =
      if S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) = true then 1 else 0 := by
  have had := S.ae_covered_atom_diffuse_blocks r a hW hd hgap hpair hzero
  have hda := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae had
  filter_upwards [S.ae_covered_atom_blocks r a hW hd hgap hpair hzero,
    had, hda, S.hDcomplete, adjacencyKernel_symm W] with p haa had hda hdd hsym
  generalize hqx : S.coveredLabel a p.1 = i
  generalize hqy : S.coveredLabel a p.2 = j
  cases i with
  | inl u =>
    have hx := (S.coveredLabel_eq_inl_iff a u p.1).mp hqx
    cases j with
    | inl v => exact haa u v hx ((S.coveredLabel_eq_inl_iff a v p.2).mp hqy)
    | inr b =>
      obtain ⟨hy, hb⟩ := (S.coveredLabel_eq_inr_iff a p.2 b).mp hqy
      have he := had u hx hy
      simpa only [coveredGraph, decide_eq_true_eq, ← hb, decide_eq_true_eq, Prod.swap] using he
  | inr b =>
    obtain ⟨hx, hb⟩ := (S.coveredLabel_eq_inr_iff a p.1 b).mp hqx
    cases j with
    | inl v =>
      have hy := (S.coveredLabel_eq_inl_iff a v p.2).mp hqy
      have he := hsym.trans (hda v hy hx)
      simpa only [coveredGraph, decide_eq_true_eq, ← hb, decide_eq_true_eq, Prod.swap] using he
    | inr e =>
      have hy := ((S.coveredLabel_eq_inr_iff a p.2 e).mp hqy).1
      simpa only [coveredGraph, ↓reduceIte, adjacencyKernel] using hdd hx hy
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredTwoExteriorBlocks
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Classical
namespace Erdos1017.CoveredTwoExterior
open VertexClassification
def blockAdjacency : Fin 5 → Fin 5 → Bool :=
  ![![false, true, false, false, false], ![true, false, true, true, true],
    ![false, true, false, true, true], ![false, true, true, false, true],
    ![false, true, true, true, true]]
def blockCharge (x : Coefficients) : Fin 5 → Fin 5 → ℝ :=
  ![![0, 1, 0, 0, 0], ![1, 0, x 0, x 1, x 2],
    ![0, x 0, 0, -x 3, -x 4], ![0, x 1, -x 3, 0, -x 5],
    ![0, x 2, -x 4, -x 5, -x 6]]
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
      a * b + b * r * x 0 + b * s * x 1 + b * l * x 2 - r * s * x 3 -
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
      a * b + b * r * x 0 + b * s * x 1 + b * l * x 2 - r * s * x 3 -
        r * l * x 4 - s * l * x 5 - x 6 * l * (l - 1) / 2 := by
  rw [blockCharge_eq_repeated_zero, repeated_tupleCharge_eq_counts]
  simp
private theorem repeated_clique_counts {n : ℕ} (v : Fin n → Fin 5)
    (hv : FiniteArity.TupleClique (repeatedAdjacency 2) v) :
    PhysicalPrimal.labelCount v 0 ≤ 1 ∧ PhysicalPrimal.labelCount v 1 ≤ 1 ∧
      PhysicalPrimal.labelCount v 3 ≤ 1 ∧
      (PhysicalPrimal.labelCount v 0 = 1 →
        PhysicalPrimal.labelCount v 2 = 0 ∧ PhysicalPrimal.labelCount v 3 = 0 ∧
          PhysicalPrimal.labelCount v 4 = 0) := by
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
  have hnot (a : Fin 5) (ha : a = 2 ∨ a = 3 ∨ a = 4) (j : Fin n) : v j ≠ a := by
    intro hj
    have hij : i ≠ j := by
      intro h
      rcases ha with rfl | rfl | rfl <;> simp [h, hj] at hi
    have h := hv i j hij
    rcases ha with rfl | rfl | rfl <;>
      simp [hi, hj, repeatedAdjacency, blockAdjacency] at h
  exact ⟨by simp [PhysicalPrimal.labelCount, hnot 2 (Or.inl rfl)],
    by simp [PhysicalPrimal.labelCount, hnot 3 (Or.inr (Or.inl rfl))],
    by simp [PhysicalPrimal.labelCount, hnot 4 (Or.inr (Or.inr rfl))]⟩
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
  · obtain ⟨hr, hs, hl⟩ := hA ha
    rw [ha, hr, hs, hl]
    have hb' : (PhysicalPrimal.labelCount v 1 : ℝ) ≤ 1 := by exact_mod_cast hb
    simpa only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, sub_zero, one_mul, add_zero, zero_div] using hb'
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
  · obtain ⟨hr, hs, hl⟩ := hA ha
    rw [ha, hr, hs, hl]
    have hb' : (PhysicalPrimal.labelCount v 1 : ℝ) ≤ 1 := by exact_mod_cast hb
    simpa only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, sub_zero, one_mul, add_zero, zero_div] using hb'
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
end Erdos1017.CoveredTwoExterior
end
end
-- SelectedCoveredTwoExteriorPartition
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredTwoBoundaryCode (S : SelectedHighLowStructure W m) (r a z1 : S.I) : S.I ⊕ Bool → Fin 5
  | Sum.inl u => if u = a then 0 else if u = r then 1 else if u = z1 then 2 else 3
  | Sum.inr _ => 4
def coveredTwoBoundaryLabel (S : SelectedHighLowStructure W m) (r a z1 : S.I) (x : Ω) : Fin 5 :=
  S.coveredTwoBoundaryCode r a z1 (S.coveredLabel a x)
def coveredTwoBoundaryIndex (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I) :
    Fin 5 → S.I ⊕ Bool := ![Sum.inl a, Sum.inl r, Sum.inl z1, Sum.inl z2, Sum.inr false]
theorem measurable_coveredTwoBoundaryLabel (S : SelectedHighLowStructure W m) (r a z1 : S.I) :
    Measurable (S.coveredTwoBoundaryLabel r a z1) := by
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  exact (measurable_of_countable (S.coveredTwoBoundaryCode r a z1)).comp
    (S.measurable_coveredLabel a)
theorem coveredTwoBoundaryLabel_fibers (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    (hra : r ≠ a) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a)
    (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    (S.coveredTwoBoundaryLabel r a z1 ⁻¹' {0}) = {x | S.ρ x = a.val} ∧
    (S.coveredTwoBoundaryLabel r a z1 ⁻¹' {1}) = {x | S.ρ x = r.val} ∧
    (S.coveredTwoBoundaryLabel r a z1 ⁻¹' {2}) = {x | S.ρ x = z1.val} ∧
    (S.coveredTwoBoundaryLabel r a z1 ⁻¹' {3}) = {x | S.ρ x = z2.val} ∧
    (S.coveredTwoBoundaryLabel r a z1 ⁻¹' {4}) = S.D := by
  have hc (i : S.I ⊕ Bool) :
      (S.coveredTwoBoundaryCode r a z1 i = 0 ↔ i = Sum.inl a) ∧
      (S.coveredTwoBoundaryCode r a z1 i = 1 ↔ i = Sum.inl r) ∧
      (S.coveredTwoBoundaryCode r a z1 i = 2 ↔ i = Sum.inl z1) ∧
      (S.coveredTwoBoundaryCode r a z1 i = 3 ↔ i = Sum.inl z2) ∧
      (S.coveredTwoBoundaryCode r a z1 i = 4 ↔ ∃ b, i = Sum.inr b) := by
    cases i with
    | inl u =>
      rcases hatoms u with rfl | rfl | rfl | rfl <;>
        simp [coveredTwoBoundaryCode, hra, hz1r, hz1a, hz2r, hz2a, hz12,
          Ne.symm hra, Ne.symm hz1r, Ne.symm hz1a, Ne.symm hz2r, Ne.symm hz2a, Ne.symm hz12]
    | inr b => simp [coveredTwoBoundaryCode]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    exact (hc (S.coveredLabel a x)).1.trans (S.coveredLabel_eq_inl_iff a a x)
  · ext x
    exact (hc (S.coveredLabel a x)).2.1.trans (S.coveredLabel_eq_inl_iff a r x)
  · ext x
    exact (hc (S.coveredLabel a x)).2.2.1.trans (S.coveredLabel_eq_inl_iff a z1 x)
  · ext x
    exact (hc (S.coveredLabel a x)).2.2.2.1.trans (S.coveredLabel_eq_inl_iff a z2 x)
  · ext x
    change S.coveredTwoBoundaryCode r a z1 (S.coveredLabel a x) = 4 ↔ x ∈ S.D
    rw [(hc (S.coveredLabel a x)).2.2.2.2]
    simp [S.coveredLabel_eq_inr_iff]
theorem coveredTwoBoundaryLabel_fibers_positive (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    (hra : r ≠ a) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a)
    (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2)
    (hD : 0 < μ S.D) (i : Fin 5) : 0 < μ (S.coveredTwoBoundaryLabel r a z1 ⁻¹' {i}) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    S.coveredTwoBoundaryLabel_fibers r a z1 z2 hra hz1r hz1a hz2r hz2a hz12 hatoms
  fin_cases i
  · change 0 < μ (S.coveredTwoBoundaryLabel r a z1 ⁻¹' {0})
    rw [h0]; exact (S.hfibers a.val a.property).2.1
  · change 0 < μ (S.coveredTwoBoundaryLabel r a z1 ⁻¹' {1})
    rw [h1]; exact (S.hfibers r.val r.property).2.1
  · change 0 < μ (S.coveredTwoBoundaryLabel r a z1 ⁻¹' {2})
    rw [h2]; exact (S.hfibers z1.val z1.property).2.1
  · change 0 < μ (S.coveredTwoBoundaryLabel r a z1 ⁻¹' {3})
    rw [h3]; exact (S.hfibers z2.val z2.property).2.1
  · change 0 < μ (S.coveredTwoBoundaryLabel r a z1 ⁻¹' {4})
    rwa [h4]
theorem coveredTwoBoundaryIndex_code (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    (hra : r ≠ a) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a)
    (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2)
    (i : S.I ⊕ Bool) (hi : i ≠ Sum.inr true) :
    S.coveredTwoBoundaryIndex r a z1 z2 (S.coveredTwoBoundaryCode r a z1 i) = i := by
  cases i with
  | inl u =>
    rcases hatoms u with rfl | rfl | rfl | rfl <;>
      simp [coveredTwoBoundaryCode, coveredTwoBoundaryIndex, hra, hz1r, hz1a, hz2r, hz2a,
        Ne.symm hz12]
  | inr b => cases b <;> simp_all [coveredTwoBoundaryCode, coveredTwoBoundaryIndex]
theorem coveredGraph_twoBoundaryIndex (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    (hra : r ≠ a) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a)
    (hz12 : z1 ≠ z2) (i j : Fin 5) :
    S.coveredGraph r a (S.coveredTwoBoundaryIndex r a z1 z2 i)
      (S.coveredTwoBoundaryIndex r a z1 z2 j) =
      CoveredTwoExterior.blockAdjacency i j := by
  fin_cases i <;> fin_cases j <;>
    simp [coveredGraph, coveredTwoBoundaryIndex, CoveredTwoExterior.blockAdjacency,
      hra, hz1r, hz1a, hz2r, hz2a, hz12,
      Ne.symm hra, Ne.symm hz1r, Ne.symm hz1a, Ne.symm hz2r, Ne.symm hz2a, Ne.symm hz12]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ae_covered_two_boundary_graph (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a)
    (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if CoveredTwoExterior.blockAdjacency
        (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2) = true
        then 1 else 0 := by
  have hn : ∀ᵐ x ∂μ, S.coveredLabel a x ≠ Sum.inr true := by
    change ∀ᵐ x ∂μ, x ∉ (S.coveredLabel a ⁻¹' {Sum.inr true})
    apply measure_eq_zero_iff_ae_notMem.mp
    rw [S.coveredLabel_fiber_true]
    exact hR
  filter_upwards [S.ae_covered_graph r a hW hd hgap hpair hzero,
    Measure.quasiMeasurePreserving_fst.ae hn,
    Measure.quasiMeasurePreserving_snd.ae hn] with p hp h1 h2
  have he (x : Ω) (hx : S.coveredLabel a x ≠ Sum.inr true) : S.coveredLabel a x =
      S.coveredTwoBoundaryIndex r a z1 z2 (S.coveredTwoBoundaryLabel r a z1 x) :=
    (S.coveredTwoBoundaryIndex_code r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms _ hx).symm
  rw [he p.1 h1, he p.2 h2, S.coveredGraph_twoBoundaryIndex r a z1 z2 hpair.1
    hz1r hz1a hz2r hz2a hz12] at hp
  exact hp
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- ConditionalCliqueAverages
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.FiniteArity
variable {Ω : Type*} [MeasurableSpace Ω]
theorem measurePreserving_heterogeneous_pair {n : ℕ} (σ : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (σ i)] (i j : Fin n) (hij : i ≠ j) :
    MeasurePreserving (fun v : Fin n → Ω => (v i, v j))
      (Measure.pi σ) ((σ i).prod (σ j)) := by
  have hind : iIndepFun (fun i (v : Fin n → Ω) => v i) (Measure.pi σ) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  rw [(hind.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval σ i).map_eq, (measurePreserving_eval σ j).map_eq]
theorem integral_tupleCharge_heterogeneous {n : ℕ} (σ : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (σ i)] (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B) :
    (∫ v : Fin n → Ω, tupleCharge Y v ∂Measure.pi σ) =
      pairCharge Finset.univ (fun i j => if i = j then 0
        else ∫ p, Y p.1 p.2 ∂(σ i).prod (σ j)) := by
  have hi (i j : Fin n) : Integrable
      (fun v : Fin n → Ω => if i = j then (0 : ℝ) else Y (v i) (v j)) (Measure.pi σ) := by
    by_cases hij : i = j
    · simp only [hij, ite_true]
      exact integrable_const 0
    · simp only [hij, ite_false]
      have hp := measurePreserving_heterogeneous_pair σ i j hij
      exact hp.integrable_comp_of_integrable
        (Integrable.of_bound hY.aestronglyMeasurable B
          (Eventually.of_forall (fun p => hbound p.1 p.2)))
  unfold tupleCharge pairCharge crossSum
  rw [integral_div]
  congr 1
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ite_false]
    have hp := measurePreserving_heterogeneous_pair σ i j hij
    have hYP : Integrable (Function.uncurry Y) ((σ i).prod (σ j)) :=
      Integrable.of_bound hY.aestronglyMeasurable B (Eventually.of_forall (fun p => hbound p.1 p.2))
    have he := integral_map (μ := Measure.pi σ) hp.measurable.aemeasurable
      (f := Function.uncurry Y) (by simpa only [hp.map_eq] using hYP.aestronglyMeasurable)
    rw [hp.map_eq] at he
    exact he.symm
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem heterogeneous_clique_average_le_one {n : ℕ} (σ : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (σ i)] (hσ : ∀ i, σ i ≪ μ)
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hfull : FeasibleOrder μ A Y n)
    (hclique : ∀ i j, i ≠ j → ∀ᵐ p ∂(σ i).prod (σ j), A p.1 p.2 = true) :
    pairCharge Finset.univ (fun i j => if i = j then 0
      else ∫ p, Y p.1 p.2 ∂(σ i).prod (σ j)) ≤ 1 := by
  have hac := DecoratedKernel.pi_fin_absolutelyContinuous n σ (fun _ => μ) hσ
  have hc : ∀ᵐ v ∂Measure.pi σ, TupleClique A v := by
    simp only [TupleClique, ae_all_iff]
    intro i j hij
    exact (measurePreserving_heterogeneous_pair σ i j hij).quasiMeasurePreserving.ae
      (hclique i j hij)
  have ht : ∀ᵐ v ∂Measure.pi σ, tupleCharge Y v ≤ 1 := by
    filter_upwards [hac.ae_le hfull, hc] with v hv hvC
    exact hv hvC
  rw [← integral_tupleCharge_heterogeneous σ Y hY B hbound]
  have hint : Integrable (fun v : Fin n → Ω => tupleCharge Y v) (Measure.pi σ) := by
    unfold tupleCharge pairCharge crossSum
    apply Integrable.div_const
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    by_cases hij : i = j
    · simp only [hij, ite_true]
      exact integrable_const 0
    · simp only [hij, ite_false]
      have hp := measurePreserving_heterogeneous_pair σ i j hij
      exact hp.integrable_comp_of_integrable
        (Integrable.of_bound hY.aestronglyMeasurable B
          (Eventually.of_forall (fun p => hbound p.1 p.2)))
  simpa using integral_mono_ae hint (integrable_const (1 : ℝ)) ht
theorem conditional_clique_average_le_one {n : ℕ} (T : Fin n → Set Ω)
    (hT : ∀ i, MeasurableSet (T i)) (hpos : ∀ i, 0 < μ (T i))
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hfull : FeasibleOrder μ A Y n)
    (hclique : ∀ i j, i ≠ j → ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ T i → p.2 ∈ T j → A p.1 p.2 = true) :
    pairCharge Finset.univ (fun i j => if i = j then 0
      else ∫ p, Y p.1 p.2 ∂(cond μ (T i)).prod (cond μ (T j))) ≤ 1 := by
  let σ := fun i => cond μ (T i)
  let : ∀ i, IsProbabilityMeasure (σ i) := fun i => cond_isProbabilityMeasure (hpos i).ne'
  apply heterogeneous_clique_average_le_one σ (fun _ => cond_absolutelyContinuous)
    A Y hY B hbound hfull
  intro i j hij
  have hac : (σ i).prod (σ j) ≪ μ.prod μ :=
    cond_absolutelyContinuous.prod cond_absolutelyContinuous
  filter_upwards [hac.ae_le (hclique i j hij),
    Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (hT i)),
    Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (hT j))] with p hp hi hj
  exact hp hi hj
theorem conditional_multiplicity_average_le_one
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : κ → Set Ω) (hT : ∀ a, MeasurableSet (T a)) (hpos : ∀ a, 0 < μ (T a))
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (k : κ → ℕ) (hfull : FeasibleOrder μ A Y (∑ a, k a))
    (hself : ∀ a, 2 ≤ k a → ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ T a → p.2 ∈ T a → A p.1 p.2 = true)
    (hcross : ∀ a b, a ≠ b → 0 < k a → 0 < k b → ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ T a → p.2 ∈ T b → A p.1 p.2 = true) :
    multiplicityCharge (fun a b => ∫ p, Y p.1 p.2 ∂(cond μ (T a)).prod (cond μ (T b))) k ≤ 1 := by
  obtain ⟨label, hlabel⟩ := exists_label_with_counts k (∑ a, k a) rfl
  have hcount (i : Fin (∑ a, k a)) : 0 < k (label i) := by
    rw [← hlabel]
    unfold PhysicalPrimal.labelCount
    exact lt_of_lt_of_le (by simp) (Finset.single_le_sum (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i))
  have ht := conditional_clique_average_le_one (fun i => T (label i))
    (fun i => hT (label i)) (fun i => hpos (label i)) A Y hY B hbound hfull
    (fun i j hij => by
      by_cases heq : label i = label j
      · have hrepeat : 2 ≤ k (label i) := by
          rw [← hlabel]
          exact two_le_labelCount_of_eq label i j hij heq
        simpa only [← heq] using hself (label i) hrepeat
      · exact hcross (label i) (label j) heq (hcount i) (hcount j))
  change tupleCharge
    (fun a b => ∫ p, Y p.1 p.2 ∂(cond μ (T a)).prod (cond μ (T b))) label ≤ 1 at ht
  rw [tupleCharge_eq_multiplicityCharge] at ht
  simpa only [funext hlabel] using ht
end Erdos1017.FiniteArity
end
end
-- ConditionalRootedCounts
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.FiniteArity
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
def regionPairCharge {κ : Type*} (Y : Ω → Ω → ℝ) (T : κ → Set Ω) (a b : κ) : ℝ :=
  ∫ p, Y p.1 p.2 ∂(cond μ (T a)).prod (cond μ (T b))
omit [IsProbabilityMeasure μ] in
theorem regionPairCharge_symm {κ : Type*} (Y : Ω → Ω → ℝ)
    (hYsym : ∀ x y, Y x y = Y y x) (T : κ → Set Ω) (a b : κ) :
    regionPairCharge μ Y T a b = regionPairCharge μ Y T b a := by
  unfold regionPairCharge
  rw [← integral_prod_swap (fun p : Ω × Ω => Y p.1 p.2)]
  exact integral_congr_ae (Eventually.of_forall (fun p => hYsym p.2 p.1))
def rootedRegionCoefficients (Y : Ω → Ω → ℝ) (T : Fin 3 → Set Ω) : Fin 5 → ℝ :=
  ![regionPairCharge μ Y T 0 1, regionPairCharge μ Y T 0 2,
    -regionPairCharge μ Y T 1 1, -regionPairCharge μ Y T 2 2,
    -regionPairCharge μ Y T 1 2]
omit [IsProbabilityMeasure μ] in
theorem multiplicityCharge_rooted_regions (Y : Ω → Ω → ℝ)
    (hYsym : ∀ x y, Y x y = Y y x) (T : Fin 3 → Set Ω) (k l : ℕ) :
    multiplicityCharge (regionPairCharge μ Y T) ![1, k, l] =
      rootedRegionCoefficients μ Y T 0 * k + rootedRegionCoefficients μ Y T 1 * l -
      rootedRegionCoefficients μ Y T 2 * k * ((k : ℝ) - 1) / 2 -
      rootedRegionCoefficients μ Y T 3 * l * ((l : ℝ) - 1) / 2 -
      rootedRegionCoefficients μ Y T 4 * k * l := by
  have h10 := regionPairCharge_symm μ Y hYsym T 1 0
  have h20 := regionPairCharge_symm μ Y hYsym T 2 0
  have h21 := regionPairCharge_symm μ Y hYsym T 2 1
  simp [multiplicityCharge, Fin.sum_univ_three, rootedRegionCoefficients, h10, h20, h21]
  ring
theorem rooted_region_count_le_one (T : Fin 3 → Set Ω)
    (hT : ∀ a, MeasurableSet (T a)) (hpos : ∀ a, 0 < μ (T a))
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (hYsym : ∀ x y, Y x y = Y y x)
    (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hfull : ∀ n, FeasibleOrder μ A Y n)
    (hclique : ∀ a b, (a ≠ 0 ∨ b ≠ 0) → ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ T a → p.2 ∈ T b → A p.1 p.2 = true) (k l : ℕ) :
    rootedRegionCoefficients μ Y T 0 * k + rootedRegionCoefficients μ Y T 1 * l -
      rootedRegionCoefficients μ Y T 2 * k * ((k : ℝ) - 1) / 2 -
      rootedRegionCoefficients μ Y T 3 * l * ((l : ℝ) - 1) / 2 -
      rootedRegionCoefficients μ Y T 4 * k * l ≤ 1 := by
  rw [← multiplicityCharge_rooted_regions μ Y hYsym T k l]
  exact conditional_multiplicity_average_le_one T hT hpos A Y hY B hbound ![1, k, l]
    (hfull _) (fun a ha => hclique a a (Or.inl (fun he => by simp [he] at ha)))
    (fun a b hab _ _ => hclique a b (by
      by_cases ha : a = 0
      · exact Or.inr (fun hb => hab (ha.trans hb.symm))
      · exact Or.inl ha))
end Erdos1017.FiniteArity
end
end
