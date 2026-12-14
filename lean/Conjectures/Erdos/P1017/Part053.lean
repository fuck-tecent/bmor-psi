import Conjectures.Erdos.P1017.Part052

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedE2ENull
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_e2_zero_body_two_neighbor
    (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hbenchmark : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
    hdq ▸ LowerE2Scalar.contact_density_mem hq
  obtain ⟨hy, V, hV, hmom, hphysical, _⟩ :=
    S.exists_covered_two_neighbor_entry r a z1 z2 hW hd hgap hpair hzero hE hR
      hz1r hz1a hz2r hz2a hz12 hatoms
  have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → objective T - benchmark (density T) ≤
        objective V - benchmark (density V) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hV.objective_eq, hV.density_eq] using
      hglobal ν T hT
  have hD : 0 < μ S.D := hR.trans_le (measure_mono inter_subset_left)
  exact CoveredTwoExteriorNeighbor.no_e2_five_region hV hd hgap hq hdq hbenchmark hderiv
    hglobalV hphysical
    (S.coveredTwoBoundaryLabel r a z1) (S.measurable_coveredTwoBoundaryLabel r a z1)
    (S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1
      hz1r hz1a hz2r hz2a hz12 hatoms hD)
    (S.coveredTwoBoundaryEntry r a z1) hy hmom
theorem no_e2_zero_body_E_null_of_R_positive
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hbenchmark : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a)) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
    hdq ▸ LowerE2Scalar.contact_density_mem hq
  obtain ⟨_, hell, _, _, hratio, _⟩ :=
    S.e2_atom_contact_guards r hW hq hdq hbenchmark hderiv hgap hglobal
  have hD : 0 < μ S.D := hR.trans_le (measure_mono inter_subset_left)
  by_cases hfirst : ∃ z1 : S.I, z1 ≠ r ∧ z1 ≠ a
  · obtain ⟨z1, hz1r, hz1a⟩ := hfirst
    by_cases hsecond : ∃ z2 : S.I, z2 ≠ r ∧ z2 ≠ a ∧ z2 ≠ z1
    · obtain ⟨z2, hz2r, hz2a, hz21⟩ := hsecond
      have hatoms := S.covered_boundary_atoms_eq_four true r a z1 z2 hW hd hgap hpair
        hzero hD (by simpa using hE) hell.1 hratio
        (Ne.symm hz1r) (Ne.symm hz1a) (Ne.symm hz2r) (Ne.symm hz2a) (Ne.symm hz21)
      exact S.no_e2_zero_body_two_neighbor r a z1 z2 hW hq hdq hbenchmark hderiv hgap hglobal
        hpair hzero hE hR hz1r hz1a hz2r hz2a (Ne.symm hz21) hatoms
    · have hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 := by
        intro u
        by_cases hur : u = r
        · exact Or.inl hur
        by_cases hua : u = a
        · exact Or.inr (Or.inl hua)
        have huz : u = z1 := by
          by_contra hn
          exact hsecond ⟨u, hur, hua, hn⟩
        exact Or.inr (Or.inr huz)
      exact S.not_coveredNeighbor_boundary r a z1 hW hd hgap hpair hzero hE hatoms
  · have hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = r := by
      intro u
      by_cases hur : u = r
      · exact Or.inl hur
      have hua : u = a := by
        by_contra hn
        exact hfirst ⟨u, hur, hn⟩
      exact Or.inr (Or.inl hua)
    exact S.not_coveredNeighbor_boundary r a r hW hd hgap hpair hzero hE hatoms
theorem no_e2_zero_body_E_null
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hbenchmark : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0) : False := by
  by_cases hR : μ (S.D ∩ S.rootNeighborhood a) = 0
  · have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
      hdq ▸ LowerE2Scalar.contact_density_mem hq
    obtain ⟨_, hell, _, _, hratio, _⟩ :=
      S.e2_atom_contact_guards r hW hq hdq hbenchmark hderiv hgap hglobal
    have hD : μ S.D = 0 := by
      have hparts : S.D = (S.D ∩ S.rootNeighborhood a) ∪
          (S.D \ S.rootNeighborhood a) := (inter_union_sdiff _ _).symm
      apply le_antisymm _ zero_le
      calc
        μ S.D = μ ((S.D ∩ S.rootNeighborhood a) ∪ (S.D \ S.rootNeighborhood a)) :=
          congrArg μ hparts
        _ ≤ μ (S.D ∩ S.rootNeighborhood a) + μ (S.D \ S.rootNeighborhood a) :=
          measure_union_le _ _
        _ = 0 := by rw [hR, hE, add_zero]
    exact S.not_covered_null_diffuse r a hW hd hgap hpair hell.1 hzero hD hratio
  · exact S.no_e2_zero_body_E_null_of_R_positive r a hW hq hdq hbenchmark hderiv hgap hglobal
      hpair hzero hE (pos_iff_ne_zero.mpr hR)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedE2RNull
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem integer_contact_eq_two_of_penalty_lt_one {j : ℕ} {b e ell : ℝ}
    (hj : 1 ≤ j) (hb : 0 < b)
    (hell : ell ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hfirst : ((j : ℝ) - 1) * b ≤ e)
    (hfloor : 2 / ((j : ℝ) * (j + 1)) < ell)
    (hrow : b * (1 - 2 / ((j : ℝ) + 1)) =
      e * (ell - 2 / ((j : ℝ) * (j + 1)))) : j = 2 := by
  have hjne : j ≠ 1 := by
    rintro rfl
    norm_num at hfloor
    linarith [hell.2]
  by_contra hne
  have hjthree : 3 ≤ j := by omega
  have hJ : (3 : ℝ) ≤ j := by exact_mod_cast hjthree
  have hJ0 : (0 : ℝ) < j := by linarith
  have hJ1 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have hden : (0 : ℝ) < (j : ℝ) * (j + 1) := mul_pos hJ0 hJ1
  have hrow' : b * (j : ℝ) * (j - 1) =
      e * ((j : ℝ) * (j + 1) * ell - 2) := by
    have h := congrArg (fun x : ℝ => x * ((j : ℝ) * (j + 1))) hrow
    field_simp at h
    nlinarith only [h]
  have hcoef : (j : ℝ) < (j : ℝ) * (j + 1) * ell - 2 := by
    have hstrict := mul_lt_mul_of_pos_left hell.1 hden
    have hquad : (4 : ℝ) < (j : ℝ) * (j - 1) := by nlinarith [sq_nonneg ((j : ℝ) - 3)]
    nlinarith only [hstrict, hquad]
  have hleft : 0 < ((j : ℝ) - 1) * b := mul_pos (by linarith) hb
  have hbound := mul_le_mul_of_nonneg_right hfirst
    (show 0 ≤ (j : ℝ) * (j + 1) * ell - 2 by linarith)
  have hstrict := mul_lt_mul_of_pos_left hcoef hleft
  nlinarith only [hrow', hbound, hstrict]
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_e2_zero_body_zero_exterior
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hbenchmark : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
    hdq ▸ LowerE2Scalar.contact_density_mem hq
  obtain ⟨j, hj, hlo, _, V, m', hV, hmom, _⟩ :=
    S.exists_covered_zero_explicit_optimum r a hW hd hgap hpair hzero hR hE hatoms
  let label := S.coveredZeroBoundaryLabel r a
  let B := μ.real (label ⁻¹' {1})
  let E := μ.real (label ⁻¹' {2})
  have hlabel := S.measurable_coveredZeroBoundaryLabel r a
  have hpos := S.coveredZeroBoundaryLabel_fibers_positive r a hpair.1 hatoms
    (hE.trans_le (measure_mono sdiff_subset))
  obtain ⟨_, hB, hD⟩ := S.coveredZeroBoundaryLabel_fibers r a hpair.1 hatoms
  have hb : 0 < B := ENNReal.toReal_pos (hpos 1).ne' (measure_ne_top _ _)
  have hfirst : ((j : ℝ) - 1) * B ≤ E := by simpa only [B, E, label, hB, hD] using hlo
  have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → objective T - benchmark (density T) ≤
        objective V - benchmark (density V) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hV.objective_eq, hV.density_eq] using
      hglobal ν T hT
  obtain ⟨hm, hell, _⟩ :=
    hV.e2_general_contact_parameters hq hdq hbenchmark hderiv hgap hglobalV
  have hfloor := CoveredZeroExterior.penalty_lt_own_multiplier hV hd hgap label hpos
    (CoveredZeroExterior.explicitDual j) hmom
  obtain ⟨hAE, _⟩ := CoveredZeroExterior.stationary_row_differences hV label hlabel hpos
    (CoveredZeroExterior.explicitDual j) hmom
  have hjtwo : j = 2 := integer_contact_eq_two_of_penalty_lt_one hj hb hell hfirst hfloor hAE
  subst j
  have hmult : (2 / 3 : ℝ) < LowerE2Scalar.multiplier q := by
    unfold LowerE2Scalar.multiplier
    apply (lt_div_iff₀ (by linarith [hq.1] : 0 < 2 + q)).mpr
    linarith [hq.2]
  have hstrong : (2 / 3 : ℝ) < -m' := by
    rw [hm, neg_neg]
    exact hmult
  have hBE : B ≤ E := by
    norm_num at hfirst
    exact hfirst
  have hEpos : 0 < E := hb.trans_le hBE
  have hprod := mul_pos hEpos (sub_pos.mpr hstrong)
  norm_num [CoveredZeroExterior.explicitDual] at hAE
  change B * (1 / 3) = E * (-m' - 1 / 3) at hAE
  nlinarith only [hAE, hBE, hprod]
theorem no_e2_zero_body_one_exterior
    (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hbenchmark : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
    hdq ▸ LowerE2Scalar.contact_density_mem hq
  obtain ⟨hy, V, hV, hmom, hphysical, _⟩ :=
    S.exists_covered_one_exterior_entry r a z hW hd hgap hpair hzero hR hE hzr hza hatoms
  have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → objective T - benchmark (density T) ≤
        objective V - benchmark (density V) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hV.objective_eq, hV.density_eq] using
      hglobal ν T hT
  have hD : 0 < μ S.D := hE.trans_le (measure_mono sdiff_subset)
  exact CoveredOneExterior.no_e2_one_exterior hV hd hgap hq hdq hbenchmark hderiv
    hglobalV hphysical
    (S.coveredBoundaryLabel r a) (S.measurable_coveredBoundaryLabel r a)
    (S.coveredBoundaryLabel_fibers_positive r a z hpair.1 hzr hza hatoms hD)
    (S.coveredBoundaryEntry r a) hy hmom
theorem no_e2_zero_body_two_exterior
    (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hbenchmark : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
    hdq ▸ LowerE2Scalar.contact_density_mem hq
  obtain ⟨hy, V, hV, hmom, hphysical, _⟩ :=
    S.exists_covered_two_exterior_entry r a z1 z2 hW hd hgap hpair hzero hR hE
      hz1r hz1a hz2r hz2a hz12 hatoms
  have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → objective T - benchmark (density T) ≤
        objective V - benchmark (density V) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hV.objective_eq, hV.density_eq] using
      hglobal ν T hT
  have hD : 0 < μ S.D := hE.trans_le (measure_mono sdiff_subset)
  exact CoveredTwoExterior.no_e2_five_region hV hd hgap hq hdq hbenchmark hderiv
    hglobalV hphysical
    (S.coveredTwoBoundaryLabel r a z1) (S.measurable_coveredTwoBoundaryLabel r a z1)
    (S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1
      hz1r hz1a hz2r hz2a hz12 hatoms hD)
    (S.coveredTwoBoundaryEntry r a z1) hy hmom
theorem no_e2_zero_body_R_null_of_E_positive
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hbenchmark : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
    hdq ▸ LowerE2Scalar.contact_density_mem hq
  obtain ⟨_, hell, _, _, hratio, _⟩ :=
    S.e2_atom_contact_guards r hW hq hdq hbenchmark hderiv hgap hglobal
  have hD : 0 < μ S.D := hE.trans_le (measure_mono sdiff_subset)
  by_cases hfirst : ∃ z1 : S.I, z1 ≠ r ∧ z1 ≠ a
  · obtain ⟨z1, hz1r, hz1a⟩ := hfirst
    by_cases hsecond : ∃ z2 : S.I, z2 ≠ r ∧ z2 ≠ a ∧ z2 ≠ z1
    · obtain ⟨z2, hz2r, hz2a, hz21⟩ := hsecond
      have hatoms := S.covered_boundary_atoms_eq_four false r a z1 z2 hW hd hgap hpair
        hzero hD (by simpa using hR) hell.1 hratio
        (Ne.symm hz1r) (Ne.symm hz1a) (Ne.symm hz2r) (Ne.symm hz2a) (Ne.symm hz21)
      exact S.no_e2_zero_body_two_exterior r a z1 z2 hW hq hdq hbenchmark hderiv hgap hglobal
        hpair hzero hR hE hz1r hz1a hz2r hz2a (Ne.symm hz21) hatoms
    · have hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 := by
        intro u
        by_cases hur : u = r
        · exact Or.inl hur
        by_cases hua : u = a
        · exact Or.inr (Or.inl hua)
        have huz : u = z1 := by
          by_contra hn
          exact hsecond ⟨u, hur, hua, hn⟩
        exact Or.inr (Or.inr huz)
      exact S.no_e2_zero_body_one_exterior r a z1 hW hq hdq hbenchmark hderiv hgap hglobal
        hpair hzero hR hE hz1r hz1a hatoms
  · have hatoms : ∀ u : S.I, u = r ∨ u = a := by
      intro u
      by_cases hur : u = r
      · exact Or.inl hur
      have hua : u = a := by
        by_contra hn
        exact hfirst ⟨u, hur, hn⟩
      exact Or.inr hua
    exact S.no_e2_zero_body_zero_exterior r a hW hq hdq hbenchmark hderiv hgap hglobal
      hpair hzero hR hE hatoms
theorem no_e2_zero_body_R_null
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hbenchmark : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0) : False := by
  by_cases hE : μ (S.D \ S.rootNeighborhood a) = 0
  · exact S.no_e2_zero_body_E_null r a hW hq hdq hbenchmark hderiv hgap hglobal
      hpair hzero hE
  · exact S.no_e2_zero_body_R_null_of_E_positive r a hW hq hdq hbenchmark hderiv hgap hglobal
      hpair hzero hR (pos_iff_ne_zero.mpr hE)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- TwoAtomE2OwnData
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.TwoAtomCountGate
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {V : Model Ω μ} {d c m q : ℝ}
theorem e2_own_count_data (hV : FullStationaryClass d c V m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (W : Model Ω ν),
      FullFeasible W → CappedModel.objective W - benchmark (density W) ≤
        CappedModel.objective V - benchmark (density V))
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i}))
    (x : Coefficients) (hx : x ∈ feasible) (hh : 0 < x 0)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2))
    (hbu : μ.real (label ⁻¹' {2}) < μ.real (label ⁻¹' {1})) :
    OwnCountGuards x (-m) ∧ OwnCountRows x
      (μ.real (label ⁻¹' {0})) (μ.real (label ⁻¹' {1}))
      (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3})) (-m) := by
  let a := μ.real (label ⁻¹' {0})
  let b := μ.real (label ⁻¹' {1})
  let u := μ.real (label ⁻¹' {2})
  let e := μ.real (label ⁻¹' {3})
  let I := label ⁻¹' {1}
  have hI : MeasurableSet I := hlabel (measurableSet_singleton 1)
  have hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I),
      adjacencyKernel V p.1 p.2 = 0 := by
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' (hI.prod hI)).mpr
    exact Eventually.of_forall (fun p hp => by
      have hi : label p.1 = 1 := hp.1
      have hj : label p.2 = 1 := hp.2
      change V.moment CappedColor.adjacency p = 0
      simp [(hmom p).1, hi, hj, blockAdjacency])
  obtain ⟨_, hell, _, _, hbonus, _⟩ :=
    hV.e2_independent_set_contact_guards hq hdq hvalue hderiv hgap hglobal I hI hind
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq
  have hmass : a + b + u + e = 1 := four_fiber_masses_sum_one label hlabel
  have hpos (i : Fin 4) : 0 < μ.real (label ⁻¹' {i}) :=
    ENNReal.toReal_pos (hpositive i).ne' (measure_ne_top _ _)
  have ha : 0 < a := hpos 0
  have hb : 0 < b := hpos 1
  have hu : 0 < u := hpos 2
  have he : 0 < e := hpos 3
  have hrows := fourRegionShiftedRows_of_block_stationary hV label hlabel hpositive x hmom
  obtain ⟨hAR, hRR, hEE, hRE, _, hgamma⟩ :=
    own_block_present_floors hV hd hgap label hpositive x hmom
  have hrowE := hrows.own_E_charge hmass
  have hrowE' : (2 * (c - m * d) + m) + -m * a =
      b * x 1 - x 4 * u - x 3 * e := by
    convert hrowE using 1
    ring
  have hopt : CappedModel.objective V = FractionalGraph.densityLimit (density V) := by
    rw [hV.objective_eq, hV.density_eq]
    exact hV.optimal
  have hcost : objective a b u e x = CappedModel.objective V := by
    rw [← block_physicalObjective (μ := μ) label hlabel x]
    unfold CappedModel.objective FiniteCappedSamplingCost.physicalObjective
    congr 1
    exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
  have hmax (y : Coefficients) (hy : y ∈ feasible) : objective a b u e y ≤ objective a b u e x := by
    rw [hcost]
    exact block_objective_le_full_optimum V hopt label hlabel
      (Eventually.of_forall (fun p => (hmom p).1)) y hy
  obtain ⟨hcoeff, _⟩ := positive_coefficients_and_contact_of_own_E_row hbu he x hx hh
    ha.le hb.le hu.le (by linarith [hell.1]) hgamma hrowE' hmax
  have hv := v_gt_ell_of_fullStationaryClass label hlabel hpositive x
    (fun i => (hcoeff i).le) V hV hd hgap hmom
  have hbody : ∀ᵐ p ∂μ.prod μ, label p.1 ≠ 1 → label p.2 ≠ 1 →
      chargeKernel V p.1 p.2 ≤ 0 := by
    apply Eventually.of_forall
    intro p hp hq
    change V.moment CappedColor.charge p ≤ 0
    rw [(hmom p).2]
    have hi : label p.1 = 0 ∨ label p.1 = 2 ∨ label p.1 = 3 := by omega
    have hj : label p.2 = 0 ∨ label p.2 = 2 ∨ label p.2 = 3 := by omega
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
      simp [blockCharge, hi, hj, (hcoeff _).le]
  have hcopy := hV.twoAtom_copy_gain_budgets hd hgap label hlabel hpositive x hx hmom hbody
  obtain ⟨hp, hq, hr⟩ := hcopy.strict_penalty_floors hx ha.le hb
    (by linarith [hell.1]) hh.le (by simpa only [I, sub_neg_eq_add] using hbonus)
  have hvone := hx.2.2.1 0 1
  norm_num [countTest_apply] at hvone
  exact ⟨⟨hh, hell.1, hAR, hRR, hEE, hRE, hv, hvone, hp, hq, hr⟩, hrows.ownCountRows⟩
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomMomentContradiction
section
namespace Erdos1017.TwoAtomCountGate
private def familyD (j w : ℝ) : ℝ := j ^ 2 * (w - 1) - j + w ^ 2 - 5 * w + 6
private def familyH (j w : ℝ) : ℝ := j * (j + 1) - 2 + w
private def familyP (j w : ℝ) : ℝ :=
  (2 * w ^ 2 - 2 * w + 1) * j ^ 2 + (2 * w ^ 2 - 4 * w - 1) * j +
    2 * w ^ 3 - 6 * w ^ 2 + 2 * w + 4
private theorem family_elimination (j w a b u : ℝ)
    (hBE : b - u - w = 0)
    (hBA : familyH j w * (b - a) - 2 * j * u - (familyH j w - 1) = 0)
    (hAR : (j * (j + 1) - 2 * j + 2 * w - 4) * a +
      (2 * j - j * (j + 1)) * b + 2 * (j - 1) * u +
      j * (j + 1) - 2 * j + 2 * w - 2 = 0) :
    2 * familyD j w * (u - 1) + familyP j w = 0 ∧
      familyH j w * (b - a - 1) = 2 * j * u - 1 := by
  constructor
  · dsimp [familyD, familyH, familyP] at *
    linear_combination (j * (j + 1) - 2 + w) * hAR +
      (j * (j + 1) - 2 * j + 2 * w - 4) * hBA -
      (j * (j + 1) - 2 + w) * (2 * w - 4) * hBE
  · linarith only [hBA]
private theorem family_moment_identity (j w a b u : ℝ)
    (hload : familyH j w * (b - a - 1) = 2 * j * u - 1) :
    familyH j w * (u ^ 2 - 2 * (1 - w) - (j - 1) * u * (b - a - 1)) =
      -(j * (j - 3) + 2 - w) * u ^ 2 + (j - 1) * u -
        2 * (1 - w) * familyH j w := by
  dsimp [familyH] at *
  linear_combination -(j - 1) * u * hload
private theorem familyP_pos {j w : ℝ} (hj : 4 ≤ j) (hw : 0 < w) :
    0 < familyP j w := by
  have hbase : 0 < 2 * w ^ 3 + 34 * (w - 23 / 34) ^ 2 + 15 / 34 := by
    positivity
  have hfirst : 0 ≤ (j - 4) ^ 2 * ((2 * w - 1) ^ 2 + 1) / 2 := by
    positivity
  have hsecond : 0 ≤ (j - 4) * (18 * (w - 5 / 9) ^ 2 + 13 / 9) := by
    exact mul_nonneg (by linarith) (by positivity)
  have hid : familyP j w =
      (2 * w ^ 3 + 34 * (w - 23 / 34) ^ 2 + 15 / 34) +
      (j - 4) ^ 2 * ((2 * w - 1) ^ 2 + 1) / 2 +
      (j - 4) * (18 * (w - 5 / 9) ^ 2 + 13 / 9) := by
    dsimp [familyP]
    ring
  rw [hid]
  linarith
private theorem familyD_neg {j w : ℝ} (hj : 4 ≤ j) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    familyD j w < 0 := by
  have hs : 0 ≤ j ^ 2 + w - 4 := by nlinarith [sq_nonneg (j - 4), hw.1]
  have hm := mul_nonneg (sub_nonneg.mpr hw.2.le) hs
  have hid : familyD j w = 2 - j - (1 - w) * (j ^ 2 + w - 4) := by
    dsimp [familyD]
    ring
  rw [hid]
  linarith
private theorem large_family_contradiction {j w a b u : ℝ}
    (hj : 4 ≤ j) (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (hvalue : 2 * familyD j w * (u - 1) + familyP j w = 0)
    (hload : familyH j w * (b - a - 1) = 2 * j * u - 1)
    (hmoment : 0 ≤ u ^ 2 - 2 * (1 - w) - (j - 1) * u * (b - a - 1)) : False := by
  have hD := familyD_neg hj hw
  have hP := familyP_pos hj hw.1
  have hu : 1 < u := by
    by_contra hn
    have hp := mul_nonneg_of_nonpos_of_nonpos hD.le (sub_nonpos.mpr (le_of_not_gt hn))
    nlinarith only [hp, hP, hvalue]
  have hH : 0 < familyH j w := by
    dsimp [familyH]
    nlinarith [hw.1, sq_nonneg (j - 4)]
  have hcoef : j - 1 < j * (j - 3) + 2 - w := by
    have hm := mul_nonneg (sub_nonneg.mpr hj) (by linarith : 0 ≤ j)
    nlinarith [hw.2]
  have hcoef0 : 0 < j * (j - 3) + 2 - w := by linarith
  have husq : u < u ^ 2 := by nlinarith
  have hprod := mul_lt_mul_of_pos_left husq hcoef0
  have hlinear := mul_lt_mul_of_pos_right hcoef (by linarith : 0 < u)
  have hnegative := mul_pos (sub_pos.mpr hw.2) hH
  have hnonneg := mul_nonneg hH.le hmoment
  rw [family_moment_identity j w a b u hload] at hnonneg
  nlinarith only [hprod, hlinear, hnegative, hnonneg]
private theorem three_family_contradiction {w a b u : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (hvalue : 2 * familyD 3 w * (u - 1) + familyP 3 w = 0)
    (hload : familyH 3 w * (b - a - 1) = 6 * u - 1)
    (hmoment : 0 ≤ u ^ 2 - 2 * (1 - w) - 2 * u * (b - a - 1)) : False := by
  have hU : (w ^ 2 + 4 * w - 6) * u + (w ^ 3 + 8 * w ^ 2 - 18 * w + 11) = 0 := by
    dsimp [familyD, familyP] at hvalue
    nlinarith only [hvalue]
  have hH : 0 < familyH 3 w := by dsimp [familyH]; linarith [hw.1]
  have hmoment' : 0 ≤ familyH 3 w *
      (u ^ 2 - 2 * (1 - w) - 2 * u * (b - a - 1)) := mul_nonneg hH.le hmoment
  have hid := family_moment_identity 3 w a b u
    (by simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using hload)
  norm_num only at hid
  rw [hid] at hmoment'
  let Q := u * w ^ 3 + 2 * u * w ^ 2 - 14 * u * w + 12 * u -
    w ^ 4 - 6 * w ^ 3 + 36 * w ^ 2 - 39 * w + 10
  have helim : (w ^ 2 + 4 * w - 6) ^ 2 *
      (-(2 - w) * u ^ 2 + 2 * u - 2 * (1 - w) * familyH 3 w) =
      familyH 3 w * (w - 1) ^ 2 *
        (w ^ 4 + 8 * w ^ 3 - 17 * w ^ 2 + 64 * w - 83) := by
    dsimp [familyH] at *
    linear_combination Q * hU
  have hquartic : w ^ 4 + 8 * w ^ 3 - 17 * w ^ 2 + 64 * w - 83 < 0 := by
    let z := 1 - w
    have hz : 0 < z ∧ z < 1 := by dsimp [z]; constructor <;> linarith [hw.1, hw.2]
    have hzsq : z ^ 2 ≤ z := by nlinarith
    have hzfour : z ^ 4 ≤ z ^ 2 := by nlinarith [sq_nonneg (z ^ 2)]
    have hzcube : 0 ≤ z ^ 3 := pow_nonneg hz.1.le 3
    have hid : w ^ 4 + 8 * w ^ 3 - 17 * w ^ 2 + 64 * w - 83 =
        z ^ 4 - 12 * z ^ 3 + 13 * z ^ 2 - 58 * z - 27 := by dsimp [z]; ring
    rw [hid]
    nlinarith only [hzsq, hzfour, hzcube, hz.1]
  have hsquare : 0 < (w - 1) ^ 2 := sq_pos_of_ne_zero (by linarith [hw.2])
  have hright := mul_neg_of_pos_of_neg (mul_pos hH hsquare) hquartic
  have hleft := mul_nonneg (sq_nonneg (w ^ 2 + 4 * w - 6)) hmoment'
  rw [helim] at hleft
  linarith
theorem integer_family_moment_contradiction {j : ℕ} (hj : 3 ≤ j)
    {w a b u : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (hBE : b - u - w = 0)
    (hBA : ((j : ℝ) * (j + 1) - 2 + w) * (b - a) - 2 * j * u -
      ((j : ℝ) * (j + 1) - 3 + w) = 0)
    (hAR : ((j : ℝ) * (j + 1) - 2 * j + 2 * w - 4) * a +
      (2 * j - (j : ℝ) * (j + 1)) * b + 2 * ((j : ℝ) - 1) * u +
      (j : ℝ) * (j + 1) - 2 * j + 2 * w - 2 = 0)
    (hmoment : 0 ≤ u ^ 2 - 2 * (1 - w) - ((j : ℝ) - 1) * u * (b - a - 1)) :
    False := by
  have hBA' : familyH j w * (b - a) - 2 * j * u - (familyH j w - 1) = 0 := by
    dsimp [familyH]
    nlinarith only [hBA]
  obtain ⟨hvalue, hload⟩ := family_elimination j w a b u hBE hBA' hAR
  by_cases hthree : j = 3
  · subst j
    norm_num only [Nat.cast_ofNat] at hvalue hload hmoment
    exact three_family_contradiction hw hvalue hload
      (by norm_num at hmoment ⊢; exact hmoment)
  · have hjfour : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
    exact large_family_contradiction hjfour hw hvalue hload hmoment
theorem stationary_integer_family_contradiction {j : ℕ} (hj : 3 ≤ j)
    {a b u ell : ℝ}
    (hell : ell ∈ Set.Ioo (1 - 4 / ((j : ℝ) * (j + 1)))
      (1 - 2 / ((j : ℝ) * (j + 1))))
    (hBE : (2 / ((j : ℝ) * (j + 1))) * b =
      ell - (1 - 4 / ((j : ℝ) * (j + 1))) + (2 / ((j : ℝ) * (j + 1))) * u)
    (hBA : (1 + ell) * (b - a) =
      (4 * j / ((j : ℝ) * (j + 1))) * u + ell + 1 - 2 / ((j : ℝ) * (j + 1)))
    (hAR : (ell - 2 * j / ((j : ℝ) * (j + 1))) * a +
      (2 * j / ((j : ℝ) * (j + 1)) - 1) * b +
      (2 * ((j : ℝ) - 1) / ((j : ℝ) * (j + 1))) * u +
      (ell - 2 * ((j : ℝ) - 1) / ((j : ℝ) * (j + 1))) = 0)
    (hmoment : 0 ≤ u ^ 2 - 2 * (1 - (ell - (1 - 4 / ((j : ℝ) * (j + 1)))) *
      ((j : ℝ) * (j + 1)) / 2) - ((j : ℝ) - 1) * u * (b - a - 1)) : False := by
  let x : ℝ := j
  let J := x * (x + 1)
  let w := (ell - (1 - 4 / J)) * J / 2
  have hx : 3 ≤ x := by dsimp [x]; exact_mod_cast hj
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJne : J ≠ 0 := hJ.ne'
  have hwEq : 2 * w = (ell - 1) * J + 4 := by
    dsimp [w]
    field_simp
    ring
  have hlo : J - 4 < ell * J := by
    calc
      J - 4 = (1 - 4 / J) * J := by field_simp
      _ < ell * J := mul_lt_mul_of_pos_right hell.1 hJ
  have hhi : ell * J < J - 2 := by
    calc
      ell * J < (1 - 2 / J) * J := mul_lt_mul_of_pos_right hell.2 hJ
      _ = J - 2 := by field_simp
  have hw : w ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> nlinarith only [hwEq, hlo, hhi]
  have hBE' : 2 * b - (ell - 1) * J - 4 - 2 * u = 0 := by
    change 2 / J * b = ell - (1 - 4 / J) + 2 / J * u at hBE
    field_simp at hBE
    nlinarith only [hBE]
  have hBA' : J * (1 + ell) * (b - a) - 4 * x * u - J * (ell + 1) + 2 = 0 := by
    change (1 + ell) * (b - a) = 4 * x / J * u + ell + 1 - 2 / J at hBA
    field_simp at hBA
    nlinarith only [hBA]
  have hAR' : (ell * J - 2 * x) * a + (2 * x - J) * b +
      2 * (x - 1) * u + ell * J - 2 * (x - 1) = 0 := by
    change (ell - 2 * x / J) * a + (2 * x / J - 1) * b +
      (2 * (x - 1) / J) * u + (ell - 2 * (x - 1) / J) = 0 at hAR
    field_simp at hAR
    nlinarith only [hAR]
  apply integer_family_moment_contradiction hj (a := a) (b := b) (u := u) hw
  · nlinarith only [hBE', hwEq]
  · change (J - 2 + w) * (b - a) - 2 * x * u - (J - 3 + w) = 0
    linear_combination hBA' / 2 + (b - a - 1) / 2 * hwEq
  · change (J - 2 * x + 2 * w - 4) * a + (2 * x - J) * b +
        2 * (x - 1) * u + J - 2 * x + 2 * w - 2 = 0
    linear_combination hAR' + (a + 1) * hwEq
  · exact hmoment
end Erdos1017.TwoAtomCountGate
end
-- TwoAtomContactGate
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
theorem IntegerFamily.contradiction_of_own_rows_moments {x : Coefficients}
    (F : IntegerFamily x) {a b u e ell : ℝ} (he : 0 < e)
    (hg : OwnCountGuards x ell) (hrows : OwnCountRows x a b u e ell)
    (D : TightMomentData x a b u e) : False := by
  let j := F.index
  let J := (j : ℝ) * ((j : ℝ) + 1)
  have hj : 3 ≤ j := F.index_ge_three
  have hJ : 0 < J := by
    have hjr : (3 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp only [J]
    positivity
  have he0 := ne_of_gt he
  have hJ0 := ne_of_gt hJ
  have hhr : x 0 - x 4 = 2 / J := by
    rw [F.h_eq, F.r_eq]
    dsimp only [J, j]
    ring
  have hhp : x 0 - x 2 = 2 * ((j : ℝ) - 1) / J := by
    rw [F.h_eq, F.p_eq]
    dsimp only [J, j]
    ring
  have hBE : (1 - x 1) * (b / e) = (ell - x 3) + (x 0 - x 4) * (u / e) := by
    apply (mul_left_inj' he0).mp
    field_simp [he0]
    nlinarith only [hrows.BE]
  have hBA : (1 + ell) * (b / e - a / e) = 2 * x 0 * (u / e) + ell + x 1 := by
    apply (mul_left_inj' he0).mp
    field_simp [he0]
    nlinarith only [hrows.BA]
  have hAR : (ell - x 0) * (a / e) + (x 0 - 1) * (b / e) +
      (x 0 - x 2) * (u / e) + (ell - x 4) = 0 := by
    apply (mul_left_inj' he0).mp
    field_simp [he0]
    nlinarith only [hrows.AR]
  have hW : b / e - u / e = (ell - x 3) * J / 2 := by
    rw [hhr, F.v_eq] at hBE
    change (1 - (1 - 2 / J)) * (b / e) = ell - x 3 + (2 / J) * (u / e) at hBE
    field_simp [hJ0] at hBE
    apply (mul_left_inj' he0).mp
    field_simp [he0]
    nlinarith only [hBE]
  have hres := F.factorial_moment_nonnegative D
  have hnorm : 0 ≤ (u / e) ^ 2 - 2 * (u / e - b / e + 1) -
      ((j : ℝ) - 1) * (u / e) * (b / e - a / e - 1) := by
    have hd := div_nonneg hres (sq_nonneg e)
    have heq : (u ^ 2 - 2 * (u * e - b * e + e ^ 2) -
        ((j : ℝ) - 1) * ((b - a) * u - u * e)) / e ^ 2 =
        (u / e) ^ 2 - 2 * (u / e - b / e + 1) -
          ((j : ℝ) - 1) * (u / e) * (b / e - a / e - 1) := by
      field_simp [he0]
    rwa [heq] at hd
  have hmoment : 0 ≤ (u / e) ^ 2 - 2 * (1 - (ell - x 3) * J / 2) -
      ((j : ℝ) - 1) * (u / e) * (b / e - a / e - 1) := by
    have hid : u / e - b / e + 1 = 1 - (ell - x 3) * J / 2 := by linarith only [hW]
    rwa [hid] at hnorm
  apply stationary_integer_family_contradiction hj
    (a := a / e) (b := b / e) (u := u / e) (ell := ell)
  · exact ⟨F.q_eq ▸ hg.q_lt_ell, F.v_eq ▸ hg.ell_lt_v⟩
  · rw [hhr, F.v_eq, F.q_eq] at hBE
    change (2 / J) * (b / e) = ell - (1 - 4 / J) + (2 / J) * (u / e)
    convert hBE using 1
    ring
  · rw [F.h_eq, F.v_eq] at hBA
    change (1 + ell) * (b / e - a / e) =
      (4 * (j : ℝ) / J) * (u / e) + ell + 1 - 2 / J
    convert hBA using 1
    ring
  · rw [hhp, F.h_eq, F.r_eq] at hAR
    exact hAR
  · rw [F.q_eq] at hmoment
    exact hmoment
theorem no_optimal_face_with_own_rows_moments {a b u e V : ℝ}
    (hab : a < b) (hb : 0 < b) (hu : 0 < u) (he : 0 < e) (hbu : u < b)
    (hentry : ∃ x ∈ optimalFace a b u e V, 0 < x 0)
    (hmax : ∀ x ∈ feasible, objective a b u e x ≤ V)
    (hown : ∀ x ∈ optimalFace a b u e V, 0 < x 0 →
      ∃ ell, OwnCountGuards x ell ∧ OwnCountRows x a b u e ell ∧
        Nonempty (TightMomentData x a b u e)) : False := by
  obtain ⟨x, hx, hobj, hH, _, _, hfamily⟩ := exists_h_maximizing_integer_family
    hab hb hu he hbu hentry hmax (fun x hx hh => by
      obtain ⟨ell, hg, _, _⟩ := hown x hx hh
      exact ⟨ell, hg⟩)
  obtain ⟨x₀, hx₀, hh₀⟩ := hentry
  have hh : 0 < x 0 := hh₀.trans_le (hH x₀ hx₀)
  obtain ⟨ell, hg, hrows, ⟨D⟩⟩ := hown x ⟨hx.1, hobj⟩ hh
  obtain ⟨F⟩ := hfamily
  exact F.contradiction_of_own_rows_moments he hg hrows D
end Erdos1017.TwoAtomCountGate
end
end
-- SelectedCoveredResidualCounts
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem exists_covered_residual_count_measure
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) :
    ∃ P : S.UniversalPhysicalPrimal r c,
      let A := {x | S.ρ x = a.val}
      let R := S.D ∩ S.rootNeighborhood a
      let E := S.D \ S.rootNeighborhood a
      let θ := PhysicalPrimal.countMeasure P.orderCap (PhysicalPrimal.withoutRegion P.laws A) R E
      IsFiniteMeasure θ ∧ (∀ F : ℕ × ℕ → ℝ, Integrable F θ) ∧
      θ.real univ = c - μ.real A * μ.real {x | S.ρ x = r.val} ∧
      (∫ z, (z.1 : ℝ) ∂θ) = (μ.real {x | S.ρ x = r.val} - μ.real A) * μ.real R ∧
      (∫ z, (z.2 : ℝ) ∂θ) = μ.real {x | S.ρ x = r.val} * μ.real E ∧
      (∫ z, (z.1 : ℝ) * ((z.1 : ℝ) - 1) ∂θ) = (μ.real R) ^ 2 ∧
      (∫ z, (z.2 : ℝ) * ((z.2 : ℝ) - 1) ∂θ) = (μ.real E) ^ 2 ∧
      (∫ z, (z.1 : ℝ) * (z.2 : ℝ) ∂θ) = μ.real R * μ.real E := by
  obtain ⟨P, hroot, _, _⟩ := S.exists_covered_tight_physical_primal
    r a hW hd hgap hpair hzero hR hE
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let A := {x | S.ρ x = a.val}
  let R := S.D ∩ S.rootNeighborhood a
  let E := S.D \ S.rootNeighborhood a
  let I := {x | S.ρ x = r.val}
  let G := {p : Ω × Ω | PhysicalRepresentative.adjacency W m p.1 p.2 = true}
  let demand := PhysicalPrimal.graphDemand μ G
  let : IsFiniteMeasure demand := by
    dsimp only [demand, PhysicalPrimal.graphDemand]
    infer_instance
  have hRm : MeasurableSet R := S.hD.inter (S.measurableSet_rootNeighborhood a)
  have hEm : MeasurableSet E := S.hD.diff (S.measurableSet_rootNeighborhood a)
  have hIm : MeasurableSet I := (S.hfibers r.val r.property).1
  have hAm : MeasurableSet A := (S.hfibers a.val a.property).1
  have hIA : Disjoint I A := Set.disjoint_left.mpr (fun _ hx hy =>
    hpair.1 (Subtype.ext (hx.symm.trans hy)))
  have hAR : Disjoint A R := Set.disjoint_left.mpr (fun x hx hy =>
    S.row_ne_atom_of_mem_diffuse x hy.1 a hx)
  have hIR : Disjoint I R := Set.disjoint_left.mpr (fun x hx hy =>
    S.row_ne_atom_of_mem_diffuse x hy.1 r hx)
  have hIE : Disjoint I E := Set.disjoint_left.mpr (fun x hx hy =>
    S.row_ne_atom_of_mem_diffuse x hy.1 r hx)
  have hRE : Disjoint R E := Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have hcap (n : ℕ) (hn : P.orderCap < n) : P.laws n = 0 := P.capped n (Or.inr hn)
  have hDD : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D → p ∈ G := by
    filter_upwards [S.hDcomplete, PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support] with p hp he hx hy
    have hm := hp hx hy
    rw [hm] at he
    change PhysicalRepresentative.adjacency W m p.1 p.2 = true
    cases hg : PhysicalRepresentative.adjacency W m p.1 p.2
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at he
      norm_num at he
    · rfl
  have hID : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ S.D → p ∈ G := by
    filter_upwards [S.ae_root_universal_of_zero_body r hW hd hgap hzero] with p hp hx hy
    exact (hp hx).mpr (S.row_ne_atom_of_mem_diffuse p.2 hy r)
  have hIAmass : demand.real (I ×ˢ A) = μ.real I * μ.real A :=
    PhysicalPrimal.graphDemand_real_rectangle μ G I A hIm hAm (by
      filter_upwards [S.ae_root_universal_of_zero_body r hW hd hgap hzero] with p hp hx hy
      exact (hp hx).mpr (fun he => hpair.1 (Subtype.ext (he.symm.trans hy))))
  have hARmass : demand.real (A ×ˢ R) = μ.real A * μ.real R :=
    PhysicalPrimal.graphDemand_real_rectangle μ G A R hAm hRm (by
      filter_upwards [S.ae_root_adjacency a hW hd hgap] with p hp hx hy
      exact (hp hx).mpr hy.2)
  have hIRmass : demand.real (I ×ˢ R) = μ.real I * μ.real R :=
    PhysicalPrimal.graphDemand_real_rectangle μ G I R hIm hRm
      (hID.mono (fun _ hp hx hy => hp hx hy.1))
  have hIEmass : demand.real (I ×ˢ E) = μ.real I * μ.real E :=
    PhysicalPrimal.graphDemand_real_rectangle μ G I E hIm hEm
      (hID.mono (fun _ hp hx hy => hp hx hy.1))
  have hRRmass : demand.real (R ×ˢ R) = (μ.real R) ^ 2 := by
    simpa only [pow_two] using PhysicalPrimal.graphDemand_real_rectangle μ G R R hRm hRm
      (hDD.mono (fun _ hp hx hy => hp hx.1 hy.1))
  have hEEmass : demand.real (E ×ˢ E) = (μ.real E) ^ 2 := by
    simpa only [pow_two] using PhysicalPrimal.graphDemand_real_rectangle μ G E E hEm hEm
      (hDD.mono (fun _ hp hx hy => hp hx.1 hy.1))
  have hREmass : demand.real (R ×ˢ E) = μ.real R * μ.real E :=
    PhysicalPrimal.graphDemand_real_rectangle μ G R E hRm hEm
      (hDD.mono (fun _ hp hx hy => hp hx.1 hy.1))
  have hm := PhysicalPrimal.residual_count_moments P.orderCap P.laws I A R E
    hIm hAm hRm hEm hIA hIR hIE hAR hRE hroot
    (P.ae_saturated_parent_count_shape a hW hd hgap hpair hzero) hcap demand P.feasible.2.2.2
  dsimp only at hm
  rw [hIAmass, hIRmass, hARmass, hIEmass, hRRmass, hEEmass, hREmass, P.cost] at hm
  refine ⟨P, inferInstance,
    PhysicalPrimal.integrable_countMeasure P.orderCap (PhysicalPrimal.withoutRegion P.laws A)
      R E hRm hEm, ?_, ?_, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
  · simpa only [mul_comm (μ.real I) (μ.real A)] using hm.1
  · rw [hm.2.1]
    ring
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- TwoAtomResidualTightness
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem ae_residual_countTest (N : ℕ) (η : PhysicalPrimal.Laws Ω)
    [∀ n, IsFiniteMeasure (η n)]
    (G : Ω → Ω → Bool) (hG : Measurable (Function.uncurry G))
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hgraph : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = blockAdjacency (label p.1) (label p.2))
    (x : Coefficients) (hx : x ∈ feasible)
    (hη : PhysicalPrimal.Feasible (fun a b => G a b = true)
      (PhysicalPrimal.graphDemand μ {p | G p.1 p.2 = true}) η)
    (hroot : ∀ n, ∀ᵐ v ∂η n, ∃! i, label (v i) = 1)
    (hcost : PhysicalPrimal.cost η = objective
      (μ.real (label ⁻¹' {0})) (μ.real (label ⁻¹' {1}))
      (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3})) x) :
    ∀ᵐ z ∂PhysicalPrimal.countMeasure N
      (PhysicalPrimal.withoutRegion η (label ⁻¹' {0}))
      (label ⁻¹' {2}) (label ⁻¹' {3}), countTest z.1 z.2 x = 1 := by
  let Y := fun a b => blockCharge x (label a) (label b)
  have hY : Measurable (Function.uncurry Y) :=
    (measurable_of_countable (Function.uncurry (blockCharge x))).comp
      ((hlabel.comp measurable_fst).prodMk (hlabel.comp measurable_snd))
  let B := ∑ i : Fin 4, ∑ j : Fin 4, ‖blockCharge x i j‖
  have hbound (a b : Ω) : ‖Y a b‖ ≤ B :=
    (Finset.single_le_sum (fun j _ => norm_nonneg (blockCharge x (label a) j))
      (Finset.mem_univ (label b))).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg
      (fun j _ => norm_nonneg (blockCharge x i j))) (Finset.mem_univ (label a)))
  apply PhysicalPrimal.ae_residual_tight_of_label_tests N η G hG label blockAdjacency
    hgraph Y hY B hbound
    (fun a b hab => (block_charge_properties x).2.2 (label a) (label b) hab)
    (fun n v hv => block_tupleCharge_le_one x hx (fun i => label (v i)) hv)
    hη (hcost.trans (block_physicalObjective label hlabel x).symm)
    (label ⁻¹' {0}) (label ⁻¹' {2}) (label ⁻¹' {3})
    (hlabel (measurableSet_singleton 0)) (hlabel (measurableSet_singleton 2))
    (hlabel (measurableSet_singleton 3)) (label ⁻¹' {1}) hroot
    (fun z => countTest z.1 z.2 x)
  intro n v ha hb _
  have h0 : PhysicalPrimal.labelCount (fun i => label (v i)) 0 = 0 := by
    simpa only [PhysicalPrimal.labelCount, mem_preimage, mem_singleton_iff] using
      (show (∑ i : Fin n, if label (v i) = 0 then 1 else 0) = 0 by
        apply Finset.sum_eq_zero
        intro i _
        exact ite_eq_right (ha i))
  have h1 : PhysicalPrimal.labelCount (fun i => label (v i)) 1 = 1 := by
    simpa only [PhysicalPrimal.labelCount, PhysicalPrimal.tupleCount, mem_preimage,
      mem_singleton_iff] using PhysicalPrimal.tupleCount_eq_one_of_unique (label ⁻¹' {1}) v hb
  simpa only [Y, FiniteArity.tupleCharge, PhysicalPrimal.labelCount,
    PhysicalPrimal.tupleCount, mem_preimage, mem_singleton_iff] using
    block_tupleCharge_eq_countTest x (fun i => label (v i)) h0 h1
end Erdos1017.TwoAtomCountGate
end
end
-- SelectedCoveredActiveMoments
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem exists_covered_active_tight_moment_data
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hA : label ⁻¹' {0} = {v | S.ρ v = a.val})
    (hB : label ⁻¹' {1} = {v | S.ρ v = r.val})
    (hRl : label ⁻¹' {2} = S.D ∩ S.rootNeighborhood a)
    (hEl : label ⁻¹' {3} = S.D \ S.rootNeighborhood a)
    (hgraph : ∀ᵐ p ∂μ.prod μ, PhysicalRepresentative.adjacency W m p.1 p.2 =
      TwoAtomCountGate.blockAdjacency (label p.1) (label p.2)) :
    ∃ P : S.UniversalPhysicalPrimal r c,
      ∀ (x : TwoAtomCountGate.Coefficients), x ∈ TwoAtomCountGate.feasible →
      TwoAtomCountGate.objective
        (μ.real {v | S.ρ v = a.val}) (μ.real {v | S.ρ v = r.val})
        (μ.real (S.D ∩ S.rootNeighborhood a)) (μ.real (S.D \ S.rootNeighborhood a)) x = c →
      ∃ D : TwoAtomCountGate.TightMomentData x
        (μ.real {v | S.ρ v = a.val}) (μ.real {v | S.ρ v = r.val})
        (μ.real (S.D ∩ S.rootNeighborhood a)) (μ.real (S.D \ S.rootNeighborhood a)),
        D.law = PhysicalPrimal.countMeasure P.orderCap
          (PhysicalPrimal.withoutRegion P.laws {v | S.ρ v = a.val})
          (S.D ∩ S.rootNeighborhood a) (S.D \ S.rootNeighborhood a) := by
  obtain ⟨P, hfinite, hi, _, hfirstR, hfirstE, hfactorR, hfactorE, hcross⟩ :=
    S.exists_covered_residual_count_measure r a hW hd hgap hpair hzero hR hE
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  have hroot (n : ℕ) : ∀ᵐ v ∂P.laws n, ∃! i, label (v i) = 1 := by
    filter_upwards [P.ae_parent_meets_of_zero_body hzero n, P.unique_root n] with v hv hu
    have he (i : Fin n) : label (v i) = 1 ↔ S.ρ (v i) = r.val := by
      change v i ∈ label ⁻¹' {1} ↔ v i ∈ {v | S.ρ v = r.val}
      rw [hB]
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, (he i).mpr hi, fun j hj => hu j i ((he j).mp hj) hi⟩
  refine ⟨P, ?_⟩
  intro x hx hvalue
  have hcost : PhysicalPrimal.cost P.laws = TwoAtomCountGate.objective
      (μ.real (label ⁻¹' {0})) (μ.real (label ⁻¹' {1}))
      (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3})) x := by
    rw [hA, hB, hRl, hEl, hvalue, P.cost]
  have ht := TwoAtomCountGate.ae_residual_countTest P.orderCap P.laws
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.measurable_adjacency W m)
    label hlabel hgraph x hx P.feasible hroot hcost
  rw [hA, hRl, hEl] at ht
  refine ⟨{
    law := PhysicalPrimal.countMeasure P.orderCap
      (PhysicalPrimal.withoutRegion P.laws {v | S.ρ v = a.val})
      (S.D ∩ S.rootNeighborhood a) (S.D \ S.rootNeighborhood a)
    finite := hfinite
    integrable_first_R := hi _
    integrable_first_E := hi _
    integrable_factor_R := hi _
    integrable_factor_E := hi _
    integrable_cross := hi _
    first_R := hfirstR
    first_E := hfirstE
    factor_R := hfactorR
    factor_E := hfactorE
    cross := hcross
    tight := ht }, rfl⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredE2Gate
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_e2_zero_body_of_two_atoms
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
    hdq ▸ LowerE2Scalar.contact_density_mem hq
  let label := S.coveredFourLabel a
  have hlabel : Measurable label := S.measurable_coveredFourLabel a
  have hpositive : ∀ i, 0 < μ (label ⁻¹' {i}) :=
    S.coveredFourLabel_fibers_positive r a hpair.1 hatoms hR hE
  obtain ⟨hA, hB, hRl, hEl⟩ := S.coveredFourLabel_fibers r a hpair.1 hatoms
  let aMass := μ.real (label ⁻¹' {0})
  let bMass := μ.real (label ⁻¹' {1})
  let uMass := μ.real (label ⁻¹' {2})
  let eMass := μ.real (label ⁻¹' {3})
  have hpos (i : Fin 4) : 0 < μ.real (label ⁻¹' {i}) :=
    ENNReal.toReal_pos (hpositive i).ne' (measure_ne_top _ _)
  have hb : 0 < bMass := hpos 1
  have hu : 0 < uMass := hpos 2
  have he : 0 < eMass := hpos 3
  obtain ⟨V, hV, hmom, hphysical, hh, hx, hentryValue⟩ :=
    S.exists_covered_four_region_entry r a hW hd hgap hpair hzero hR hE hatoms
  have hrows := TwoAtomCountGate.fourRegionShiftedRows_of_block_stationary
    hV label hlabel hpositive (S.coveredEntry r a) hmom
  obtain ⟨hAR, _, _, _, hBE, _⟩ := TwoAtomCountGate.own_block_present_floors
    hV hd hgap label hpositive (S.coveredEntry r a) hmom
  have hab : aMass < bMass := hrows.a_lt_b hh hu.le he (by linarith) hBE
  have hweak : uMass ≤ bMass := by
    change μ.real (label ⁻¹' {2}) ≤ μ.real (label ⁻¹' {1})
    rw [hRl, hB]
    exact S.covered_R_mass_le_root r a hW hd hgap hpair hzero
  have hbu : uMass < bMass := TwoAtomCountGate.u_lt_b_of_fullStationaryClass
    hV hd hgap hphysical label hlabel hpositive (S.coveredEntry r a) hx hh hmom hweak
  have hopt : objective V = FractionalGraph.densityLimit (density V) := by
    rw [hV.objective_eq, hV.density_eq]
    exact hV.optimal
  have hmax (x : TwoAtomCountGate.Coefficients) (hx : x ∈ TwoAtomCountGate.feasible) :
      TwoAtomCountGate.objective aMass bMass uMass eMass x ≤ c := by
    have h := TwoAtomCountGate.block_objective_le_full_optimum V hopt label hlabel
      (Eventually.of_forall (fun p => (hmom p).1)) x hx
    rwa [hV.objective_eq] at h
  have hentryCost : TwoAtomCountGate.objective aMass bMass uMass eMass
      (S.coveredEntry r a) = c := by
    dsimp only [aMass, bMass, uMass, eMass, label]
    rw [hA, hB, hRl, hEl]
    exact hentryValue
  have hgraph := S.ae_covered_four_graph r a hW hd hgap hpair hzero hatoms
  obtain ⟨P, hdata⟩ := S.exists_covered_active_tight_moment_data r a hW hd hgap
    hpair hzero hR hE label hlabel hA hB hRl hEl hgraph
  apply TwoAtomCountGate.no_optimal_face_with_own_rows_moments hab hb hu he hbu
    ⟨S.coveredEntry r a, ⟨hx, hentryCost⟩, hh⟩ hmax
  intro x hx hh
  obtain ⟨U, m', hU, hmomU, _, _⟩ :=
    TwoAtomCountGate.exists_active_block_fullStationaryClass V hV.full hopt hphysical
      (by rwa [hV.density_eq]) (by rwa [hV.density_eq, hV.objective_eq])
      label hlabel hpositive (TwoAtomCountGate.blockCharge (S.coveredEntry r a))
      (Eventually.of_forall hmom) x hx.1
      (by simpa only [hV.objective_eq] using hx.2)
  have hU' : FullStationaryClass d c U m' := by
    rwa [hV.density_eq, hV.objective_eq] at hU
  have hglobalU : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → objective T - benchmark (density T) ≤
        objective U - benchmark (density U) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hU'.objective_eq, hU'.density_eq] using
      hglobal ν T hT
  obtain ⟨hguards, hownRows⟩ := TwoAtomCountGate.e2_own_count_data hU'
    hq hdq hvalue hderiv hgap hglobalU label hlabel hpositive x hx.1 hh hmomU hbu
  have hcost : TwoAtomCountGate.objective
      (μ.real {v | S.ρ v = a.val}) (μ.real {v | S.ρ v = r.val})
      (μ.real (S.D ∩ S.rootNeighborhood a)) (μ.real (S.D \ S.rootNeighborhood a)) x = c := by
    have h := hx.2
    dsimp only [aMass, bMass, uMass, eMass, label] at h
    rwa [hA, hB, hRl, hEl] at h
  obtain ⟨D, hDlaw⟩ := hdata x hx.1 hcost
  have hfixedLaw : D.law = PhysicalPrimal.countMeasure P.orderCap
      (PhysicalPrimal.withoutRegion P.laws {v | S.ρ v = a.val})
      (S.D ∩ S.rootNeighborhood a) (S.D \ S.rootNeighborhood a) := hDlaw
  refine ⟨-m', hguards, hownRows, ?_⟩
  rw [← hA, ← hB, ← hRl, ← hEl] at D
  exact ⟨D⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedE2SaturatedPositiveRegions
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_e2_zero_body_of_positive_regions
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
    hdq ▸ LowerE2Scalar.contact_density_mem hq
  obtain ⟨_, hell, _, _, hbonus, _⟩ :=
    S.e2_atom_contact_guards r hW hq hdq hvalue hderiv hgap hglobal
  have hatoms := S.covered_atoms_eq_root_or_saturated r a hW hd hgap hpair hzero hR hE
    hell.1 hbonus
  exact S.no_e2_zero_body_of_two_atoms r a hW hq hdq hvalue hderiv hgap hglobal
    hpair hzero hR hE hatoms
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedE2UnsaturatedZeroBody
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {W : Model Ω μ} {m : ℝ}
theorem not_e2_zero_body_of_no_saturated_partner
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hnosat : ∀ u : S.I, u ≠ r → ¬S.IsSaturatedAtomPair r u) : False := by
  obtain ⟨_, hell, _, _, hbonus, _⟩ := S.e2_atom_contact_guards r hW hq hdq hvalue hderiv hgap hglobal
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq
  exact S.not_zero_body_of_no_saturated_partner r hW hd hgap hell.1 hzero hbonus hnosat
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedE2ZeroBody
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_e2_saturated_zero_body
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) : False := by
  by_cases hR : μ (S.D ∩ S.rootNeighborhood a) = 0
  · exact S.no_e2_zero_body_R_null r a hW hq hdq hvalue hderiv hgap hglobal hpair hzero hR
  · by_cases hE : μ (S.D \ S.rootNeighborhood a) = 0
    · exact S.no_e2_zero_body_E_null r a hW hq hdq hvalue hderiv hgap hglobal hpair hzero hE
    · exact S.no_e2_zero_body_of_positive_regions r a hW hq hdq hvalue hderiv hgap hglobal
        hpair hzero (pos_iff_ne_zero.mpr hR) (pos_iff_ne_zero.mpr hE)
theorem no_e2_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) : False := by
  by_cases hsat : ∃ a : S.I, S.IsSaturatedAtomPair r a
  · obtain ⟨a, hpair⟩ := hsat
    exact S.no_e2_saturated_zero_body r a hW hq hdq hvalue hderiv hgap hglobal hpair hzero
  · exact S.not_e2_zero_body_of_no_saturated_partner r hW hq hdq hvalue hderiv hgap hglobal
      hzero (fun a _ hpair => hsat ⟨a, hpair⟩)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedE2HeadTrace
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
theorem no_e2_common_peak_head (R : S.ReverseRecovery) (r : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 10 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 2) (hr : r ∈ R.plateau)
    (hpeak : S.IsCommonForwardPeak d c r) : False := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], hq.2⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, _, hgamma⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  let I := {x | S.ρ x = r.val}
  have hzero : PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) I ≠ 0 :=
    fun hz => S.no_e2_zero_body r hW hq' hdq hvalue hderiv hgap hglobal hz
  have hpositive := lt_of_le_of_ne (bodyPositiveEnergy_nonnegative W I) (Ne.symm hzero)
  rw [hW.bodyPositiveEnergy_eq_physicalBody hd hgap I (S.hfibers r.val r.property).1]
    at hpositive
  have htrace := R.common_peak_head_positive_body_trace r hr hW hd hgap hpeak hpositive
  have hbudget := R.common_peak_head_square_budget r hr hW hd hgap hpeak hcard
  apply LowerE2Scalar.not_two_center_head_trace hq (measureReal_nonneg : 0 ≤ μ.real I)
    hgamma.le
  · simpa only [hm, sub_eq_add_neg] using hbudget
  · have hmissing : 1 - 2 * d = LowerE2Scalar.missingMass q := by rw [hdq]; ring
    simpa only [hmissing] using htrace
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedLowerE2NonuniversalQuarter
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.LowerE2Scalar
private theorem pairFloor_pos_through_two_fifteen {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (2 / 15)) : 0 < pairFloor q := by
  have hq2 : q ^ 2 ≤ (2 / 15 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hq.1 hq.2 2
  have hq4 : q ^ 4 ≤ (2 / 15 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hq.1 hq.2 4
  have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq.1 3
  have hP : 0 < pairNumerator q := by
    unfold pairNumerator
    nlinarith [hq.2]
  exact div_pos hP (mul_pos (by norm_num) (sq_pos_of_pos (denominator_pos hq.1)))
private theorem quarter_gap_pos_through_two_fifteen {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (2 / 15)) :
    (2 - multiplier q) / 16 <
      gapFloor q + multiplier q * (2 * pairFloor q) := by
  have hR : denominator q ≠ 0 := (denominator_pos hq.1).ne'
  have hq2p : 2 + q ≠ 0 := by linarith [hq.1]
  have hid :
      16 * (denominator q) ^ 2 * (q + 2) *
        (gapFloor q + multiplier q * (2 * pairFloor q) -
          (2 - multiplier q) / 16) =
      14 - 87 * q - 116 * q ^ 2 + 433 * q ^ 3 - 24 * q ^ 4 + 23 * q ^ 5 := by
    unfold gapFloor multiplier pairFloor pairNumerator
    field_simp
    unfold denominator
    ring
  have hq2 : q ^ 2 ≤ (2 / 15 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hq.1 hq.2 2
  have hq4 : q ^ 4 ≤ (2 / 15 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hq.1 hq.2 4
  have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq.1 3
  have hq5 : 0 ≤ q ^ 5 := pow_nonneg hq.1 5
  have hP : 0 < 14 - 87 * q - 116 * q ^ 2 + 433 * q ^ 3 -
      24 * q ^ 4 + 23 * q ^ 5 := by
    nlinarith [hq.2]
  rw [← hid] at hP
  have hmul : 0 < 16 * (denominator q) ^ 2 * (q + 2) := by
    have hRpos := denominator_pos hq.1
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hRpos)) (by linarith [hq.1])
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hmul).mp hP)
end Erdos1017.LowerE2Scalar
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
private theorem high_peak_ne_saturated_head
    {S : SelectedHighLowStructure W m} {i r u : S.I}
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) : i ≠ r := by
  intro heq
  subst r
  have hIi : MeasurableSet {x | S.ρ x = i.val} := (S.hfibers i.val i.property).1
  have hnot : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.H := by
    apply (ae_restrict_iff' hIi).mpr
    filter_upwards [compl_mem_ae_iff.mpr (hpair.high_head_null hW hd hgap hell)]
      with x hx hi hH
    exact hx ⟨hi, hH⟩
  obtain ⟨x, _, hxH, hxnot⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers i.val i.property).2.1.ne' (hhigh.and hnot)
  exact hxnot hxH
theorem exists_original_e2_peak_quarter_or_universal
    (S : SelectedHighLowStructure W m)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (0 : ℝ) (2 / 15))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    0 < forwardPeakGap d c m ∧ ∃ i : S.I,
      0 < S.originalAtomMass i ∧
      ((∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H) ∨
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.N)) ∧
      (∀ (v : Ω × Ω → ℝ), S.IsFullForwardFlow v →
        0 < S.forwardClassMass v i ∧
        ForwardPeak.massPeak (S.forwardClassMass v) = S.forwardClassMass v i ∧
        ForwardPeak.IsSeparatedPeak (S.forwardClassMass v) (forwardPeakGap d c m) i) ∧
      (∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i) ∧
      (2 * (c - m * d) + m + (-m) *
        (∑' k, (S.originalAtomMass k) ^ 2) ≤
          2 * (S.originalAtomMass i) ^ 2) ∧
      ((∑' k : {k : S.I // k ≠ i}, (S.originalAtomMass k.val) ^ 2) <
        (S.originalAtomMass i) ^ 2) ∧
      ((∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
        (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔
          S.ρ p.2 ≠ i.val)) ∨ 1 / 4 < S.originalAtomMass i) := by
  have hq' : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨hq.1, by linarith [hq.2]⟩
  have hqClosed : q ∈ Icc (0 : ℝ) (2 / 15) := ⟨hq.1.le, hq.2.le⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq'
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_gamma_floor hq' hdq hgap hglobal
  obtain ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, hmajority⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  refine ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, hmajority, ?_⟩
  rcases hside with hhigh | hneutral
  · right
    have hB : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3) := by
      rw [hdq]
      exact Benchmark.benchmark_e2_q hq'
    have hpairEq : 2 * LowerE2Scalar.pairFloor q = 3 * benchmark d - d := by
      have h := LowerE2Scalar.pairFloor_eq_twoHeadValue hq.1.le
      rw [← hB, ← hdq] at h
      exact h
    have hpairPos := LowerE2Scalar.pairFloor_pos_through_two_fifteen hqClosed
    have h3c : d < 3 * c := by linarith [hpairEq, hgap]
    obtain ⟨r, u, hpair, hcap⟩ :=
      S.exists_saturated_atom_pair_with_capacity hW hd hgap hell.2 h3c
    have hir : i ≠ r := high_peak_ne_saturated_head hhigh hpair hW hd hgap hell.2
    have hiu : i ≠ u := high_peak_ne_saturated_head hhigh hpair.symm hW hd hgap hell.2
    let _ : Countable S.I := S.hI.to_subtype
    have hfinite := Summable.sum_le_tsum (s := {i, r, u})
      (fun k _ => sq_nonneg (S.originalAtomMass k)) S.originalAtomMass_sq_summable
    have hnot : i ∉ ({r, u} : Finset S.I) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro hir hiu
    have hQ : (S.originalAtomMass i) ^ 2 + (S.originalAtomMass r) ^ 2 +
        (S.originalAtomMass u) ^ 2 ≤
        ∑' k, (S.originalAtomMass k) ^ 2 := by
      simpa only [Finset.sum_insert hnot, Finset.sum_pair hpair.1, add_assoc] using hfinite
    have hpairSq : 2 * S.originalAtomMass r * S.originalAtomMass u ≤
        (S.originalAtomMass r) ^ 2 + (S.originalAtomMass u) ^ 2 := by
      nlinarith [sq_nonneg (S.originalAtomMass r - S.originalAtomMass u)]
    change (3 * c - d) / 2 ≤ S.originalAtomMass r * S.originalAtomMass u at hcap
    have hcap2 : 3 * c - d ≤ 2 * S.originalAtomMass r * S.originalAtomMass u := by
      linarith [hcap]
    have hellpos : 0 < -m := hell.1
    have hQmul := mul_le_mul_of_nonneg_left hQ hellpos.le
    have hSqmul := mul_le_mul_of_nonneg_left hpairSq hellpos.le
    have hCapmul := mul_le_mul_of_nonneg_left hcap2 hellpos.le
    have hpairBound : 2 * LowerE2Scalar.pairFloor q < 3 * c - d := by
      linarith [hpairEq, hgap]
    have hPairmul := mul_lt_mul_of_pos_left hpairBound hellpos
    have hmneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
    have hscalar := LowerE2Scalar.quarter_gap_pos_through_two_fifteen hqClosed
    rw [← hmneg] at hscalar
    have hstrict : (2 + m) / 16 <
        2 * (c - m * d) + m + (-m) * (3 * c - d) := by
      nlinarith [hgamma, hscalar, hPairmul]
    have hmain : 2 * (c - m * d) + m + (-m) * (3 * c - d) ≤
        (2 + m) * (S.originalAtomMass i) ^ 2 := by
      nlinarith [hreserve, hQmul, hSqmul, hCapmul]
    by_contra hnotQuarter
    have hAquarter : S.originalAtomMass i ≤ 1 / 4 := le_of_not_gt hnotQuarter
    have hA2 : (S.originalAtomMass i) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      nlinarith [hA.le]
    have hcoef : 0 < 2 + m := by linarith [hell.2]
    have hA2mul := mul_le_mul_of_nonneg_left hA2 hcoef.le
    nlinarith
  · left
    exact S.neutral_atom_physical_adjacency i hW hd hgap hneutral
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- ConditionalMissingMassCap
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {W : Model Ω μ} {m : ℝ}
def missingMassCapRadius (d c m A : ℝ) : ℝ :=
  Real.sqrt (((2 + m) * A ^ 2 - (2 * (c - m * d) + m)) / (-m))
theorem IsFullForwardFlow.avoiding_common_peak_budget
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
    (hq : S.IsFullForwardFlow q) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (i : S.I) (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L)
    (hpeak : ForwardPeak.massPeak (S.forwardClassMass q) = S.forwardClassMass q i)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) :
    S.forwardClassMass q i = S.originalAtomMass i ∧
      2 * (c - m * d) + m ≤ 2 * (S.originalAtomMass i) ^ 2 +
        m * (1 - 2 * density hq.endpoint) := by
  have hmass := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  have hcost := hq.objective_le_peak_sq hW hd hgap
  rw [hpeak, hmass] at hcost
  change objective hq.endpoint ≤ (S.originalAtomMass i) ^ 2 at hcost
  have he := hq.energy_nonnegative hW hd hgap
  have hb := hq.endpoint_budget hW
  exact ⟨hmass, by nlinarith⟩
theorem IsFullForwardFlow.avoiding_common_peak_pair_budget
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
    (hq : S.IsFullForwardFlow q) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (i : S.I) (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L)
    (hpeak : ForwardPeak.massPeak (S.forwardClassMass q) = S.forwardClassMass q i)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) (k : S.I) (hki : k ≠ i) :
    2 * (c - m * d) + m ≤ (2 + m) * (S.originalAtomMass i) ^ 2 +
      m * (S.forwardClassMass q k) ^ 2 := by
  have hp := hq.classMass_properties
  have hsq : Summable (fun j => (S.forwardClassMass q j) ^ 2) :=
    hp.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      nlinarith [(hp.1 j).1, (hp.1 j).2])
  have htwo := (hsq.sum_le_tsum {i, k} (fun _ _ => sq_nonneg _)).trans_eq
    (hq.missing_density_eq_classMass_sq hW hd hgap).symm
  simp only [Finset.sum_pair hki.symm] at htwo
  obtain ⟨hmass, hbudget⟩ := hq.avoiding_common_peak_budget hW hd hgap i hnonlow hpeak havoid
  rw [hmass] at htwo
  have hmul := mul_le_mul_of_nonpos_left htwo (hW.strict_gap_structure hd hgap).multiplier_neg.le
  nlinarith
theorem IsFullForwardFlow.missingMassCapRadius_properties
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
    (hq : S.IsFullForwardFlow q) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (i : S.I) (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L)
    (hpeak : ForwardPeak.massPeak (S.forwardClassMass q) = S.forwardClassMass q i)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) :
    0 ≤ ((2 + m) * (S.originalAtomMass i) ^ 2 - (2 * (c - m * d) + m)) / (-m) ∧
      0 ≤ missingMassCapRadius d c m (S.originalAtomMass i) ∧
      2 * (c - m * d) + m = (2 + m) * (S.originalAtomMass i) ^ 2 +
        m * (missingMassCapRadius d c m (S.originalAtomMass i)) ^ 2 := by
  have hp := hq.classMass_properties
  have hsq : Summable (fun j => (S.forwardClassMass q j) ^ 2) :=
    hp.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      nlinarith [(hp.1 j).1, (hp.1 j).2])
  have hsingle := (hsq.le_tsum i (fun _ _ => sq_nonneg _)).trans_eq
    (hq.missing_density_eq_classMass_sq hW hd hgap).symm
  obtain ⟨hmass, hbudget⟩ := hq.avoiding_common_peak_budget hW hd hgap i hnonlow hpeak havoid
  rw [hmass] at hsingle
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hmul := mul_le_mul_of_nonpos_left hsingle hm.le
  have hnum : 0 ≤ (2 + m) * (S.originalAtomMass i) ^ 2 - (2 * (c - m * d) + m) := by
    nlinarith
  have hrad := div_nonneg hnum (neg_nonneg.mpr hm.le)
  refine ⟨hrad, Real.sqrt_nonneg _, ?_⟩
  have hsqrt := Real.sq_sqrt hrad
  have hdiv := (div_mul_cancel₀
    ((2 + m) * (S.originalAtomMass i) ^ 2 - (2 * (c - m * d) + m)) (neg_ne_zero.mpr hm.ne))
  change (missingMassCapRadius d c m (S.originalAtomMass i)) ^ 2 = _ at hsqrt
  rw [← hsqrt] at hdiv
  nlinarith
private theorem mass_le_radius_of_budget {gamma m A R b : ℝ}
    (hm : m < 0) (hR : 0 ≤ R)
    (hidentity : gamma = (2 + m) * A ^ 2 + m * R ^ 2)
    (hbudget : gamma ≤ (2 + m) * A ^ 2 + m * b ^ 2) : b ≤ R := by
  by_contra h
  have hb : R < b := lt_of_not_ge h
  have hsq : R ^ 2 < b ^ 2 := by nlinarith
  have hmul := mul_lt_mul_of_neg_left hsq hm
  linarith
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
theorem ae_diffuse_missing_le_radius_of_guard (S : SelectedHighLowStructure W m)
    {d c A R : ℝ} (hA : 0 < A) (hm : m < 0) (hR : 0 ≤ R)
    (hidentity : 2 * (c - m * d) + m = (2 + m) * A ^ 2 + m * R ^ 2)
    (hguard : 2 * (1 + m) * A ^ 2 < 2 * (c - m * d) + m)
    (hcontrolled : ∀ b ∈ Ioc (0 : ℝ) A,
      0 < μ (S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x}) →
        2 * (c - m * d) + m ≤ (2 + m) * A ^ 2 + m * b ^ 2) :
    R < A ∧ ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.H → S.outsideSectionMass x ≤ R := by
  have hRA : R < A := by
    by_contra h
    have hAR := le_of_not_gt h
    have hsq : A ^ 2 ≤ R ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonpos_left hsq hm.le
    nlinarith
  refine ⟨hRA, ?_⟩
  have hall : ∀ᵐ x ∂μ, ∀ b : ℚ, R < (b : ℝ) → (b : ℝ) < A →
      x ∈ S.D → x ∈ S.H → S.outsideSectionMass x ≤ (b : ℝ) := by
    rw [ae_all_iff]
    intro b
    by_cases hb : R < (b : ℝ) ∧ (b : ℝ) < A
    · have hnull : μ (S.D ∩ S.H ∩ {x | (b : ℝ) < S.outsideSectionMass x}) = 0 := by
        by_contra hn
        have hp : 0 < μ (S.D ∩ S.H ∩ {x | (b : ℝ) < S.outsideSectionMass x}) :=
          pos_iff_ne_zero.mpr hn
        have hbudget := hcontrolled b ⟨hR.trans_lt hb.1, hb.2.le⟩ hp
        exact (not_lt_of_ge (mass_le_radius_of_budget hm hR hidentity hbudget)) hb.1
      have hnot : ∀ᵐ x ∂μ, x ∉ S.D ∩ S.H ∩ {x | (b : ℝ) < S.outsideSectionMass x} := by
        rw [ae_iff]
        have he : {x | ¬x ∉ S.D ∩ S.H ∩ {x | (b : ℝ) < S.outsideSectionMass x}} =
            S.D ∩ S.H ∩ {x | (b : ℝ) < S.outsideSectionMass x} := by
          ext x
          simp only [mem_ofPred_eq, not_not]
        rw [he]
        exact hnull
      filter_upwards [hnot] with x hx _ _ hxD hxH
      exact le_of_not_gt (fun hlt => hx ⟨⟨hxD, hxH⟩, hlt⟩)
    · exact Eventually.of_forall (fun _ h₁ h₂ => False.elim (hb ⟨h₁, h₂⟩))
  filter_upwards [hall] with x hx hxD hxH
  by_contra h
  have hlt : R < min A (S.outsideSectionMass x) := lt_min hRA (lt_of_not_ge h)
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn hlt
  have hbA := hb₂.trans_le (min_le_left _ _)
  have hbs := hb₂.trans_le (min_le_right _ _)
  exact (not_lt_of_ge (hx b hb₁ hbA hxD hxH)) hbs
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem ae_nonpeak_high_outside_le (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m) (i : S.I) (R : ℝ)
    (hatomic : ∀ k : S.I, k ≠ i →
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H) →
      S.originalAtomMass k + μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) ≤ R)
    (hdiffuse : ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.H → S.outsideSectionMass x ≤ R) :
    ∀ᵐ x ∂μ, x ∈ S.H → S.ρ x ≠ i → S.outsideSectionMass x ≤ R := by
  let : Countable S.I := S.hI.to_subtype
  have hall : ∀ᵐ x ∂μ, ∀ k : S.I, S.ρ x = k → x ∈ S.H → k ≠ i →
      S.outsideSectionMass x ≤ R := by
    rw [ae_all_iff]
    intro k
    rcases S.hfiberClass k k.property with hH | hL | hN
    · have he := (ae_restrict_iff' (S.hfibers k k.property).1).mp
        (S.ae_outsideSectionMass_eq_missingRegion_on_fiber hW k k.property)
      filter_upwards [he] with x hx hxk _ hki
      rw [hx hxk]
      have hb := hatomic k hki hH
      have hn := S.originalAtomMass_summable.1 k
      linarith
    · have hl := (ae_restrict_iff' (S.hfibers k k.property).1).mp hL
      filter_upwards [hl] with x hx hxk hxH _
      exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hxH (hx hxk))
    · have hn := (ae_restrict_iff' (S.hfibers k k.property).1).mp hN
      filter_upwards [hn] with x hx hxk hxH _
      exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 hxH (hx hxk))
  filter_upwards [hall, hdiffuse] with x ha hd hxH hxi
  by_cases hxD : x ∈ S.D
  · exact hd hxD hxH
  · have hxU : x ∈ ⋃ r ∈ S.I, {x | S.ρ x = r} := by
      simpa only [S.hDeq, mem_compl_iff, not_not] using hxD
    obtain ⟨r, hr⟩ := mem_iUnion.mp hxU
    obtain ⟨hrI, hxr⟩ := mem_iUnion.mp hr
    exact ha ⟨r, hrI⟩ hxr hxH (fun he => hxi (hxr.trans (congrArg Subtype.val he)))
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem IsFullForwardFlow.low_atom_mass_le_of_recipient_bound
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
    (hq : S.IsFullForwardFlow q) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (i : S.I) (R : ℝ)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i)
    (hrecipients : ∀ᵐ x ∂μ, x ∈ S.H → S.ρ x ≠ i → S.outsideSectionMass x ≤ R)
    (j : S.I) (hjL : ∀ᵐ y ∂μ.restrict {y | S.ρ y = j}, y ∈ S.L) :
    S.originalAtomMass j ≤ R := by
  by_contra h
  have hpair : ∀ᵐ p ∂μ.prod μ, S.ρ p.2 = j → q p = 0 := by
    filter_upwards [hq.support, havoid, hq.ae_atom_source_mass_le_recipient_missing hW j,
      Measure.quasiMeasurePreserving_fst.ae hrecipients] with p hs ha hm hr hyj
    by_contra hq0
    exact h ((hm hq0 hyj).trans (hr (hs hq0).2.1 (ha hq0)))
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hpair
  have hnested := Measure.ae_ae_of_ae_prod hswap
  obtain ⟨y, hyj, hyL, hys, hyp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers j j.property).2.1.ne'
    (hjL.and ((ae_restrict_of_ae hq.supply).and (ae_restrict_of_ae hnested)))
  have hz : MissingFlow.supply μ q y = 0 :=
    integral_eq_zero_of_ae (hyp.mono (fun _ hx => hx hyj))
  rw [indicator_of_mem hyL] at hys
  linarith
theorem exists_conditional_missing_mass_cap (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∃ i : S.I,
      0 < S.originalAtomMass i ∧
      ((∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.H) ∨
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.N)) ∧
      (∀ (u : Ω × Ω → ℝ), S.IsFullForwardFlow u →
        0 < S.forwardClassMass u i ∧
        ForwardPeak.massPeak (S.forwardClassMass u) = S.forwardClassMass u i ∧
        ForwardPeak.IsSeparatedPeak (S.forwardClassMass u) (forwardPeakGap d c m) i) ∧
      (∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ k : S.I, k ≠ i →
        S.originalAtomMass k ≤ S.originalAtomMass i - ε) ∧
      0 ≤ ((2 + m) * (S.originalAtomMass i) ^ 2 - (2 * (c - m * d) + m)) / (-m) ∧
      (∀ k : S.I, k ≠ i →
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H) →
        S.originalAtomMass k + μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) ≤
          missingMassCapRadius d c m (S.originalAtomMass i)) ∧
      (∀ k : S.I, k ≠ i →
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.N) →
        S.originalAtomMass k ≤ missingMassCapRadius d c m (S.originalAtomMass i)) ∧
      (2 * (1 + m) * (S.originalAtomMass i) ^ 2 < 2 * (c - m * d) + m →
        missingMassCapRadius d c m (S.originalAtomMass i) < S.originalAtomMass i ∧
        (∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.H →
          S.outsideSectionMass x ≤ missingMassCapRadius d c m (S.originalAtomMass i)) ∧
        ∀ j : S.I, (∀ᵐ y ∂μ.restrict {y | S.ρ y = j}, y ∈ S.L) →
          S.originalAtomMass j ≤ missingMassCapRadius d c m (S.originalAtomMass i)) := by
  obtain ⟨_, i, hA, hside, hpeak, _, hlarge, hgapOriginal, hcontrolled⟩ :=
    S.exists_unique_largest_original_forward_peak hW hd hgap
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  obtain ⟨hrad, hR, hidentity⟩ := hq.missingMassCapRadius_properties
    hW hd hgap i hnonlow (hpeak q hq).2.1 havoid
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hhigh : ∀ k : S.I, k ≠ i →
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H) →
      S.originalAtomMass k + μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) ≤
        missingMassCapRadius d c m (S.originalAtomMass i) := by
    intro k hki hkH
    have hu := hq.atomRedirect_of_stationary hW k k.property hkH
    have hne : (k : Lp ℝ 2 μ) ≠ i := fun he => hki (Subtype.ext he)
    have hstill := S.atomRedirect_avoids k i hne q havoid
    have hb := hu.avoiding_common_peak_pair_budget hW hd hgap i hnonlow
      (hpeak _ hu).2.1 hstill k hki
    have hmass : S.forwardClassMass (S.atomRedirect k q) k =
        S.originalAtomMass k + μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) := by
      rw [S.forwardClassMass_eq_fiber]
      exact hq.atomRedirect_endpoint_mass hW k k.property hkH
    rw [hmass] at hb
    exact mass_le_radius_of_budget hm hR hidentity hb
  refine ⟨i, hA, hside, hpeak, hlarge, hgapOriginal, hrad, hhigh, ?_, ?_⟩
  · intro k hki hkN
    have hb := hq.avoiding_common_peak_pair_budget hW hd hgap i hnonlow
      (hpeak q hq).2.1 havoid k hki
    have hmass : S.forwardClassMass q k = S.originalAtomMass k :=
      hq.classMass_eq_original_of_neutral k hkN
    rw [hmass] at hb
    exact mass_le_radius_of_budget hm hR hidentity hb
  · intro hguard
    obtain ⟨hRA, hdiffuse⟩ := S.ae_diffuse_missing_le_radius_of_guard
      hA hm hR hidentity hguard hcontrolled
    have hrecipients := S.ae_nonpeak_high_outside_le hW i _ hhigh hdiffuse
    exact ⟨hRA, hdiffuse, fun j hjL =>
      hq.low_atom_mass_le_of_recipient_bound hW i _ havoid hrecipients j hjL⟩
theorem gamma_guard_of_multiplier_le_neg_one (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hm : m ≤ -1) (i : S.I) :
    2 * (1 + m) * (S.originalAtomMass i) ^ 2 < 2 * (c - m * d) + m := by
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg (show 1 + m ≤ 0 by linarith)
    (sq_nonneg (S.originalAtomMass i))
  linarith [(hW.strict_gap_structure hd hgap).gamma_pos]
theorem gamma_guard_of_two_peak_sq_le_missing (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (i : S.I) (hsq : 2 * (S.originalAtomMass i) ^ 2 ≤ 1 - 2 * d) :
    2 * (1 + m) * (S.originalAtomMass i) ^ 2 < 2 * (c - m * d) + m := by
  by_cases hm : m ≤ -1
  · exact S.gamma_guard_of_multiplier_le_neg_one hW hd hgap hm i
  · have hmpos : 0 < 1 + m := by linarith
    have hbase := Benchmark.benchmark_ge_missing ⟨hd.1.le, hd.2.le⟩
    have hdelta : 0 < 2 * c - (1 - 2 * d) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsq hmpos.le
    nlinarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedE2PrivateRadius
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.LowerE2Scalar
private theorem gapFloor_gt_delta_quarter {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    (1 - multiplier q) / 4 < gapFloor q := by
  have hR : denominator q ≠ 0 := (denominator_pos hq.1.le).ne'
  have hq2 : q + 2 ≠ 0 := by linarith [hq.1]
  have hq2' : 2 + q ≠ 0 := by linarith [hq.1]
  have hidentity : gapFloor q - (1 - multiplier q) / 4 =
      q * (q - 1) ^ 2 / (2 * denominator q * (q + 2)) := by
    unfold gapFloor multiplier
    field_simp [hq2']
    unfold denominator
    ring
  rw [← sub_pos, hidentity]
  apply div_pos
  · have hq1 : 0 < 1 - q := by linarith [hq.2]
    have hs : 0 < (q - 1) ^ 2 := by nlinarith [sq_pos_of_pos hq1]
    exact mul_pos hq.1 hs
  · exact mul_pos (mul_pos (by norm_num) (denominator_pos hq.1.le))
      (by linarith [hq.1])
end Erdos1017.LowerE2Scalar
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m q : ℝ}
theorem FullStationaryClass.e2_intercept_guard (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    (1 + m) / 4 < 2 * (c - m * d) + m := by
  obtain ⟨hm, _, hγ⟩ := hW.e2_gamma_floor hq hdq hgap hglobal
  have hscalar := LowerE2Scalar.gapFloor_gt_delta_quarter hq
  rw [hm]
  rw [hm] at hγ
  nlinarith
end Erdos1017.CappedModel
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
theorem private_e2_radius_bounds (i r u : S.I) (hru : r ≠ u)
    (hp : R.plateau = {r, u})
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.twoCenterPrivate r u)
    (hmax : ∀ k : S.I, S.originalAtomMass k ≤ S.originalAtomMass i)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    let B := missingMassCapRadius d c m (S.originalAtomMass i)
    0 ≤ B ∧
      (-m) * B ^ 2 = (2 + m) * (S.originalAtomMass i) ^ 2 -
        (2 * (c - m * d) + m) ∧
      B < S.originalAtomMass i ∧
      S.originalAtomMass r ≤ B ∧ S.originalAtomMass u ≤ B ∧
      ∀ k : S.I, 0 < μ (S.twoCenterPrivate u r ∩ {x | S.ρ x = k.val}) →
        S.originalAtomMass k + S.originalAtomMass u ≤ B := by
  let B := missingMassCapRadius d c m (S.originalAtomMass i)
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  obtain ⟨_, hell, _⟩ := hW.e2_gamma_floor hq hdq hgap hglobal
  have hintercept := hW.e2_intercept_guard hq hdq hgap hglobal
  have hthird := R.private_atom_mass_lt_third i r u hru hW hd hgap hp
    hintercept hprivate
  have hApos : 0 < S.originalAtomMass i :=
    ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ _)
  have hA2 : (S.originalAtomMass i) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
    change S.originalAtomMass i < 1 / 3 at hthird
    nlinarith [hApos]
  have hδ : 0 < 1 + m := by linarith [hell.2]
  have hguard : 2 * (1 + m) * (S.originalAtomMass i) ^ 2 <
      2 * (c - m * d) + m := by
    have hsmall : 2 * (S.originalAtomMass i) ^ 2 < (1 / 4 : ℝ) := by
      nlinarith [hA2]
    have hmul := mul_lt_mul_of_pos_left hsmall hδ
    nlinarith [hmul, hintercept]
  obtain ⟨j, _, _, hjpeak, hjlargest, _, _, hhighcap, hneutralcap, htail⟩ :=
    S.exists_conditional_missing_mass_cap hW hd hgap
  have hji : j = i := by
    by_contra hne
    have hlt := hjlargest i (fun h => hne h.symm)
    have hle := hmax j
    linarith
  subst j
  obtain ⟨hBlt, _, hLowcap⟩ := htail hguard
  have hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H :=
    hprivate.mono (fun _ hx => hx.1.1.1)
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L :=
    hhigh.mono (fun _ hx hy => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hy)
  obtain ⟨v, hv, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  obtain ⟨_, hBnonneg, hidentity⟩ := hv.missingMassCapRadius_properties
    hW hd hgap i hnonlow (hjpeak v hv).2.1 havoid
  have hneq := R.private_atom_ne_heads i r u hp hprivate
  have hhead (k : S.I) (hk : k ∈ R.plateau) (hki : k ≠ i) :
      S.originalAtomMass k ≤ B := by
    rcases S.eligibleReverseAtom_low_or_neutral k (R.plateau_eligible k hk) with hL | hN
    · exact hLowcap k hL
    · exact hneutralcap k hki hN
  have hr : r ∈ R.plateau := by rw [hp]; simp
  have hu : u ∈ R.plateau := by rw [hp]; simp
  have hrbound := hhead r hr hneq.1.symm
  have hubound := hhead u hu hneq.2.symm
  refine ⟨hBnonneg, ?_, hBlt, hrbound, hubound, ?_⟩
  · nlinarith [hidentity]
  intro k hkpos
  have hkhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.H :=
    S.high_fiber_of_positive_high_subset k
      (S.twoCenterPrivate u r ∩ {x | S.ρ x = k.val}) hkpos
      (fun _ hx => hx.1.1.1.1) (fun _ hx => hx.2)
  have hki : k ≠ i := by
    intro heq
    subst k
    have hglobalPrivate := (ae_restrict_iff' (S.hfibers i.val i.property).1).mp hprivate
    obtain ⟨x, hx, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hkpos.ne' (ae_restrict_of_ae hglobalPrivate)
    exact Set.disjoint_left.mp (S.twoCenter_patterns_disjoint r u).1
      (hgood hx.2) hx.1
  have hcap := hhighcap k hki hkhigh
  have hmissing := S.ae_atomMass_le_outsideSectionMass_on_missing hW u
  have hrow := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp
    (S.ae_outsideSectionMass_eq_missingRegion_on_fiber hW k.val k.property)
  obtain ⟨x, hx, hxmissing, hxrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hkpos.ne' ((ae_restrict_of_ae hmissing).and (ae_restrict_of_ae hrow))
  have huN : x ∈ KernelOperator.wholeFiberMissingSet S.ρ u.val := hx.1.1.2
  have haubound := hxmissing huN
  rw [hxrow hx.2] at haubound
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedTwoCenterHeadDegree
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem head_mass_add_fraction_integral (r : S.I) (hr : r ∈ R.plateau) :
    μ.real {x | S.ρ x = r.val} + (∫ x, R.headFraction r x ∂μ) = R.height := by
  have hcode := (R.data.code_mem_iff_plateauLabels R.codePlateau R.active_codePlateau r).mpr hr
  have hm := (R.mass_eq_iff (R.data.code r)).mpr hcode
  have hbase : R.data.a (R.data.code r) = μ.real {x | S.ρ x = r.val} := by
    rw [R.data.ha]
    simp only [reverseAtomMass, R.data.label_at_code r (R.plateau_eligible r hr)]
  rwa [ReverseAssignment.mass, hbase, ← (R.headFraction_properties r).2.2] at hm
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_headFraction_le_one (r : S.I) :
    ∀ᵐ x ∂μ, R.headFraction r x ≤ 1 := by
  have hb := (ae_restrict_iff' S.hpartition.1).mp
    ((R.feasible.box (R.data.code r)).mono (fun _ hx => hx.2))
  filter_upwards [hb] with x hx
  by_cases hH : x ∈ S.H
  · simpa only [headFraction, MissingFlow.RestrictedAtomicAssignment.liftFraction,
      indicator_of_mem hH] using hx hH
  · simp only [headFraction, MissingFlow.RestrictedAtomicAssignment.liftFraction,
      indicator_of_notMem hH, zero_le_one]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem wholeRowDegree_le_one_sub_height (r : S.I) (hr : r ∈ R.plateau) :
    wholeRowDegree r.val ≤ 1 - R.height := by
  let I : Set Ω := {x | S.ρ x = r.val}
  let J : Set Ω := {x | 0 < r.val x}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hJ : MeasurableSet J :=
    measurableSet_lt (measurable_const (a := (0 : ℝ))) (Lp.stronglyMeasurable r.val).measurable
  have hiI : Integrable (I.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hI
  have hiJ : Integrable (J.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hJ
  have hiF := (R.headFraction_properties r).1
  have hzero := (ae_restrict_iff' hI).mp (S.root_row_zero_on_fiber r)
  have hnotH := (ae_restrict_iff' hI).mp (R.plateau_eligible r hr)
  have hpoint : ∀ᵐ x ∂μ,
      J.indicator (fun _ => (1 : ℝ)) x + I.indicator (fun _ => (1 : ℝ)) x +
        R.headFraction r x ≤ 1 := by
    filter_upwards [hzero, hnotH, R.ae_headFraction_le_one r,
      R.headFraction_zero_off_missing r hr] with x hz hn hbound hsupport
    by_cases hxI : x ∈ I
    · have hxJ : x ∉ J := by
        change ¬0 < r.val x
        rw [hz hxI]
        exact lt_irrefl 0
      have hfrac : R.headFraction r x = 0 := by
        simp only [headFraction, MissingFlow.RestrictedAtomicAssignment.liftFraction,
          indicator_of_notMem (hn hxI)]
      simp only [indicator_of_notMem hxJ, indicator_of_mem hxI, hfrac,
        zero_add, add_zero, le_refl]
    · by_cases hxJ : x ∈ J
      · have hmissing : x ∉ KernelOperator.wholeFiberMissingSet S.ρ r.val := by
          intro h
          exact not_lt_of_ge h.2 hxJ
        simp only [indicator_of_mem hxJ, indicator_of_notMem hxI,
          hsupport hmissing, add_zero, le_refl]
      · simpa only [indicator_of_notMem hxJ, indicator_of_notMem hxI,
          zero_add] using hbound
  have hint := integral_mono_ae ((hiJ.add hiI).add hiF) (integrable_const (1 : ℝ)) hpoint
  rw [integral_add' (hiJ.add hiI) hiF, integral_add' hiJ hiI,
    integral_indicator hI, setIntegral_const, smul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul] at hint
  have hdegree : (∫ x, J.indicator (fun _ => (1 : ℝ)) x ∂μ) = wholeRowDegree r.val := by
    rfl
  rw [hdegree] at hint
  have hmass := R.head_mass_add_fraction_integral r hr
  change μ.real I + _ = R.height at hmass
  linarith
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem mean_head_degree_inner_le (r u : S.I) (hr : r ∈ R.plateau)
    (hu : u ∈ R.plateau) {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) -
        Lp.const 2 μ (1 : ℝ)⟫ ≤ 1 - R.height - 2 * d := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hhead (v : S.I) : ⟪g, S.normalizedHead v⟫ = wholeRowDegree v.val := by
    rw [real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers v.val v.property).2.1 g _
      (wholeRowFiber_degree W m S.ρ v.val (S.hfibers v.val v.property).2.2.2)
  have hone : ⟪g, Lp.const 2 μ (1 : ℝ)⟫ = 2 * d := by
    change ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ = _
    rw [← weighted_adjacency_eq, weightedPairIntegral_one]
    have hdW := hW.density_eq
    unfold density at hdW
    change (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 = d at hdW
    linarith
  change ⟪g, (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) -
    Lp.const 2 μ (1 : ℝ)⟫ ≤ _
  rw [inner_sub_right, real_inner_smul_right, inner_add_right, hhead r, hhead u, hone]
  linarith [R.wholeRowDegree_le_one_sub_height r hr,
    R.wholeRowDegree_le_one_sub_height u hu]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem mean_head_degree_inner_neg_of_height_gt_missing
    (r u : S.I) (hr : r ∈ R.plateau) (hu : u ∈ R.plateau)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hheight : 1 - 2 * d < R.height) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) -
        Lp.const 2 μ (1 : ℝ)⟫ < 0 := by
  have hbound := R.mean_head_degree_inner_le r u hr hu hW
  linarith
private theorem e2_gapFloor_gt_missing_square {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    2 * (1 - LowerE2Scalar.multiplier q) * (LowerE2Scalar.missingMass q) ^ 2 <
      LowerE2Scalar.gapFloor q := by
  let P : ℝ := 17 * q ^ 6 + 86 * q ^ 5 + 14 * q ^ 4 -
    500 * q ^ 3 - 455 * q ^ 2 - 122 * q - 12
  have hq4 : q ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hq.1.le hq.2 4
  have hq5 : q ^ 5 ≤ (1 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ hq.1.le hq.2 5
  have hq6 : q ^ 6 ≤ (1 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ hq.1.le hq.2 6
  have hP : P < 0 := by
    dsimp only [P]
    nlinarith [sq_nonneg q, pow_nonneg hq.1.le 3, hq.1]
  have hQ := LowerE2Scalar.denominator_pos hq.1.le
  have hQne := hQ.ne'
  have hq2 : 2 + q ≠ 0 := by linarith [hq.1]
  have hid : 16 * LowerE2Scalar.denominator q ^ 4 *
      (LowerE2Scalar.gapFloor q - 2 * (1 - LowerE2Scalar.multiplier q) *
        (LowerE2Scalar.missingMass q) ^ 2) = -9 * q ^ 2 * P := by
    dsimp only [LowerE2Scalar.gapFloor, LowerE2Scalar.multiplier,
      LowerE2Scalar.missingMass, P]
    field_simp
    unfold LowerE2Scalar.denominator
    ring
  have hpositive : 0 < -9 * q ^ 2 * P :=
    mul_pos_of_neg_of_neg (by nlinarith [sq_pos_of_pos hq.1]) hP
  rw [← hid] at hpositive
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity :
    0 < 16 * LowerE2Scalar.denominator q ^ 4)).mp hpositive)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem e2_height_gt_missing (r u : S.I) (hru : r ≠ u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hp : R.plateau = {r, u}) : 1 - 2 * d < R.height := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_gamma_floor hq hdq hgap hglobal
  have hcard : R.plateau.card = 2 := by rw [hp, Finset.card_pair hru]
  have hb := R.isFullReverseFlow.plateau_budget hW hd hgap R.plateau R.height
    (R.classMass_le hW) (fun v hv => (R.classMass_eq_iff hW v).mpr hv)
  rw [hcard] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have henergy := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hpaid : 2 * (c - m * d) + m ≤ 2 * (1 + m) * R.height ^ 2 := by
    nlinarith only [hb.1, hb.2, henergy]
  have hgapSquare := e2_gapFloor_gt_missing_square hq
  have hmissing : LowerE2Scalar.missingMass q = 1 - 2 * d := by linarith [hdq]
  rw [hmissing, ← neg_eq_iff_eq_neg.mpr hm] at hgapSquare
  by_contra hn
  have ht : R.height ≤ 1 - 2 * d := le_of_not_gt hn
  have hsq : R.height ^ 2 ≤ (1 - 2 * d) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ 1 - 2 * d + R.height by linarith [R.height_pos])
    nlinarith only [hp]
  have hcoef : 0 ≤ 2 * (1 + m) := by linarith [hell.2]
  have hscaled := mul_le_mul_of_nonneg_left hsq hcoef
  nlinarith [hgamma, hpaid, hgapSquare, hscaled]
theorem e2_mean_head_degree_inner_neg (r u : S.I) (hru : r ≠ u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hp : R.plateau = {r, u}) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) -
        Lp.const 2 μ (1 : ℝ)⟫ < 0 := by
  exact R.mean_head_degree_inner_neg_of_height_gt_missing r u
    (by rw [hp]; simp) (by rw [hp]; simp)
    hW (R.e2_height_gt_missing r u hru hW hq hdq hgap hglobal hp)
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedTwoCenterDeficits
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem private_degree_gt_head (r u : S.I) (hr : r ∈ R.plateau)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (C : Set Ω) (hC : MeasurableSet C) (hCpos : 0 < μ C)
    (hCprivate : C ⊆ S.twoCenterPrivate r u) :
    wholeRowDegree r.val < ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      KernelOperator.normalizedSetL2 C hC⟫ := by
  let I := {x | S.ρ x = r.val}
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hI := (S.hfibers r.val r.property).1
  have hIpos := (S.hfibers r.val r.property).2.1
  have hCmiss : C ⊆ KernelOperator.wholeFiberMissingSet S.ρ r.val :=
    fun x hx => (hCprivate hx).1.2
  have hzero := KernelOperator.ae_zero_fiber_prod_missingSet (shiftedKernel W m)
    S.ρ S.hρ r.val ((S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.1))
    (shiftedKernel_measurable W m) (hW.moment_mem.mono (fun _ hp => hp.1))
  have hzeroC : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict C),
      shiftedKernel W m p.1 p.2 = 0 :=
    ae_mono (Measure.prod_mono le_rfl (Measure.restrict_mono hCmiss le_rfl)) hzero
  have hdegreeI := wholeRowFiber_degree W m S.ρ r.val
    (S.hfibers r.val r.property).2.2.2
  have hhighiff := ae_fiber_high_iff (S := S)
  have hcover := S.hcoverage
  have hrelation := S.hrelation
  have hgood : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict C),
      wholeRowDegree r.val < g p.2 := by
    filter_upwards [hzeroC,
      ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) hcover,
      ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) hrelation,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hC),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hhighiff),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae hhighiff),
      Measure.quasiMeasurePreserving_fst.ae hdegreeI]
      with p hz hc hrel hx hy hfirst hsecond hdegree
    have hrx : S.ρ p.1 = r.val := hx
    have hhigh : p.2 ∈ S.H := (hCprivate hy).1.1.1
    have hyne : S.ρ p.2 ≠ r.val := by
      intro hρ
      exact ((hsecond r hρ).mp hhigh) (R.plateau_eligible r hr)
    have hactual : p ∈ actualZeroRelation W m S.ρ := by
      rcases hc hz with hsame | hactual
      · obtain ⟨v, _, hvx, hvy⟩ := hsame
        have hvr : v = r.val := hvx.symm.trans hrx
        exact False.elim (hyne (hvy.trans hvr))
      · exact hactual
    rcases hrel hactual with h | h
    · exact False.elim (((hfirst r hrx).mp h.1) (R.plateau_eligible r hr))
    · exact hdegree ▸ h.2.2
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIpos.ne'
    (Measure.ae_ae_of_ae_prod hgood)
  exact KernelOperator.normalizedSetL2_inner_gt_of_ae_gt C hC hCpos g _ hx
theorem private_cross_le_headPairing (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hdegree0 : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) -
        Lp.const 2 μ (1 : ℝ)⟫ < 0)
    (C : Set Ω) (hC : MeasurableSet C) (hCpos : 0 < μ C)
    (hCprivate : C ⊆ S.twoCenterPrivate r u) :
    schurForm W m (S.normalizedHead u) (KernelOperator.normalizedSetL2 C hC) ≤
      S.headPairing r u := by
  let a := S.normalizedHead r
  let b := S.normalizedHead u
  let z := KernelOperator.normalizedSetL2 (μ := μ) C hC
  let e := Lp.const 2 μ (1 : ℝ)
  let g := adjacencyOperator W e
  let B := schurForm W m
  let ν := 2 * (c - m * d)
  let f₀ := (1 / 2 : ℝ) • (a + b) - e
  let fC := z - a
  have hr : r ∈ R.plateau := by rw [hp]; simp
  have hdegreeHead : ⟪g, a⟫ = wholeRowDegree r.val := by
    change ⟪g, KernelOperator.normalizedSetL2 _ _⟫ = _
    exact KernelOperator.normalizedSetL2_inner_eq_of_ae_eq _ _
      (S.hfibers r.val r.property).2.1 g _
      (wholeRowFiber_degree W m S.ρ r.val (S.hfibers r.val r.property).2.2.2)
  have hdegreeC : 0 < ⟪g, fC⟫ := by
    change 0 < ⟪g, z - a⟫
    rw [inner_sub_right, hdegreeHead]
    exact sub_pos.mpr (R.private_degree_gt_head r u hr hW C hC hCpos hCprivate)
  have hκ : 2 * ν ≤ B a b := by
    change 2 * (2 * (c - m * d)) ≤ S.headPairing r u
    exact R.headPairing_ge_two_stationary r u hru hW hd hgap hp hintercept
  have haa : B a a = 0 := S.schurForm_head_self r
  have hbb : B b b = 0 := S.schurForm_head_self u
  have hab : B a b = S.headPairing r u := rfl
  have hsym : ∀ x y, B x y = B y x := fun x y => schurForm_symm x y
  have haν : B e a = ν := by
    change schurForm W m (Lp.const 2 μ (1 : ℝ)) (S.normalizedHead r) = _
    exact S.schurForm_constant_head r hW
  have hbν : B e b = ν := by
    change schurForm W m (Lp.const 2 μ (1 : ℝ)) (S.normalizedHead u) = _
    exact S.schurForm_constant_head u hW
  have heν : B e e = ν := schurForm_constant_self hW
  have hzν : B e z = ν := by
    rw [schurForm_constant hW, KernelOperator.normalizedSetL2_integral C hC hCpos]
    ring
  have haz : B a z = 0 := by
    change B a ((μ.real C)⁻¹ • indicatorVector C hC) = 0
    rw [map_smul, smul_eq_mul,
      S.schurForm_head_indicator_zero_of_missing r C hC
        (fun x hx => (hCprivate hx).1.2) hW, mul_zero]
  have hzz : 0 ≤ B z z := by
    have hdiag := schurForm_indicator_nonnegative (W := W) (m := m) C hC hW
    have hmass : 0 ≤ (μ.real C)⁻¹ := inv_nonneg.mpr measureReal_nonneg
    change 0 ≤ B ((μ.real C)⁻¹ • indicatorVector C hC)
      ((μ.real C)⁻¹ • indicatorVector C hC)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonneg hmass (mul_nonneg hmass hdiag)
  have h0 : 0 ≤ B f₀ f₀ := by
    have hba : B b a = B a b := hsym b a
    have heq : B f₀ f₀ = (B a b) / 2 - ν := by
      simp only [f₀, map_sub, map_add, map_smul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [haa, hbb, hba, haν, hbν, heν, hsym a e, hsym b e, haν, hbν]
      ring
    rw [heq]
    linarith
  have hCquad : 0 ≤ B fC fC := by
    have hza : B z a = 0 := (hsym z a).trans haz
    have heq : B fC fC = B z z := by
      simp only [fC, map_sub, LinearMap.sub_apply]
      rw [haz, hza, haa]
      ring
    rw [heq]
    exact hzz
  have hcross : B f₀ fC = (B b z - B a b) / 2 := by
    simp only [f₀, fC, map_sub, map_add, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [haz, haa, hsym b a, haν, hzν]
    ring
  have hmeanA : (∫ x, a x ∂μ) = 1 :=
    KernelOperator.normalizedSetL2_integral _ _ (S.hfibers r.val r.property).2.1
  have hmeanB : (∫ x, b x ∂μ) = 1 :=
    KernelOperator.normalizedSetL2_integral _ _ (S.hfibers u.val u.property).2.1
  have hmeanZ : (∫ x, z x ∂μ) = 1 :=
    KernelOperator.normalizedSetL2_integral C hC hCpos
  have heA : ⟪e, a⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact hmeanA
  have heB : ⟪e, b⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact hmeanB
  have heZ : ⟪e, z⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact hmeanZ
  have hee : ⟪e, e⟫ = 1 := by
    change ⟪Lp.const 2 μ (1 : ℝ), Lp.const 2 μ (1 : ℝ)⟫ = 1
    rw [real_inner_self_eq_norm_sq, KernelOperator.constant_one_norm]
    norm_num
  have hmean0 : (∫ x, f₀ x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one]
    change ⟪e, f₀⟫ = 0
    simp only [f₀, inner_sub_right, real_inner_smul_right, inner_add_right,
      heA, heB, hee]
    ring
  have hmeanC : (∫ x, fC x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one]
    change ⟪e, fC⟫ = 0
    simp only [fC, inner_sub_right, heZ, heA]
    ring
  have hbounded0 : f₀ ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem
      ((KernelOperator.boundedL2Submodule μ).smul_mem (1 / 2 : ℝ)
        ((KernelOperator.boundedL2Submodule μ).add_mem
          (KernelOperator.normalizedSetL2_bounded _ _)
          (KernelOperator.normalizedSetL2_bounded _ _)))
      Variation.constant_one_bounded
  have hboundedC : fC ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem
      (KernelOperator.normalizedSetL2_bounded C hC)
      (KernelOperator.normalizedSetL2_bounded _ _)
  let t := ⟪g, fC⟫ / (-⟪g, f₀⟫)
  have hdegree0' : ⟪g, f₀⟫ < 0 := hdegree0
  have ht : 0 < t := div_pos hdegreeC (neg_pos.mpr hdegree0')
  have htd : t * ⟪g, f₀⟫ = -⟪g, fC⟫ := by
    dsimp only [t]
    field_simp [ne_of_lt hdegree0']
  let v := fC + t • f₀
  have hvbound : v ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).add_mem hboundedC
      ((KernelOperator.boundedL2Submodule μ).smul_mem t hbounded0)
  have hvmean : (∫ x, v x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one]
    change ⟪e, fC + t • f₀⟫ = 0
    rw [inner_add_right, real_inner_smul_right,
      KernelOperator.inner_constant_one, KernelOperator.inner_constant_one, hmeanC, hmean0]
    ring
  have hvdegree : ⟪g, v⟫ = 0 := by
    change ⟪g, fC + t • f₀⟫ = 0
    rw [inner_add_right, real_inner_smul_right]
    linarith only [htd]
  have hQ : B v v ≤ 0 :=
    hW.bounded_tangent_nonpositive (hW.strict_gap_structure hd hgap).regular
      v hvbound hvmean hvdegree
  have hQexp : B v v = B fC fC + 2 * t * B f₀ fC + t ^ 2 * B f₀ f₀ := by
    have hswap : B fC f₀ = B f₀ fC := hsym fC f₀
    simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hswap]
    ring
  by_contra hnot
  have hbad : B a b < B b z := by
    change ¬ B b z ≤ B a b at hnot
    exact lt_of_not_ge hnot
  have hcrosspos : 0 < B f₀ fC := by rw [hcross]; linarith
  have hpart1 : 0 < 2 * t * B f₀ fC := by positivity
  have hpart2 : 0 ≤ t ^ 2 * B f₀ f₀ := mul_nonneg (sq_nonneg _) h0
  rw [hQexp] at hQ
  linarith only [hQ, hCquad, hpart1, hpart2]
theorem ae_private_head_deficit_nonnegative (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hdegree0 : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) -
        Lp.const 2 μ (1 : ℝ)⟫ < 0) :
    ∀ᵐ x ∂μ.restrict (S.twoCenterPrivate r u),
      0 ≤ S.headPairing r u - r.val x - u.val x := by
  let P := S.twoCenterPrivate r u
  let κ := S.headPairing r u
  let E := P ∩ {x | κ < u.val x}
  have hP : MeasurableSet P := (R.measurableSet_twoCenter_patterns r u hp).1
  have hE : MeasurableSet E := hP.inter
    (measurableSet_lt (measurable_const (a := κ)) (Lp.stronglyMeasurable u.val).measurable)
  have hEzero : μ E = 0 := by
    by_contra hn
    have hEpos : 0 < μ E := pos_iff_ne_zero.mpr hn
    have hcross := R.private_cross_le_headPairing r u hru hW hd hgap hp hintercept
      hdegree0 E hE hEpos (fun _ hx => hx.1)
    have hstrict : κ < ⟪u.val, KernelOperator.normalizedSetL2 E hE⟫ :=
      KernelOperator.normalizedSetL2_inner_gt_of_ae_gt E hE hEpos u.val κ
        ((ae_restrict_mem hE).mono (fun _ hx => hx.2))
    have heq : schurForm W m (S.normalizedHead u)
        (KernelOperator.normalizedSetL2 E hE) =
        ⟪u.val, KernelOperator.normalizedSetL2 E hE⟫ := by
      change ⟪shiftedOperator W m (S.normalizedHead u), _⟫ = _
      rw [S.operator_normalizedHead u]
    rw [heq] at hcross
    exact (not_lt_of_ge hcross) hstrict
  have hPmiss : P ⊆ KernelOperator.wholeFiberMissingSet S.ρ r.val :=
    fun _ hx => hx.1.2
  have hzero := KernelOperator.ae_zero_fiber_prod_missingSet (shiftedKernel W m)
    S.ρ S.hρ r.val ((S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.1))
    (shiftedKernel_measurable W m) (hW.moment_mem.mono (fun _ hp => hp.1))
  have hzeroP : ∀ᵐ p ∂(μ.restrict {x | S.ρ x = r.val}).prod (μ.restrict P),
      shiftedKernel W m p.1 p.2 = 0 :=
    ae_mono (Measure.prod_mono le_rfl (Measure.restrict_mono hPmiss le_rfl)) hzero
  have hrzero : ∀ᵐ x ∂μ.restrict P, r.val x = 0 :=
    KernelOperator.homogeneous_row_zero_of_zero_rectangle (shiftedKernel W m)
      {x | S.ρ x = r.val} P (S.hfibers r.val r.property).2.1 r.val
      ((S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.1)) hzeroP
  have hnot := measure_eq_zero_iff_ae_notMem.mp hEzero
  filter_upwards [ae_restrict_of_ae hnot, ae_restrict_mem hP, hrzero]
    with x hnot hx hrzero
  have hu : u.val x ≤ κ := le_of_not_gt (fun h => hnot ⟨hx, h⟩)
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
