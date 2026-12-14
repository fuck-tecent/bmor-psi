import Conjectures.Erdos.P1017.CornerBase
import Conjectures.Erdos.P1017.Part057

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedCornerZeroExterior
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem integer_contact_eq_two_of_penalty_lt_one {j : ℕ} {b e ell : ℝ}
    (hj : 1 ≤ j) (hb : 0 < b) (hell : ell ∈ Ioo (1 / 2 : ℝ) 1)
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
private theorem stationary_parameter_mem {a s : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hprofile : a = (-3 * s ^ 2 + 3 * s + 1) / Benchmark.mixedDenominator s)
    (hgap : Benchmark.mixedDensity s < Benchmark.mixedValue s) (hone : 1 ≤ s) :
    s ∈ Icc Benchmark.sigmaD Benchmark.sigmaZero := by
  have hQ := Benchmark.mixedDenominator_pos hs.le
  have hnum : 0 ≤ -3 * s ^ 2 + 3 * s + 1 := by
    have heq := (eq_div_iff hQ.ne').mp hprofile
    nlinarith only [heq, mul_nonneg ha hQ.le]
  have hzero : -3 * Benchmark.sigmaZero ^ 2 + 3 * Benchmark.sigmaZero + 1 = 0 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
    unfold Benchmark.sigmaZero
    nlinarith only [hsq]
  have hupper : s ≤ Benchmark.sigmaZero := by
    by_contra hn
    have hlt : Benchmark.sigmaZero < s := lt_of_not_ge hn
    have hprod := mul_pos (sub_pos.mpr hlt)
      (show 0 < s + Benchmark.sigmaZero - 1 by linarith [Benchmark.sigmaZero_bounds.1])
    nlinarith only [hprod, hnum, hzero]
  have hid : Benchmark.mixedValue s - Benchmark.mixedDensity s =
      s * Benchmark.mixedRootPolynomial s / (6 * Benchmark.mixedDenominator s ^ 2) := by
    unfold Benchmark.mixedValue Benchmark.mixedDensity Benchmark.mixedRootPolynomial
    ring
  have hroot : 0 < Benchmark.mixedRootPolynomial s := by
    have hpos := sub_pos.mpr hgap
    rw [hid] at hpos
    have hden : 0 < 6 * Benchmark.mixedDenominator s ^ 2 := by positivity
    have hmul := (div_pos_iff_of_pos_right hden).mp hpos
    exact (mul_pos_iff_of_pos_left hs).mp hmul
  have hlower : Benchmark.sigmaD < s := by
    by_contra hn
    have hmono := Benchmark.mixedRootPolynomial_strictMonoOn.monotoneOn hone
      Benchmark.sigmaD_spec.1.1 (le_of_not_gt hn)
    rw [Benchmark.sigmaD_spec.2] at hmono
    exact (not_le_of_gt hroot) hmono
  exact ⟨hlower.le, hupper⟩
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_corner_zero_body_zero_exterior
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) : False := by
  obtain ⟨j, hj, hlo, _, V, m', hV, hmom, _⟩ :=
    S.exists_covered_zero_explicit_optimum r a hW hd hgap hpair hzero hR hE hatoms
  let label := S.coveredZeroBoundaryLabel r a
  let A := μ.real (label ⁻¹' {0})
  let B := μ.real (label ⁻¹' {1})
  let E := μ.real (label ⁻¹' {2})
  let s := E / B
  have hlabel := S.measurable_coveredZeroBoundaryLabel r a
  have hpos := S.coveredZeroBoundaryLabel_fibers_positive r a hpair.1 hatoms
    (hE.trans_le (measure_mono sdiff_subset))
  obtain ⟨_, hB, hD⟩ := S.coveredZeroBoundaryLabel_fibers r a hpair.1 hatoms
  have hb : 0 < B := ENNReal.toReal_pos (hpos 1).ne' (measure_ne_top _ _)
  have hepos : 0 < E := ENNReal.toReal_pos (hpos 2).ne' (measure_ne_top _ _)
  have hs : 0 < s := div_pos hepos hb
  have hfirst : ((j : ℝ) - 1) * B ≤ E := by simpa only [B, E, label, hB, hD] using hlo
  have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → objective T - benchmark (density T) ≤
        objective V - benchmark (density V) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hV.objective_eq, hV.density_eq] using
      hglobal ν T hT
  obtain ⟨hinterval, hcBound, hhBound, _⟩ :=
    hV.corner_contact_parameters hd hgap he heq hglobalV
  have hell : -m' ∈ Ioo (1 / 2 : ℝ) 1 := by
    constructor <;> linarith [hinterval.1, hinterval.2]
  have hfloor := CoveredZeroExterior.penalty_lt_own_multiplier hV hd hgap label hpos
    (CoveredZeroExterior.explicitDual j) hmom
  obtain ⟨hAE, hBA⟩ := CoveredZeroExterior.stationary_row_differences hV label hlabel hpos
    (CoveredZeroExterior.explicitDual j) hmom
  have hjtwo := integer_contact_eq_two_of_penalty_lt_one hj hb hell hfirst hfloor hAE
  subst j
  norm_num [CoveredZeroExterior.explicitDual] at hAE hBA hfirst
  have hone : 1 ≤ s := (le_div_iff₀ hb).mpr (by simpa only [one_mul] using hfirst)
  have hslope : -m' = (s + 1) / (3 * s) := by
    have hsB : s * B = E := by dsimp only [s]; field_simp
    apply (eq_div_iff (by positivity : 3 * s ≠ 0)).mpr
    change B * (1 / 3) = E * (-m' - 1 / 3) at hAE
    rw [← hsB] at hAE
    apply (mul_left_inj' hb.ne').mp
    nlinarith only [hAE]
  have hmass : A + B + E = 1 := CoveredZeroExterior.block_mass label hlabel
  have hprofile := MixedContactIdentity.profile_eq hs hmass hslope
    (by norm_num; exact hAE)
    (show A * (1 + -m') + E * (2 / 3 + -m') = B * (1 + -m') by
      dsimp only [A, B, E]
      nlinarith only [hBA])
  obtain ⟨hmissing, hvalue⟩ := MixedContactIdentity.density_value_eq hs
    hprofile.1 hprofile.2.1 hprofile.2.2
  have hdensity : A * B + B * E + E ^ 2 / 2 = d := by
    have hi := CoveredZeroExterior.block_physicalDensity (μ := μ) label hlabel
    have hm : FiniteCappedSamplingCost.physicalDensity μ
        (fun x y => CoveredZeroExterior.blockAdjacency (label x) (label y)) = density V := by
      unfold FiniteCappedSamplingCost.physicalDensity density
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).1.symm))
    rw [hm, hV.density_eq] at hi
    exact hi.symm
  have hepsilon : Benchmark.mixedDensity s = 1 / 2 - d := by
    have hmasssq := congrArg (fun x : ℝ => x ^ 2) hmass
    nlinarith only [hmissing, hdensity, hmasssq]
  have hcost : A * B + B * E * (2 / 3) - E ^ 2 / 6 = c := by
    have hi := CoveredZeroExterior.block_physicalObjective (μ := μ) label hlabel
      (CoveredZeroExterior.explicitDual 2)
    have hm : FiniteCappedSamplingCost.physicalObjective μ
        (fun x y => CoveredZeroExterior.blockCharge (CoveredZeroExterior.explicitDual 2)
          (label x) (label y)) = objective V := by
      unfold FiniteCappedSamplingCost.physicalObjective objective
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
    rw [hm, hV.objective_eq] at hi
    norm_num [CoveredZeroExterior.objective, CoveredZeroExterior.explicitDual] at hi
    dsimp only [A, B, E]
    nlinarith only [hi]
  have hcurve : Benchmark.mixedValue s = c := hvalue.symm.trans hcost
  have hdomain := stationary_parameter_mem hs (show 0 ≤ A from measureReal_nonneg)
    hprofile.1 (by rw [hepsilon, hcurve]; linarith only [hcBound, hhBound]) hone
  have hloc := (Benchmark.crossing_contact_location he heq).2
  have hstar : Benchmark.epsilonStar < 1 / 2 - d := by
    linarith [hloc.1, Benchmark.epsilonStar_lt_tenth, Benchmark.tenth_lt_epsilonC]
  have hinverse := Benchmark.mixedInverse_unique ⟨hstar.le, hloc.2.le⟩ hdomain hepsilon
  have hbenchmark : benchmark d = c := by
    simp only [Erdos1017.benchmark, not_le.mpr hd.1, ite_false, hd.2, ite_true,
      heq, max_self, Benchmark.mixedCurve, not_le.mpr hstar, hloc.2.le, ite_true,
      ← hinverse, hcurve]
  exact (ne_of_lt hgap) hbenchmark
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCornerENull
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
private theorem no_corner_zero_body_two_neighbor
    (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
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
  obtain ⟨hy, V, hV, hmom, hphysical, _⟩ :=
    S.exists_covered_two_neighbor_entry r a z1 z2 hW hd hgap hpair hzero hE hR
      hz1r hz1a hz2r hz2a hz12 hatoms
  have hslope (U : Model Ω μ) (m' : ℝ) (hU : FullStationaryClass d c U m') :
      1 / 2 < -m' := by
    have hglobalU : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
        FullFeasible T → objective T - benchmark (density T) ≤
          objective U - benchmark (density U) := by
      intro ν _ T hT
      simpa only [hW.objective_eq, hW.density_eq, hU.objective_eq, hU.density_eq] using
        hglobal ν T hT
    have hell := (hU.corner_contact_parameters hd hgap he heq hglobalU).1
    linarith [hell.1]
  have hD : 0 < μ S.D := hR.trans_le (measure_mono inter_subset_left)
  exact CoveredTwoExteriorNeighbor.no_optimum_of_own_half_slope hV hd hgap hslope hphysical
    (S.coveredTwoBoundaryLabel r a z1) (S.measurable_coveredTwoBoundaryLabel r a z1)
    (S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1
      hz1r hz1a hz2r hz2a hz12 hatoms hD)
    (S.coveredTwoBoundaryEntry r a z1) hy hmom
private theorem no_corner_zero_body_E_null_of_R_positive
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a)) : False := by
  obtain ⟨hell, _, _, hratio, _⟩ :=
    S.corner_atom_contact_guards r hW hd hgap he heq hglobal
  have hD : 0 < μ S.D := hR.trans_le (measure_mono inter_subset_left)
  by_cases hfirst : ∃ z1 : S.I, z1 ≠ r ∧ z1 ≠ a
  · obtain ⟨z1, hz1r, hz1a⟩ := hfirst
    by_cases hsecond : ∃ z2 : S.I, z2 ≠ r ∧ z2 ≠ a ∧ z2 ≠ z1
    · obtain ⟨z2, hz2r, hz2a, hz21⟩ := hsecond
      have hatoms := S.covered_boundary_atoms_eq_four true r a z1 z2 hW hd hgap hpair
        hzero hD (by simpa using hE) hell.1 hratio
        (Ne.symm hz1r) (Ne.symm hz1a) (Ne.symm hz2r) (Ne.symm hz2a) (Ne.symm hz21)
      exact S.no_corner_zero_body_two_neighbor r a z1 z2 hW hd hgap he heq hglobal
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
theorem no_corner_zero_body_E_null
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0) : False := by
  by_cases hR : μ (S.D ∩ S.rootNeighborhood a) = 0
  · obtain ⟨hell, _, _, hratio, _⟩ :=
      S.corner_atom_contact_guards r hW hd hgap he heq hglobal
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
  · exact S.no_corner_zero_body_E_null_of_R_positive r a hW hd hgap he heq hglobal
      hpair hzero hE (pos_iff_ne_zero.mpr hR)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCornerRNull
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
private theorem no_corner_zero_body_one_exterior
    (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) : False := by
  obtain ⟨hy, V, hV, hmom, hphysical, _⟩ :=
    S.exists_covered_one_exterior_entry r a z hW hd hgap hpair hzero hR hE hzr hza hatoms
  have hslope (U : Model Ω μ) (m' : ℝ) (hU : FullStationaryClass d c U m') :
      1 / 2 < -m' := by
    have hglobalU : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
        FullFeasible T → objective T - benchmark (density T) ≤
          objective U - benchmark (density U) := by
      intro ν _ T hT
      simpa only [hW.objective_eq, hW.density_eq, hU.objective_eq, hU.density_eq] using
        hglobal ν T hT
    obtain ⟨hell, _, _, _⟩ := hU.corner_contact_parameters hd hgap he heq hglobalU
    linarith [hell.1]
  have hD : 0 < μ S.D := hE.trans_le (measure_mono sdiff_subset)
  exact CoveredOneExterior.no_optimum_of_own_half_slope hV hd hgap hslope hphysical
    (S.coveredBoundaryLabel r a) (S.measurable_coveredBoundaryLabel r a)
    (S.coveredBoundaryLabel_fibers_positive r a z hpair.1 hzr hza hatoms hD)
    (S.coveredBoundaryEntry r a) hy hmom
private theorem no_corner_zero_body_two_exterior
    (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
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
  obtain ⟨hy, V, hV, hmom, hphysical, _⟩ :=
    S.exists_covered_two_exterior_entry r a z1 z2 hW hd hgap hpair hzero hR hE
      hz1r hz1a hz2r hz2a hz12 hatoms
  have hslope (U : Model Ω μ) (m' : ℝ) (hU : FullStationaryClass d c U m') :
      1 / 2 < -m' := by
    have hglobalU : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
        FullFeasible T → objective T - benchmark (density T) ≤
          objective U - benchmark (density U) := by
      intro ν _ T hT
      simpa only [hW.objective_eq, hW.density_eq, hU.objective_eq, hU.density_eq] using
        hglobal ν T hT
    obtain ⟨hell, _, _, _⟩ := hU.corner_contact_parameters hd hgap he heq hglobalU
    linarith [hell.1]
  have hD : 0 < μ S.D := hE.trans_le (measure_mono sdiff_subset)
  exact CoveredTwoExterior.no_optimum_of_own_half_slope hV hd hgap hslope hphysical
    (S.coveredTwoBoundaryLabel r a z1) (S.measurable_coveredTwoBoundaryLabel r a z1)
    (S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1
      hz1r hz1a hz2r hz2a hz12 hatoms hD)
    (S.coveredTwoBoundaryEntry r a z1) hy hmom
private theorem no_corner_zero_body_R_null_of_E_positive
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) : False := by
  obtain ⟨hell, _, _, hratio, _⟩ :=
    S.corner_atom_contact_guards r hW hd hgap he heq hglobal
  have hD : 0 < μ S.D := hE.trans_le (measure_mono sdiff_subset)
  by_cases hfirst : ∃ z1 : S.I, z1 ≠ r ∧ z1 ≠ a
  · obtain ⟨z1, hz1r, hz1a⟩ := hfirst
    by_cases hsecond : ∃ z2 : S.I, z2 ≠ r ∧ z2 ≠ a ∧ z2 ≠ z1
    · obtain ⟨z2, hz2r, hz2a, hz21⟩ := hsecond
      have hatoms := S.covered_boundary_atoms_eq_four false r a z1 z2 hW hd hgap hpair
        hzero hD (by simpa using hR) hell.1 hratio
        (Ne.symm hz1r) (Ne.symm hz1a) (Ne.symm hz2r) (Ne.symm hz2a) (Ne.symm hz21)
      exact no_corner_zero_body_two_exterior S r a z1 z2 hW hd hgap he heq hglobal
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
      exact no_corner_zero_body_one_exterior S r a z1 hW hd hgap he heq hglobal
        hpair hzero hR hE hz1r hz1a hatoms
  · have hatoms : ∀ u : S.I, u = r ∨ u = a := by
      intro u
      by_cases hur : u = r
      · exact Or.inl hur
      have hua : u = a := by
        by_contra hn
        exact hfirst ⟨u, hur, hn⟩
      exact Or.inr hua
    exact S.no_corner_zero_body_zero_exterior r a hW hd hgap he heq hglobal
      hpair hzero hR hE hatoms
theorem no_corner_zero_body_R_null
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0) : False := by
  by_cases hE : μ (S.D \ S.rootNeighborhood a) = 0
  · exact S.no_corner_zero_body_E_null r a hW hd hgap he heq hglobal hpair hzero hE
  · exact no_corner_zero_body_R_null_of_E_positive S r a hW hd hgap he heq hglobal
      hpair hzero hR (pos_iff_ne_zero.mpr hE)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- TwoAtomOwnCountData
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.TwoAtomCountGate
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {V : Model Ω μ} {d c m : ℝ}
theorem own_count_data_of_half_slope_bonus (hV : FullStationaryClass d c V m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i}))
    (x : Coefficients) (hx : x ∈ feasible) (hh : 0 < x 0)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2))
    (hbu : μ.real (label ⁻¹' {2}) < μ.real (label ⁻¹' {1}))
    (hell : 1 / 2 < -m)
    (hbonus : μ.real (label ⁻¹' {1}) * (1 + m) < 2 * (2 * (c - m * d) + m)) :
    OwnCountGuards x (-m) ∧ OwnCountRows x
      (μ.real (label ⁻¹' {0})) (μ.real (label ⁻¹' {1}))
      (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3})) (-m) := by
  let a := μ.real (label ⁻¹' {0})
  let b := μ.real (label ⁻¹' {1})
  let u := μ.real (label ⁻¹' {2})
  let e := μ.real (label ⁻¹' {3})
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
    ha.le hb.le hu.le (by linarith [hell]) hgamma hrowE' hmax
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
    (by linarith [hell]) hh.le (by simpa only [sub_neg_eq_add] using hbonus)
  have hvone := hx.2.2.1 0 1
  norm_num [countTest_apply] at hvone
  exact ⟨⟨hh, hell, hAR, hRR, hEE, hRE, hv, hvone, hp, hq, hr⟩, hrows.ownCountRows⟩
end Erdos1017.TwoAtomCountGate
end
end
-- SelectedCornerZeroBodyCases
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem not_corner_zero_body_of_no_saturated_partner
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hnosat : ∀ u : S.I, u ≠ r → ¬S.IsSaturatedAtomPair r u) : False := by
  obtain ⟨hell, _, _, hbonus, _⟩ :=
    S.corner_atom_contact_guards r hW hd hgap he heq hglobal
  exact S.not_zero_body_of_no_saturated_partner r hW hd hgap hell.1 hzero hbonus hnosat
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
private theorem no_corner_zero_body_of_two_atoms
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) : False := by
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
  have hEpos : 0 < eMass := hpos 3
  obtain ⟨V, hV, hmom, hphysical, hh, hx, hentryValue⟩ :=
    S.exists_covered_four_region_entry r a hW hd hgap hpair hzero hR hE hatoms
  have hrows := TwoAtomCountGate.fourRegionShiftedRows_of_block_stationary
    hV label hlabel hpositive (S.coveredEntry r a) hmom
  obtain ⟨hAR, _, _, _, hBE, _⟩ := TwoAtomCountGate.own_block_present_floors
    hV hd hgap label hpositive (S.coveredEntry r a) hmom
  have hab : aMass < bMass := hrows.a_lt_b hh hu.le hEpos (by linarith) hBE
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
  apply TwoAtomCountGate.no_optimal_face_with_own_rows_moments hab hb hu hEpos hbu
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
  let I := label ⁻¹' {1}
  have hI : MeasurableSet I := hlabel (measurableSet_singleton 1)
  have hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I), adjacencyKernel U p.1 p.2 = 0 := by
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' (hI.prod hI)).mpr
    exact Eventually.of_forall (fun p hp => by
      have hi : label p.1 = 1 := hp.1
      have hj : label p.2 = 1 := hp.2
      change U.moment CappedColor.adjacency p = 0
      simp [(hmomU p).1, hi, hj, TwoAtomCountGate.blockAdjacency])
  obtain ⟨hell, _, _, hbonus, _⟩ :=
    hU'.corner_independent_set_contact_guards hd hgap he heq hglobalU I hI hind
  obtain ⟨hguards, hownRows⟩ := TwoAtomCountGate.own_count_data_of_half_slope_bonus
    hU' hd hgap label hlabel hpositive x hx.1 hh hmomU hbu hell.1 hbonus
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
theorem no_corner_zero_body_of_positive_regions
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) : False := by
  obtain ⟨hell, _, _, hbonus, _⟩ :=
    S.corner_atom_contact_guards r hW hd hgap he heq hglobal
  have hatoms := S.covered_atoms_eq_root_or_saturated r a hW hd hgap hpair hzero hR hE
    hell.1 hbonus
  exact no_corner_zero_body_of_two_atoms S r a hW hd hgap he heq hglobal
    hpair hzero hR hE hatoms
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCornerZeroBody
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_corner_saturated_zero_body
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) : False := by
  by_cases hR : μ (S.D ∩ S.rootNeighborhood a) = 0
  · exact S.no_corner_zero_body_R_null r a hW hd hgap he heq hglobal hpair hzero hR
  · by_cases hE : μ (S.D \ S.rootNeighborhood a) = 0
    · exact S.no_corner_zero_body_E_null r a hW hd hgap he heq hglobal hpair hzero hE
    · exact S.no_corner_zero_body_of_positive_regions r a hW hd hgap he heq hglobal
        hpair hzero (pos_iff_ne_zero.mpr hR) (pos_iff_ne_zero.mpr hE)
theorem no_corner_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) : False := by
  by_cases hsat : ∃ a : S.I, S.IsSaturatedAtomPair r a
  · obtain ⟨a, hpair⟩ := hsat
    exact S.no_corner_saturated_zero_body r a hW hd hgap he heq hglobal hpair hzero
  · exact S.not_corner_zero_body_of_no_saturated_partner r hW hd hgap he heq hglobal
      hzero (fun a _ hpair => hsat ⟨a, hpair⟩)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- EmptySatCornerScalar
section
noncomputable section
namespace Erdos1017.EmptySatCorner
open Set
open scoped BigOperators unitInterval
theorem contact_margin {A ell gamma : ℝ}
    (hell : ell ∈ Set.Icc (363 / 589 : ℝ) (9 / 11)) (hA : 1 / 3 < A)
    (hfloor : 2 * (138261458236451 / 1116960975000000 : ℝ) -
      ell * (23243417 / 10 ^ 8) < gamma) :
    (1 - ell) * (1 - A) < 3 * gamma := by
  have hdelta : 0 < 1 - ell := by linarith only [hell.2]
  have hline : 2 * (1 - ell) / 3 < 3 * gamma := by
    linarith only [hfloor, hell.2]
  have hp := mul_pos hdelta (show 0 < A - 1 / 3 by linarith only [hA])
  nlinarith only [hp, hline]
theorem unsaturated_false {A h c gamma : ℝ}
    (hA : 0 ≤ A) (hgamma : 0 ≤ gamma) (hc : 3 / 25 < c) (hh : h < 6 / 25)
    (htrace : 3 * A ^ 2 + 2 * A * gamma + gamma ^ 2 ≤ 2 * h)
    (hquota : c ≤ A * (1 - A) / 2) : False := by
  have hAlt : A < 2 / 5 := by
    by_contra hn
    have hge : 2 / 5 ≤ A := le_of_not_gt hn
    have hsquare : (2 / 5 : ℝ) ^ 2 ≤ A ^ 2 := by nlinarith only [hge]
    have hp := mul_nonneg hA hgamma
    nlinarith only [htrace, hh, hsquare, hp, sq_nonneg gamma]
  have hp := mul_pos (show 0 < 2 / 5 - A by linarith only [hAlt])
    (show 0 < 3 / 5 - A by linarith only [hAlt])
  nlinarith only [hp, hquota, hc]
def supportPolynomial (delta h X V T : ℝ) : ℝ :=
  delta * (X - 2 * h) - 2 * (1 - delta) * V ^ 2 + (2 * X - 1) * T -
    (1 - X) ^ 2 / 12 + (12 / 25) *
      max ((2 - delta) * V - T - (1 - X) / 12) 0 ^ 2
private def squarePolynomial (delta h X V T : ℝ) : ℝ :=
  delta * (X - 2 * h) - 2 * (1 - delta) * V ^ 2 + (2 * X - 1) * T -
    (1 - X) ^ 2 / 12 + (12 / 25) *
      ((2 - delta) * V - T - (1 - X) / 12) ^ 2
private def referencePolynomial (delta h w : ℝ) : ℝ :=
  squarePolynomial delta h w (3 / 4 - w) 0
private def referenceNumerator (delta h : ℝ) : ℝ :=
  let wn := 2 * h * delta + 37 / 1250
  let vn := 3 * delta / 4 - wn
  let rn := delta - wn
  (37 / 1250) * delta ^ 2 - 2 * (1 - delta) * vn ^ 2 - rn ^ 2 / 12 +
    (12 / 25) * ((2 - delta) * vn - rn / 12) ^ 2
private theorem reference_numerator_chart (x y : I) :
    0 < referenceNumerator (2 / 11 + (2 / 5 - 2 / 11) * (x : ℝ))
      (23 / 100 + (467 / 2000 - 23 / 100) * (y : ℝ)) := by
  let coeff : Fin 5 → Fin 3 → ℝ := fun i j =>
    ![![9865679100, 10349839350, 10821259600],
      ![9439253340, 10283829765, 11108867440],
      ![5742408804, 7085428944, 8400582784],
      ![1772907972, 3677852475, 5546926528],
      ![3144359724, 5537021226, 7889507824]] i j
  have hunit : (∑ i : Fin 5, ∑ j : Fin 3,
      bernstein 4 i x * bernstein 2 j y) = 1 := by
    simp_rw [← Finset.mul_sum, bernstein.probability, mul_one]
    exact bernstein.probability _ _
  have hsum : 1 ≤ ∑ i : Fin 5, ∑ j : Fin 3,
      coeff i j * (bernstein 4 i x * bernstein 2 j y) := by
    rw [← hunit]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hc : 1 ≤ coeff i j := by
      fin_cases i <;> fin_cases j <;> norm_num [coeff]
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hc
      (mul_nonneg bernstein_nonneg bernstein_nonneg))
  have hid : (28595703125000 : ℝ) *
      referenceNumerator (2 / 11 + (2 / 5 - 2 / 11) * (x : ℝ))
        (23 / 100 + (467 / 2000 - 23 / 100) * (y : ℝ)) =
      ∑ i : Fin 5, ∑ j : Fin 3, coeff i j * (bernstein 4 i x * bernstein 2 j y) := by
    norm_num [referenceNumerator, coeff, Fin.sum_univ_succ, bernstein_apply, Nat.choose]
    ring
  have hpos : 0 < (28595703125000 : ℝ) *
      referenceNumerator (2 / 11 + (2 / 5 - 2 / 11) * (x : ℝ))
        (23 / 100 + (467 / 2000 - 23 / 100) * (y : ℝ)) := by
    rw [hid]
    linarith only [hsum]
  exact (mul_pos_iff_of_pos_left (by norm_num)).mp hpos
private theorem reference_polynomial_pos {delta h : ℝ}
    (hdelta : delta ∈ Icc (2 / 11 : ℝ) (2 / 5))
    (hh : h ∈ Icc (23 / 100 : ℝ) (467 / 2000)) :
    0 < referencePolynomial delta h (2 * h + 37 / (1250 * delta)) := by
  let x : I := ⟨(delta - 2 / 11) / (2 / 5 - 2 / 11), by
    constructor <;> norm_num <;> linarith only [hdelta.1, hdelta.2]⟩
  let y : I := ⟨(h - 23 / 100) / (467 / 2000 - 23 / 100), by
    constructor <;> norm_num <;> linarith only [hh.1, hh.2]⟩
  have hpos := reference_numerator_chart x y
  have hx : 2 / 11 + (2 / 5 - 2 / 11) * (x : ℝ) = delta := by dsimp [x]; ring
  have hy : 23 / 100 + (467 / 2000 - 23 / 100) * (y : ℝ) = h := by dsimp [y]; ring
  rw [hx, hy] at hpos
  have hdelta0 : 0 < delta := by linarith only [hdelta.1]
  have hid : referenceNumerator delta h = delta ^ 2 *
      referencePolynomial delta h (2 * h + 37 / (1250 * delta)) := by
    unfold referenceNumerator referencePolynomial squarePolynomial
    field_simp [hdelta0.ne']
    ring
  rw [hid] at hpos
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hdelta0)).mp hpos
private theorem squarePolynomial_antitone {delta h X T V W : ℝ}
    (hdelta : delta ∈ Icc (2 / 11 : ℝ) (2 / 5))
    (hX : X < 137 / 200) (hT : 0 ≤ T)
    (hV : 0 ≤ V) (hVW : V ≤ W) (hW : W ≤ 1 / 4) :
    squarePolynomial delta h X W T ≤ squarePolynomial delta h X V T := by
  have hcoef : -(18 / 625 : ℝ) ≤
      2 * (1 - delta) - (12 / 25) * (2 - delta) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hdelta.2)
      (show 0 ≤ (12 / 25) * delta + 34 / 125 by linarith only [hdelta.1])
    nlinarith only [hp]
  have hsum : 0 ≤ W + V := by linarith only [hV, hVW]
  have hsumhi : W + V ≤ 1 / 2 := by linarith only [hVW, hW]
  have hfactor : 0 ≤
      (2 * (1 - delta) - (12 / 25) * (2 - delta) ^ 2) * (W + V) +
        (24 / 25) * (2 - delta) * (T + (1 - X) / 12) := by
    have hp := mul_nonneg (sub_nonneg.mpr hcoef) hsum
    have hq := mul_nonneg (show 0 ≤ 2 - delta by linarith only [hdelta.2]) hT
    have hr : (8 / 5 : ℝ) * (63 / 200) ≤ (2 - delta) * (1 - X) := by
      have ha : (8 / 5 : ℝ) ≤ 2 - delta := by linarith only [hdelta.2]
      have hb : (63 / 200 : ℝ) ≤ 1 - X := by linarith only [hX]
      exact mul_le_mul ha hb (by norm_num) (by linarith only [hdelta.2])
    nlinarith only [hp, hq, hr, hsumhi]
  have hp := mul_nonneg (sub_nonneg.mpr hVW) hfactor
  have hid : squarePolynomial delta h X V T - squarePolynomial delta h X W T =
      (W - V) * ((2 * (1 - delta) - (12 / 25) * (2 - delta) ^ 2) * (W + V) +
        (24 / 25) * (2 - delta) * (T + (1 - X) / 12)) := by
    unfold squarePolynomial
    ring
  linarith only [hp, hid]
private theorem supportPolynomial_ge_endpoint {delta h X V T : ℝ}
    (hdelta : delta ∈ Icc (2 / 11 : ℝ) (2 / 5))
    (hXlo : 1 / 2 < X) (hXhi : X < 137 / 200) (hT : 0 ≤ T)
    (hV : 0 ≤ V) (hVhi : V ≤ 3 / 4 - X)
    (hactive : 0 < (2 - delta) * (3 / 4 - X) - T - (1 - X) / 12) :
    squarePolynomial delta h X (3 / 4 - X) T ≤ supportPolynomial delta h X V T := by
  by_cases hsmall : 0 ≤ (2 - delta) * V - T - (1 - X) / 12
  · have hpoly := squarePolynomial_antitone (h := h) hdelta hXhi hT hV hVhi
      (show 3 / 4 - X ≤ 1 / 4 by linarith only [hXlo])
    simpa only [supportPolynomial, squarePolynomial, max_eq_left hsmall] using hpoly
  · let V0 := (T + (1 - X) / 12) / (2 - delta)
    have hm : 0 < 2 - delta := by linarith only [hdelta.2]
    have hV0 : 0 ≤ V0 := div_nonneg (by linarith only [hT, hXhi]) hm.le
    have hVV0 : V ≤ V0 := (le_div_iff₀ hm).mpr (by linarith only [hsmall])
    have hV0hi : V0 ≤ 3 / 4 - X := (div_le_iff₀ hm).mpr (by linarith only [hactive])
    have hroot : (2 - delta) * V0 - T - (1 - X) / 12 = 0 := by
      dsimp only [V0]
      field_simp [hm.ne']
      ring
    have hpoly := squarePolynomial_antitone (h := h) hdelta hXhi hT hV0 hV0hi
      (show 3 / 4 - X ≤ 1 / 4 by linarith only [hXlo])
    have hsquare : V ^ 2 ≤ V0 ^ 2 := pow_le_pow_left₀ hV hVV0 2
    have hp := mul_nonneg (show 0 ≤ 2 * (1 - delta) by linarith only [hdelta.2])
      (sub_nonneg.mpr hsquare)
    unfold squarePolynomial at hpoly
    rw [hroot] at hpoly
    unfold supportPolynomial
    unfold squarePolynomial
    rw [max_eq_right (le_of_not_ge hsmall)]
    nlinarith only [hpoly, hp]
theorem supportPolynomial_pos_of_nonpositive_excess {delta h X V w : ℝ}
    (hdelta : delta ∈ Icc (2 / 11 : ℝ) (2 / 5))
    (hh : h ∈ Icc (23 / 100 : ℝ) (467 / 2000))
    (hw : 2 * h + 37 / (1250 * delta) < w) (hwX : w ≤ X)
    (hX : X < 137 / 200) (hV : 0 ≤ V) (hVhi : V ≤ 3 / 4 - X) :
    0 < supportPolynomial delta h X V (delta * (X - w)) := by
  have hdelta0 : 0 < delta := by linarith only [hdelta.1]
  let w0 := 2 * h + 37 / (1250 * delta)
  have hdelta_w0 : delta * w0 = 2 * h * delta + 37 / 1250 := by
    dsimp only [w0]
    field_simp
  have hw0lo : 1 / 2 < w0 := by
    have hp := mul_le_mul_of_nonneg_right hh.1 hdelta0.le
    have hmul : delta / 2 < delta * w0 := by
      nlinarith only [hdelta_w0, hp, hdelta.2]
    nlinarith only [hmul, hdelta0]
  have hw0 : w0 < w := hw
  have hwlo : 1 / 2 < w := hw0lo.trans hw0
  have hXlo : 1 / 2 < X := hwlo.trans_le hwX
  have hT : 0 ≤ delta * (X - w) := mul_nonneg hdelta0.le (sub_nonneg.mpr hwX)
  have hactive : 0 < (2 - delta) * (3 / 4 - X) -
      delta * (X - w) - (1 - X) / 12 := by
    have hp := mul_pos hdelta0 (sub_pos.mpr hw0)
    have hq := mul_le_mul_of_nonneg_right hh.1 hdelta0.le
    have hr := mul_nonneg (show 0 ≤ 2 / 5 - delta by linarith only [hdelta.2])
      (show 0 ≤ 29 / 100 by norm_num)
    nlinarith only [hdelta_w0, hp, hq, hr, hX]
  have hend := supportPolynomial_ge_endpoint (h := h) hdelta hXlo hX hT hV hVhi hactive
  have hXcoef : 0 ≤ 4 * delta - 8 / 25 := by linarith only [hdelta.1]
  have hfirstFactor : 0 < (4 * delta - 8 / 25) * (X + w) +
      14 / 25 - 81 * delta / 50 - (96 / 25) * delta * w := by
    have hp := mul_nonneg hXcoef (sub_nonneg.mpr hwX)
    have hq := mul_pos
      (show 0 < (104 / 25) * delta - 16 / 25 by linarith only [hdelta.1])
      (show 0 < w - 1 / 2 by linarith only [hwlo])
    nlinarith only [hp, hq, hdelta0]
  have hfirst := mul_nonneg (sub_nonneg.mpr hwX) hfirstFactor.le
  have hfirstId : squarePolynomial delta h X (3 / 4 - X) (delta * (X - w)) -
      referencePolynomial delta h w = (X - w) *
        ((4 * delta - 8 / 25) * (X + w) + 14 / 25 - 81 * delta / 50 -
          (96 / 25) * delta * w) := by
    unfold referencePolynomial squarePolynomial
    ring
  have hcoef : 0 ≤ 4 * (1 - delta) - (24 / 25) * (23 / 12 - delta) ^ 2 := by
    have hsq : delta ^ 2 ≤ (2 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hdelta0.le hdelta.2 2
    nlinarith only [hsq, hdelta.2]
  have hsecondFactor : 0 < delta + (1 - (w + w0) / 2) / 6 +
      (3 / 4 - (w + w0) / 2) *
        (4 * (1 - delta) - (24 / 25) * (23 / 12 - delta) ^ 2) +
      (23 / 12 - delta) / 50 := by
    have hwupper : w < 137 / 200 := hwX.trans_lt hX
    have hp := mul_nonneg (show 0 ≤ 3 / 4 - (w + w0) / 2 by linarith only [hw0, hwupper]) hcoef
    linarith only [hdelta0, hdelta.2, hw0, hwupper, hp]
  have hsecond := mul_pos (sub_pos.mpr hw0) hsecondFactor
  have hsecondId : referencePolynomial delta h w - referencePolynomial delta h w0 =
      (w - w0) * (delta + (1 - (w + w0) / 2) / 6 +
        (3 / 4 - (w + w0) / 2) *
          (4 * (1 - delta) - (24 / 25) * (23 / 12 - delta) ^ 2) +
        (23 / 12 - delta) / 50) := by
    unfold referencePolynomial squarePolynomial
    ring
  have hreference := reference_polynomial_pos hdelta hh
  change 0 < referencePolynomial delta h w0 at hreference
  linarith only [hend, hfirst, hfirstId, hsecond, hsecondId, hreference]
theorem nonnegative_bad_row_mass_cap {A beta delta ell gamma u missing D : ℝ}
    (hdelta : 0 < delta) (hell : 0 ≤ ell) (hbeta : 0 ≤ beta)
    (hmissing : 0 ≤ missing) (hu : u ≤ 1 - A)
    (hthreshold : A * (beta + delta) < 3 * gamma)
    (hmargin : 2 * A * delta < 3 * gamma) (hD : delta * D = delta - 2 * gamma)
    (hrow : gamma + ell * missing ≤ beta * (2 * A + u - 1) + delta * (D - u)) :
    delta * u ≤ delta - 3 * gamma := by
  have hp := mul_nonneg hell hmissing
  have hrow' : 3 * gamma + delta * u ≤ delta + beta * (2 * A + u - 1) := by
    nlinarith only [hrow, hD, hp]
  have hbetahi : beta < delta := by
    by_contra hn
    have hprod := mul_nonneg (show 0 ≤ beta - delta by linarith only [hn])
      (show 0 ≤ 1 - A - u by linarith only [hu])
    nlinarith only [hprod, hthreshold, hrow']
  by_contra hn
  have hprod := mul_pos (sub_pos.mpr hbetahi)
    (show 0 < delta * u - delta + 3 * gamma by linarith only [hn])
  have hscaled := mul_le_mul_of_nonneg_left hrow' hdelta.le
  have hmargin' := mul_nonneg hbeta (show 0 ≤ 3 * gamma - 2 * A * delta by
    linarith only [hmargin])
  nlinarith only [hprod, hscaled, hmargin']
theorem negative_bad_row_mass_lt {A a delta ell gamma u missing D : ℝ}
    (hdelta : 0 < delta) (hell : 0 ≤ ell) (hsum : delta + ell = 1)
    (ha : 0 ≤ a) (haell : a < ell) (hmissing : 0 ≤ missing)
    (hmargin : 2 * A * delta < 3 * gamma) (hD : delta * D = delta - 2 * gamma)
    (hrow : gamma + ell * missing ≤ a * (1 - 2 * A - u) + delta * (D - u)) :
    u + ell * missing < 1 - 2 * ell * A - 3 * gamma := by
  have hp := mul_nonneg hell hmissing
  have hrow' : 3 * gamma + ell * missing + delta * u ≤
      delta + a * (1 - 2 * A - u) := by nlinarith only [hrow, hD]
  have hmass : 0 < 1 - 2 * A - u := by
    by_contra hn
    have hprod := mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hn)
    have hscaled := mul_nonneg hdelta.le
      (show 0 ≤ u - (1 - 2 * A) by linarith only [hn])
    nlinarith only [hprod, hscaled, hp, hrow', hmargin]
  have hstrict := mul_pos (sub_pos.mpr haell) hmass
  have hdeltaeq : delta = 1 - ell := by linarith only [hsum]
  rw [hdeltaeq] at hrow'
  nlinarith only [hstrict, hrow']
theorem corner_negative_ratio {ell gamma : ℝ}
    (hell : ell ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hfloor : 2 * (138261458236451 / 1116960975000000 : ℝ) -
      ell * (23243417 / 10 ^ 8) < gamma) :
    (3 / 8 : ℝ) * (1 - ell) * (1 + ell) < gamma * (1 + 2 * ell) := by
  have hfactor : 0 ≤ (ell - 363 / 589) *
      ((3 / 8 - 2 * (23243417 / 10 ^ 8 : ℝ)) * (ell + 363 / 589) +
        4 * (138261458236451 / 1116960975000000 : ℝ) - 23243417 / 10 ^ 8) := by
    apply mul_nonneg (sub_nonneg.mpr hell.1)
    nlinarith only [hell.2]
  have hmul := mul_pos (sub_pos.mpr hfloor)
    (show 0 < 1 + 2 * ell by linarith only [hell.1])
  nlinarith only [hfactor, hmul]
theorem saturated_initial_guards {A ell gamma h c : ℝ}
    (hell : ell ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hc : 138261458236451 / 1116960975000000 < c)
    (hh : h < 23243417 / 10 ^ 8) (hA0 : 0 ≤ A) (hcA : c ≤ A ^ 2)
    (hfloor : 2 * (138261458236451 / 1116960975000000 : ℝ) -
      ell * (23243417 / 10 ^ 8) < gamma)
    (htrace : 3 * A ^ 2 + 2 * A * gamma + gamma ^ 2 ≤ 2 * h) :
    7 / 20 < A ∧ A < 3 / 8 ∧ 2 * A * (1 - ell) < 3 * gamma ∧
      ((21 / 100 < 1 - ell) →
        63 / 1000 < gamma ∧ 29 / 100 < 3 * gamma / A - (1 - ell)) := by
  have hAlow : 7 / 20 < A := by
    by_contra hn
    have hp := mul_nonpos_of_nonneg_of_nonpos hA0 (sub_nonpos.mpr (le_of_not_gt hn))
    nlinarith only [hc, hcA, hp]
  have hgamma : 7 / 125 < gamma := by linarith only [hfloor, hell.2]
  have hAhi : A < 3 / 8 := by
    by_contra hn
    have hge : 3 / 8 ≤ A := le_of_not_gt hn
    have hsquare := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 8) hge 2
    have hp : (3 / 8 : ℝ) * (7 / 125) < A * gamma := by
      calc
        _ ≤ A * (7 / 125) := mul_le_mul_of_nonneg_right hge (by norm_num)
        _ < A * gamma := mul_lt_mul_of_pos_left hgamma (by linarith only [hge])
    have hsq : (7 / 125 : ℝ) ^ 2 < gamma ^ 2 := by
      have hprod := mul_pos (sub_pos.mpr hgamma)
        (show 0 < gamma + 7 / 125 by linarith only [hgamma])
      nlinarith only [hprod]
    nlinarith only [htrace, hh, hsquare, hp, hsq]
  have hdelta : 0 < 1 - ell := by linarith only [hell.2]
  have hmargin : 2 * A * (1 - ell) < 3 * gamma := by
    have hp := mul_pos (sub_pos.mpr hAhi) hdelta
    have hline : (3 / 4 : ℝ) * (1 - ell) < 3 * gamma := by
      linarith only [hfloor, hell.1]
    nlinarith only [hp, hline]
  refine ⟨hAlow, hAhi, hmargin, ?_⟩
  intro hstrip
  have hcorrelated : (23 / 100 : ℝ) * (1 - ell) + 37 / 2500 < gamma := by
    linarith only [hfloor, hell.2]
  have hg63 : 63 / 1000 < gamma := by linarith only [hcorrelated, hstrip]
  refine ⟨hg63, ?_⟩
  have hprod := mul_pos (sub_pos.mpr hAhi)
    (show 0 < 29 / 100 + (1 - ell) by linarith only [hdelta])
  have hscaled : (29 / 100 + (1 - ell)) * A < 3 * gamma := by
    nlinarith only [hprod, hcorrelated, hstrip]
  have hdiv := (lt_div_iff₀ (show 0 < A by linarith only [hAlow])).mpr hscaled
  linarith only [hdiv]
theorem exceptional_price_pos {δ A E L r : ℝ}
    (hδ : δ ∈ Icc (21 / 100 : ℝ) (2 / 5))
    (hA : A ∈ Icc (3507 / 10000 : ℝ) (3 / 8))
    (hE : E ∈ Icc (0 : ℝ) (cornerDeficitCap δ - A))
    (hr : r ∈ Icc (0 : ℝ) E) (hEL : E ≤ L)
    (hLmax : L ≤ 2 - 5 * A - E) (hLr : L ≤ E + 6 * r) :
    0 < cornerExceptionalPrice δ A E L r := by
  let rstar := (2 - 5 * A - 2 * E) / 6
  have hδ0 : 0 ≤ δ := by linarith only [hδ.1]
  have hrstar : 0 ≤ rstar := by dsimp only [rstar]; linarith only [hEL, hLmax]
  have hgap := (exceptional_guards hδ hA hE).2.1
  have hcoef : 0 ≤ A + E - cornerBadCap δ A E - r := by linarith only [hgap, hr.2]
  have hmono {L' : ℝ} (hLL' : L ≤ L') :
      cornerExceptionalPrice δ A E L' r ≤ cornerExceptionalPrice δ A E L r := by
    have hid : cornerExceptionalPrice δ A E L r -
        cornerExceptionalPrice δ A E L' r =
          4 * δ * (L' - L) * (A + E - cornerBadCap δ A E - r) := by
      unfold cornerExceptionalPrice
      ring
    have hp : 0 ≤ 4 * δ * (L' - L) * (A + E - cornerBadCap δ A E - r) :=
      mul_nonneg (mul_nonneg (by linarith only [hδ0]) (sub_nonneg.mpr hLL')) hcoef
    linarith only [hid, hp]
  by_cases hrr : r ≤ rstar
  · exact (exceptional_boundary_price_pos hδ hA hE ⟨hr.1, hrr⟩).trans_le
      (hmono hLr)
  · have hrr' : rstar ≤ r := le_of_lt (lt_of_not_ge hrr)
    have hboundary := exceptional_boundary_price_pos hδ hA hE ⟨hrstar, le_rfl⟩
    have hLstar : E + 6 * rstar = 2 - 5 * A - E := by dsimp only [rstar]; ring
    rw [hLstar] at hboundary
    have hslope := exceptional_slope_pos hδ hA hE
    have hquadratic := exceptional_quadratic_coefficient_pos hδ
    have hdifference : cornerExceptionalPrice δ A E (2 - 5 * A - E) r -
        cornerExceptionalPrice δ A E (2 - 5 * A - E) rstar =
          (r - rstar) * (cornerExceptionalSlope δ A E +
            ((12 * δ ^ 2 + 54 * δ - 8) / 25) * (r + rstar)) := by
      rw [cornerExceptionalPrice_quadratic δ A E r, cornerExceptionalPrice_quadratic δ A E rstar]
      ring
    have hnonneg : 0 ≤ (r - rstar) * (cornerExceptionalSlope δ A E +
        ((12 * δ ^ 2 + 54 * δ - 8) / 25) * (r + rstar)) := by
      exact mul_nonneg (sub_nonneg.mpr hrr')
        (add_nonneg hslope.le (mul_nonneg hquadratic.le (add_nonneg hr.1 hrstar)))
    exact (show 0 < cornerExceptionalPrice δ A E (2 - 5 * A - E) r by
      linarith only [hboundary, hdifference, hnonneg]).trans_le (hmono hLmax)
theorem small_excess_price_pos {δ A E L : ℝ}
    (hδ : δ ∈ Icc (21 / 100 : ℝ) (2 / 5))
    (hA : A ∈ Icc (3507 / 10000 : ℝ) (3 / 8))
    (hE : E ∈ Icc (0 : ℝ) (cornerDeficitCap δ - A))
    (hL : L ∈ Icc (0 : ℝ) E) : 0 < cornerPrice δ A E L := by
  have hA' : A ∈ Icc (7 / 20 : ℝ) (3 / 8) := ⟨by linarith only [hA.1], hA.2⟩
  have hbase := small_L_price_pos hδ hA' hE
  have hgap := (exceptional_guards hδ hA hE).2.1
  have hδ0 : 0 ≤ δ := by linarith only [hδ.1]
  have hv : 0 ≤ EmptySatE2.baseDifference A (A + E) := by
    unfold EmptySatE2.baseDifference
    linarith only [hA.1, hE.1]
  have hm : 0 ≤ 2 - δ := by linarith only [hδ.2]
  have hD : 0 ≤ A + E := by linarith only [hA.1, hE.1]
  have hp : 0 ≤ (4 * (2 - δ) * EmptySatE2.baseDifference A (A + E) +
      8 * (A + E)) / 25 := by positivity
  have hg : 0 ≤ A + E - cornerBadCap δ A E := by linarith only [hgap, hE.1]
  have hid : cornerPrice δ A E L - cornerPrice δ A E E =
      (E - L) * ((4 * (2 - δ) * EmptySatE2.baseDifference A (A + E) +
        8 * (A + E)) / 25 + 8 * (E + L) / 25 +
        4 * δ * (A + E - cornerBadCap δ A E)) := by
    unfold cornerPrice cornerBadCap
    ring
  have hnonneg : 0 ≤ (E - L) *
      ((4 * (2 - δ) * EmptySatE2.baseDifference A (A + E) + 8 * (A + E)) / 25 +
        8 * (E + L) / 25 + 4 * δ * (A + E - cornerBadCap δ A E)) := by
    exact mul_nonneg (sub_nonneg.mpr hL.2)
      (add_nonneg (add_nonneg hp (div_nonneg (mul_nonneg (by norm_num)
          (add_nonneg hE.1 hL.1)) (by norm_num)))
        (mul_nonneg (by linarith only [hδ0]) hg))
  linarith only [hbase, hid, hnonneg]
theorem small_E_price_pos {δ A E L : ℝ}
    (hδ : δ ∈ Icc (21 / 100 : ℝ) (2 / 5))
    (hA : A ∈ Icc (7 / 20 : ℝ) (3 / 8))
    (hE : E ∈ Icc (0 : ℝ) (1 / 20)) (hL : L ∈ Icc E (1 / 10))
    (hcap : A + E ≤ cornerDeficitCap δ) (htrace : 0 ≤ cornerTraceSlack δ A) :
    0 < cornerPrice δ A E L := by
  have hp := small_E_corrected_price_pos hδ hA hE hL
  linarith only [hp, hcap, htrace]
theorem middle_delta_price_pos {δ A E L : ℝ}
    (hδ : δ ∈ Icc (37 / 172 : ℝ) (1 / 4))
    (hA : A ∈ Icc (7 / 20 : ℝ) (cornerDeficitCap δ - 1 / 20))
    (hE : E ∈ Icc (1 / 20 : ℝ) (cornerDeficitCap δ - A))
    (hL : L ∈ Icc E (E + (3 * A - 1) / 2))
    (htrace : 0 ≤ cornerTraceSlack δ A) : 0 < cornerPrice δ A E L := by
  have hp := middle_delta_corrected_price_pos hδ hA hE hL
  linarith only [hp, htrace]
theorem nonexceptional_easy_price_pos {δ A E L j : ℝ}
    (hδ : δ ∈ Icc (21 / 100 : ℝ) (2 / 5))
    (hA : A ∈ Icc (7 / 20 : ℝ) (3 / 8))
    (hE : 0 < E) (hEL : E < L)
    (hcap : A + E ≤ cornerDeficitCap δ)
    (htrace : 0 ≤ cornerTraceSlack δ A)
    (hmean : (L + E) * L ≤ E * j) (hj : j < 3 * A - 1 + E + L)
    (heasy : E ≤ 1 / 20 ∨ δ ≤ 1 / 4) : 0 < cornerPrice δ A E L := by
  have hv : 0 < 3 * A - 1 := by linarith only [hA.1]
  have hEJ := mul_lt_mul_of_pos_left hj hE
  have hsquare : L ^ 2 < E * (3 * A - 1 + E) := by
    nlinarith only [hmean, hEJ]
  have hwidth : L - E < (3 * A - 1) / 2 := by
    by_contra hn
    have hL0 : 0 < L := hE.trans hEL
    have hp := mul_nonneg
      (show 0 ≤ L - (E + (3 * A - 1) / 2) by linarith only [hn])
      (show 0 ≤ L + (E + (3 * A - 1) / 2) by linarith only [hL0, hE, hv])
    nlinarith only [hsquare, hp, sq_nonneg (3 * A - 1)]
  by_cases hEsmall : E ≤ 1 / 20
  · have hLhi : L ≤ 1 / 10 := by
      by_contra hn
      have hL0 : 1 / 10 < L := lt_of_not_ge hn
      have hbound : E * (3 * A - 1 + E) ≤ (1 / 20 : ℝ) * (7 / 40) :=
        mul_le_mul hEsmall (by linarith only [hA.2, hEsmall])
          (by linarith only [hA.1, hE]) (by norm_num)
      nlinarith only [hsquare, hbound, hL0]
    exact small_E_price_pos hδ hA ⟨hE.le, hEsmall⟩ ⟨hEL.le, hLhi⟩ hcap htrace
  · have hδsmall := heasy.resolve_left hEsmall
    have hδ0 : 0 < δ := by linarith only [hδ.1]
    have hcap' := mul_le_mul_of_nonneg_left hcap hδ0.le
    have hid : δ * (37 / (1250 * δ)) = 37 / 1250 := by field_simp
    have hlow : 37 / 172 < δ := by
      unfold cornerDeficitCap at hcap'
      have hbound := mul_lt_mul_of_pos_left
        (show 2 / 5 < A + E by linarith only [hA.1, hEsmall]) hδ0
      nlinarith only [hcap', hbound, hid]
    exact middle_delta_price_pos ⟨hlow.le, hδsmall⟩
      ⟨hA.1, by linarith only [hcap, hEsmall]⟩
      ⟨by linarith only [hEsmall], by linarith only [hcap]⟩
      ⟨hEL.le, by linarith only [hwidth]⟩ htrace
end Erdos1017.EmptySatCorner
end
end
-- UpperE2UniversalTrace
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem copy_row_trace_bound_of_ae_cap (K J : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (hK0 : ∀ x y, 0 ≤ K x y) (hJB : ∀ x y, ‖J x y‖ ≤ 1)
    (hsym : ∀ x y, K x y = K y x)
    (a g ell : ℝ) (hell : 0 < ell) (hg : 0 ≤ g) (hag : 0 ≤ a + g / ell)
    (hcap : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 ≤ ell)
    (hpositive : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)
    (horthogonal : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0)
    (hrow : ∀ᵐ p ∂μ.prod μ, a * (K p.1 p.2) ^ 2 + g * K p.1 p.2 ≤
      K p.1 p.2 * (composedKernel (μ := μ) J K p.1 p.2 +
        composedKernel (μ := μ) J K p.2 p.1)) :
    (a + g / ell) ^ 2 ≤ 2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ) := by
  let L := fun x y => min (K x y) ell / ell
  have hL : Measurable (Function.uncurry L) :=
    (hK.min measurable_const).div_const ell
  have hL01 (x y : Ω) : L x y ∈ Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (le_min (hK0 x y) hell.le) hell.le,
      (div_le_one hell).mpr (min_le_right _ _)⟩
  have hLsym (x y : Ω) : L x y = L y x := by
    dsimp only [L]
    rw [hsym x y]
  have hsame : ∀ᵐ p ∂μ.prod μ, L p.1 p.2 = K p.1 p.2 / ell :=
    hcap.mono (fun _ hp => by dsimp only [L]; rw [min_eq_left hp])
  have hpositiveL : 0 < ∫ p : Ω × Ω, (L p.1 p.2) ^ 2 ∂μ.prod μ := by
    have heq : (∫ p : Ω × Ω, (L p.1 p.2) ^ 2 ∂μ.prod μ) =
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) / ell ^ 2 := by
      calc
        _ = ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 / ell ^ 2 ∂μ.prod μ := by
          apply integral_congr_ae
          filter_upwards [hsame] with p hp
          rw [hp, div_pow]
        _ = _ := integral_div _ _
    rw [heq]
    exact div_pos hpositive (sq_pos_of_pos hell)
  have horthogonalL : (∫ p : Ω × Ω, J p.1 p.2 * L p.1 p.2 ∂μ.prod μ) = 0 := by
    calc
      _ = ∫ p : Ω × Ω, (J p.1 p.2 * K p.1 p.2) / ell ∂μ.prod μ := by
        apply integral_congr_ae
        filter_upwards [hsame] with p hp
        rw [hp, mul_div_assoc]
      _ = (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) / ell := integral_div _ _
      _ = 0 := by rw [horthogonal, zero_div]
  have hsections := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hsame)
  have hcomposed : ∀ᵐ p ∂μ.prod μ, composedKernel (μ := μ) J L p.1 p.2 =
      composedKernel (μ := μ) J K p.1 p.2 / ell := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hsections] with p hp
    change (∫ z, J p.1 z * L z p.2 ∂μ) = (∫ z, J p.1 z * K z p.2 ∂μ) / ell
    calc
      _ = ∫ z, (J p.1 z * K z p.2) / ell ∂μ := by
        apply integral_congr_ae
        filter_upwards [hp] with z hz
        change L z p.2 = K z p.2 / ell at hz
        rw [hz, mul_div_assoc]
      _ = _ := integral_div _ _
  have hrowL : ∀ᵐ p ∂μ.prod μ, a * (L p.1 p.2) ^ 2 + (g / ell) * L p.1 p.2 ≤
      L p.1 p.2 * (composedKernel (μ := μ) J L p.1 p.2 +
        composedKernel (μ := μ) J L p.2 p.1) := by
    filter_upwards [hrow, hsame, hcomposed,
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hcomposed]
      with p hp he hc hcr
    change composedKernel (μ := μ) J L p.2 p.1 =
      composedKernel (μ := μ) J K p.2 p.1 / ell at hcr
    rw [he, hc, hcr]
    convert div_le_div_of_nonneg_right hp (sq_nonneg ell) using 1 <;>
      field_simp [hell.ne']
  exact copy_row_trace_bound L J hL hJ hL01 hJB hLsym a (g / ell)
    (div_nonneg hg hell.le) hag hpositiveL horthogonalL hrowL
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem universal_positive_body_trace_of_cap (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpositive : 0 < PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val})
    (hcap : ∀ᵐ p ∂μ.prod μ,
      IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        {x | S.ρ x = r.val} p.1 p.2 ≤ -m) :
    (S.originalAtomMass r + (2 * (c - m * d) + m) / (-m)) ^ 2 ≤
      2 * (1 - 2 * d - (S.originalAtomMass r) ^ 2) := by
  let Y := PhysicalRepresentative.charge W m
  let A := PhysicalRepresentative.adjacency W m
  let I := {x | S.ρ x = r.val}
  let K := IndependentAtomCopy.positiveBody Y I
  let J := IndependentAtomCopy.missingBody A I
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hgamma := (hW.strict_gap_structure hd hgap).gamma_pos
  have hell : 0 < -m := neg_pos.mpr (hW.strict_gap_structure hd hgap).multiplier_neg
  have hphysical : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ := by
    rw [hW.bodyPositiveEnergy_eq_physicalBody hd hgap I hI] at hpositive
    exact hpositive
  have horth : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0 := by
    calc
      _ = ∫ _p : Ω × Ω, (0 : ℝ) ∂μ.prod μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => IndependentAtomCopy.missingBody_positiveBody_mul
          A Y I (PhysicalRepresentative.charge_zero_of_nonedge W m) p.1 p.2)
      _ = 0 := integral_zero _ _
  have htrace := KernelOperator.copy_row_trace_bound_of_ae_cap K J
    (IndependentAtomCopy.measurable_positiveBody Y
      (PhysicalRepresentative.measurable_charge W m) I hI)
    (IndependentAtomCopy.measurable_missingBody A
      (PhysicalRepresentative.measurable_adjacency W m) I hI)
    (fun x y => (IndependentAtomCopy.positiveBody_mem Y I hY1 x y).1)
    (fun x y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (IndependentAtomCopy.missingBody_mem A I x y).1]
      exact (IndependentAtomCopy.missingBody_mem A I x y).2)
    (IndependentAtomCopy.positiveBody_symm Y I (PhysicalRepresentative.charge_symm W m))
    (S.originalAtomMass r) (2 * (c - m * d) + m) (-m) hell hgamma.le
    (add_nonneg measureReal_nonneg (div_nonneg hgamma.le hell.le)) hcap hphysical horth
    (S.ae_universal_positive_body_row r hW hd hgap hN)
  have hinventory := S.universal_missing_body_square_integral r hW hd hgap hN
  change (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ) =
    1 - 2 * d - (S.originalAtomMass r) ^ 2 at hinventory
  rw [hinventory] at htrace
  exact htrace
end Erdos1017.CappedModel.SelectedHighLowStructure
namespace Erdos1017.UpperE2Parameter
theorem mass_lt_cutoff_of_normalized_trace {A x h : ℝ}
    (hx : (77 / 1098 : ℝ) ≤ x) (hh : h ≤ 3509 / 14884)
    (htrace : (A + x) ^ 2 ≤ 2 * (h - A ^ 2)) : A < 93 / 250 := by
  by_contra hn
  have hA : (93 / 250 : ℝ) ≤ A := le_of_not_gt hn
  have hA2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 93 / 250) hA 2
  have hsum : (93 / 250 : ℝ) + 77 / 1098 ≤ A + x := add_le_add hA hx
  have hsum2 := pow_le_pow_left₀
    (by norm_num : (0 : ℝ) ≤ 93 / 250 + 77 / 1098) hsum 2
  norm_num at hA2 hsum2
  nlinarith
end Erdos1017.UpperE2Parameter
namespace Erdos1017.UpperE2Parameter
theorem body_cap_price_guard_of_mass_ge_cutoff {A b gamma ell : ℝ}
    (hell : 0 < ell) (hA : (93 / 250 : ℝ) ≤ A)
    (hb : b ≤ 1 - 2 * A) (hgamma : (77 / 1098 : ℝ) ≤ gamma / ell) :
    b * ell - gamma ≤ ell * (6 * A - 2) := by
  have hscaled := (le_div_iff₀ hell).mp hgamma
  have hmargin : (3 : ℝ) - 8 * A ≤ 77 / 1098 := by linarith
  have hm := mul_le_mul_of_nonneg_right hmargin hell.le
  have hb' := mul_le_mul_of_nonneg_right hb hell.le
  nlinarith
end Erdos1017.UpperE2Parameter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem universal_upperE2_mass_lt_cutoff_of_body_cap
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpositive : 0 < PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val})
    (hcap : (93 / 250 : ℝ) ≤ S.originalAtomMass r → ∀ᵐ p ∂μ.prod μ,
      IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        {x | S.ρ x = r.val} p.1 p.2 ≤ -m) : S.originalAtomMass r < 93 / 250 := by
  have hmissing := UpperE2Parameter.missingMass_mem hq
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    constructor <;> linarith [hmissing.1, hmissing.2]
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) :=
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨hm, hell, hfloor⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hratio : (77 / 1098 : ℝ) ≤ (2 * (c - m * d) + m) / (-m) := by
    have hfloorRatio := UpperE2Parameter.gapFloor_div_multiplier_ge hq
    rw [← neg_eq_iff_eq_neg.mpr hm] at hfloorRatio
    exact hfloorRatio.trans (div_le_div_of_nonneg_right hfloor.le (by linarith [hell.1]))
  by_contra hn
  have htrace := S.universal_positive_body_trace_of_cap r hW hd hgap hN hpositive
    (hcap (le_of_not_gt hn))
  apply (not_lt_of_ge (le_of_not_gt hn))
  apply UpperE2Parameter.mass_lt_cutoff_of_normalized_trace hratio hmissing.2
  have hmissingEq : 1 - 2 * d = LowerE2Scalar.missingMass q := by rw [hdq]; ring
  rw [hmissingEq] at htrace
  exact htrace
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
