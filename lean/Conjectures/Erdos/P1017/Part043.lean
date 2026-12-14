import Conjectures.Erdos.P1017.Part042

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedCoveredNullDiffuseDensity
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem ae_covered_null_diffuse_bipartite (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hDnull : μ S.D = 0)
    (hrz : r ≠ z) (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if (S.ρ p.1 = r.val ∧ S.ρ p.2 ≠ r.val) ∨
        (S.ρ p.1 ≠ r.val ∧ S.ρ p.2 = r.val) then 1 else 0 := by
  have hlabels : ∀ᵐ x ∂μ, ∃ u : S.I, S.ρ x = u.val := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hDnull] with x hx
    cases hq : S.coveredCountableBoundaryLabel x with
    | inl u => exact ⟨u, (S.coveredCountableBoundaryLabel_eq_inl_iff u x).mp hq⟩
    | inr flag =>
      cases flag
      exact False.elim (hx ((S.coveredCountableBoundaryLabel_eq_inr_iff x).mp hq))
  have hgraph (u v : S.I) :
      (if S.coveredGraph r a (Sum.inl u) (Sum.inl v) = true then (1 : ℝ) else 0) =
        if (u = r ∧ v ≠ r) ∨ (u ≠ r ∧ v = r) then 1 else 0 := by
    rcases hatoms u with rfl | rfl | rfl <;> rcases hatoms v with rfl | rfl | rfl <;>
      simp [coveredGraph, hpair.1, Ne.symm hpair.1, hrz, Ne.symm hrz]
  filter_upwards [S.ae_covered_atom_blocks r a hW hd hgap hpair hzero,
    Measure.quasiMeasurePreserving_fst.ae hlabels,
    Measure.quasiMeasurePreserving_snd.ae hlabels] with p hp hleft hright
  obtain ⟨u, hu⟩ := hleft
  obtain ⟨v, hv⟩ := hright
  change adjacencyKernel W p.1 p.2 = _
  rw [hp u v hu hv]
  have hux : u = r ↔ S.ρ p.1 = r.val := by rw [hu]; exact Subtype.ext_iff
  have hvx : v = r ↔ S.ρ p.2 = r.val := by rw [hv]; exact Subtype.ext_iff
  simpa only [ne_eq, hux, hvx] using hgraph u v
theorem covered_null_diffuse_density_eq (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hDnull : μ S.D = 0)
    (hrz : r ≠ z) (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    d = μ.real {x | S.ρ x = r.val} * (1 - μ.real {x | S.ρ x = r.val}) := by
  let B := {x | S.ρ x = r.val}
  have hB : MeasurableSet B := (S.hfibers r.val r.property).1
  have hleft : Integrable ((B ×ˢ Bᶜ).indicator (fun _ : Ω × Ω => (1 : ℝ))) (μ.prod μ) :=
    (integrable_const 1).indicator (hB.prod hB.compl)
  have hright : Integrable ((Bᶜ ×ˢ B).indicator (fun _ : Ω × Ω => (1 : ℝ))) (μ.prod μ) :=
    (integrable_const 1).indicator (hB.compl.prod hB)
  have heq : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      (B ×ˢ Bᶜ).indicator (fun _ => (1 : ℝ)) p +
        (Bᶜ ×ˢ B).indicator (fun _ => (1 : ℝ)) p := by
    filter_upwards [S.ae_covered_null_diffuse_bipartite r a z hW hd hgap hpair
      hzero hDnull hrz hatoms] with p hp
    rw [hp]
    by_cases hx : S.ρ p.1 = r.val <;> by_cases hy : S.ρ p.2 = r.val <;>
      simp [B, hx, hy]
  rw [← hW.density_eq]
  unfold density
  rw [integral_congr_ae heq, integral_add hleft hright,
    integral_indicator (hB.prod hB.compl), integral_indicator (hB.compl.prod hB)]
  simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_prod_prod]
  rw [measureReal_compl hB, probReal_univ]
  change (μ.real B * (1 - μ.real B) + (1 - μ.real B) * μ.real B) / 2 = _
  ring
theorem not_covered_null_diffuse (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a) (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hDnull : μ S.D = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m)) : False := by
  obtain ⟨z, hrz, hatoms⟩ := S.exists_covered_null_diffuse_three_label_cover r a hW hd hgap
    hpair hell hzero hDnull hratio
  have heq := S.covered_null_diffuse_density_eq r a z hW hd hgap hpair hzero hDnull hrz hatoms
  nlinarith [sq_nonneg (μ.real {x | S.ρ x = r.val} - 1 / 2), hd.1]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWZeroBodyCases
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_zero_body_of_E_positive
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) : False := by
  by_cases hR : μ (S.D ∩ S.rootNeighborhood a) = 0
  · exact S.no_smoothW_zero_body_R_null r a hW hd hgap he hactive hglobal hpair hzero hR hE
  · exact S.no_smoothW_zero_body_of_positive_regions r a hW hd hgap he hactive hglobal
      hpair hzero (pos_iff_ne_zero.mpr hR) hE
theorem no_smoothW_zero_body_of_D_null
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hD : μ S.D = 0) : False := by
  obtain ⟨hell, _, _, hratio, _⟩ :=
    S.smoothW_covered_contact_guards r a hpair.1 hW hd hgap he hactive hglobal
  exact S.not_covered_null_diffuse r a hW hd hgap hpair hell.1 hzero hD hratio
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWZeroBody
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_saturated_zero_body
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) : False := by
  by_cases hE : μ (S.D \ S.rootNeighborhood a) = 0
  · by_cases hR : μ (S.D ∩ S.rootNeighborhood a) = 0
    · have hD : μ S.D = 0 := by
        have hparts : S.D = (S.D ∩ S.rootNeighborhood a) ∪
            (S.D \ S.rootNeighborhood a) := (inter_union_sdiff _ _).symm
        apply le_antisymm _ zero_le
        calc
          μ S.D = μ ((S.D ∩ S.rootNeighborhood a) ∪ (S.D \ S.rootNeighborhood a)) :=
            congrArg μ hparts
          _ ≤ μ (S.D ∩ S.rootNeighborhood a) + μ (S.D \ S.rootNeighborhood a) :=
            measure_union_le _ _
          _ = 0 := by rw [hR, hE, add_zero]
      exact S.no_smoothW_zero_body_of_D_null r a hW hd hgap he hactive hglobal hpair hzero hD
    · exact S.no_smoothW_zero_body_E_null r a hW hd hgap he hactive hglobal hpair hzero
        hE (pos_iff_ne_zero.mpr hR)
  · exact S.no_smoothW_zero_body_of_E_positive r a hW hd hgap he hactive hglobal hpair hzero
      (pos_iff_ne_zero.mpr hE)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWAtomGuards
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {W : Model Ω μ} {m : ℝ}
theorem originalAtomMass_sq_le_missing_density (S : SelectedHighLowStructure W m) (r : S.I) :
    (S.originalAtomMass r) ^ 2 ≤ 1 - 2 * density W := by
  let : Countable S.I := S.hI.to_subtype
  have hs : Summable (fun i => (S.originalAtomMass i) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ S.originalAtomMass_summable.2
    intro i
    have hn := S.originalAtomMass_summable.1 i
    have hb : S.originalAtomMass i ≤ 1 := measureReal_le_one
    nlinarith
  have h := Summable.sum_le_tsum (s := {r}) (fun i _ => sq_nonneg (S.originalAtomMass i)) hs
  simpa only [Finset.sum_singleton] using h.trans S.originalAtomMass_sq_sum_le_missing_density
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem smoothW_atom_contact_guards (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    -m ∈ Ioo (1 / 2 : ℝ) (2 / 3) ∧
      0 < 2 * (c - m * d) + m ∧ S.originalAtomMass r < 1 / 2 ∧
      S.originalAtomMass r * (1 + m) < 2 * (2 * (c - m * d) + m) ∧
      S.originalAtomMass r * (1 + m) / (2 * (c - m * d) + m) < 2 := by
  obtain ⟨_, _, hell, hdelta, hgamma, hmissing⟩ :=
    hW.smoothW_contact_parameters hd hgap he hactive hglobal
  have hsquare := S.originalAtomMass_sq_le_missing_density r
  rw [hW.density_eq] at hsquare
  have hb : S.originalAtomMass r < 1 / 2 := by
    by_contra h
    have hlarge : 1 / 2 ≤ S.originalAtomMass r := le_of_not_gt h
    nlinarith only [hsquare, hmissing, hlarge]
  have hproduct := mul_nonneg (sub_nonneg.mpr hb.le)
    (show 0 ≤ 1 + m by linarith [hell.2])
  have hbonus : S.originalAtomMass r * (1 + m) < 2 * (2 * (c - m * d) + m) := by
    nlinarith only [hproduct, hdelta, hgamma]
  have hg : 0 < 2 * (c - m * d) + m := by linarith only [hgamma]
  exact ⟨hell, hg, hb, hbonus, (div_lt_iff₀ hg).mpr (by nlinarith only [hbonus])⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUnsaturatedBareRepeat
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem zero_body_bare_repeat (S : SelectedHighLowStructure W m) (r u : S.I)
    (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m)) :
    -m < 2 * S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u) - 1 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let t := S.coveredCountableBoundaryCoefficient (Sum.inl u) (Sum.inl r)
  have hs := hW.strict_gap_structure hd hgap
  have hpenalty : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      A p.1 p.2 = true → Y p.1 p.2 < -(1 + m) / 2 := by
    filter_upwards [S.ae_body_penalty_gt_half_delta_of_zero_body r hW hd hgap hzero hratio,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hp hg hy hx hz ha
    have hG : adjacencyKernel W p.1 p.2 = 1 := by
      change W.moment CappedColor.adjacency p = 1
      change PhysicalRepresentative.adjacency W m p.1 p.2 = true at ha
      simpa only [ha, ite_true] using hg
    change Y p.1 p.2 = chargeKernel W p.1 p.2 at hy
    linarith [hp hx hz hG]
  let P : Ω × Ω → Prop := fun p =>
    (S.ρ p.1 = r.val → S.ρ p.2 = r.val → A p.1 p.2 = false) ∧
    (S.ρ p.1 = u.val → S.ρ p.2 = u.val → A p.1 p.2 = false) ∧
    (S.ρ p.1 = u.val → Y p.1 p.2 = S.rootChargeRow u p.2) ∧
    (S.ρ p.1 = r.val → Y p.1 p.2 = S.rootChargeRow r p.2) ∧
    (S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val → A p.1 p.2 = true →
      S.rootChargeRow r p.1 + S.rootChargeRow r p.2 + Y p.1 p.2 ≤ 1) ∧
    (S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val → A p.1 p.2 = true →
      Y p.1 p.2 < -(1 + m) / 2)
  have hP : ∀ᵐ p ∂μ.prod μ, P p :=
    (S.ae_root_fiber_physical_independent r hW hd hgap).and
      ((S.ae_root_fiber_physical_independent u hW hd hgap).and
        ((S.ae_root_charge u hW hd hgap).and ((S.ae_root_charge r hW hd hgap).and
          ((S.ae_universal_root_triangle r hW hd hgap
            (S.root_neutral_of_zero_body r hW hd hgap hzero)).and hpenalty))))
  let Vx := fun x : Ω =>
    (S.ρ x = r.val → S.rootChargeRow u x = t) ∧
    (S.ρ x = u.val → S.rootChargeRow r x = t)
  have hVx : ∀ᵐ x ∂μ, Vx x := by
    have h₁ := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp
      (S.ae_atomic_rootChargeRow u r hW hd hgap)
    have h₂ := (ae_restrict_iff' (S.hfibers u.val u.property).1).mp
      (S.ae_atomic_rootChargeRow r u hW hd hgap)
    filter_upwards [h₁, h₂] with x h₁ h₂
    exact ⟨h₁, fun hx => (h₂ hx).trans
      (S.coveredCountableBoundaryCoefficient_symm (Sum.inl r) (Sum.inl u))⟩
  let Good : ∀ n, (Fin n → Ω) → Prop := fun _ cfg =>
    (∀ i j, i ≠ j → P (cfg i, cfg j)) ∧ ∀ i, Vx (cfg i)
  have hGood (n : ℕ) : ∀ᵐ cfg ∂Measure.pi (fun _ : Fin n => μ), Good n cfg := by
    have hv : ∀ᵐ cfg ∂Measure.pi (fun _ : Fin n => μ), ∀ i, Vx (cfg i) := by
      apply ae_all_iff.mpr
      intro i
      exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hVx
    exact (FiniteArity.ae_all_pairs μ n P hP).and hv
  obtain ⟨n, _, cfg, hclique, hgood, T, hTC, hcard, hbad, hinc, ⟨b, hb, hbR⟩, hsmall, _⟩ :=
    S.exists_root_diffuse_completion_witness r u hru hW hd hgap hell hzero hratio Good hGood
  let E := Finset.univ.filter (fun i : Fin n => cfg i ∉ {x | S.ρ x = u.val})
  let Z := fun i j : Fin n => if i = j then 0 else
    FiniteArity.completeCharge A Y {x | S.ρ x = u.val} (-m) (cfg i) (cfg j)
  have hE (i : Fin n) (hi : i ∈ E) : S.ρ (cfg i) ≠ u.val := (Finset.mem_filter.mp hi).2
  have hT (i : Fin n) (hi : i ∈ T) : S.ρ (cfg i) = u.val := (Finset.mem_filter.mp (hTC hi)).2
  have hrootUnique {i : Fin n} (hi : i ∈ E) (hiR : S.ρ (cfg i) = r.val) : i = b := by
    by_contra hib
    have hz := (hgood.1 i b hib).1 hiR hbR
    have hDD : ¬(cfg i ∈ {x | S.ρ x = u.val} ∧ cfg b ∈ {x | S.ρ x = u.val}) :=
      fun h => hE i hi h.1
    have hc : A (cfg i) (cfg b) = true := by
      simpa only [FiniteArity.completeAdjacency, ite_eq_right hDD] using hclique i b hib
    rw [hc] at hz
    contradiction
  have hdiag (i : Fin n) : Z i i = 0 := by simp [Z]
  have hsym (i j : Fin n) : Z i j = Z j i := by
    by_cases hij : i = j
    · simp [Z, hij]
    · simp only [Z, hij, Ne.symm hij, ite_false, FiniteArity.completeCharge,
        PhysicalRepresentative.adjacency_symm W m (cfg i) (cfg j),
        PhysicalRepresentative.charge_symm W m (cfg i) (cfg j), A, Y]
      congr 1
      exact propext (by tauto)
  have hdisj : Disjoint T E := by
    apply Finset.disjoint_left.mpr
    exact fun i hi he => hE i he (hT i hi)
  have hcell (i : Fin n) (hi : i ∈ T) (j : Fin n) (hj : j ∈ T) (hij : i ≠ j) :
      Z i j = -(-m) := by
    have hz := (hgood.1 i j hij).2.1 (hT i hi) (hT j hj)
    simp [Z, hij, FiniteArity.completeCharge, hT i hi, hT j hj, hz]
  have hrow (i : Fin n) (hi : i ∈ T) (j : Fin n) (hj : j ∈ E) :
      Z i j = S.rootChargeRow u (cfg j) := by
    have hij : i ≠ j := fun he => hE j hj (he ▸ hT i hi)
    simp only [Z, hij, ite_false, FiniteArity.completeCharge, Set.mem_ofPred_eq,
      hE j hj, and_false, false_and, ite_false]
    exact (hgood.1 i j hij).2.2.1 (hT i hi)
  have hformula := FiniteArity.pairCharge_homogeneous_cell T E hdisj Z hdiag hsym (-m)
    (fun i => S.rootChargeRow u (cfg i)) hcell hrow
  change 1 < FiniteArity.pairCharge (T ∪ E) Z at hbad
  rw [hformula, hcard] at hbad
  norm_num only [Nat.cast_ofNat] at hbad
  have hwb : S.rootChargeRow u (cfg b) = t := (hgood.2 b).1 hbR
  have hbare : -m < 2 * t - 1 := by
    by_cases hex : ∃ j ∈ E, S.ρ (cfg j) ≠ r.val
    · obtain ⟨j, hj, hjR⟩ := hex
      have hjb : j ≠ b := fun he => hjR (he ▸ hbR)
      have hEeq : E = {b, j} := by
        ext i
        constructor
        · intro hi
          by_cases hiR : S.ρ (cfg i) = r.val
          · simp [hrootUnique hi hiR]
          · have he := Finset.card_le_one.mp hsmall i (Finset.mem_filter.mpr ⟨hi, hiR⟩)
              j (Finset.mem_filter.mpr ⟨hj, hjR⟩)
            simp [he]
        · intro hi
          rcases Finset.mem_insert.mp hi with he | he
          · exact he ▸ hb
          · exact (Finset.mem_singleton.mp he) ▸ hj
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      have haU := hT a ha
      have haR : S.ρ (cfg a) ≠ r.val := fun he => hru (Subtype.ext (he.symm.trans haU))
      have haj : a ≠ j := fun he => hE j hj (he ▸ haU)
      have hDD : ¬(cfg a ∈ {x | S.ρ x = u.val} ∧ cfg j ∈ {x | S.ρ x = u.val}) :=
        fun h => hE j hj h.2
      have hA : A (cfg a) (cfg j) = true := by
        simpa only [FiniteArity.completeAdjacency, ite_eq_right hDD] using hclique a j haj
      have htriangle := (hgood.1 a j haj).2.2.2.2.1 haR hjR hA
      have hpen := (hgood.1 a j haj).2.2.2.2.2 haR hjR hA
      have hY := (hgood.1 a j haj).2.2.1 haU
      rw [(hgood.2 a).2 haU, hY] at htriangle
      rw [hY] at hpen
      have hZj : Z b j = S.rootChargeRow r (cfg j) := by
        simp only [Z, Ne.symm hjb, ite_false, FiniteArity.completeCharge,
          Set.mem_ofPred_eq, hE b hb, false_and]
        exact (hgood.1 b j (Ne.symm hjb)).2.2.2.1 hbR
      have hpair : FiniteArity.pairCharge {b, j} Z = S.rootChargeRow r (cfg j) := by
        simp [FiniteArity.pairCharge, FiniteArity.crossSum, hdiag, hsym j b,
          Ne.symm hjb, hZj]
      rw [hEeq, hpair] at hbad
      change -m < ∑ i ∈ E, S.rootChargeRow u (cfg i) at hinc
      rw [hEeq] at hinc
      simp only [Finset.sum_pair (Ne.symm hjb), hwb] at hbad hinc
      linarith
    · have hEeq : E = {b} := by
        ext i
        constructor
        · intro hi
          exact Finset.mem_singleton.mpr (hrootUnique hi (by
            by_contra hn
            exact hex ⟨i, hi, hn⟩))
        · intro hi
          exact (Finset.mem_singleton.mp hi) ▸ hb
      have hpair : FiniteArity.pairCharge {b} Z = 0 := by
        simp [FiniteArity.pairCharge, FiniteArity.crossSum, hdiag]
      rw [hEeq, hpair] at hbad
      simp only [Finset.sum_singleton, hwb] at hbad
      linarith
  simpa only [t, S.coveredCountableBoundaryCoefficient_symm (Sum.inl u) (Sum.inl r)] using hbare
theorem ae_exterior_atomic_blocks_missing_of_zero_body
    (S : SelectedHighLowStructure W m) (r u v : S.I) (hru : r ≠ u) (hrv : r ≠ v)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m)) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → S.ρ p.2 = v.val →
      adjacencyKernel W p.1 p.2 = 0 := by
  have hu := S.zero_body_bare_repeat r u hru hW hd hgap hell hzero hratio
  have hv := S.zero_body_bare_repeat r v hrv hW hd hgap hell hzero hratio
  have hU := (ae_restrict_iff' (S.hfibers u.val u.property).1).mp
    (S.ae_atomic_rootChargeRow r u hW hd hgap)
  have hV := (ae_restrict_iff' (S.hfibers v.val v.property).1).mp
    (S.ae_atomic_rootChargeRow r v hW hd hgap)
  have hs := hW.strict_gap_structure hd hgap
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hU,
    Measure.quasiMeasurePreserving_snd.ae hV,
    S.ae_universal_root_triangle r hW hd hgap
      (S.root_neutral_of_zero_body r hW hd hgap hzero), hs.strict_support,
    PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
    PhysicalRepresentative.charge_ae_eq W m hs.strict_support]
    with p hU hV htri hstrict hphys hY hx hy
  have hxR : S.ρ p.1 ≠ r.val := fun he => hru (Subtype.ext (he.symm.trans hx))
  have hyR : S.ρ p.2 ≠ r.val := fun he => hrv (Subtype.ext (he.symm.trans hy))
  by_cases hpos : 0 < shiftedMoment W m p
  · have hG : W.moment CappedColor.adjacency p = 1 := by simpa only [hpos, ite_true] using hstrict
    have hA : PhysicalRepresentative.adjacency W m p.1 p.2 = true := by
      rw [hG] at hphys
      cases he : PhysicalRepresentative.adjacency W m p.1 p.2
      · simp only [he, Bool.false_eq_true, ite_false] at hphys
        norm_num at hphys
      · rfl
    have ht := htri hxR hyR hA
    rw [hU hx, hV hy, hY] at ht
    rw [shiftedMoment_eq, hG] at hpos
    change 0 < chargeKernel W p.1 p.2 - m * 1 at hpos
    linarith
  · change W.moment CappedColor.adjacency p = 0
    simpa only [hpos, ite_false] using hstrict
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- IndependentStarPerturbation
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.IndependentStarPerturbation
open FiniteArity
def direction {Ω : Type*} (A : Ω → Ω → Bool) (I J : Set Ω) (x y : Ω) : ℝ :=
  if (x ∈ I ∧ y ∈ J) ∨ (y ∈ I ∧ x ∈ J) then 1
  else if A x y = true ∧ ((x ∈ J ∧ y ∉ I ∪ J) ∨ (y ∈ J ∧ x ∉ I ∪ J)) then -1
  else 0
def charge {Ω : Type*} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (I J : Set Ω) (eps : ℝ) (x y : Ω) : ℝ :=
  Y x y + eps * direction A I J x y
def radius (t p0 : ℝ) : ℝ := min (1 - t) (min (p0 - (1 - t)) p0)
theorem radius_pos {t p0 : ℝ} (ht : t < 1) (hp : 1 - t < p0) :
    0 < radius t p0 := by
  exact lt_min (sub_pos.mpr ht) (lt_min (sub_pos.mpr hp) (by linarith))
theorem direction_symm {Ω : Type*} (A : Ω → Ω → Bool)
    (hA : ∀ x y, A x y = A y x) (I J : Set Ω) (x y : Ω) :
    direction A I J x y = direction A I J y x := by
  simp only [direction, hA x y, or_comm]
theorem charge_symm {Ω : Type*} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hA : ∀ x y, A x y = A y x) (hY : ∀ x y, Y x y = Y y x)
    (I J : Set Ω) (eps : ℝ) (x y : Ω) :
    charge A Y I J eps x y = charge A Y I J eps y x := by
  rw [charge, charge, hY, direction_symm A hA]
private theorem pairCharge_erase {α : Type*} [DecidableEq α]
    (U : Finset α) (a : α) (ha : a ∈ U) (Y : α → α → ℝ)
    (hdiag : ∀ i, Y i i = 0) (hsym : ∀ i j, Y i j = Y j i) :
    pairCharge U Y = pairCharge (U.erase a) Y + ∑ b ∈ U.erase a, Y a b := by
  have hU : {a} ∪ U.erase a = U := by ext b; simp; grind
  have hdisj : Disjoint ({a} : Finset α) (U.erase a) := by simp
  nth_rw 1 [← hU]
  rw [pairCharge_union _ _ hdisj]
  simp only [pairCharge, crossSum, Finset.sum_singleton, hdiag, zero_div, zero_add]
  simp_rw [hsym a]
  ring
private theorem pairCharge_le_penalty {α : Type*} [DecidableEq α]
    (T : Finset α) (Z : α → α → ℝ) (p0 : ℝ)
    (hdiag : ∀ i, Z i i = 0)
    (hbound : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Z i j ≤ -p0) :
    pairCharge T Z ≤ -p0 * (T.card : ℝ) * ((T.card : ℝ) - 1) / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  unfold crossSum
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, (-p0 - if i = j then -p0 else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases hij : i = j
      · simp [hij, hdiag]
      · simpa [hij] using hbound i hi j hj hij
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.sum_ite_eq]
      simp
      ring
private theorem pairCharge_two_anchors_le {α : Type*} [DecidableEq α]
    (S : Finset α) (Z : α → α → ℝ) (a b : α) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (hdiag : ∀ i, Z i i = 0) (hsym : ∀ i j, Z i j = Z j i)
    (p0 : ℝ) (hp0 : 0 ≤ p0) (hstar : Z a b ≤ 1) (hslack : 1 - Z a b ≤ p0)
    (htriangle : ∀ k ∈ S, k ≠ a → k ≠ b → Z a b + Z a k + Z b k ≤ 1)
    (hbody : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i ≠ a → i ≠ b →
      j ≠ a → j ≠ b → Z i j ≤ -p0) : pairCharge S Z ≤ 1 := by
  let T := (S.erase a).erase b
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hsum : (∑ k ∈ T, (Z a k + Z b k)) ≤ (T.card : ℝ) * (1 - Z a b) := by
    calc
      _ ≤ ∑ _k ∈ T, (1 - Z a b) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_erase.mp hk
        have hk'' := Finset.mem_erase.mp hk'.2
        linarith only [htriangle k hk''.2 hk''.1 hk'.1]
      _ = _ := by simp; ring
  have hbody' := pairCharge_le_penalty T Z p0 hdiag (by
    intro i hi j hj hij
    have hi' := Finset.mem_erase.mp hi
    have hi'' := Finset.mem_erase.mp hi'.2
    have hj' := Finset.mem_erase.mp hj
    have hj'' := Finset.mem_erase.mp hj'.2
    exact hbody i hi''.2 j hj''.2 hij hi''.1 hi'.1 hj''.1 hj'.1)
  have hinv : pairCharge S Z = pairCharge T Z + Z a b +
      ∑ k ∈ T, (Z a k + Z b k) := by
    rw [pairCharge_erase S a ha Z hdiag hsym,
      pairCharge_erase (S.erase a) b hb' Z hdiag hsym]
    have he := Finset.sum_erase_add (S.erase a) (fun k => Z a k) hb'
    change _ + ∑ k ∈ S.erase a, Z a k = _
    rw [← he, Finset.sum_add_distrib]
    ring
  by_cases hn : T.card = 0
  · have hT : T = ∅ := Finset.card_eq_zero.mp hn
    rw [hinv, hT]
    simpa [pairCharge, crossSum] using hstar
  · have hn1 : (1 : ℝ) ≤ T.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    by_cases hone : T.card = 1
    · rw [hone] at hbody' hsum
      norm_num at hbody' hsum
      linarith only [hinv, hbody', hsum]
    · have hn2 : (2 : ℝ) ≤ T.card := by exact_mod_cast (show 2 ≤ T.card by omega)
      have hpair := mul_nonneg (sub_nonneg.mpr hn2) (sub_nonneg.mpr hn1)
      have hweight := mul_nonneg hp0 hpair
      have hslack' := mul_le_mul_of_nonneg_left hslack (sub_nonneg.mpr hn1)
      nlinarith only [hinv, hbody', hsum, hweight, hslack']
theorem direction_abs_le_one {Ω : Type*} (A : Ω → Ω → Bool) (I J : Set Ω) (x y : Ω) :
    |direction A I J x y| ≤ 1 := by
  unfold direction
  split_ifs <;> norm_num
theorem full_feasible {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hA : ∀ x y, A x y = A y x) (hY : ∀ x y, Y x y = Y y x)
    (I J : Set Ω) (hdisj : Disjoint I J) (t p0 eps : ℝ)
    (ht : t < 1) (hp : 1 - t < p0) (heps : |eps| ≤ radius t p0)
    (hI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false)
    (hJ : ∀ᵐ p ∂μ.prod μ, p.1 ∈ J → p.2 ∈ J → A p.1 p.2 = false)
    (hstar : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ J → Y p.1 p.2 = t)
    (hbody : ∀ᵐ p ∂μ.prod μ,
      p.1 ∉ I → p.2 ∉ I → A p.1 p.2 = true → Y p.1 p.2 ≤ -p0)
    (hfull : ∀ n, FeasibleOrder μ A Y n) :
    ∀ n, FeasibleOrder μ A (charge A Y I J eps) n := by
  have he1 : |eps| ≤ 1 - t := heps.trans (min_le_left _ _)
  have he2 : |eps| ≤ p0 - (1 - t) :=
    heps.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he3 : |eps| ≤ p0 := heps.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp0 : 0 ≤ p0 := by linarith
  intro n
  have hpairs := ae_all_pairs μ n _ (hI.and (hJ.and (hstar.and hbody)))
  have hsub := ae_all_subtuples μ n n
    (fun _ v => TupleClique A v → tupleCharge Y v ≤ 1) (fun k _ => hfull k)
  filter_upwards [hpairs, hsub] with v hv htests hc
  let Z (i j : Fin n) : ℝ := if i = j then 0 else charge A Y I J eps (v i) (v j)
  let Z0 (i j : Fin n) : ℝ := if i = j then 0 else Y (v i) (v j)
  have hzdiag (i : Fin n) : Z i i = 0 := by simp [Z]
  have hzsym (i j : Fin n) : Z i j = Z j i := by
    by_cases hij : i = j
    · simp [Z, hij]
    · simp [Z, hij, Ne.symm hij, charge_symm A Y hA hY]
  have hold (T : Finset (Fin n)) : pairCharge T Z0 ≤ 1 := by
    let e := (T.orderEmbOfFin rfl).toEmbedding
    have htest := htests T.card (by simpa using Finset.card_le_univ T) e
      (fun i j hij => hc (e i) (e j) (fun he => hij (e.injective he)))
    rwa [tupleCharge_subtuple, Finset.map_orderEmbOfFin_univ T rfl] at htest
  have huniI (a b : Fin n) (ha : v a ∈ I) (hb : v b ∈ I) : a = b := by
    by_contra hab
    have hfalse := (hv a b hab).1 ha hb
    exact Bool.false_ne_true (hfalse.symm.trans (hc a b hab))
  have huniJ (a b : Fin n) (ha : v a ∈ J) (hb : v b ∈ J) : a = b := by
    by_contra hab
    have hfalse := (hv a b hab).2.1 ha hb
    exact Bool.false_ne_true (hfalse.symm.trans (hc a b hab))
  change pairCharge Finset.univ Z ≤ 1
  by_cases hexJ : ∃ b, v b ∈ J
  · obtain ⟨b, hb⟩ := hexJ
    by_cases hexI : ∃ a, v a ∈ I
    · obtain ⟨a, ha⟩ := hexI
      have hab : a ≠ b := fun he => Set.disjoint_left.mp hdisj ha (he.symm ▸ hb)
      have haJ : v a ∉ J := fun h => Set.disjoint_left.mp hdisj ha h
      have hbI : v b ∉ I := fun h => Set.disjoint_left.mp hdisj h hb
      have houtI (k : Fin n) (hk : k ≠ a) : v k ∉ I := fun h => hk (huniI k a h ha)
      have houtJ (k : Fin n) (hk : k ≠ b) : v k ∉ J := fun h => hk (huniJ k b h hb)
      have habstar : Z a b = t + eps := by
        simp [Z, hab, charge, direction, ha, hb, (hv a b hab).2.2.1 ha hb]
      apply pairCharge_two_anchors_le Finset.univ Z a b (Finset.mem_univ _) (Finset.mem_univ _)
        hab hzdiag hzsym p0 hp0
      · rw [habstar]
        linarith only [le_abs_self eps, he1]
      · rw [habstar]
        linarith only [neg_abs_le eps, he2]
      · intro k _ hka hkb
        have hkI := houtI k hka
        have hkJ := houtJ k hkb
        have ht := hold {a, b, k}
        have hyab := (hv a b hab).2.2.1 ha hb
        simp [pairCharge, crossSum, Z0, hab, hab.symm, hka, hka.symm,
          hkb, hkb.symm, hY (v b) (v a), hY (v k) (v a), hY (v k) (v b)] at ht
        simp [Z, hab, hka.symm, hkb.symm, charge, direction,
          ha, hb, haJ, hbI, hkI, hkJ, hc b k hkb.symm, hyab]
        nlinarith only [ht, hyab]
      · intro i _ j _ hij hia hib hja hjb
        have hiI := houtI i hia
        have hjI := houtI j hja
        have hiJ := houtJ i hib
        have hjJ := houtJ j hjb
        simpa [Z, hij, charge, direction, hiI, hjI, hiJ, hjJ] using
          (hv i j hij).2.2.2 hiI hjI (hc i j hij)
    · have hnonpos (i j : Fin n) : Z i j ≤ 0 := by
        by_cases hij : i = j
        · simp [Z, hij]
        · have hiI : v i ∉ I := fun h => hexI ⟨i, h⟩
          have hjI : v j ∉ I := fun h => hexI ⟨j, h⟩
          have hbody := (hv i j hij).2.2.2 hiI hjI (hc i j hij)
          have he : eps * direction A I J (v i) (v j) ≤ |eps| := by
            calc
              _ ≤ |eps * direction A I J (v i) (v j)| := le_abs_self _
              _ = |eps| * |direction A I J (v i) (v j)| := abs_mul _ _
              _ ≤ |eps| * 1 := mul_le_mul_of_nonneg_left
                (direction_abs_le_one A I J (v i) (v j)) (abs_nonneg _)
              _ = _ := mul_one _
          dsimp only [Z]
          rw [ite_eq_right hij, charge]
          linarith only [hbody, he, he3]
      have hn : pairCharge Finset.univ Z ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => hnonpos i j)))
          (by norm_num)
      linarith
  · have heq : Z = Z0 := by
      funext i j
      have hiJ : v i ∉ J := fun h => hexJ ⟨i, h⟩
      have hjJ : v j ∉ J := fun h => hexJ ⟨j, h⟩
      simp [Z, Z0, charge, direction, hiJ, hjJ]
    rw [heq]
    exact hold Finset.univ
theorem measurable_direction {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (I J : Set Ω) (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    Measurable (Function.uncurry (direction A I J)) := by
  apply Measurable.ite (((hI.preimage measurable_fst).inter
    (hJ.preimage measurable_snd)).union
      ((hI.preimage measurable_snd).inter (hJ.preimage measurable_fst))) measurable_const
  have hcond : MeasurableSet {x : Ω × Ω | A x.1 x.2 = true ∧
      ((x.1 ∈ J ∧ x.2 ∉ I ∪ J) ∨ (x.2 ∈ J ∧ x.1 ∉ I ∪ J))} :=
    ((hA (measurableSet_singleton true)).inter
      (((hJ.preimage measurable_fst).inter ((hI.union hJ).compl.preimage measurable_snd)).union
        ((hJ.preimage measurable_snd).inter ((hI.union hJ).compl.preimage measurable_fst))))
  exact Measurable.ite hcond (measurable_const (a := (-1 : ℝ))) (measurable_const (a := (0 : ℝ)))
theorem measurable_charge {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (I J : Set Ω) (hI : MeasurableSet I) (hJ : MeasurableSet J) (eps : ℝ) :
    Measurable (Function.uncurry (charge A Y I J eps)) :=
  hY.add (measurable_const.mul (measurable_direction A hA I J hI hJ))
theorem charge_abs_bound {Ω : Type*} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (I J : Set Ω) (eps B : ℝ) (hB : ∀ x y, |Y x y| ≤ B) (x y : Ω) :
    |charge A Y I J eps x y| ≤ B + |eps| := by
  calc
    _ ≤ |Y x y| + |eps * direction A I J x y| := abs_add_le _ _
    _ = |Y x y| + |eps| * |direction A I J x y| := by rw [abs_mul]
    _ ≤ B + |eps| * 1 := add_le_add (hB x y)
      (mul_le_mul_of_nonneg_left (direction_abs_le_one A I J x y) (abs_nonneg _))
    _ = _ := by ring
theorem charge_zero_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I J : Set Ω) (eps : ℝ)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hjoined : ∀ᵐ p ∂μ.prod μ,
      (p.1 ∈ I ∧ p.2 ∈ J) ∨ (p.2 ∈ I ∧ p.1 ∈ J) → A p.1 p.2 = true) :
    ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → charge A Y I J eps p.1 p.2 = 0 := by
  filter_upwards [hzero, hjoined] with p hz hj hp
  have hn : ¬((p.1 ∈ I ∧ p.2 ∈ J) ∨ (p.2 ∈ I ∧ p.1 ∈ J)) := by
    intro h
    have ht := hj h
    simp [hp] at ht
  simp [charge, direction, hn, hp, hz hp]
end Erdos1017.IndependentStarPerturbation
end
end
-- IndependentStarPerturbationIntegrals
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.IndependentStarPerturbation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
def outsideNeighbors (A : Ω → Ω → Bool) (I J : Set Ω) (x : Ω) : Set Ω :=
  (I ∪ J)ᶜ ∩ {y | A x y = true}
def outsideNeighborMass (μ : Measure Ω) (A : Ω → Ω → Bool) (I J : Set Ω) (x : Ω) : ℝ :=
  μ.real (outsideNeighbors A I J x)
theorem measurableSet_outsideNeighbors (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (I J : Set Ω)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (x : Ω) :
    MeasurableSet (outsideNeighbors A I J x) :=
  (hI.union hJ).compl.inter
    ((hA.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton true))
theorem integrable_direction (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (I J : Set Ω) (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    Integrable (Function.uncurry (direction A I J)) (μ.prod μ) := by
  apply Integrable.of_bound (measurable_direction A hA I J hI hJ).aestronglyMeasurable 1
  exact Eventually.of_forall (fun p => by simpa [Real.norm_eq_abs, Function.uncurry] using
    (direction_abs_le_one A I J p.1 p.2))
theorem integrable_direction_row (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (I J : Set Ω)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (x : Ω) :
    Integrable (direction A I J x) μ := by
  apply Integrable.of_bound
    ((measurable_direction A hA I J hI hJ).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
  exact Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs, Function.uncurry] using
    (direction_abs_le_one A I J x y))
omit [IsFiniteMeasure μ] in
theorem integral_direction_row_root (A : Ω → Ω → Bool) (I J : Set Ω)
    (hJ : MeasurableSet J) (hdisj : Disjoint I J) (x : Ω) (hx : x ∈ I) :
    (∫ y, direction A I J x y ∂μ) = μ.real J := by
  have hxJ : x ∉ J := fun h => Set.disjoint_left.mp hdisj hx h
  have he : direction A I J x = J.indicator (fun _ => (1 : ℝ)) := by
    funext y
    by_cases hy : y ∈ J <;> simp [direction, hx, hxJ, hy]
  rw [he, integral_indicator hJ]
  simp
theorem integral_direction_row_cell (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (I J : Set Ω)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hdisj : Disjoint I J)
    (x : Ω) (hx : x ∈ J) :
    (∫ y, direction A I J x y ∂μ) = μ.real I - outsideNeighborMass μ A I J x := by
  have hxI : x ∉ I := fun h => Set.disjoint_left.mp hdisj h hx
  have he : direction A I J x = fun y => I.indicator (fun _ => (1 : ℝ)) y -
      (outsideNeighbors A I J x).indicator (fun _ => (1 : ℝ)) y := by
    funext y
    by_cases hi : y ∈ I <;> by_cases hj : y ∈ J <;>
      by_cases ha : A x y = true <;>
      simp [direction, hx, hxI, hi, hj, ha, outsideNeighbors]
  have hS := measurableSet_outsideNeighbors A hA I J hI hJ x
  rw [he, integral_sub ((integrable_const 1).indicator hI)
    ((integrable_const 1).indicator hS), integral_indicator hI, integral_indicator hS]
  simp [outsideNeighborMass]
omit [IsFiniteMeasure μ] in
theorem integral_direction_row_outside (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (I J : Set Ω)
    (hJ : MeasurableSet J) (x : Ω) (hxI : x ∉ I) (hxJ : x ∉ J) :
    (∫ y, direction A I J x y ∂μ) = -μ.real (J ∩ {y | A x y = true}) := by
  have hS : MeasurableSet (J ∩ {y | A x y = true}) := hJ.inter
    ((hA.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton true))
  have he : direction A I J x = fun y =>
      -(J ∩ {y | A x y = true}).indicator (fun _ => (1 : ℝ)) y := by
    funext y
    by_cases hj : y ∈ J <;> by_cases ha : A x y = true <;>
      simp [direction, hxI, hxJ, hj, ha]
  rw [he, integral_neg, integral_indicator hS]
  simp
theorem integral_charge_row (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (I J : Set Ω) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (eps : ℝ) (x : Ω) (hY : Integrable (Y x) μ) :
    (∫ y, charge A Y I J eps x y ∂μ) =
      (∫ y, Y x y ∂μ) + eps * ∫ y, direction A I J x y ∂μ := by
  exact (integral_add hY ((integrable_direction_row A hA I J hI hJ x).const_mul eps)).trans
    (by rw [integral_const_mul])
theorem integral_direction (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (hsym : ∀ x y, A x y = A y x) (I J : Set Ω)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hdisj : Disjoint I J) :
    (∫ p : Ω × Ω, direction A I J p.1 p.2 ∂μ.prod μ) =
      2 * (μ.real I * μ.real J - ∫ x in J, outsideNeighborMass μ A I J x ∂μ) := by
  let F : Ω × Ω → ℝ := (I ×ˢ J).indicator (fun _ => 1)
  let D : Set (Ω × Ω) := {p | p.1 ∈ J ∧ p.2 ∈ outsideNeighbors A I J p.1}
  let H : Ω × Ω → ℝ := D.indicator (fun _ => 1)
  have hD : MeasurableSet D := (hJ.preimage measurable_fst).inter
    (((hI.union hJ).compl.preimage measurable_snd).inter
      (hA (measurableSet_singleton true)))
  have hF : Integrable F (μ.prod μ) := (integrable_const 1).indicator (hI.prod hJ)
  have hH : Integrable H (μ.prod μ) := (integrable_const 1).indicator hD
  have heq : (fun p : Ω × Ω => direction A I J p.1 p.2) =
      fun p => F p + F p.swap - H p - H p.swap := by
    funext p
    have hx : ¬(p.1 ∈ I ∧ p.1 ∈ J) := fun h => Set.disjoint_left.mp hdisj h.1 h.2
    have hy : ¬(p.2 ∈ I ∧ p.2 ∈ J) := fun h => Set.disjoint_left.mp hdisj h.1 h.2
    by_cases hi : p.1 ∈ I <;> by_cases hj : p.1 ∈ J <;>
      by_cases hI' : p.2 ∈ I <;> by_cases hJ' : p.2 ∈ J <;>
      by_cases ha : A p.1 p.2 = true <;>
      simp_all [direction, F, H, D, outsideNeighbors, hsym p.2 p.1]
  have hFi : (∫ p, F p ∂μ.prod μ) = μ.real I * μ.real J := by
    rw [show F = (I ×ˢ J).indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator (hI.prod hJ)]
    simp [measureReal_prod_prod]
  have hHi : (∫ p, H p ∂μ.prod μ) =
      ∫ x in J, outsideNeighborMass μ A I J x ∂μ := by
    rw [integral_prod _ hH, ← integral_indicator hJ]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      change (∫ y, H (x, y) ∂μ) = _
      by_cases hx : x ∈ J
      · have he : (fun y => H (x, y)) =
            (outsideNeighbors A I J x).indicator (fun _ => (1 : ℝ)) := by
          funext y
          simp [H, D, hx, Set.indicator_apply]
        rw [he, integral_indicator (measurableSet_outsideNeighbors A hA I J hI hJ x)]
        simp [hx, outsideNeighborMass]
      · simp [H, D, hx])
  have hFs : Integrable (fun p : Ω × Ω => F p.swap) (μ.prod μ) := hF.swap
  have hHs : Integrable (fun p : Ω × Ω => H p.swap) (μ.prod μ) := hH.swap
  have hsum : Integrable (fun p : Ω × Ω => F p + F p.swap) (μ.prod μ) := hF.add hFs
  have hsub : Integrable (fun p : Ω × Ω => F p + F p.swap - H p) (μ.prod μ) :=
    hsum.sub hH
  rw [heq, integral_sub hsub hHs,
    integral_sub hsum hH, integral_add hF hFs,
    integral_prod_swap F, integral_prod_swap H, hFi, hHi]
  ring
theorem physicalObjective_charge (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (hsym : ∀ x y, A x y = A y x)
    (Y : Ω → Ω → ℝ) (hY : Integrable (Function.uncurry Y) (μ.prod μ))
    (I J : Set Ω) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hdisj : Disjoint I J) (eps : ℝ) :
    FiniteCappedSamplingCost.physicalObjective μ (charge A Y I J eps) =
      FiniteCappedSamplingCost.physicalObjective μ Y +
        eps * (μ.real I * μ.real J - ∫ x in J, outsideNeighborMass μ A I J x ∂μ) := by
  unfold FiniteCappedSamplingCost.physicalObjective
  change (∫ p : Ω × Ω, Y p.1 p.2 + eps * direction A I J p.1 p.2 ∂μ.prod μ) / 2 = _
  have hY' : Integrable (fun p : Ω × Ω => Y p.1 p.2) (μ.prod μ) := hY
  have hD : Integrable (fun p : Ω × Ω => eps * direction A I J p.1 p.2) (μ.prod μ) :=
    (integrable_direction A hA I J hI hJ).const_mul eps
  rw [integral_add hY' hD,
    integral_const_mul, integral_direction A hA hsym I J hI hJ hdisj]
  ring
theorem physicalObjective_charge_of_constant_outside (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (hsym : ∀ x y, A x y = A y x)
    (Y : Ω → Ω → ℝ) (hY : Integrable (Function.uncurry Y) (μ.prod μ))
    (I J : Set Ω) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hdisj : Disjoint I J) (eps s : ℝ)
    (hsection : ∀ᵐ x ∂μ, x ∈ J → outsideNeighborMass μ A I J x = s) :
    FiniteCappedSamplingCost.physicalObjective μ (charge A Y I J eps) =
      FiniteCappedSamplingCost.physicalObjective μ Y + eps * μ.real J * (μ.real I - s) := by
  have he : (∫ x in J, outsideNeighborMass μ A I J x ∂μ) = μ.real J * s := by
    calc
      _ = ∫ _x in J, s ∂μ := integral_congr_ae ((ae_restrict_iff' hJ).mpr hsection)
      _ = _ := by simp
  rw [physicalObjective_charge A hA hsym Y hY I J hI hJ hdisj, he]
  ring
end Erdos1017.IndependentStarPerturbation
end
end
-- SelectedUnsaturatedAtomDegree
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem unsaturated_atom_star_margin (S : SelectedHighLowStructure W m) (r u : S.I)
    (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hnot : ¬S.IsSaturatedAtomPair r u) :
    0 < 1 - S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u) ∧
      1 - S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u) < (1 + m) / 2 := by
  have hbare := S.zero_body_bare_repeat r u hru hW hd hgap hell hzero hratio
  have heq := S.ae_atomic_rootChargeRow r u hW hd hgap
  have hlt := S.ae_rootChargeRow_lt_one_of_not_saturated r u hru hW hd hgap hnot
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers u.val u.property).2.1.ne' (heq.and hlt)
  have ht := hx.2
  rw [hx.1] at ht
  constructor <;> linarith
theorem unsaturated_atom_star_full_tests
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hnot : ¬S.IsSaturatedAtomPair r u) (eps : ℝ)
    (heps : |eps| ≤ IndependentStarPerturbation.radius
      (S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u)) ((1 + m) / 2)) :
    ∀ n, FiniteArity.FeasibleOrder μ (PhysicalRepresentative.adjacency W m)
      (IndependentStarPerturbation.charge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) {x | S.ρ x = r.val} {x | S.ρ x = u.val} eps) n := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨ht, hp⟩ := S.unsaturated_atom_star_margin r u hru hW hd hgap hell hzero hratio hnot
  have hdisj : Disjoint {x | S.ρ x = r.val} {x | S.ρ x = u.val} := by
    apply Set.disjoint_left.mpr
    exact fun x hx hy => hru (Subtype.ext (hx.symm.trans hy))
  have hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = u.val →
      Y p.1 p.2 = S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u) := by
    filter_upwards [S.ae_atomic_charge_block r u hW,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hb hy hx hz
    exact hy.trans (hb hx hz)
  have hbody : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      A p.1 p.2 = true → Y p.1 p.2 ≤ -((1 + m) / 2) := by
    filter_upwards [S.ae_body_penalty_gt_half_delta_of_zero_body r hW hd hgap hzero hratio,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hp hg hy hx hz ha
    have hG : adjacencyKernel W p.1 p.2 = 1 := by
      change W.moment CappedColor.adjacency p = 1
      change PhysicalRepresentative.adjacency W m p.1 p.2 = true at ha
      simpa only [ha, ite_true] using hg
    change Y p.1 p.2 = chargeKernel W p.1 p.2 at hy
    linarith [hp hx hz hG]
  exact IndependentStarPerturbation.full_feasible μ A Y
    (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.charge_symm W m)
    _ _ hdisj _ _ eps (by linarith) hp heps
    (S.ae_root_fiber_physical_independent r hW hd hgap)
    (S.ae_root_fiber_physical_independent u hW hd hgap) hstar hbody
    (PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic)
theorem unsaturated_atom_star_objective_le
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hnot : ¬S.IsSaturatedAtomPair r u) (eps : ℝ)
    (heps : |eps| ≤ IndependentStarPerturbation.radius
      (S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u)) ((1 + m) / 2)) :
    FiniteCappedSamplingCost.physicalObjective μ
      (IndependentStarPerturbation.charge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) {x | S.ρ x = r.val} {x | S.ρ x = u.val} eps) ≤ c := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = r.val}
  let J := {x | S.ρ x = u.val}
  have hs := hW.strict_gap_structure hd hgap
  have hjoined : ∀ᵐ p ∂μ.prod μ,
      (p.1 ∈ I ∧ p.2 ∈ J) ∨ (p.2 ∈ I ∧ p.1 ∈ J) → A p.1 p.2 = true := by
    have hu := S.ae_root_universal_of_zero_body r hW hd hgap hzero
    filter_upwards [hu,
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hu]
      with p hp hq h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (hp hx).mpr (fun he => hru (Subtype.ext (he.symm.trans hy)))
    · exact (PhysicalRepresentative.adjacency_symm W m p.1 p.2).trans
        ((hq hx).mpr (fun he => hru (Subtype.ext (he.symm.trans hy))))
  have hB (p : Ω × Ω) : ‖IndependentStarPerturbation.charge A Y I J eps p.1 p.2‖ ≤ 3 + |eps| := by
    rw [Real.norm_eq_abs]
    exact IndependentStarPerturbation.charge_abs_bound A Y I J eps 3
      (fun x y => PhysicalRepresentative.charge_bound W m x y) p.1 p.2
  have hbound := FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
    A (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.measurable_adjacency W m)
    (IndependentStarPerturbation.charge A Y I J eps)
    (IndependentStarPerturbation.measurable_charge A (PhysicalRepresentative.measurable_adjacency W m)
      Y (PhysicalRepresentative.measurable_charge W m) I J
      (S.hfibers r.val r.property).1 (S.hfibers u.val u.property).1 eps)
    (3 + |eps|) hB
    (Eventually.of_forall (fun p => IndependentStarPerturbation.charge_symm A Y
      (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.charge_symm W m) I J eps _ _))
    (IndependentStarPerturbation.charge_zero_ae μ A Y I J eps
      (Eventually.of_forall (fun p => PhysicalRepresentative.charge_zero_of_nonedge W m _ _)) hjoined)
    (S.unsaturated_atom_star_full_tests r u hru hW hd hgap hell hzero hratio hnot eps heps)
  rw [PhysicalRepresentative.density_eq W m hs.strict_support, hW.density_eq, ← hW.optimal] at hbound
  exact hbound
theorem ae_atom_outside_neighbor_mass (S : SelectedHighLowStructure W m) (r u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, S.ρ x = u.val → IndependentStarPerturbation.outsideNeighborMass μ
      (PhysicalRepresentative.adjacency W m) {x | S.ρ x = r.val} {x | S.ρ x = u.val} x =
        μ.real (S.rootNeighborhood u \ {x | S.ρ x = r.val}) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (S.ae_root_adjacency u hW hd hgap)] with x hx hu
  have he : IndependentStarPerturbation.outsideNeighbors (PhysicalRepresentative.adjacency W m)
      {x | S.ρ x = r.val} {x | S.ρ x = u.val} x =ᵐ[μ]
        S.rootNeighborhood u \ {x | S.ρ x = r.val} := by
    filter_upwards [hx] with y hy

    have ha := hy hu
    change (y ∉ {x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val} ∧
      PhysicalRepresentative.adjacency W m x y = true) ↔
      y ∈ S.rootNeighborhood u ∧ S.ρ y ≠ r.val
    rw [ha]
    have hn : y ∈ S.rootNeighborhood u → S.ρ y ≠ u.val := fun h => h.1
    simp only [mem_union, mem_ofPred_eq, not_or]
    tauto
  unfold IndependentStarPerturbation.outsideNeighborMass
  exact congrArg ENNReal.toReal (measure_congr he)
theorem unsaturated_atom_outside_mass_eq (S : SelectedHighLowStructure W m) (r u : S.I)
    (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hnot : ¬S.IsSaturatedAtomPair r u) :
    μ.real (S.rootNeighborhood u \ {x | S.ρ x = r.val}) = μ.real {x | S.ρ x = r.val} := by
  let t := S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u)
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = r.val}
  let J := {x | S.ρ x = u.val}
  let s := μ.real (S.rootNeighborhood u \ I)
  obtain ⟨ht, hp⟩ := S.unsaturated_atom_star_margin r u hru hW hd hgap hell hzero hratio hnot
  have hrad : 0 < IndependentStarPerturbation.radius t ((1 + m) / 2) :=
    IndependentStarPerturbation.radius_pos (by dsimp [t]; linarith) hp
  let eps := IndependentStarPerturbation.radius t ((1 + m) / 2) / 2
  have heps : 0 < eps := half_pos hrad
  have hepsB : |eps| ≤ IndependentStarPerturbation.radius t ((1 + m) / 2) := by
    rw [abs_of_pos heps]
    dsimp [eps]
    linarith
  have hdisj : Disjoint I J := by
    apply Set.disjoint_left.mpr
    exact fun x hx hy => hru (Subtype.ext (hx.symm.trans hy))
  have hY : Integrable (Function.uncurry Y) (μ.prod μ) := Integrable.of_bound
    (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
    (Eventually.of_forall (fun p => by
      change ‖Y p.1 p.2‖ ≤ 3
      rw [Real.norm_eq_abs]
      exact PhysicalRepresentative.charge_bound W m p.1 p.2))
  have hobj : FiniteCappedSamplingCost.physicalObjective μ Y = c :=
    (PhysicalRepresentative.objective_eq W m (hW.strict_gap_structure hd hgap).strict_support).trans
      hW.objective_eq
  have hform (e : ℝ) := IndependentStarPerturbation.physicalObjective_charge_of_constant_outside
    A (PhysicalRepresentative.measurable_adjacency W m) (PhysicalRepresentative.adjacency_symm W m)
    Y hY I J (S.hfibers r.val r.property).1 (S.hfibers u.val u.property).1 hdisj e s
    (S.ae_atom_outside_neighbor_mass r u hW hd hgap)
  have hplus := S.unsaturated_atom_star_objective_le r u hru hW hd hgap hell hzero hratio hnot
    eps hepsB
  have hminus := S.unsaturated_atom_star_objective_le r u hru hW hd hgap hell hzero hratio hnot
    (-eps) (by simpa only [abs_neg] using hepsB)
  rw [hform eps, hobj] at hplus
  rw [hform (-eps), hobj] at hminus
  have hJ : 0 < μ.real J := ENNReal.toReal_pos (S.hfibers u.val u.property).2.1.ne'
    (measure_ne_top _ _)
  have hgain : eps * μ.real J * (μ.real I - s) = 0 := by
    apply le_antisymm
    · linarith only [hplus]
    · nlinarith only [hminus]
  have hdiff := (mul_eq_zero.mp hgain).resolve_left (mul_ne_zero heps.ne' hJ.ne')
  change s = μ.real I
  linarith only [hdiff]
theorem ae_root_mem_exterior_neighborhood (S : SelectedHighLowStructure W m) (r u : S.I)
    (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ x ∂μ, S.ρ x = r.val → x ∈ S.rootNeighborhood u := by
  have hroot := S.neutral_atom_adjacency r hW hd hgap
    (S.root_neutral_of_zero_body r hW hd hgap hzero)
  have hblock : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = if true = true then 1 else 0 := by
    filter_upwards [(Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      hroot, adjacencyKernel_symm W] with p hr hsym hx hy
    have hn : S.ρ p.1 ≠ r.val := fun he => hru (Subtype.ext (he.symm.trans hx))
    exact hsym.trans ((hr hy).trans (ite_eq_right hn))
  exact (S.ae_rootNeighborhood_on_constant_block u r hW hd hgap true hblock).mono
    (fun x hx hr => (hx hr).mpr rfl)
theorem unsaturated_atom_neighborhood_mass_eq_twice
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hnot : ¬S.IsSaturatedAtomPair r u) :
    μ.real (S.rootNeighborhood u) = 2 * μ.real {x | S.ρ x = r.val} := by
  have hs := S.unsaturated_atom_outside_mass_eq r u hru hW hd hgap hell hzero hratio hnot
  have he : S.rootNeighborhood u ∩ {x | S.ρ x = r.val} =ᵐ[μ] {x | S.ρ x = r.val} := by
    filter_upwards [S.ae_root_mem_exterior_neighborhood r u hru hW hd hgap hzero] with x hx
    exact ⟨fun h => h.2, fun h => ⟨hx h, h⟩⟩
  have hmass : μ.real (S.rootNeighborhood u ∩ {x | S.ρ x = r.val}) = μ.real {x | S.ρ x = r.val} :=
    congrArg ENNReal.toReal (measure_congr he)
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := S.rootNeighborhood u)
    (S.hfibers r.val r.property).1
  rw [hmass, hs] at hsplit
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem wholeRowDegree_eq_neighborhood_mass (S : SelectedHighLowStructure W m) (u : S.I) :
    wholeRowDegree u.val = μ.real (S.rootNeighborhood u) := by
  unfold wholeRowDegree
  have he : (fun y => if 0 < u.val y then (1 : ℝ) else 0) =ᵐ[μ]
      (S.rootNeighborhood u).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [S.ae_rootNeighborhood_iff u] with y hy
    by_cases h : y ∈ S.rootNeighborhood u
    · simp [h, hy.mp h]
    · have hn : ¬0 < u.val y := fun hp => h (hy.mpr hp)
      simp only [hn, ite_false, indicator_of_notMem h]
  rw [integral_congr_ae he, integral_indicator (S.measurableSet_rootNeighborhood u), setIntegral_const]
  simp
theorem ae_unsaturated_atom_degree_eq_twice
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hnot : ¬S.IsSaturatedAtomPair r u) :
    ∀ᵐ x ∂μ, S.ρ x = u.val → adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x =
      2 * μ.real {x | S.ρ x = r.val} := by
  have hdg := (ae_restrict_iff' (S.hfibers u.val u.property).1).mp
    (wholeRowFiber_degree W m S.ρ u.val (S.hfibers u.val u.property).2.2.2)
  have he := S.wholeRowDegree_eq_neighborhood_mass u
  rw [S.unsaturated_atom_neighborhood_mass_eq_twice r u hru hW hd hgap hell hzero hratio hnot] at he
  exact hdg.mono (fun x hx hu => (hx hu).trans he)
theorem unsaturated_exterior_atom_unique
    (S : SelectedHighLowStructure W m) (r u v : S.I) (hru : r ≠ u) (hrv : r ≠ v)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hnotu : ¬S.IsSaturatedAtomPair r u) (hnotv : ¬S.IsSaturatedAtomPair r v) : u = v := by
  by_contra huv
  have hs := hW.strict_gap_structure hd hgap
  have hfalse : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → S.ρ p.2 = v.val → False := by
    filter_upwards [S.ae_exterior_atomic_blocks_missing_of_zero_body r u v hru hrv
        hW hd hgap hell hzero hratio,
      Measure.quasiMeasurePreserving_fst.ae
        (S.ae_unsaturated_atom_degree_eq_twice r u hru hW hd hgap hell hzero hratio hnotu),
      Measure.quasiMeasurePreserving_snd.ae
        (S.ae_unsaturated_atom_degree_eq_twice r v hrv hW hd hgap hell hzero hratio hnotv),
      S.hdegreeNe, hs.strict_support, hW.moment_mem] with p hg hu hv hn hsupport hmem hx hy
    have hG := hg hx hy
    have hM : shiftedMoment W m p = 0 := by
      have hnpos : ¬0 < shiftedMoment W m p := by
        intro hp
        rw [ite_eq_left hp] at hsupport
        change W.moment CappedColor.adjacency p = 0 at hG
        linarith
      exact le_antisymm (le_of_not_gt hnpos) hmem.1
    have hneq : S.ρ p.1 ≠ S.ρ p.2 := fun he => huv (Subtype.ext (hx.symm.trans (he.trans hy)))
    have hrel : p ∈ actualZeroRelation W m S.ρ := ⟨hM, hneq⟩
    exact hn hrel ((hu hx).trans (hv hy).symm)
  have hurest := ae_restrict_of_ae (s := {x | S.ρ x = u.val}) (Measure.ae_ae_of_ae_prod hfalse)
  obtain ⟨x, hx, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers u.val u.property).2.1.ne' hurest
  obtain ⟨y, hy, hxy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers v.val v.property).2.1.ne' (ae_restrict_of_ae hrow)
  exact hxy hx hy
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- BoundedScalarStationarity
section
noncomputable section
open MeasureTheory Filter
namespace Erdos1017.FiniteCappedSamplingCost
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem weight_local_max_of_bounded_full_scalar_optimum
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (B : ℝ)
    (hB : ∀ p : Ω × Ω, ‖Y p.1 p.2‖ ≤ B)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (hopt : physicalObjective μ Y = FractionalGraph.densityLimit (physicalDensity μ A))
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1)
    (hd : Variation.weightedPairIntegral (fun x y => if A x y = true then (1 : ℝ) else 0)
        (Variation.vertexWeight f) =
      Variation.weightedPairIntegral (fun x y => if A x y = true then (1 : ℝ) else 0)
        (Lp.const 2 μ (1 : ℝ))) :
    Variation.weightedPairIntegral Y (Variation.vertexWeight f) ≤
      Variation.weightedPairIntegral Y (Lp.const 2 μ (1 : ℝ)) := by
  let w := Variation.vertexWeight f
  have hw : Integrable w μ := (Lp.memLp w).integrable (by norm_num)
  have hw0 := Variation.vertexWeight_nonnegative f hf
  let ν := CappedModel.weightedMeasure (μ := μ) w
  let : IsProbabilityMeasure ν := CappedModel.weightedMeasure_probability
    hw hw0 (Variation.vertexWeight_integral f)
  have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hfullν : ∀ n, FiniteArity.FeasibleOrder ν A Y n := by
    intro n
    exact (DecoratedKernel.pi_absolutelyContinuous hac n).ae_le (hfull n)
  have hden : physicalDensity ν A = physicalDensity μ A := by
    unfold physicalDensity
    rw [CappedModel.integral_weightedMeasure_prod w (Lp.aestronglyMeasurable w).aemeasurable
      hw0 (fun x y => if A x y = true then (1 : ℝ) else 0)]
    change Variation.weightedPairIntegral
      (fun x y => if A x y = true then (1 : ℝ) else 0) (Variation.vertexWeight f) / 2 = _
    rw [hd, CappedModel.weightedPairIntegral_one]
  have hbound := physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
    (μ := ν) A hsym hA Y hY B hB ((hac.prod hac).ae_le hYsym)
    ((hac.prod hac).ae_le hzero) hfullν
  rw [hden, ← hopt] at hbound
  unfold physicalObjective at hbound
  rw [CappedModel.integral_weightedMeasure_prod w (Lp.aestronglyMeasurable w).aemeasurable
    hw0 Y] at hbound
  rw [CappedModel.weightedPairIntegral_one]
  change Variation.weightedPairIntegral Y (Variation.vertexWeight f) / 2 ≤ _ at hbound
  linarith
theorem exists_stationary_shift_of_bounded_full_scalar_optimum
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ p : Ω × Ω, ‖Y p.1 p.2‖ ≤ B)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (hopt : physicalObjective μ Y = FractionalGraph.densityLimit (physicalDensity μ A))
    (G : Ω → Ω → ℝ) (hG : ∀ x y, G x y = if A x y = true then 1 else 0)
    (hGmeas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ))
    (hGone : ∀ᵐ p ∂μ.prod μ, ‖G p.1 p.2‖ ≤ 1)
    (hregular : Variation.weightFirstVariation
      (KernelOperator.operator G (by norm_num : (0 : ℝ) ≤ 1) hGmeas hGone) ≠ 0) :
    ∃ m ν D : ℝ, ∃ hD0 : 0 ≤ D,
      ∃ hM : AEStronglyMeasurable (fun p : Ω × Ω => Y p.1 p.2 - m * G p.1 p.2) (μ.prod μ),
      ∃ hD : ∀ᵐ p ∂μ.prod μ, ‖Y p.1 p.2 - m * G p.1 p.2‖ ≤ D,
      (∀ᵐ x ∂μ, (∫ y, Y x y - m * G x y ∂μ) = ν) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace
        (KernelOperator.operator (fun x y => Y x y - m * G x y) hD0 hM hD)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace
        (KernelOperator.operator (fun x y => Y x y - m * G x y) hD0 hM hD)) ≤ 2 := by
  have hGeq : G = fun x y => if A x y = true then (1 : ℝ) else 0 := by
    funext x y
    exact hG x y
  have hGsym : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = G p.2 p.1 := by
    exact Eventually.of_forall (fun p => by rw [hG, hG, hsym])
  apply Variation.exists_stationary_kernel_of_weight_local_max G Y (by norm_num) hB0
    hGmeas hY.aestronglyMeasurable hGone (Eventually.of_forall hB) hGsym hYsym hregular
    1 (by norm_num) le_rfl
  intro f hf hd
  rw [hGeq] at hd
  exact weight_local_max_of_bounded_full_scalar_optimum A hsym hA Y hY B hB
    hYsym hzero hfull hopt f hf hd
end Erdos1017.FiniteCappedSamplingCost
end
end
-- SelectedUnsaturatedZeroBody
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem objective_le_benchmark_of_universal_atom_blocks
    (S : SelectedHighLowStructure W m) (hfull : FullFeasible W)
    (hjoin : ∀ u : S.I, ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → S.ρ p.2 ≠ u.val →
      adjacencyKernel W p.1 p.2 = 1) : objective W ≤ benchmark (density W) := by
  let : Countable S.I := S.hI.to_subtype
  have hblocks : ∀ᵐ p ∂μ.prod μ, ∀ u : S.I,
      (S.ρ p.1 = u.val → S.ρ p.2 = u.val → adjacencyKernel W p.1 p.2 = 0) ∧
      (S.ρ p.1 = u.val → S.ρ p.2 ≠ u.val → adjacencyKernel W p.1 p.2 = 1) := by
    apply ae_all_iff.mpr
    intro u
    have hi := (S.hfibers u.val u.property).2.2.1
    rw [Measure.prod_restrict] at hi
    have hi' := (ae_restrict_iff' ((S.hfibers u.val u.property).1.prod
      (S.hfibers u.val u.property).1)).mp hi
    exact (hi'.mono (fun _ hp hx hy => hp ⟨hx, hy⟩)).and (hjoin u)
  have hD (x : Ω) (hx : S.ρ x ∉ S.I) : x ∈ S.D := by
    rw [S.hDeq]
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq]
    rintro ⟨u, hu, he⟩
    exact hx (he ▸ hu)
  have hsupp : ∀ᵐ p ∂μ.prod μ, adjacencyKernel W p.1 p.2 =
      if HalfGraphMultipartite.atomicDustLabel S.ρ S.I p.1 ≠
        HalfGraphMultipartite.atomicDustLabel S.ρ S.I p.2 then 1 else 0 := by
    filter_upwards [hblocks,
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hblocks,
      S.hDcomplete, adjacencyKernel_symm W,
      HalfGraphMultipartite.ae_coordinates_ne (μ := μ)] with p hb hbSwap hd hsym hne
    have he := HalfGraphMultipartite.atomicDustLabel_eq_iff_of_ne S.ρ S.I hne
    by_cases hs : HalfGraphMultipartite.sameAtom S.ρ S.I p.1 p.2
    · obtain ⟨u, hu, hx, hy⟩ := hs
      have heq := he.mpr ⟨u, hu, hx, hy⟩
      rw [ite_eq_right (not_not.mpr heq)]
      exact (hb ⟨u, hu⟩).1 hx hy
    · rw [ite_eq_left (fun heq => hs (he.mp heq))]
      by_cases hx : S.ρ p.1 ∈ S.I
      · exact (hb ⟨S.ρ p.1, hx⟩).2 rfl
          (fun hy => hs ⟨S.ρ p.1, hx, rfl, hy⟩)
      · by_cases hy : S.ρ p.2 ∈ S.I
        · have hneq : S.ρ p.1 ≠ S.ρ p.2 := fun heq => hx (heq.symm ▸ hy)
          exact hsym.trans ((hbSwap ⟨S.ρ p.2, hy⟩).2 rfl hneq)
        · exact hd (hD p.1 hx) (hD p.2 hy)
  apply objective_le_benchmark_of_partition_support W hfull
    (HalfGraphMultipartite.atomicDustLabel S.ρ S.I)
  filter_upwards [hsupp] with p hp
  by_cases hne : HalfGraphMultipartite.atomicDustLabel S.ρ S.I p.1 ≠
      HalfGraphMultipartite.atomicDustLabel S.ρ S.I p.2
  · rw [ite_eq_left hne] at hp
    filter_upwards [ae_adjacency_one_of_moment_one W p hp] with z hz
    exact ⟨fun _ => hne, fun _ => hz⟩
  · rw [ite_eq_right hne] at hp
    filter_upwards [ae_adjacency_zero_of_moment_zero W p hp] with z hz
    exact iff_of_false (by simp [hz]) hne
theorem not_zero_body_only_root (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hatoms : ∀ u : S.I, u = r) : False := by
  have hN := S.root_neutral_of_zero_body r hW hd hgap hzero
  have hjoin : ∀ u : S.I, ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → S.ρ p.2 ≠ u.val →
      adjacencyKernel W p.1 p.2 = 1 := by
    intro u
    rw [hatoms u]
    filter_upwards [S.neutral_atom_adjacency r hW hd hgap hN] with p hp hx hy
    exact (hp hx).trans (ite_eq_right hy)
  have hb := objective_le_benchmark_of_universal_atom_blocks S hW.full hjoin
  rw [hW.objective_eq, hW.density_eq] at hb
  exact (not_le_of_gt hgap) hb
theorem not_zero_body_two_atoms_of_null_missing
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hatoms : ∀ v : S.I, v = r ∨ v = u)
    (hP : μ (S.D \ S.rootNeighborhood u) = 0) : False := by
  have hN := S.root_neutral_of_zero_body r hW hd hgap hzero
  have hroot := S.neutral_atom_adjacency r hW hd hgap hN
  have hrootSwap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hroot
  have hjoin : ∀ v : S.I, ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = v.val → S.ρ p.2 ≠ v.val →
      adjacencyKernel W p.1 p.2 = 1 := by
    intro v
    rcases hatoms v with hv | hv
    · rw [hv]
      filter_upwards [hroot] with p hp hx hy
      exact (hp hx).trans (ite_eq_right hy)
    · rw [hv]
      filter_upwards [S.ae_original_root_adjacency u hW hd hgap, hrootSwap, adjacencyKernel_symm W,
        Measure.quasiMeasurePreserving_snd.ae (measure_eq_zero_iff_ae_notMem.mp hP)]
        with p hp hr hsym hP hx hy
      by_cases hyr : S.ρ p.2 = r.val
      · have hxr : S.ρ p.1 ≠ r.val := fun he => hru (Subtype.ext (he.symm.trans hx))
        have hG := hr hyr
        exact hsym.trans (hG.trans (ite_eq_right hxr))
      · have hyD : p.2 ∈ S.D := by
          rw [S.hDeq]
          simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq]
          rintro ⟨v, hv, he⟩
          rcases hatoms ⟨v, hv⟩ with hv | hv
          · exact hyr (he.trans (congrArg Subtype.val hv))
          · exact hy (he.trans (congrArg Subtype.val hv))
        have hyN : p.2 ∈ S.rootNeighborhood u := by
          by_contra hn
          exact hP ⟨hyD, hn⟩
        exact (hp hx).trans (ite_eq_left hyN)
  have hb := objective_le_benchmark_of_universal_atom_blocks S hW.full hjoin
  rw [hW.objective_eq, hW.density_eq] at hb
  exact (not_le_of_gt hgap) hb
theorem not_zero_body_two_atoms_of_positive_missing
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hnot : ¬S.IsSaturatedAtomPair r u) (hatoms : ∀ v : S.I, v = r ∨ v = u)
    (hPpos : 0 < μ (S.D \ S.rootNeighborhood u)) : False := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = r.val}
  let J := {x | S.ρ x = u.val}
  let P := S.D \ S.rootNeighborhood u
  let G := fun x y => if A x y = true then (1 : ℝ) else 0
  let t := S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u)
  let eps := IndependentStarPerturbation.radius t ((1 + m) / 2) / 2
  let Z := IndependentStarPerturbation.charge A Y I J eps
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hJ : MeasurableSet J := (S.hfibers u.val u.property).1
  have hP : MeasurableSet P := S.hD.diff (S.measurableSet_rootNeighborhood u)
  have hdisj : Disjoint I J := Set.disjoint_left.mpr
    (fun x hx hy => hru (Subtype.ext (hx.symm.trans hy)))
  have hDchar (x : Ω) : x ∈ S.D ↔ S.ρ x ≠ r.val ∧ S.ρ x ≠ u.val := by
    rw [S.hDeq]
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨fun hr => hx ⟨r.val, r.property, hr⟩, fun hu => hx ⟨u.val, u.property, hu⟩⟩
    · rintro ⟨hr, hu⟩ ⟨v, hv, he⟩
      rcases hatoms ⟨v, hv⟩ with hv | hv
      · exact hr (he.trans (congrArg Subtype.val hv))
      · exact hu (he.trans (congrArg Subtype.val hv))
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨ht, hp⟩ := S.unsaturated_atom_star_margin r u hru hW hd hgap hell hzero hratio hnot
  have hrad : 0 < IndependentStarPerturbation.radius t ((1 + m) / 2) :=
    IndependentStarPerturbation.radius_pos (by dsimp [t]; linarith) hp
  have heps : 0 < eps := half_pos hrad
  have hepsB : |eps| ≤ IndependentStarPerturbation.radius t ((1 + m) / 2) := by
    rw [abs_of_pos heps]
    dsimp [eps]
    linarith
  have hfull := S.unsaturated_atom_star_full_tests r u hru hW hd hgap hell hzero hratio hnot eps hepsB
  have hA := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hZ : Measurable (Function.uncurry Z) :=
    IndependentStarPerturbation.measurable_charge A hA Y hY I J hI hJ eps
  have hZbound (p : Ω × Ω) : ‖Z p.1 p.2‖ ≤ 3 + |eps| := by
    rw [Real.norm_eq_abs]
    exact IndependentStarPerturbation.charge_abs_bound A Y I J eps 3
      (PhysicalRepresentative.charge_bound W m) p.1 p.2
  have hYint : Integrable (Function.uncurry Y) (μ.prod μ) := Integrable.of_bound
    hY.aestronglyMeasurable 3 (Eventually.of_forall (fun p => by
      change ‖Y p.1 p.2‖ ≤ 3
      rw [Real.norm_eq_abs]
      exact PhysicalRepresentative.charge_bound W m p.1 p.2))
  have hsection := S.ae_atom_outside_neighbor_mass r u hW hd hgap
  have hbalance := S.unsaturated_atom_outside_mass_eq r u hru hW hd hgap hell hzero hratio hnot
  have hcost : FiniteCappedSamplingCost.physicalObjective μ Z = c := by
    rw [IndependentStarPerturbation.physicalObjective_charge_of_constant_outside A hA
      (PhysicalRepresentative.adjacency_symm W m) Y hYint I J hI hJ hdisj eps _ hsection,
      hbalance, sub_self, mul_zero, add_zero]
    exact (PhysicalRepresentative.objective_eq W m hs.strict_support).trans hW.objective_eq
  have hdensity : FiniteCappedSamplingCost.physicalDensity μ A = d :=
    (PhysicalRepresentative.density_eq W m hs.strict_support).trans hW.density_eq
  have hopt : FiniteCappedSamplingCost.physicalObjective μ Z =
      FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity μ A) := by
    rw [hcost, hdensity]
    exact hW.optimal
  have hGeq : ∀ᵐ p ∂μ.prod μ, adjacencyKernel W p.1 p.2 = G p.1 p.2 :=
    PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support
  have hGmeas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) :=
    (Measurable.ite (hA (measurableSet_singleton true)) measurable_const measurable_const).aestronglyMeasurable
  have hGbound : ∀ᵐ p ∂μ.prod μ, ‖G p.1 p.2‖ ≤ 1 := Eventually.of_forall (fun p => by
    dsimp [G]
    split_ifs <;> norm_num)
  have hregular : Variation.weightFirstVariation
      (KernelOperator.operator G (by norm_num : (0 : ℝ) ≤ 1) hGmeas hGbound) ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := (Variation.kernel_weightFirstVariation_eq_zero_iff G (by norm_num)
      hGmeas hGbound).mp hz
    apply hs.nonconstant_degree
    refine ⟨a, ?_⟩
    filter_upwards [ha, Measure.ae_ae_of_ae_prod hGeq] with x hx he
    exact (integral_congr_ae he).trans hx
  have hjoined : ∀ᵐ p ∂μ.prod μ,
      (p.1 ∈ I ∧ p.2 ∈ J) ∨ (p.2 ∈ I ∧ p.1 ∈ J) → A p.1 p.2 = true := by
    have hu := S.ae_root_universal_of_zero_body r hW hd hgap hzero
    filter_upwards [hu,
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hu]
      with p hp hq h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (hp hx).mpr (fun he => hru (Subtype.ext (he.symm.trans hy)))
    · exact (PhysicalRepresentative.adjacency_symm W m _ _).trans
        ((hq hx).mpr (fun he => hru (Subtype.ext (he.symm.trans hy))))
  have hZzero := IndependentStarPerturbation.charge_zero_ae μ A Y I J eps
    (Eventually.of_forall (fun p => PhysicalRepresentative.charge_zero_of_nonedge W m _ _)) hjoined
  obtain ⟨n, nu, _, _, _, _, hnew, _, _⟩ :=
    FiniteCappedSamplingCost.exists_stationary_shift_of_bounded_full_scalar_optimum
      A (PhysicalRepresentative.adjacency_symm W m) hA Z hZ (3 + |eps|) (by positivity) hZbound
      (Eventually.of_forall (fun p => IndependentStarPerturbation.charge_symm A Y
        (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.charge_symm W m)
        I J eps p.1 p.2)) hZzero hfull hopt G (fun _ _ => rfl) hGmeas hGbound hregular
  have hYrow (x : Ω) : Integrable (Y x) μ := Integrable.of_bound
    ((hY.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 3
    (Eventually.of_forall (fun y => by rw [Real.norm_eq_abs]; exact PhysicalRepresentative.charge_bound W m x y))
  have hGrow (x : Ω) : Integrable (G x) μ := Integrable.of_bound
    ((Measurable.ite (hA (measurableSet_singleton true)) measurable_const measurable_const).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall (fun y => by dsimp [G]; split_ifs <;> norm_num))
  have hZrow (x : Ω) : Integrable (Z x) μ := Integrable.of_bound
    ((hZ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (3 + |eps|)
    (Eventually.of_forall (fun y => hZbound (x, y)))
  have hold : ∀ᵐ x ∂μ, (∫ y, Y x y - m * G x y ∂μ) = 2 * (c - m * d) := by
    filter_upwards [hW.stationary, Measure.ae_ae_of_ae_prod
      ((PhysicalRepresentative.charge_ae_eq W m hs.strict_support).and hGeq)] with x hx he
    apply Eq.trans _ hx
    apply integral_congr_ae
    filter_upwards [he] with y hy
    change Y x y - m * G x y = shiftedMoment W m (x, y)
    rw [shiftedMoment_eq]
    exact congrArg₂ (fun a b => a - m * b) hy.1 hy.2.symm
  have hrows : ∀ᵐ x ∂μ, nu = 2 * (c - m * d) +
      eps * (∫ y, IndependentStarPerturbation.direction A I J x y ∂μ) +
        (m - n) * (∫ y, G x y ∂μ) := by
    filter_upwards [hnew, hold] with x hn hm
    rw [integral_sub (hZrow x) ((hGrow x).const_mul n),
      IndependentStarPerturbation.integral_charge_row A hA Y I J hI hJ eps x (hYrow x),
      integral_const_mul] at hn
    rw [integral_sub (hYrow x) ((hGrow x).const_mul m), integral_const_mul] at hm
    linarith
  have hRmass : μ.real (S.D ∩ S.rootNeighborhood u) = μ.real I := by
    have he : S.rootNeighborhood u \ I = S.D ∩ S.rootNeighborhood u := by
      ext x
      change (x ∈ S.rootNeighborhood u ∧ x ∉ I) ↔ x ∈ S.D ∧ x ∈ S.rootNeighborhood u
      rw [hDchar]
      change (S.ρ x ≠ u.val ∧ 0 < u.val x) ∧ S.ρ x ≠ r.val ↔
        (S.ρ x ≠ r.val ∧ S.ρ x ≠ u.val) ∧ (S.ρ x ≠ u.val ∧ 0 < u.val x)
      tauto
    rw [he] at hbalance
    exact hbalance
  have hmass : 1 - μ.real J = 2 * μ.real I + μ.real P := by
    have he : I ∪ J = S.Dᶜ := by
      ext x
      rw [mem_compl_iff, hDchar]
      change (S.ρ x = r.val ∨ S.ρ x = u.val) ↔ ¬(S.ρ x ≠ r.val ∧ S.ρ x ≠ u.val)
      tauto
    have hi := measureReal_union (μ := μ) hdisj hJ
    rw [he, measureReal_compl S.hD, probReal_univ] at hi
    have hd := measureReal_inter_add_sdiff (μ := μ) (s := S.D) (S.measurableSet_rootNeighborhood u)
    rw [hRmass] at hd
    change μ.real I + μ.real P = μ.real S.D at hd
    linarith
  have hdegJ : ∀ᵐ x ∂μ, x ∈ J → (∫ y, G x y ∂μ) = 2 * μ.real I := by
    filter_upwards [Measure.ae_ae_of_ae_prod (S.ae_root_adjacency u hW hd hgap)] with x hx hu
    have he : G x =ᵐ[μ] (S.rootNeighborhood u).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hx] with y hy
      change (if A x y = true then (1 : ℝ) else 0) = _
      by_cases hn : y ∈ S.rootNeighborhood u
      · have ha : A x y = true := (hy hu).mpr hn
        simp [ha, hn]
      · have ha : ¬A x y = true := fun h => hn ((hy hu).mp h)
        simp [ha, hn]
    rw [integral_congr_ae he, integral_indicator (S.measurableSet_rootNeighborhood u), setIntegral_const]
    simpa using S.unsaturated_atom_neighborhood_mass_eq_twice r u hru hW hd hgap hell hzero hratio hnot
  have hdirJ : ∀ᵐ x ∂μ, x ∈ J → (∫ y, IndependentStarPerturbation.direction A I J x y ∂μ) = 0 := by
    filter_upwards [hsection] with x hx hu
    rw [IndependentStarPerturbation.integral_direction_row_cell A hA I J hI hJ hdisj x hu,
      hx hu, hbalance, sub_self]
  have houtside : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P →
      G p.1 p.2 = if p.2 ∈ J then 0 else 1 := by
    have hroot := S.ae_root_universal_of_zero_body r hW hd hgap hzero
    filter_upwards [(Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
        (S.ae_root_adjacency u hW hd hgap),
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hroot,
      S.hDcomplete, PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support]
      with p hj hr hd hp hx
    have hxD : p.1 ∈ S.D := hx.1
    have hxI := (hDchar p.1).mp hxD
    by_cases hy : p.2 ∈ J
    · have hn : A p.2 p.1 ≠ true := fun ha => hx.2 ((hj hy).mp ha)
      have ha : A p.1 p.2 = false :=
        (PhysicalRepresentative.adjacency_symm W m _ _).trans (Bool.eq_false_iff.mpr hn)
      simp [G, ha, hy]
    · by_cases hyI : p.2 ∈ I
      · have ha : A p.1 p.2 = true := (PhysicalRepresentative.adjacency_symm W m _ _).trans
          ((hr hyI).mpr hxI.1)
        simp [G, ha, hy]
      · have hyD := (hDchar p.2).mpr ⟨hyI, hy⟩
        have hG := hd hxD hyD
        change W.moment CappedColor.adjacency p = 1 at hG
        have he : G p.1 p.2 = 1 := hp.symm.trans hG
        simpa only [hy, ite_false] using he
  have hdegP : ∀ᵐ x ∂μ, x ∈ P → (∫ y, G x y ∂μ) = 1 - μ.real J := by
    filter_upwards [Measure.ae_ae_of_ae_prod houtside] with x hx hp
    have he : G x =ᵐ[μ] Jᶜ.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hx] with y hy
      rw [hy hp]
      by_cases hyJ : y ∈ J <;> simp [hyJ]
    rw [integral_congr_ae he, integral_indicator hJ.compl, setIntegral_const]
    simp [measureReal_compl hJ]
  have hdirP : ∀ᵐ x ∂μ, x ∈ P → (∫ y, IndependentStarPerturbation.direction A I J x y ∂μ) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod houtside] with x hx hp
    obtain ⟨hxI, hxJ⟩ := (hDchar x).mp hp.1
    rw [IndependentStarPerturbation.integral_direction_row_outside A hA I J hJ x hxI hxJ]
    have hnull : μ (J ∩ {y | A x y = true}) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hx] with y hy hm
      have hg := hy hp
      simp only [hm.1, ite_true] at hg
      change (if A x y = true then (1 : ℝ) else 0) = 0 at hg
      rw [ite_eq_left (show A x y = true from hm.2)] at hg
      norm_num at hg
    simp [Measure.real, hnull]
  have hjointJ : ∀ᵐ x ∂μ.restrict J,
      nu = 2 * (c - m * d) + eps * (∫ y, IndependentStarPerturbation.direction A I J x y ∂μ) +
        (m - n) * (∫ y, G x y ∂μ) ∧
      (∫ y, G x y ∂μ) = 2 * μ.real I ∧
      (∫ y, IndependentStarPerturbation.direction A I J x y ∂μ) = 0 := by
    filter_upwards [ae_restrict_of_ae hrows, ae_restrict_of_ae hdegJ,
      ae_restrict_of_ae hdirJ, ae_restrict_mem hJ] with x hr hg hd hx
    exact ⟨hr, hg hx, hd hx⟩
  have hjointP : ∀ᵐ x ∂μ.restrict P,
      nu = 2 * (c - m * d) + eps * (∫ y, IndependentStarPerturbation.direction A I J x y ∂μ) +
        (m - n) * (∫ y, G x y ∂μ) ∧
      (∫ y, G x y ∂μ) = 1 - μ.real J ∧
      (∫ y, IndependentStarPerturbation.direction A I J x y ∂μ) = 0 := by
    filter_upwards [ae_restrict_of_ae hrows, ae_restrict_of_ae hdegP,
      ae_restrict_of_ae hdirP, ae_restrict_mem hP] with x hr hg hd hx
    exact ⟨hr, hg hx, hd hx⟩
  obtain ⟨x, _, hxr, hxg, hxd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers u.val u.property).2.1.ne' hjointJ
  obtain ⟨y, _, hyr, hyg, hyd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hPpos.ne' hjointP
  rw [hxg, hxd] at hxr
  rw [hyg, hyd] at hyr
  have hPmass : 0 < μ.real P := ENNReal.toReal_pos hPpos.ne' (measure_ne_top _ _)
  have hdiff : 0 < (1 - μ.real J) - 2 * μ.real I := by linarith
  have hmul : (m - n) * ((1 - μ.real J) - 2 * μ.real I) = 0 := by nlinarith only [hxr, hyr]
  have hmn : m = n := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdiff.ne')
  have hnu : nu = 2 * (c - m * d) := by rw [← hmn] at hxr; simpa using hxr
  obtain ⟨z, hz, hzr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne' (ae_restrict_of_ae hrows)
  rw [IndependentStarPerturbation.integral_direction_row_root A I J hJ hdisj z hz,
    ← hmn, sub_self, zero_mul, add_zero, hnu] at hzr
  have hJmass : 0 < μ.real J := ENNReal.toReal_pos (S.hfibers u.val u.property).2.1.ne' (measure_ne_top _ _)
  nlinarith [mul_pos heps hJmass]
theorem not_zero_body_of_no_saturated_partner
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hnosat : ∀ u : S.I, u ≠ r → ¬S.IsSaturatedAtomPair r u) : False := by
  by_cases hex : ∃ u : S.I, u ≠ r
  · obtain ⟨u, hur⟩ := hex
    have hru := Ne.symm hur
    have hnot := hnosat u hur
    have hatoms : ∀ v : S.I, v = r ∨ v = u := by
      intro v
      by_cases hvr : v = r
      · exact Or.inl hvr
      · exact Or.inr (S.unsaturated_exterior_atom_unique r v u (Ne.symm hvr) hru
          hW hd hgap hell hzero hratio (hnosat v hvr) hnot)
    by_cases hP : μ (S.D \ S.rootNeighborhood u) = 0
    · exact S.not_zero_body_two_atoms_of_null_missing r u hru hW hd hgap hzero hatoms hP
    · exact S.not_zero_body_two_atoms_of_positive_missing r u hru hW hd hgap hell hzero hratio
        hnot hatoms (pos_iff_ne_zero.mpr hP)
  · exact S.not_zero_body_only_root r hW hd hgap hzero
      (fun u => by by_contra hur; exact hex ⟨u, hur⟩)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWUniversalZeroBody
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) : False := by
  by_cases hsat : ∃ a : S.I, S.IsSaturatedAtomPair r a
  · obtain ⟨a, hpair⟩ := hsat
    exact S.no_smoothW_saturated_zero_body r a hW hd hgap he hactive hglobal hpair hzero
  · obtain ⟨hell, _, _, hratio, _⟩ :=
      S.smoothW_atom_contact_guards r hW hd hgap he hactive hglobal
    exact S.not_zero_body_of_no_saturated_partner r hW hd hgap hell.1 hzero hratio
      (fun a _ hpair => hsat ⟨a, hpair⟩)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWEmptySource
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
theorem no_smoothW_one_center_empty_source (R : S.ReverseRecovery)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 1)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) : False := by
  obtain ⟨r, _, hpeak, _, hN, _, _, _⟩ :=
    R.exists_empty_source_universal_peak hW hd hgap hcard hnull
  let I := {x | S.ρ x = r.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hnonnegative := bodyPositiveEnergy_nonnegative W I
  by_cases hzero : PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) I = 0
  · exact S.no_smoothW_zero_body r hW hd hgap he hactive hglobal hzero
  have hpositive := lt_of_le_of_ne hnonnegative (Ne.symm hzero)
  rw [hW.bodyPositiveEnergy_eq_physicalBody hd hgap I hI] at hpositive
  exact S.no_smoothW_universal_peak_positive_body r hW hd hgap he hactive hglobal
    hpeak hN hpositive
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedSaturatedHeadScore
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem tupleCharge_three {Ω : Type*} (Y : Ω → Ω → ℝ)
    (x y z : Ω) (hxy : Y x y = Y y x) (hxz : Y x z = Y z x)
    (hyz : Y y z = Y z y) :
    FiniteArity.tupleCharge Y ![x, y, z] = Y x y + Y x z + Y y z := by
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
    FiniteArity.crossSum, Fin.sum_univ_succ, hxy, hxz, hyz]
  ring
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
theorem ae_saturated_head_score_le
    (S : SelectedHighLowStructure W m) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (r s : S.I) (_hrs : r ≠ s)
    (hsat : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = s.val →
      chargeKernel W p.1 p.2 = 1) :
    ∀ᵐ x ∂μ, r.val x + s.val x ≤ 1 - m := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Is : Set Ω := {x | S.ρ x = s.val}
  have hIr : MeasurableSet Ir := (S.hfibers r.val r.property).1
  have hIs : MeasurableSet Is := (S.hfibers s.val s.property).1
  have hIrpos : 0 < μ Ir := (S.hfibers r.val r.property).2.1
  have hIspos : 0 < μ Is := (S.hfibers s.val s.property).2.1
  have hs := hW.strict_gap_structure hd hgap
  have hfull := PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic
  let row (q : S.I) (z : Ω) : ℝ := q.val z
  let indicator (q : S.I) (z : Ω) : ℝ := if 0 < row q z then 1 else 0
  have hrows (q : S.I) : ∀ᵐ x ∂μ.restrict {x | S.ρ x = q.val},
      (shiftedKernel W m x =ᵐ[μ] row q) ∧
      (adjacencyKernel W x =ᵐ[μ] indicator q) ∧
      (chargeKernel W x =ᵐ[μ] fun z => row q z + m * indicator q z) := by
    simpa only [row, indicator] using (S.hfibers q.val q.property).2.2.2.rows
  have hpair : ∀ᵐ p ∂μ.prod μ,
      (p.1 ∈ Ir → p.2 ∈ Is → chargeKernel W p.1 p.2 = 1) ∧
      Y p.1 p.2 = chargeKernel W p.1 p.2 ∧
      adjacencyKernel W p.1 p.2 = (if A p.1 p.2 = true then 1 else 0) ∧
      0 ≤ shiftedKernel W m p.1 p.2 := by
    filter_upwards [hsat, PhysicalRepresentative.charge_ae_eq W m hs.strict_support,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
      hW.moment_mem] with p hsat hpY hpA hpK
    exact ⟨hsat, hpY, hpA, hpK.1⟩
  have htest : ∀ᵐ v ∂Measure.pi (fun _ : Fin 3 => μ),
      FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1 := hfull 3
  have htrip : ∀ᵐ v ∂Measure.pi (fun _ : Fin 3 => μ),
      (FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1) ∧
      ∀ i j, i ≠ j →
        (v i ∈ Ir → v j ∈ Is → chargeKernel W (v i) (v j) = 1) ∧
        Y (v i) (v j) = chargeKernel W (v i) (v j) ∧
        adjacencyKernel W (v i) (v j) =
          (if A (v i) (v j) = true then 1 else 0) ∧
        0 ≤ shiftedKernel W m (v i) (v j) :=
    htest.and (FiniteArity.ae_all_pairs μ 3 _ hpair)
  have hroot := FiniteArity.ae_root_sections μ 2 _ htrip
  have hpairx := Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x, hxIr, hxrows, hxroot, hxpair⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIrpos.ne'
      ((hrows r).and ((ae_restrict_of_ae hroot).and (ae_restrict_of_ae hpairx)))
  have hpairSection : ∀ᵐ p ∂μ.prod μ,
      (FiniteArity.TupleClique A ![x, p.1, p.2] →
        FiniteArity.tupleCharge Y ![x, p.1, p.2] ≤ 1) ∧
      ∀ i j, i ≠ j →
        (![x, p.1, p.2] i ∈ Ir → ![x, p.1, p.2] j ∈ Is →
          chargeKernel W (![x, p.1, p.2] i) (![x, p.1, p.2] j) = 1) ∧
        Y (![x, p.1, p.2] i) (![x, p.1, p.2] j) =
          chargeKernel W (![x, p.1, p.2] i) (![x, p.1, p.2] j) ∧
        adjacencyKernel W (![x, p.1, p.2] i) (![x, p.1, p.2] j) =
          (if A (![x, p.1, p.2] i) (![x, p.1, p.2] j) = true then 1 else 0) ∧
        0 ≤ shiftedKernel W m (![x, p.1, p.2] i) (![x, p.1, p.2] j) := by
    have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
      (measurePreserving_finTwoArrow μ)
    have hvec (p : Ω × Ω) :
        Fin.cons x ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) =
          ![x, p.1, p.2] := by
      ext i
      fin_cases i <;> rfl
    filter_upwards [hmp.quasiMeasurePreserving.ae hxroot] with p hp
    simpa only [hvec] using hp
  have hys := Measure.ae_ae_of_ae_prod hpairSection
  obtain ⟨y, hyIs, hyrows, hysection, hxy⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIspos.ne'
      ((hrows s).and ((ae_restrict_of_ae hys).and (ae_restrict_of_ae hxpair)))
  filter_upwards [hxrows.1, hxrows.2.1, hxrows.2.2,
    hyrows.1, hyrows.2.1, hyrows.2.2, hysection]
    with z hKxz hAxz hYxz hKyz hAyz hYyz htr
  have hxy' := hxy.1 hxIr hyIs
  have hxyY : Y x y = 1 := (hxy.2.1).trans hxy'
  have hxyA : A x y = true := by
    by_contra hn
    have hf : A x y = false := Bool.eq_false_iff.mpr hn
    have hz := PhysicalRepresentative.charge_zero_of_nonedge W m x y hf
    linarith
  have hxz := htr.2 0 2 (by decide)
  have hyz := htr.2 1 2 (by decide)
  have hKx : 0 ≤ row r z := by
    have h : 0 ≤ shiftedKernel W m x z := by simpa using hxz.2.2.2
    rwa [hKxz] at h
  have hKy : 0 ≤ row s z := by
    have h : 0 ≤ shiftedKernel W m y z := by simpa using hyz.2.2.2
    rwa [hKyz] at h
  have hphys_xz : Y x z = chargeKernel W x z := by simpa using hxz.2.1
  have hphys_yz : Y y z = chargeKernel W y z := by simpa using hyz.2.1
  by_cases hrz : 0 < row r z
  · by_cases hsz : 0 < row s z
    · have hAx : A x z = true := by
        have h := hxz.2.2.1
        change adjacencyKernel W x z =
          (if A x z = true then (1 : ℝ) else 0) at h
        rw [hAxz] at h
        simp [indicator, hrz] at h
        by_contra hn
        have hf : A x z = false := Bool.eq_false_iff.mpr hn
        simp [hf] at h
      have hAy : A y z = true := by
        have h := hyz.2.2.1
        change adjacencyKernel W y z =
          (if A y z = true then (1 : ℝ) else 0) at h
        rw [hAyz] at h
        simp [indicator, hsz] at h
        by_contra hn
        have hf : A y z = false := Bool.eq_false_iff.mpr hn
        simp [hf] at h
      have hAyX : A y x = true := by
        simpa [A, PhysicalRepresentative.adjacency_symm] using hxyA
      have hAzX : A z x = true := by
        simpa [A, PhysicalRepresentative.adjacency_symm] using hAx
      have hAzY : A z y = true := by
        simpa [A, PhysicalRepresentative.adjacency_symm] using hAy
      have hclique : FiniteArity.TupleClique A ![x, y, z] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp <;>
          first | exact hxyA | exact hAyX | exact hAx | exact hAy | exact hAzX |
            exact hAzY | exact False.elim (hij rfl)
      have hbound := htr.1 hclique
      rw [tupleCharge_three Y x y z (PhysicalRepresentative.charge_symm W m x y)
        (PhysicalRepresentative.charge_symm W m x z)
        (PhysicalRepresentative.charge_symm W m y z)] at hbound
      have hYx : Y x z = row r z + m := by
        rw [hphys_xz, hYxz]
        simp [indicator, hrz]
      have hYy : Y y z = row s z + m := by
        rw [hphys_yz, hYyz]
        simp [indicator, hsz]
      linarith
    · have hs0 : row s z = 0 := le_antisymm (le_of_not_gt hsz) hKy
      have hYx : Y x z = row r z + m := by
        rw [hphys_xz, hYxz]
        simp [indicator, hrz]
      have hYxle := (PhysicalRepresentative.charge_mem_Icc W m x z).2
      linarith
  · have hr0 : row r z = 0 := le_antisymm (le_of_not_gt hrz) hKx
    by_cases hsz : 0 < row s z
    · have hYy : Y y z = row s z + m := by
        rw [hphys_yz, hYyz]
        simp [indicator, hsz]
      have hYyle := (PhysicalRepresentative.charge_mem_Icc W m y z).2
      linarith
    · have hs0 : row s z = 0 := le_antisymm (le_of_not_gt hsz) hKy
      have hm : m < 0 := hs.multiplier_neg
      linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedPairDegree
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
omit [IsProbabilityMeasure μ] in
private theorem inner_eq_integral_mul (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by simp only [RCLike.inner_apply, conj_trivial]; ring)
theorem IsSaturatedAtomPair.adjacency_first_variation
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (_hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x *
      S.saturatedDirection r u x ∂μ) =
      wholeRowDegree r.val + wholeRowDegree u.val - 4 * d := by
  let o := Lp.const 2 μ (1 : ℝ)
  let g := adjacencyOperator W o
  let v : Lp ℝ 2 μ := KernelOperator.normalizedSetL2 {x | S.ρ x = r.val}
    (S.hfibers r.val r.property).1
  let w : Lp ℝ 2 μ := KernelOperator.normalizedSetL2 {x | S.ρ x = u.val}
    (S.hfibers u.val u.property).1
  have hrv : ⟪g, v⟫ = wholeRowDegree r.val := by
    rw [real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers r.val r.property).2.1 g _
      (wholeRowFiber_degree W m S.ρ r.val (S.hfibers r.val r.property).2.2.2)
  have huw : ⟪g, w⟫ = wholeRowDegree u.val := by
    rw [real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers u.val u.property).2.1 g _
      (wholeRowFiber_degree W m S.ρ u.val (S.hfibers u.val u.property).2.2.2)
  have hgo : ⟪g, o⟫ = 2 * d := by
    change ⟪adjacencyOperator W o, o⟫ = _
    rw [← weighted_adjacency_eq, weightedPairIntegral_one]
    have hdW := hW.density_eq
    unfold density at hdW
    change (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 = d at hdW
    linarith
  rw [← inner_eq_integral_mul, saturatedDirection]
  change ⟪g, v + w - (2 : ℝ) • o⟫ = _
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, hrv, huw, hgo]
  ring
omit [IsProbabilityMeasure μ] in
private theorem two_head_energy (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : T.toLinearMap.IsSymmetric) (v w o : Lp ℝ 2 μ)
    (hv : ⟪T v, v⟫ = 0) (hw : ⟪T w, w⟫ = 0) :
    ⟪T (v + w - (2 : ℝ) • o), v + w - (2 : ℝ) • o⟫ =
      2 * ⟪T v, w⟫ - 4 * ⟪T o, v + w⟫ + 4 * ⟪T o, o⟫ := by
  have hvw : ⟪T w, v⟫ = ⟪T v, w⟫ := (hT w v).trans (real_inner_comm _ _)
  have hvo : ⟪T v, o⟫ = ⟪T o, v⟫ := (hT v o).trans (real_inner_comm _ _)
  have hwo : ⟪T w, o⟫ = ⟪T o, w⟫ := (hT w o).trans (real_inner_comm _ _)
  simp only [map_sub, map_add, map_smul, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hv, hw, hvw, hvo, hwo]
  ring
theorem IsSaturatedAtomPair.adjacency_energy
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ⟪adjacencyOperator W (S.saturatedDirection r u), S.saturatedDirection r u⟫ =
      2 * (1 - 4 * d) -
        4 * (wholeRowDegree r.val + wholeRowDegree u.val - 4 * d) := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Iu : Set Ω := {x | S.ρ x = u.val}
  let v : Lp ℝ 2 μ := KernelOperator.normalizedSetL2 Ir
    (S.hfibers r.val r.property).1
  let w : Lp ℝ 2 μ := KernelOperator.normalizedSetL2 Iu
    (S.hfibers u.val u.property).1
  let o := Lp.const 2 μ (1 : ℝ)
  let T := adjacencyOperator W
  have hv : ⟪T v, v⟫ = 0 :=
    KernelOperator.operator_inner_normalizedSetL2_eq_zero (adjacencyKernel W)
      (by norm_num) (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      Ir Ir (S.hfibers r.val r.property).1 (S.hfibers r.val r.property).1
      (S.hfibers r.val r.property).2.2.1
  have hw : ⟪T w, w⟫ = 0 :=
    KernelOperator.operator_inner_normalizedSetL2_eq_zero (adjacencyKernel W)
      (by norm_num) (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      Iu Iu (S.hfibers u.val u.property).1 (S.hfibers u.val u.property).1
      (S.hfibers u.val u.property).2.2.1
  have hblock : ∀ᵐ p ∂(μ.restrict Ir).prod (μ.restrict Iu),
      adjacencyKernel W p.1 p.2 = 1 := by
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
      Measure.restrict_le_self) hpair.shifted_block,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (S.hfibers r.val r.property).1),
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (S.hfibers u.val u.property).1)] with p hp hr hu
    exact (hp hr hu).1
  have hcross : ⟪T v, w⟫ = 1 := by
    have heq := KernelOperator.operator_inner_normalizedSetL2 (adjacencyKernel W)
      (by norm_num) (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      Ir Iu (S.hfibers r.val r.property).1 (S.hfibers u.val u.property).1
    change ⟪T w, v⟫ = _ at heq
    rw [integral_congr_ae hblock, integral_const] at heq
    have hmass : ((μ.restrict Ir).prod (μ.restrict Iu)).real univ =
        μ.real Ir * μ.real Iu := by
      rw [← Set.univ_prod_univ, measureReal_prod_prod,
        measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
    rw [hmass, smul_eq_mul, mul_one] at heq
    have hrpos : μ.real Ir ≠ 0 :=
      (ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne'
        (measure_ne_top μ Ir)).ne'
    have hupos : μ.real Iu ≠ 0 :=
      (ENNReal.toReal_pos (S.hfibers u.val u.property).2.1.ne'
        (measure_ne_top μ Iu)).ne'
    have hvalue : (μ.real Ir)⁻¹ * (μ.real Iu)⁻¹ *
        (μ.real Ir * μ.real Iu) = 1 := by
      field_simp
    rw [hvalue] at heq
    exact ((adjacencyOperator_symmetric W v w).trans
      (real_inner_comm _ _)).trans heq
  have hdegree (t : S.I) :
      ⟪T o, KernelOperator.normalizedSetL2 {x | S.ρ x = t.val}
        (S.hfibers t.val t.property).1⟫ = wholeRowDegree t.val := by
    rw [real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers t.val t.property).2.1 (T o) _
      (wholeRowFiber_degree W m S.ρ t.val (S.hfibers t.val t.property).2.2.2)
  have hgo : ⟪T o, o⟫ = 2 * d := by
    change ⟪adjacencyOperator W o, o⟫ = _
    rw [← weighted_adjacency_eq, weightedPairIntegral_one]
    have hdW := hW.density_eq
    unfold density at hdW
    change (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 = d at hdW
    linarith
  change ⟪T (v + w - (2 : ℝ) • o), v + w - (2 : ℝ) • o⟫ = _
  rw [two_head_energy T (adjacencyOperator_symmetric W) v w o hv hw,
    hcross, inner_add_right, hdegree r, hdegree u, hgo]
  ring
private theorem kernelEnergy_half (K : Ω → Ω → ℝ) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B) (h : Lp ℝ 2 μ) :
    KernelOperator.kernelEnergy (μ := μ) K (fun x => h x / 2) =
      (1 / 4 : ℝ) * ⟪KernelOperator.operator K hB0 hK hB h, h⟫ := by
  unfold KernelOperator.kernelEnergy
  rw [KernelOperator.operator_inner K hB0 hK hB h h, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => by ring)
private theorem saturatedHalf_integrable (S : SelectedHighLowStructure W m) (r u : S.I) :
    Integrable (fun x => S.saturatedDirection r u x / 2) μ :=
  ((Lp.memLp (S.saturatedDirection r u)).integrable (by norm_num)).div_const 2
private theorem saturatedHalf_integral (S : SelectedHighLowStructure W m) (r u : S.I) :
    (∫ x, S.saturatedDirection r u x / 2 ∂μ) = 0 := by
  rw [integral_div, S.saturatedDirection_integral]
  norm_num
private theorem saturatedHalf_below (S : SelectedHighLowStructure W m) (r u : S.I) :
    ∀ᵐ x ∂μ, -1 ≤ S.saturatedDirection r u x / 2 := by
  let a : Lp ℝ 2 μ := KernelOperator.normalizedSetL2 {x | S.ρ x = r.val}
    (S.hfibers r.val r.property).1
  let b : Lp ℝ 2 μ := KernelOperator.normalizedSetL2 {x | S.ρ x = u.val}
    (S.hfibers u.val u.property).1
  let one : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have ha := KernelOperator.normalizedSetL2_nonnegative (μ := μ)
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1
  have hb := KernelOperator.normalizedSetL2_nonnegative (μ := μ)
    {x | S.ρ x = u.val} (S.hfibers u.val u.property).1
  filter_upwards [ha, hb, Lp.coeFn_add a b, Lp.coeFn_smul (2 : ℝ) one,
    Lp.coeFn_sub (a + b) ((2 : ℝ) • one), Lp.coeFn_const 2 μ (1 : ℝ)]
    with x hx hy hab htwo hsub hone
  change -1 ≤ ((a + b - (2 : ℝ) • one : Lp ℝ 2 μ) x) / 2
  rw [hsub, Pi.sub_apply, hab, Pi.add_apply, htwo, Pi.smul_apply, smul_eq_mul]
  change 0 ≤ a x at hx
  change 0 ≤ b x at hy
  change one x = 1 at hone
  rw [hone]
  linarith
private theorem IsSaturatedAtomPair.saturatedHalf_linear
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x *
      (S.saturatedDirection r u x / 2) ∂μ) =
      (wholeRowDegree r.val + wholeRowDegree u.val - 4 * d) / 2 := by
  calc
    _ = ∫ x, (adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x *
      S.saturatedDirection r u x) / 2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun _ => by ring)
    _ = (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x *
      S.saturatedDirection r u x ∂μ) / 2 := by rw [integral_div]
    _ = _ := by rw [hpair.adjacency_first_variation hW]
private theorem IsSaturatedAtomPair.saturatedHalf_endpoint_density
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    density (integrableTilt W (fun x => S.saturatedDirection r u x / 2)
      (saturatedHalf_integrable S r u) (saturatedHalf_integral S r u)
      (saturatedHalf_below S r u) 1 ⟨by norm_num, le_rfl⟩) = 1 / 4 := by
  have hL := hpair.saturatedHalf_linear hW
  have hQ := kernelEnergy_half (adjacencyKernel W) (by norm_num)
    (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
    (S.saturatedDirection r u)
  change KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W)
    (fun x => S.saturatedDirection r u x / 2) =
      (1 / 4 : ℝ) *
        ⟪adjacencyOperator W (S.saturatedDirection r u), S.saturatedDirection r u⟫ at hQ
  have hAdj := hpair.adjacency_energy hW
  have hdens := density_integrableTilt W
    (fun x => S.saturatedDirection r u x / 2)
    (saturatedHalf_integrable S r u) (saturatedHalf_integral S r u)
    (saturatedHalf_below S r u) 1 ⟨by norm_num, le_rfl⟩
  rw [hW.density_eq, hL, hQ, hAdj] at hdens
  norm_num at hdens ⊢
  linarith
private theorem IsSaturatedAtomPair.saturatedHalf_shifted_energy_pos
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (_hpair : S.IsSaturatedAtomPair r u)
    (hE : 0 < ⟪shiftedOperator W m (S.saturatedDirection r u),
      S.saturatedDirection r u⟫) :
    0 < KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
      (fun x => S.saturatedDirection r u x / 2) := by
  have heq := kernelEnergy_half (shiftedKernel W m) (by positivity)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
    (S.saturatedDirection r u)
  change KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
    (fun x => S.saturatedDirection r u x / 2) =
      (1 / 4 : ℝ) * ⟪shiftedOperator W m (S.saturatedDirection r u),
        S.saturatedDirection r u⟫ at heq
  rw [heq]
  positivity
theorem IsSaturatedAtomPair.degree_sum_le_four_density
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hdq : (1 / 4 : ℝ) < d)
    (hE : 0 < ⟪shiftedOperator W m (S.saturatedDirection r u),
      S.saturatedDirection r u⟫) :
    wholeRowDegree r.val + wholeRowDegree u.val ≤ 4 * d := by
  have hsign := hW.endpoint_density_sign_of_positive_energy
    (fun x => S.saturatedDirection r u x / 2)
    (saturatedHalf_integrable S r u) (saturatedHalf_integral S r u)
    (saturatedHalf_below S r u)
    (hpair.saturatedHalf_shifted_energy_pos hE)
  rw [hpair.saturatedHalf_linear hW,
    hpair.saturatedHalf_endpoint_density hW] at hsign
  by_contra hn
  have hpos : 0 < (wholeRowDegree r.val + wholeRowDegree u.val - 4 * d) / 2 := by
    have hgt := lt_of_not_ge hn
    linarith
  have hneg : (1 / 4 : ℝ) - d < 0 := by linarith
  exact (not_le_of_gt (mul_neg_of_pos_of_neg hpos hneg)) hsign
theorem IsSaturatedAtomPair.degree_sum_lt_four_density
    [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hE : 0 < ⟪shiftedOperator W m (S.saturatedDirection r u),
      S.saturatedDirection r u⟫) :
    wholeRowDegree r.val + wholeRowDegree u.val < 4 * d := by
  have hle := hpair.degree_sum_le_four_density hW hd.1 hE
  by_contra hnot
  have heq : wholeRowDegree r.val + wholeRowDegree u.val = 4 * d :=
    le_antisymm hle (le_of_not_gt hnot)
  have hL := hpair.saturatedHalf_linear hW
  rw [heq] at hL
  have hLzero : (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x *
      (S.saturatedDirection r u x / 2) ∂μ) = 0 := by
    simpa using hL
  have hnonpos := hW.integrable_tangent_nonpositive_of_strict_gap hd hgap
    (fun x => S.saturatedDirection r u x / 2)
    (saturatedHalf_integrable S r u) (saturatedHalf_integral S r u) hLzero
  exact (not_le_of_gt (hpair.saturatedHalf_shifted_energy_pos hE)) hnonpos
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedPairStrict
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsSaturatedAtomPair
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {r u : S.I}
theorem gap_nonnegative (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    0 ≤ 1 - m - 2 * (2 * (c - m * d)) := by
  have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hu : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
  have hscore := S.ae_saturated_head_score_le hW hd hgap hell r u hpair.1 hpair.2
  have hi := integral_mono_ae (hr.add hu) (integrable_const (1 - m)) hscore
  change (∫ x, r.val x + u.val x ∂μ) ≤ ∫ _ : Ω, 1 - m ∂μ at hi
  rw [integral_add hr hu, S.row_integral_of_stationary r hW,
    S.row_integral_of_stationary u hW] at hi
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
  linarith
theorem direction_null_of_gap_zero (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hzero : 1 - m - 2 * (2 * (c - m * d)) = 0) :
    shiftedOperator W m (S.saturatedDirection r u) = 0 := by
  let ν := 2 * (c - m * d)
  have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hu : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
  have hscore := S.ae_saturated_head_score_le hW hd hgap hell r u hpair.1 hpair.2
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ (1 - m) - (r.val x + u.val x) :=
    hscore.mono (fun _ hx => sub_nonneg.mpr hx)
  have hi : Integrable (fun x => (1 - m) - (r.val x + u.val x)) μ :=
    (integrable_const (1 - m)).sub (hr.add hu)
  have hint : (∫ x, (1 - m) - (r.val x + u.val x) ∂μ) = 0 := by
    have hexp := integral_sub (integrable_const (1 - m)) (hr.add hu)
    simp only [Pi.add_apply] at hexp
    rw [hexp, integral_add hr hu,
      S.row_integral_of_stationary r hW, S.row_integral_of_stationary u hW]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have heq := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hint
  have hvec : r.val + u.val = (2 * ν) • Lp.const 2 μ (1 : ℝ) := by
    apply Lp.ext
    filter_upwards [heq, Lp.coeFn_add r.val u.val,
      Lp.coeFn_smul (2 * ν) (Lp.const 2 μ (1 : ℝ)), Lp.coeFn_const 2 μ (1 : ℝ)]
      with x hx ha hs hc
    rw [ha, hs]
    change r.val x + u.val x = (2 * ν) * (Lp.const 2 μ (1 : ℝ)) x
    rw [hc]
    change (1 - m) - (r.val x + u.val x) = 0 at hx
    change r.val x + u.val x = (2 * ν) * 1
    dsimp only [ν]
    linarith
  rw [S.shiftedOperator_saturatedDirection r u hW]
  change r.val + u.val - (2 * ν) • Lp.const 2 μ (1 : ℝ) = 0
  rw [hvec, sub_self]
theorem adjacency_null_of_gap_zero (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hzero : 1 - m - 2 * (2 * (c - m * d)) = 0) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), S.saturatedDirection r u⟫ = 0 ∧
      ⟪adjacencyOperator W (S.saturatedDirection r u), S.saturatedDirection r u⟫ = 0 := by
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := hs.positive_eigenvector
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hnull := hpair.direction_null_of_gap_zero hW hd hgap hell hzero
  exact (full_null_vector_density_rigidity_of_positive_eigenvector W hW.full hopt m _
    hs.stationary_pos hW.stationary hs.regular w hw hmean σ hσ heigen
    (S.saturatedDirection r u) (S.saturatedDirection_bounded r u) hnull).2
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem inner_eq_integral_mul (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by simp only [RCLike.inner_apply, conj_trivial]; ring)
theorem gap_pos (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    0 < 1 - m - 2 * (2 * (c - m * d)) := by
  by_contra hnot
  have hzero : 1 - m - 2 * (2 * (c - m * d)) = 0 :=
    le_antisymm (le_of_not_gt hnot) (hpair.gap_nonnegative hW hd hgap hell)
  obtain ⟨hlinear, hquadratic⟩ := hpair.adjacency_null_of_gap_zero hW hd hgap hell hzero
  rw [inner_eq_integral_mul, hpair.adjacency_first_variation hW] at hlinear
  have henergy := hpair.adjacency_energy hW
  rw [hquadratic] at henergy
  linarith [hd.1]
theorem shifted_energy_pos (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    0 < ⟪shiftedOperator W m (S.saturatedDirection r u), S.saturatedDirection r u⟫ := by
  rw [hpair.shifted_energy hW]
  exact mul_pos (by norm_num) (hpair.gap_pos hW hd hgap hell)
theorem degree_sum_lt_four_density_of_multiplier_lt_one (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    wholeRowDegree r.val + wholeRowDegree u.val < 4 * d :=
  hpair.degree_sum_lt_four_density hW hd hgap (hpair.shifted_energy_pos hW hd hgap hell)
theorem degree_inner_neg (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), S.saturatedDirection r u⟫ < 0 := by
  rw [inner_eq_integral_mul, hpair.adjacency_first_variation hW]
  linarith [hpair.degree_sum_lt_four_density_of_multiplier_lt_one hW hd hgap hell]
end Erdos1017.CappedModel.SelectedHighLowStructure.IsSaturatedAtomPair
end
end
