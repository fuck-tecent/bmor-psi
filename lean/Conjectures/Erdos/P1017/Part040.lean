import Conjectures.Erdos.P1017.Part039

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CoveredOneExteriorPhysicalPrimal
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CoveredOneExterior
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [StandardBorelSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem exists_tightMomentData_of_fullStationaryClass
    (label : Ω → Fin 4) (hlabel : Measurable label) (y : Coefficients) (hy : y ∈ feasible)
    (V : CappedModel.Model Ω μ) {d c m : ℝ} (hV : CappedModel.FullStationaryClass d c V m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    Nonempty (TightMomentData y (μ.real (label ⁻¹' {1}))
      (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3}))) := by
  obtain ⟨N, _, _, η, hfinite, hcap, _, hη, _, _, htight⟩ :=
    hV.exists_physical_primal_of_strict_gap hd.2 hgap
  let : ∀ n, IsFiniteMeasure (η n) := hfinite
  let B := label ⁻¹' {1}
  let C := label ⁻¹' {2}
  let E := label ⁻¹' {3}
  let G := {p : Ω × Ω | blockAdjacency (label p.1) (label p.2) = true}
  have hB : MeasurableSet B := hlabel (measurableSet_singleton 1)
  have hC : MeasurableSet C := hlabel (measurableSet_singleton 2)
  have hE : MeasurableSet E := hlabel (measurableSet_singleton 3)
  have hG : MeasurableSet G :=
    ((measurable_of_countable (Function.uncurry blockAdjacency)).comp
      ((hlabel.comp measurable_fst).prodMk (hlabel.comp measurable_snd)))
      (measurableSet_singleton true)
  let demand := PhysicalPrimal.graphDemand μ G
  let : IsFiniteMeasure demand := by
    dsimp only [demand, PhysicalPrimal.graphDemand]
    infer_instance
  have hdem : (μ.prod μ).withDensity
      (fun p => ENNReal.ofReal (V.moment CappedColor.adjacency p)) = demand := by
    change _ = (μ.prod μ).restrict G
    rw [← withDensity_indicator_one hG]
    apply withDensity_congr_ae
    filter_upwards with p
    rw [(hmom p).1]
    by_cases hp : blockAdjacency (label p.1) (label p.2) = true <;>
      simp [G, hp]
  have hbalance : PhysicalPrimal.occupation η = demand := hη.2.2.2.trans hdem
  have hclique (n : ℕ) : ∀ᵐ v ∂η n,
      FiniteArity.TupleClique (fun a b => blockAdjacency (label a) (label b)) v := by
    filter_upwards [hη.2.2.1 n] with v hv i j hij
    have h := hv i j hij
    rw [(hmom (v i, v j)).1] at h
    cases hg : blockAdjacency (label (v i)) (label (v j)) <;> simp_all
  have hcover : ∀ᵐ p ∂demand, p.1 ∉ B → p.2 ∉ B →
      CappedModel.chargeKernel V p.1 p.2 ≤ 0 := by
    filter_upwards with p hp hq
    change label p.1 ≠ 1 at hp
    change label p.2 ≠ 1 at hq
    change V.moment CappedColor.charge p ≤ 0
    rw [(hmom p).2]
    have hi : label p.1 = 0 ∨ label p.1 = 2 ∨ label p.1 = 3 := by omega
    have hj : label p.2 = 0 ∨ label p.2 = 2 ∨ label p.2 = 3 := by omega
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
      simp [blockCharge, hi, hj, hy.1]
  have hroot (n : ℕ) : ∀ᵐ v ∂η n, ∃! i, v i ∈ B := by
    filter_upwards [PhysicalPrimal.ae_parent_meets_positive_cover η demand hbalance
      (Function.uncurry (CappedModel.chargeKernel V)) B hcover htight n, hclique n]
      with v hv hc
    obtain ⟨i, hi⟩ := hv
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra hji
    have h := hc j i hji
    change label (v i) = 1 at hi
    change label (v j) = 1 at hj
    simp [hi, hj, blockAdjacency] at h
  have hCcount (n : ℕ) : ∀ᵐ v ∂η n, PhysicalPrimal.tupleCount C v ≤ 1 := by
    filter_upwards [hclique n] with v hv
    suffices PhysicalPrimal.labelCount (fun i => label (v i)) 2 ≤ 1 by
      simpa only [PhysicalPrimal.labelCount, PhysicalPrimal.tupleCount, C,
        mem_preimage, mem_singleton_iff] using this
    apply PhysicalPrimal.labelCount_le_one
    intro i j hi hj
    by_contra hij
    have h := hv i j hij
    simp [hi, hj, blockAdjacency] at h
  let θ := PhysicalPrimal.countMeasure N η C E
  have hbool : ∀ᵐ z ∂θ, z.1 ≤ 1 :=
    PhysicalPrimal.ae_countMeasure N η C E hC hE (fun z => z.1 ≤ 1) hCcount
  have hBC : Disjoint B C := by
    apply Set.disjoint_left.mpr
    intro v hvB hvC
    change label v = 1 at hvB
    change label v = 2 at hvC
    omega
  have hCE : Disjoint C E := by
    apply Set.disjoint_left.mpr
    intro v hvC hvE
    change label v = 2 at hvC
    change label v = 3 at hvE
    omega
  have hcap' (n : ℕ) (hn : N < n) : η n = 0 := hcap n (Or.inr hn)
  have hBCmass : demand.real (B ×ˢ C) = μ.real B * μ.real C := by
    apply PhysicalPrimal.graphDemand_real_rectangle μ G B C hB hC
    filter_upwards with p hp hq
    change label p.1 = 1 at hp
    change label p.2 = 2 at hq
    simp [G, hp, hq, blockAdjacency]
  have hCEmass : demand.real (C ×ˢ E) = μ.real C * μ.real E := by
    apply PhysicalPrimal.graphDemand_real_rectangle μ G C E hC hE
    filter_upwards with p hp hq
    change label p.1 = 2 at hp
    change label p.2 = 3 at hq
    simp [G, hp, hq, blockAdjacency]
  have htrue : ∀ᵐ z ∂θ, z.1 = 1 → test true z.2 y = 1 := by
    apply PhysicalPrimal.ae_countMeasure N η C E hC hE
    intro n
    filter_upwards [hclique n, hroot n, htight n] with v hv hb ht hc
    have h2 : PhysicalPrimal.labelCount (fun i => label (v i)) 2 = 1 := by
      simpa only [PhysicalPrimal.labelCount, PhysicalPrimal.tupleCount, C,
        mem_preimage, mem_singleton_iff] using hc
    have h1 : PhysicalPrimal.labelCount (fun i => label (v i)) 1 = 1 := by
      simpa only [PhysicalPrimal.labelCount, PhysicalPrimal.tupleCount, B,
        mem_preimage, mem_singleton_iff] using
        PhysicalPrimal.tupleCount_eq_one_of_unique B v hb
    have hex : ∃ i, label (v i) = 2 := by
      by_contra hn
      push Not at hn
      simp [PhysicalPrimal.labelCount, hn] at h2
    obtain ⟨j, hj⟩ := hex
    have hnot (i : Fin n) : label (v i) ≠ 0 := by
      intro hi
      have hij : i ≠ j := by intro he; simp [he, hj] at hi
      have h := hv i j hij
      simp [hi, hj, blockAdjacency] at h
    have h0 : PhysicalPrimal.labelCount (fun i => label (v i)) 0 = 0 := by
      simp [PhysicalPrimal.labelCount, hnot]
    have hY : Function.uncurry (CappedModel.chargeKernel V) =
        Function.uncurry (fun a b => blockCharge y (label a) (label b)) := by
      funext p
      exact (hmom p).2
    rw [hY, PhysicalPrimal.charge_uncurry_eq_tupleCharge] at ht
    have he := block_tupleCharge_eq_test y (fun i => label (v i)) h0 h1 h2
    have ht' : FiniteArity.tupleCharge (blockCharge y) (fun i => label (v i)) = 1 := ht
    rw [he] at ht'
    simpa only [PhysicalPrimal.labelCount, PhysicalPrimal.tupleCount, E,
      mem_preimage, mem_singleton_iff] using ht'
  refine ⟨⟨PhysicalPrimal.childCountMeasure θ, inferInstance, ?_, ?_, ?_, ?_⟩⟩
  · exact PhysicalPrimal.integrable_childCountMeasure θ (fun n : ℕ => (n : ℝ))
      (PhysicalPrimal.integrable_countMeasure N η C E hC hE (fun z => (z.2 : ℝ)))
  · rw [PhysicalPrimal.childCountMeasure_mass θ hbool]
    exact (PhysicalPrimal.countMeasure_first_moment N η B C E hB hC hE
      hBC hroot hcap' demand hbalance).trans hBCmass
  · rw [PhysicalPrimal.childCountMeasure_first θ hbool]
    exact (PhysicalPrimal.countMeasure_cross_moment N η C E hC hE
      hCE hcap' demand hbalance).trans hCEmass
  · exact PhysicalPrimal.ae_childCountMeasure θ (fun n => test true n y = 1) htrue
end Erdos1017.CoveredOneExterior
end
end
-- CoveredOneExteriorSmoothWGate
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CoveredOneExterior
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {d c m : ℝ}
theorem no_smoothW_one_exterior (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hepsilon : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → CappedModel.objective V - benchmark (density V) ≤
        CappedModel.objective W - benchmark (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i}))
    (y₀ : Coefficients) (hy₀ : y₀ ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y₀ (label p.1) (label p.2)) : False := by
  let a := μ.real (label ⁻¹' {0})
  let b := μ.real (label ⁻¹' {1})
  let x := μ.real (label ⁻¹' {2})
  let e := μ.real (label ⁻¹' {3})
  have hpos (i : Fin 4) : 0 < μ.real (label ⁻¹' {i}) :=
    ENNReal.toReal_pos (hpositive i).ne' (measure_ne_top _ _)
  have hb : 0 < b := hpos 1
  have hx : 0 < x := hpos 2
  have he : 0 < e := hpos 3
  have hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hmax (y : Coefficients) (hy : y ∈ feasible) : objective b x e y ≤ c - a * b := by
    have h := block_objective_le_full_optimum W hopt label hlabel
      (Eventually.of_forall (fun p => (hmom p).1)) y hy
    rwa [hW.objective_eq] at h
  have hvalue : objective b x e y₀ = c - a * b := by
    have hi := block_physicalObjective (μ := μ) label hlabel y₀
    have ho : FiniteCappedSamplingCost.physicalObjective μ
        (fun v w => blockCharge y₀ (label v) (label w)) = CappedModel.objective W := by
      unfold CappedModel.objective FiniteCappedSamplingCost.physicalObjective
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
    rw [ho, hW.objective_eq] at hi
    dsimp only at hi
    change objective b x e y₀ = c - a * b
    linarith only [hi]
  apply no_optimal_face_with_own_rows_moments hb hx he ⟨y₀, hy₀, hvalue⟩ hmax
  intro y hy
  obtain ⟨V, m', hV, hmomV, _, _⟩ := exists_active_block_fullStationaryClass W hW.full hopt
    hphysical (by rwa [hW.density_eq]) (by rwa [hW.density_eq, hW.objective_eq])
    label hlabel hpositive (blockCharge y₀) (Eventually.of_forall hmom) y hy.1
    (by simpa only [hW.objective_eq] using hy.2)
  have hV' : FullStationaryClass d c V m' := by
    rwa [hW.density_eq, hW.objective_eq] at hV
  have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → CappedModel.objective T - benchmark (density T) ≤
        CappedModel.objective V - benchmark (density V) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hV'.objective_eq, hV'.density_eq] using
      hglobal ν T hT
  obtain ⟨_, _, hell, _, _, _⟩ :=
    hV'.smoothW_contact_parameters hd hgap hepsilon hactive hglobalV
  obtain ⟨hcoords, ht, hrow, hrepeat⟩ := own_row_parameters hV' hd hgap label hlabel
    hpositive y hy.1 hmomV
  have hmoment := exists_tightMomentData_of_fullStationaryClass label hlabel y hy.1 V hV' hd hgap hmomV
  exact ⟨-m', hcoords, ht, hell.1, hrow, hmoment, hrepeat⟩
end Erdos1017.CoveredOneExterior
end
end
-- SelectedCoveredOneExteriorPartition
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredBoundaryCode (S : SelectedHighLowStructure W m) (r a : S.I) : S.I ⊕ Bool → Fin 4
  | Sum.inl u => if u = a then 0 else if u = r then 1 else 2
  | Sum.inr _ => 3
def coveredBoundaryLabel (S : SelectedHighLowStructure W m) (r a : S.I) (x : Ω) : Fin 4 :=
  S.coveredBoundaryCode r a (S.coveredLabel a x)
def coveredBoundaryIndex (S : SelectedHighLowStructure W m) (r a z : S.I) :
    Fin 4 → S.I ⊕ Bool := ![Sum.inl a, Sum.inl r, Sum.inl z, Sum.inr false]
theorem measurable_coveredBoundaryLabel (S : SelectedHighLowStructure W m) (r a : S.I) :
    Measurable (S.coveredBoundaryLabel r a) := by
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  exact (measurable_of_countable (S.coveredBoundaryCode r a)).comp (S.measurable_coveredLabel a)
theorem coveredBoundaryLabel_fibers (S : SelectedHighLowStructure W m) (r a z : S.I)
    (hra : r ≠ a) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    (S.coveredBoundaryLabel r a ⁻¹' {0}) = {x | S.ρ x = a.val} ∧
    (S.coveredBoundaryLabel r a ⁻¹' {1}) = {x | S.ρ x = r.val} ∧
    (S.coveredBoundaryLabel r a ⁻¹' {2}) = {x | S.ρ x = z.val} ∧
    (S.coveredBoundaryLabel r a ⁻¹' {3}) = S.D := by
  have hc (i : S.I ⊕ Bool) :
      (S.coveredBoundaryCode r a i = 0 ↔ i = Sum.inl a) ∧
      (S.coveredBoundaryCode r a i = 1 ↔ i = Sum.inl r) ∧
      (S.coveredBoundaryCode r a i = 2 ↔ i = Sum.inl z) ∧
      (S.coveredBoundaryCode r a i = 3 ↔ ∃ b, i = Sum.inr b) := by
    cases i with
    | inl u =>
      rcases hatoms u with rfl | rfl | rfl <;>
        simp [coveredBoundaryCode, hra, hzr, hza, Ne.symm hra, Ne.symm hzr, Ne.symm hza]
    | inr b => simp [coveredBoundaryCode]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    exact (hc (S.coveredLabel a x)).1.trans (S.coveredLabel_eq_inl_iff a a x)
  · ext x
    exact (hc (S.coveredLabel a x)).2.1.trans (S.coveredLabel_eq_inl_iff a r x)
  · ext x
    exact (hc (S.coveredLabel a x)).2.2.1.trans (S.coveredLabel_eq_inl_iff a z x)
  · ext x
    change S.coveredBoundaryCode r a (S.coveredLabel a x) = 3 ↔ x ∈ S.D
    rw [(hc (S.coveredLabel a x)).2.2.2]
    simp [S.coveredLabel_eq_inr_iff]
theorem coveredBoundaryLabel_fibers_positive (S : SelectedHighLowStructure W m) (r a z : S.I)
    (hra : r ≠ a) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z)
    (hD : 0 < μ S.D) (i : Fin 4) : 0 < μ (S.coveredBoundaryLabel r a ⁻¹' {i}) := by
  obtain ⟨h0, h1, h2, h3⟩ := S.coveredBoundaryLabel_fibers r a z hra hzr hza hatoms
  fin_cases i
  · change 0 < μ (S.coveredBoundaryLabel r a ⁻¹' {0})
    rw [h0]; exact (S.hfibers a.val a.property).2.1
  · change 0 < μ (S.coveredBoundaryLabel r a ⁻¹' {1})
    rw [h1]; exact (S.hfibers r.val r.property).2.1
  · change 0 < μ (S.coveredBoundaryLabel r a ⁻¹' {2})
    rw [h2]; exact (S.hfibers z.val z.property).2.1
  · change 0 < μ (S.coveredBoundaryLabel r a ⁻¹' {3})
    rwa [h3]
theorem coveredBoundaryIndex_code (S : SelectedHighLowStructure W m) (r a z : S.I)
    (hra : r ≠ a) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z)
    (i : S.I ⊕ Bool) (hi : i ≠ Sum.inr true) :
    S.coveredBoundaryIndex r a z (S.coveredBoundaryCode r a i) = i := by
  cases i with
  | inl u =>
    rcases hatoms u with rfl | rfl | rfl <;>
      simp [coveredBoundaryCode, coveredBoundaryIndex, hra, hzr, hza]
  | inr b => cases b <;> simp_all [coveredBoundaryCode, coveredBoundaryIndex]
theorem coveredGraph_boundaryIndex (S : SelectedHighLowStructure W m) (r a z : S.I)
    (hra : r ≠ a) (hzr : z ≠ r) (hza : z ≠ a) (i j : Fin 4) :
    S.coveredGraph r a (S.coveredBoundaryIndex r a z i) (S.coveredBoundaryIndex r a z j) =
      CoveredOneExterior.blockAdjacency i j := by
  fin_cases i <;> fin_cases j <;>
    simp [coveredGraph, coveredBoundaryIndex, CoveredOneExterior.blockAdjacency,
      hra, hzr, hza, Ne.symm hra, Ne.symm hzr, Ne.symm hza]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ae_covered_boundary_graph (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if CoveredOneExterior.blockAdjacency
        (S.coveredBoundaryLabel r a p.1) (S.coveredBoundaryLabel r a p.2) = true then 1 else 0 := by
  have hn : ∀ᵐ x ∂μ, S.coveredLabel a x ≠ Sum.inr true := by
    change ∀ᵐ x ∂μ, x ∉ (S.coveredLabel a ⁻¹' {Sum.inr true})
    rw [S.coveredLabel_fiber_true]
    apply measure_eq_zero_iff_ae_notMem.mp
    exact hR
  filter_upwards [S.ae_covered_graph r a hW hd hgap hpair hzero,
    Measure.quasiMeasurePreserving_fst.ae hn,
    Measure.quasiMeasurePreserving_snd.ae hn] with p hp h1 h2
  have he (x : Ω) (hx : S.coveredLabel a x ≠ Sum.inr true) : S.coveredLabel a x =
      S.coveredBoundaryIndex r a z (S.coveredBoundaryLabel r a x) :=
    (S.coveredBoundaryIndex_code r a z hpair.1 hzr hza hatoms _ hx).symm
  rw [he p.1 h1, he p.2 h2, S.coveredGraph_boundaryIndex r a z hpair.1 hzr hza] at hp
  exact hp
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredOneExteriorEntry
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredBoundaryCoefficient (S : SelectedHighLowStructure W m) (r a : S.I)
    (i j : Fin 4) : ℝ :=
  FiniteArity.regionPairCharge μ (chargeKernel W)
    (fun i => S.coveredBoundaryLabel r a ⁻¹' {i}) i j
def coveredBoundaryEntry (S : SelectedHighLowStructure W m) (r a : S.I) :
    CoveredOneExterior.Coefficients :=
  ![S.coveredBoundaryCoefficient r a 1 2, S.coveredBoundaryCoefficient r a 1 3,
    -S.coveredBoundaryCoefficient r a 2 3, -S.coveredBoundaryCoefficient r a 3 3]
theorem coveredBoundaryCoefficient_symm (S : SelectedHighLowStructure W m) (r a : S.I)
    (i j : Fin 4) : S.coveredBoundaryCoefficient r a i j =
      S.coveredBoundaryCoefficient r a j i := by
  unfold coveredBoundaryCoefficient FiniteArity.regionPairCharge
  rw [← integral_prod_swap (fun p : Ω × Ω => chargeKernel W p.1 p.2)]
  apply integral_congr_ae
  exact (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
    (W.moment_symm CappedColor.charge)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_covered_boundary_stationary_average
    (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if CoveredOneExterior.blockAdjacency
            (S.coveredBoundaryLabel r a p.1) (S.coveredBoundaryLabel r a p.2) = true
            then 1 else 0) ∧
        V.moment CappedColor.charge p = S.coveredBoundaryCoefficient r a
          (S.coveredBoundaryLabel r a p.1) (S.coveredBoundaryLabel r a p.2)) ∧
      (∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d)) ∧
      ∀ p, ∀ᵐ w ∂V.kernel p,
        CappedColor.charge w = conditionalCharge V p * CappedColor.adjacency w := by
  have hpos := S.coveredBoundaryLabel_fibers_positive r a z hpair.1 hzr hza hatoms
    (hE.trans_le (measure_mono sdiff_subset))
  obtain ⟨V, hfull, hdV, hcV, hmom, hrow⟩ := exists_full_conditional_average_stationary
    W hW.full m (2 * (c - m * d)) hW.stationary (S.coveredBoundaryLabel r a)
    (S.measurable_coveredBoundaryLabel r a) hpos CoveredOneExterior.blockAdjacency
    (CoveredOneExterior.block_charge_properties (S.coveredBoundaryEntry r a)).1
    (S.ae_covered_boundary_graph r a z hW hd hgap hpair hzero hR hzr hza hatoms)
  have hdU : density (averaged V) = d := (density_averaged V).trans (hdV.trans hW.density_eq)
  have hcU : objective (averaged V) = c :=
    (objective_averaged V).trans (hcV.trans hW.objective_eq)
  have hfullU : FullFeasible (averaged V) := fun n => feasible_averaged V (hfull n)
  have hphysical : ∀ p, ∀ᵐ w ∂(averaged V).kernel p,
      CappedColor.charge w = conditionalCharge (averaged V) p * CappedColor.adjacency w := by
    intro p
    rw [conditionalCharge_averaged]
    exact averaged_deterministic V p
  have hrowU (x : Ω) : (∫ y, shiftedKernel (averaged V) m x y ∂μ) = 2 * (c - m * d) := by
    convert hrow x using 1
    apply integral_congr_ae
    filter_upwards with y
    simp only [shiftedKernel, shiftedMoment_eq, charge_moment_averaged, adjacency_moment_averaged]
  have hopt : objective (averaged V) = FractionalGraph.densityLimit (density (averaged V)) := by
    rw [hdU, hcU]; exact hW.optimal
  obtain ⟨hclass, _⟩ := fullStationaryClass_of_recorded_rows (averaged V) hfullU hopt
    hphysical (hdU ▸ hd) (by rw [hdU, hcU]; exact hgap) m (2 * (c - m * d))
    (Eventually.of_forall hrowU)
  rw [hdU, hcU] at hclass
  refine ⟨averaged V, hclass, ?_, hrowU, hphysical⟩
  intro p
  exact ⟨(adjacency_moment_averaged V p).trans (hmom p).1,
    (charge_moment_averaged V p).trans (hmom p).2⟩
theorem coveredBoundaryEntry_table (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) (i j : Fin 4) :
    S.coveredBoundaryCoefficient r a i j =
      CoveredOneExterior.blockCharge (S.coveredBoundaryEntry r a) i j := by
  have hpos := S.coveredBoundaryLabel_fibers_positive r a z hpair.1 hzr hza hatoms
    (hE.trans_le (measure_mono sdiff_subset))
  obtain ⟨V, _, hmom, _⟩ :=
    S.exists_covered_boundary_stationary_average r a z hW hd hgap hpair hzero hR hE hzr hza hatoms
  have hz (u v : Fin 4) (huv : CoveredOneExterior.blockAdjacency u v = false) :
      S.coveredBoundaryCoefficient r a u v = 0 := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (hpos u).ne'
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (hpos v).ne'
    change S.coveredBoundaryLabel r a x = u at hx
    change S.coveredBoundaryLabel r a y = v at hy
    have hG := (hmom (x, y)).1
    have hY := (hmom (x, y)).2
    rw [hx, hy, huv] at hG
    simp only [Bool.false_eq_true, ↓reduceIte] at hG
    rw [hx, hy] at hY
    have hlo := neg_three_adjacency_moment_le_charge V (x, y)
    have hhi := charge_moment_le_adjacency V (x, y)
    rw [hG, hY] at hlo hhi
    linarith
  have hBA : S.coveredBoundaryCoefficient r a 1 0 = 1 := by
    obtain ⟨h0, h1, _⟩ := S.coveredBoundaryLabel_fibers r a z hpair.1 hzr hza hatoms
    let I := {x | S.ρ x = r.val}
    let A := {x | S.ρ x = a.val}
    let : IsProbabilityMeasure (cond μ I) :=
      cond_isProbabilityMeasure (S.hfibers r.val r.property).2.1.ne'
    let : IsProbabilityMeasure (cond μ A) :=
      cond_isProbabilityMeasure (S.hfibers a.val a.property).2.1.ne'
    unfold coveredBoundaryCoefficient FiniteArity.regionPairCharge
    dsimp only
    rw [h0, h1]
    have he : (fun p : Ω × Ω => chargeKernel W p.1 p.2) =ᵐ[(cond μ I).prod (cond μ A)]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le hpair.2,
        Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (S.hfibers r.val r.property).1),
        Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (S.hfibers a.val a.property).1)]
        with p hp hx hy
      exact hp hx hy
    rw [integral_congr_ae he]
    simp
  have hAB := (S.coveredBoundaryCoefficient_symm r a 0 1).trans hBA
  have hAA := hz 0 0 rfl
  have hBB := hz 1 1 rfl
  have hCC := hz 2 2 rfl
  have hAC := hz 0 2 rfl
  have hCA := hz 2 0 rfl
  have hAE := hz 0 3 rfl
  have hEA := hz 3 0 rfl
  have hCB := S.coveredBoundaryCoefficient_symm r a 2 1
  have hEB := S.coveredBoundaryCoefficient_symm r a 3 1
  have hEC := S.coveredBoundaryCoefficient_symm r a 3 2
  fin_cases i <;> fin_cases j <;>
    simp_all [CoveredOneExterior.blockCharge, coveredBoundaryEntry]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredOneExteriorCounts
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem coveredBoundaryEntry_feasible (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    S.coveredBoundaryEntry r a ∈ CoveredOneExterior.feasible := by
  let label := S.coveredBoundaryLabel r a
  let T : Fin 3 → Set Ω := fun i => label ⁻¹' {i.succ}
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hlabel := S.measurable_coveredBoundaryLabel r a
  have hpos4 := S.coveredBoundaryLabel_fibers_positive r a z hpair.1 hzr hza hatoms
    (hE.trans_le (measure_mono sdiff_subset))
  have hT (i : Fin 3) : MeasurableSet (T i) := hlabel (measurableSet_singleton i.succ)
  have hpos (i : Fin 3) : 0 < μ (T i) := hpos4 i.succ
  obtain ⟨_, hB, hC, hD⟩ := S.coveredBoundaryLabel_fibers r a z hpair.1 hzr hza hatoms
  have hroot : T 0 = {x | S.ρ x = r.val} := hB
  have hout (i : Fin 3) (hi : i ≠ 0) (x : Ω) (hx : x ∈ T i) : S.ρ x ≠ r.val := by
    fin_cases i
    · exact False.elim (hi rfl)
    · change x ∈ label ⁻¹' {2} at hx
      rw [hC] at hx
      exact fun he => hzr (Subtype.ext (hx.symm.trans he))
    · change x ∈ label ⁻¹' {3} at hx
      rw [hD] at hx
      exact S.row_ne_atom_of_mem_diffuse x hx r
  have hs := hW.strict_gap_structure hd hgap
  have heY := PhysicalRepresentative.charge_ae_eq W m hs.strict_support
  have heG := PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support
  have hg := S.ae_covered_boundary_graph r a z hW hd hgap hpair hzero hR hzr hza hatoms
  have hcoef (i j : Fin 3) : FiniteArity.regionPairCharge μ Y T i j =
      S.coveredBoundaryCoefficient r a i.succ j.succ := by
    exact integral_congr_ae
      ((cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le heY)
  have havg (i j : Fin 3) (h : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ T i → p.2 ∈ T j → 0 ≤ Y p.1 p.2) :
      0 ≤ FiniteArity.regionPairCharge μ Y T i j := by
    apply integral_nonneg_of_ae
    filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le h,
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (hT i)),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (hT j))] with p hp hi hj
    exact hp hi hj
  have hstar (j : Fin 3) (hj : j ≠ 0) :
      0 ≤ FiniteArity.regionPairCharge μ Y T 0 j := by
    apply havg
    filter_upwards [S.ae_root_charge r hW hd hgap,
      Measure.quasiMeasurePreserving_snd.ae
        (S.ae_rootChargeRow_pos_of_zero_body r hW hd hgap hzero)] with p hp ht hx hy
    rw [hroot] at hx
    exact (hp hx).trans_ge (ht (hout j hj p.2 hy)).le
  have hbody (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) :
      FiniteArity.regionPairCharge μ Y T i j ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
        (S.zero_body_ae_charge_nonpositive r hzero),
      (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le heY,
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (hT i)),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (hT j))] with p hp he hx hy
    exact he.trans_le (hp (hout i hi p.1 hx) (hout j hj p.2 hy))
  refine ⟨?_, ?_⟩
  · intro i
    have h01 := hstar 1 (by decide)
    have h02 := hstar 2 (by decide)
    have h12 := hbody 1 2 (by decide) (by decide)
    have h22 := hbody 2 2 (by decide) (by decide)
    rw [hcoef] at h01 h02 h12 h22
    fin_cases i
    · exact h01
    · exact h02
    · exact neg_nonneg.mpr h12
    · exact neg_nonneg.mpr h22
  · intro s n
    let k : Fin 3 → ℕ := ![1, if s then 1 else 0, n]
    have hclique (i j : Fin 3)
        (hij : CoveredOneExterior.blockAdjacency i.succ j.succ = true) :
        ∀ᵐ p ∂μ.prod μ, p.1 ∈ T i → p.2 ∈ T j → A p.1 p.2 = true := by
      filter_upwards [hg, heG] with p hp he hx hy
      change label p.1 = i.succ at hx
      change label p.2 = j.succ at hy
      change W.moment CappedColor.adjacency p =
        (if CoveredOneExterior.blockAdjacency (label p.1) (label p.2) = true then 1 else 0) at hp
      rw [hx, hy, hij] at hp
      cases ha : A p.1 p.2 <;> simp_all [A]
    have ht := FiniteArity.conditional_multiplicity_average_le_one T hT hpos A Y
      (PhysicalRepresentative.measurable_charge W m) 3 (PhysicalRepresentative.charge_bound W m)
      k (PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic _)
      (fun i hi => by
        fin_cases i
        · simp [k] at hi
        · cases s <;> simp [k] at hi
        · exact hclique 2 2 rfl)
      (fun i j hij _ _ => by
        apply hclique
        fin_cases i <;> fin_cases j <;> simp_all [CoveredOneExterior.blockAdjacency])
    change FiniteArity.multiplicityCharge (FiniteArity.regionPairCharge μ Y T) k ≤ 1 at ht
    have he : (FiniteArity.regionPairCharge μ Y T) =
        fun i j => S.coveredBoundaryCoefficient r a i.succ j.succ :=
      funext (fun i => funext (hcoef i))
    rw [he] at ht
    simp_rw [S.coveredBoundaryEntry_table r a z hW hd hgap hpair hzero hR hE hzr hza hatoms] at ht
    cases s <;>
      simp [FiniteArity.multiplicityCharge, k, Fin.sum_univ_three,
        CoveredOneExterior.blockCharge, CoveredOneExterior.test, CoveredOneExterior.constant,
        CoveredOneExterior.slope] at ht ⊢ <;> nlinarith only [ht]
theorem exists_covered_one_exterior_entry (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    S.coveredBoundaryEntry r a ∈ CoveredOneExterior.feasible ∧
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if CoveredOneExterior.blockAdjacency
            (S.coveredBoundaryLabel r a p.1) (S.coveredBoundaryLabel r a p.2) = true
            then 1 else 0) ∧
        V.moment CappedColor.charge p = CoveredOneExterior.blockCharge
          (S.coveredBoundaryEntry r a)
          (S.coveredBoundaryLabel r a p.1) (S.coveredBoundaryLabel r a p.2)) ∧
      (∀ p, ∀ᵐ w ∂V.kernel p,
        CappedColor.charge w = conditionalCharge V p * CappedColor.adjacency w) ∧
      ∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d) := by
  obtain ⟨V, hV, hmom, hrow, hphysical⟩ :=
    S.exists_covered_boundary_stationary_average r a z hW hd hgap hpair hzero hR hE hzr hza hatoms
  refine ⟨S.coveredBoundaryEntry_feasible r a z hW hd hgap hpair hzero hR hE hzr hza hatoms,
    V, hV, ?_, hphysical, hrow⟩
  intro p
  exact ⟨(hmom p).1, (hmom p).2.trans
    (S.coveredBoundaryEntry_table r a z hW hd hgap hpair hzero hR hE hzr hza hatoms _ _)⟩
theorem covered_one_exterior_objective (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    μ.real {v | S.ρ v = a.val} * μ.real {v | S.ρ v = r.val} +
      CoveredOneExterior.objective (μ.real {v | S.ρ v = r.val})
        (μ.real {v | S.ρ v = z.val}) (μ.real S.D) (S.coveredBoundaryEntry r a) = c := by
  obtain ⟨_, V, hV, hmom, _⟩ :=
    S.exists_covered_one_exterior_entry r a z hW hd hgap hpair hzero hR hE hzr hza hatoms
  have hi := CoveredOneExterior.block_physicalObjective (μ := μ)
    (S.coveredBoundaryLabel r a) (S.measurable_coveredBoundaryLabel r a)
    (S.coveredBoundaryEntry r a)
  obtain ⟨h0, h1, h2, h3⟩ := S.coveredBoundaryLabel_fibers r a z hpair.1 hzr hza hatoms
  dsimp only at hi
  rw [h0, h1, h2, h3] at hi
  rw [← hi, ← hV.objective_eq]
  change (∫ p : Ω × Ω, CoveredOneExterior.blockCharge (S.coveredBoundaryEntry r a)
      (S.coveredBoundaryLabel r a p.1) (S.coveredBoundaryLabel r a p.2) ∂μ.prod μ) / 2 =
    (∫ p, V.moment CappedColor.charge p ∂μ.prod μ) / 2
  congr 1
  exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWOneExterior
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_zero_body_one_exterior
    (S : SelectedHighLowStructure W m) (r a z : S.I)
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
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) : False := by
  obtain ⟨hy, V, hV, hmom, hphysical, _⟩ :=
    S.exists_covered_one_exterior_entry r a z hW hd hgap hpair hzero hR hE hzr hza hatoms
  have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → objective T - benchmark (density T) ≤
        objective V - benchmark (density V) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hV.objective_eq, hV.density_eq] using
      hglobal ν T hT
  have hD : 0 < μ S.D := hE.trans_le (measure_mono sdiff_subset)
  exact CoveredOneExterior.no_smoothW_one_exterior hV hd hgap he hactive hglobalV hphysical
    (S.coveredBoundaryLabel r a) (S.measurable_coveredBoundaryLabel r a)
    (S.coveredBoundaryLabel_fibers_positive r a z hpair.1 hzr hza hatoms hD)
    (S.coveredBoundaryEntry r a) hy hmom
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredTwoExteriorBlockMoments
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Erdos1017.CoveredTwoExterior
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
    let e := μ.real (label ⁻¹' {4})
    FiniteCappedSamplingCost.physicalDensity μ
      (fun x y => blockAdjacency (label x) (label y)) =
        (1 - a ^ 2 - b ^ 2 - u1 ^ 2 - u2 ^ 2 - 2 * a * (u1 + u2 + e)) / 2 := by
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
          TwoHeadVertexComparison.objective (μ.real (label ⁻¹' {1}))
            (μ.real (label ⁻¹' {2})) (μ.real (label ⁻¹' {3})) (μ.real (label ⁻¹' {4})) x := by
  change (∫ p : Ω × Ω, blockCharge x (label p.1) (label p.2) ∂μ.prod μ) / 2 = _
  rw [integral_label_pairs label hlabel, TwoHeadVertexComparison.objective_apply]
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
end Erdos1017.CoveredTwoExterior
end
end
-- SelectedCoveredTwoExteriorChargeBox
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CoveredTwoExterior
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
    TwoHeadVertexComparison.objective (μ.real (label ⁻¹' {1})) (μ.real (label ⁻¹' {2}))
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
    (hcost : TwoHeadVertexComparison.objective (μ.real (label ⁻¹' {1})) (μ.real (label ⁻¹' {2}))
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
    (hcost : TwoHeadVertexComparison.objective (μ.real (label ⁻¹' {1})) (μ.real (label ⁻¹' {2}))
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
end Erdos1017.CoveredTwoExterior
end
end
-- CoveredTwoExteriorRepeatObstruction
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CoveredTwoExterior
open VertexClassification
private theorem repeat_at_star_le_one (y : Coefficients) (hy : y ∈ feasible)
    (r b n : ℕ) (hb : b ≤ 1) :
    Repeat.oneSidedCharge (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6)
      (y 0) r b n ≤ 1 := by
  by_cases hr : r = 0
  · subst r
    simpa [Repeat.oneSidedCharge, Repeat.pairs] using
      VertexRepeat.original_boolean_feasibility y hy 0 b n (by norm_num) hb
  · have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
    have ht := mul_nonneg (hy.1 0) (TightCounts.gap_nonneg 1 r)
    norm_num only [Nat.cast_one] at ht
    have hc := mul_nonneg (mul_nonneg (hy.1 3) (Nat.cast_nonneg b))
      (by linarith : 0 ≤ (r : ℝ) - 1)
    have hd := mul_nonneg (mul_nonneg (hy.1 4) (Nat.cast_nonneg n))
      (by linarith : 0 ≤ (r : ℝ) - 1)
    have h := VertexRepeat.original_boolean_feasibility y hy 1 b n (by norm_num) hb
    unfold Repeat.oneSidedCharge Repeat.pairs at h ⊢
    norm_num only [Nat.cast_one, one_mul, mul_one, sub_self, mul_zero, zero_div,
      sub_zero] at h
    nlinarith only [h, ht, hc, hd]
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
private theorem first_repeat_penalty_gt_own_multiplier {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 5) (hlabel : Measurable label) (hC : 0 < μ (label ⁻¹' {2}))
    (y : Coefficients) (hy : y ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    ∀ D : ℝ, (∀ r b n : ℕ, b ≤ 1 →
      Repeat.oneSidedCharge (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) D r b n ≤ 1) →
        -m < D := by
  intro D hfull
  by_contra hnot
  have hD : D ≤ -m := le_of_not_gt hnot
  have hs := hW.strict_gap_structure hd hgap
  have hell : 0 ≤ -m := (neg_pos.mpr hs.multiplier_neg).le
  have hneutral (r b n : ℕ) (hb : b ≤ 1) :
      Repeat.oneSidedCharge (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6)
        (-m) r b n ≤ 1 := by
    have hgap := mul_nonneg (sub_nonneg.mpr hD) (TightCounts.gap_nonneg 0 r)
    have h := hfull r b n hb
    unfold Repeat.oneSidedCharge Repeat.pairs at h ⊢
    norm_num only [Nat.cast_zero, sub_zero] at hgap
    nlinarith only [h, hgap]
  let C := label ⁻¹' {2}
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hCmeas : MeasurableSet C := hlabel (measurableSet_singleton 2)
  have hrep : ∀ᵐ p ∂μ.prod μ,
      A p.1 p.2 = blockAdjacency (label p.1) (label p.2) ∧
      Y p.1 p.2 = blockCharge y (label p.1) (label p.2) := by
    filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p ha hy
    have he := ha.symm.trans (hmom p).1
    change (if A p.1 p.2 = true then (1 : ℝ) else 0) =
      (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) at he
    constructor
    · cases hA : A p.1 p.2 <;>
        cases hG : blockAdjacency (label p.1) (label p.2) <;> simp_all
    · exact hy.trans (hmom p).2
  have hcompleted : ∀ᵐ p ∂μ.prod μ,
      FiniteArity.completeAdjacency A C p.1 p.2 =
        repeatedAdjacency 2 (label p.1) (label p.2) ∧
      FiniteArity.completeCharge A Y C (-m) p.1 p.2 =
        repeatedCharge y 2 (-m) (label p.1) (label p.2) := by
    filter_upwards [hrep] with p hp
    by_cases hCC : label p.1 = 2 ∧ label p.2 = 2
    · obtain ⟨hx, hz⟩ := hCC
      simp [FiniteArity.completeAdjacency, FiniteArity.completeCharge, C,
        repeatedAdjacency, repeatedCharge, hp.1, hx, hz, blockAdjacency]
    · have hmissing : ¬(label p.1 = 2 ∧ label p.2 = 2 ∧
          blockAdjacency (label p.1) (label p.2) = false) :=
        fun h => hCC ⟨h.1, h.2.1⟩
      simp [FiniteArity.completeAdjacency, FiniteArity.completeCharge, C,
        repeatedAdjacency, repeatedCharge, hp.1, hp.2, hCC, hmissing]
  have hcap (n : ℕ) : FiniteArity.FeasibleOrder μ
      (FiniteArity.completeAdjacency A C) (FiniteArity.completeCharge A Y C (-m)) n := by
    have hpairs := FiniteArity.ae_all_pairs μ n _ hcompleted
    filter_upwards [hpairs] with v hp hc
    have hc' : FiniteArity.TupleClique (repeatedAdjacency 2) (fun i => label (v i)) := by
      intro i j hij
      rw [← (hp i j hij).1]
      exact hc i j hij
    have ht := repeated_tupleCharge_le_one y hy (-m) hell hneutral (fun i => label (v i)) hc'
    have heq : FiniteArity.tupleCharge (FiniteArity.completeCharge A Y C (-m)) v =
        FiniteArity.tupleCharge (repeatedCharge y 2 (-m)) (fun i => label (v i)) := by
      unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · simp only [hij, ite_true]
      · simp only [hij, ite_false, (hp i j hij).2]
    rw [heq]
    exact ht
  obtain ⟨u, hL, hQ⟩ := hW.exists_transverse_positive_direction hd hgap
  have hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hzero := ZeroCompletion.missingMass_eq_zero_of_full_optimum W hopt m
    (2 * (c - m * d)) hW.multiplier_mem hs.strict_support hW.stationary u hL hQ C hCmeas
    (fun n _ => hcap n)
  have hfill := ZeroCompletion.ae_complete_of_missingMass_eq_zero W m C hCmeas
    hs.strict_support hzero
  obtain ⟨z, hz, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hC.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hfill))
  obtain ⟨w, hw, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hC.ne'
    (ae_restrict_of_ae hrow)
  have h₁ := hp hz hw
  have h₀ : W.moment CappedColor.adjacency (z, w) = 0 := by
    have hz' : label z = 2 := hz
    have hw' : label w = 2 := hw
    simpa [hz', hw', blockAdjacency] using (hmom (z, w)).1
  change W.moment CappedColor.adjacency (z, w) = 1 at h₁
  linarith
theorem repeat_penalties_gt_own_multiplier {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (hx : x ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) :
    ∀ y : Coefficients, (y = x ∨ y = VertexRepeat.swap x) → ∀ D : ℝ,
      (∀ r b n : ℕ, b ≤ 1 →
        Repeat.oneSidedCharge (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) D r b n ≤ 1) →
          -m < D := by
  intro y hy
  rcases hy with hy | hy
  · subst y
    exact first_repeat_penalty_gt_own_multiplier hW hd hgap label hlabel
      (hpositive 2) x hx hmom
  · subst y
    let label' := fun z => swapLabel (label z)
    have hlabel' : Measurable label' := (measurable_of_countable swapLabel).comp hlabel
    have hCeq : label' ⁻¹' {2} = label ⁻¹' {3} := by
      ext z
      change swapLabel (label z) = 2 ↔ label z = 3
      generalize label z = i
      fin_cases i <;> decide
    have hC : 0 < μ (label' ⁻¹' {2}) := hCeq ▸ hpositive 3
    have hmom' : ∀ p : Ω × Ω,
        W.moment CappedColor.adjacency p =
          (if blockAdjacency (label' p.1) (label' p.2) = true then 1 else 0) ∧
        W.moment CappedColor.charge p =
          blockCharge (VertexRepeat.swap x) (label' p.1) (label' p.2) := by
      intro p
      constructor
      · simpa only [label', (block_swap x (label p.1) (label p.2)).1] using (hmom p).1
      · exact (hmom p).2.trans (block_swap x (label p.1) (label p.2)).2.symm
    exact first_repeat_penalty_gt_own_multiplier hW hd hgap label' hlabel' hC
      (VertexRepeat.swap x) (VertexRepeat.swap_feasible x hx) hmom'
theorem stars_gt_own_multiplier {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (hx : x ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) :
    -m < x 0 ∧ -m < x 1 := by
  have h := repeat_penalties_gt_own_multiplier hW hd hgap label hlabel hpositive x hx hmom
  refine ⟨h x (Or.inl rfl) (x 0) (repeat_at_star_le_one x hx), ?_⟩
  have hs := h (VertexRepeat.swap x) (Or.inr rfl) ((VertexRepeat.swap x) 0)
    (repeat_at_star_le_one (VertexRepeat.swap x) (VertexRepeat.swap_feasible x hx))
  simpa [VertexRepeat.swap] using hs
theorem no_affordable_repeat {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (hx : x ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) :
    ¬(VertexRepeat.HasRepeat x ∨ VertexRepeat.HasRepeat (VertexRepeat.swap x)) := by
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  obtain ⟨z, hz, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hpositive 2).ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hs))
  obtain ⟨w, hw, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hpositive 3).ne'
    (ae_restrict_of_ae hrow)
  have hz' : label z = 2 := hz
  have hw' : label w = 3 := hw
  have hadj : W.moment CappedColor.adjacency (z, w) = 1 := by
    simpa [hz', hw', blockAdjacency] using (hmom (z, w)).1
  have hcharge : W.moment CappedColor.charge (z, w) = -x 3 := by
    simpa [hz', hw', blockCharge] using (hmom (z, w)).2
  have hshift : 0 < shiftedMoment W m (z, w) := by
    by_contra h
    simp [hadj, h] at hp
  have hcross : x 3 < -m := by
    rw [shiftedMoment_eq, hadj, hcharge] at hshift
    linarith
  have hbound := repeat_penalties_gt_own_multiplier hW hd hgap label hlabel hpositive x hx hmom
  rintro (⟨D, _, hD, hfull⟩ | ⟨D, _, hD, hfull⟩)
  · have hlt := hbound x (Or.inl rfl) D hfull
    linarith
  · have hlt := hbound (VertexRepeat.swap x) (Or.inr rfl) D hfull
    have hD' : D ≤ x 3 := by simpa [VertexRepeat.swap] using hD
    linarith
end Erdos1017.CoveredTwoExterior
end
end
-- FullCoveredTwoExteriorCopy
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical BigOperators
namespace Erdos1017.CoveredTwoExterior
private theorem integral_labels_local2 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (label : Ω → Fin 5) (hlabel : Measurable label) (f : Fin 5 → ℝ) :
    (∫ z, f (label z) ∂μ) = ∑ i, μ.real (label ⁻¹' {i}) * f i := by
  have he : (fun z => f (label z)) =
      fun z => ∑ i, (label ⁻¹' {i}).indicator (fun _ => f i) z := by
    funext z
    simp [Set.indicator_apply]
  rw [he, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hlabel (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hlabel (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
private theorem own_row_sum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : CappedModel.Model Ω μ}
    {d c m : ℝ} (hW : CappedModel.FullStationaryClass d c W m)
    (x : VertexClassification.Coefficients) (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpos : ∀ i, 0 < μ (label ⁻¹' {i}))
    (hA : ∀ z w, CappedModel.adjacencyKernel W z w =
      if blockAdjacency (label z) (label w) = true then 1 else 0)
    (hY : ∀ z w, CappedModel.chargeKernel W z w = blockCharge x (label z) (label w))
    (i : Fin 5) :
    (∑ j, μ.real (label ⁻¹' {j}) *
      (blockCharge x i j - m * (if blockAdjacency i j = true then 1 else 0))) =
        2 * (c - m * d) := by
  obtain ⟨z, hz, hflat⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hpos i).ne'
    (ae_restrict_of_ae hW.stationary)
  have he : (∫ w, CappedModel.shiftedKernel W m z w ∂μ) =
      ∫ w, blockCharge x i (label w) -
        m * (if blockAdjacency i (label w) = true then 1 else 0) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun w => by
      change CappedModel.shiftedMoment W m (z, w) = _
      rw [CappedModel.shiftedMoment_eq]
      change CappedModel.chargeKernel W z w - m * CappedModel.adjacencyKernel W z w = _
      rw [hY, hA, show label z = i from hz])
  rw [he, integral_labels_local2 (μ := μ) label hlabel (fun j => blockCharge x i j -
    m * (if blockAdjacency i j = true then 1 else 0))] at hflat
  exact hflat
private theorem own_copy_row_bound {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    {W : CappedModel.Model Ω μ} {d c m : ℝ}
    (hW : CappedModel.FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (x : VertexClassification.Coefficients) (hx : x ∈ VertexClassification.feasible)
    (label : Ω → Fin 5) (hlabel : Measurable label) (hpos : ∀ i, 0 < μ (label ⁻¹' {i}))
    (hA : ∀ z w, CappedModel.adjacencyKernel W z w =
      if blockAdjacency (label z) (label w) = true then 1 else 0)
    (hY : ∀ z w, CappedModel.chargeKernel W z w = blockCharge x (label z) (label w))
    (i j : Fin 5) (hi : i ≠ 1) (hj : j ≠ 1) (hij : blockAdjacency i j = true) :
    (∫ z, IndependentAtomCopy.rowCharge blockAdjacency (blockCharge x) {1}
      i j (label z) ∂μ) -
        m * (∫ z, IndependentAtomCopy.rowAdjacency blockAdjacency i j (label z) ∂μ) ≤
          2 * (c - m * d) := by
  let I := label ⁻¹' {(1 : Fin 5)}
  let G := CappedModel.PhysicalRepresentative.adjacency W m
  let Y := CappedModel.PhysicalRepresentative.charge W m
  have hI : MeasurableSet I := hlabel (measurableSet_singleton 1)
  have hind : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I →
      CappedModel.adjacencyKernel W p.1 p.2 = 0 := by
    exact Eventually.of_forall (fun p hp hq => by
      rw [hA]
      simp [I] at hp hq
      simp [hp, hq, blockAdjacency])
  have hsign (a b : Fin 5) (ha : a ≠ 1) (hb : b ≠ 1) : blockCharge x a b ≤ 0 := by
    fin_cases a <;> fin_cases b <;> simp_all [blockCharge]
    all_goals linarith [hx.1 3, hx.1 4, hx.1 5, hx.1 6]
  have hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ I → p.2 ∉ I →
      CappedModel.chargeKernel W p.1 p.2 ≤ 0 := by
    exact Eventually.of_forall (fun p hp hq => by
      rw [hY]
      exact hsign _ _ hp hq)
  have hcopy := hW.ae_covered_copy_shifted_row_le_stationary hd hgap I hI hind hbody
  have hstructure := hW.strict_gap_structure hd hgap
  have hG : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = blockAdjacency (label p.1) (label p.2) := by
    filter_upwards [CappedModel.PhysicalRepresentative.adjacency_moment_ae_eq W m
      hstructure.strict_support] with p hp
    have he := hp.symm.trans (hA p.1 p.2)
    change (if G p.1 p.2 = true then (1 : ℝ) else 0) =
      (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) at he
    cases hg : G p.1 p.2 <;> cases hb : blockAdjacency (label p.1) (label p.2) <;> simp_all
  have hcharge : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = blockCharge x (label p.1) (label p.2) := by
    filter_upwards [CappedModel.PhysicalRepresentative.charge_ae_eq W m
      hstructure.strict_support] with p hp
    exact hp.trans (hY p.1 p.2)
  have hrows := Measure.ae_ae_of_ae_prod (hG.and hcharge)
  have hall : ∀ᵐ p ∂μ.prod μ, label p.1 = i → label p.2 = j →
      (∫ z, IndependentAtomCopy.rowCharge blockAdjacency (blockCharge x) {1}
        i j (label z) ∂μ) -
          m * (∫ z, IndependentAtomCopy.rowAdjacency blockAdjacency i j (label z) ∂μ) ≤
            2 * (c - m * d) := by
    filter_upwards [hcopy, hG, hcharge, Measure.quasiMeasurePreserving_fst.ae hrows,
      Measure.quasiMeasurePreserving_snd.ae hrows] with p hp hg hy hpx hpy hpi hpj
    have htrue : G p.1 p.2 = true := by simpa [hpi, hpj, hij] using hg
    have hbound := hp (by simpa [I, hpi] using hi) (by simpa [I, hpj] using hj) htrue
    have hyrow : IndependentAtomCopy.rowCharge G Y I p.1 p.2 =ᵐ[μ]
        fun z => IndependentAtomCopy.rowCharge blockAdjacency (blockCharge x) {1}
          i j (label z) := by
      filter_upwards [hpx, hpy] with z hz hw
      simp only [IndependentAtomCopy.rowCharge, hz.1, hw.1, hz.2, hw.2, hy, hpi, hpj]
      simp [I, Set.indicator_apply]
    have harow : IndependentAtomCopy.rowAdjacency G p.1 p.2 =ᵐ[μ]
        fun z => IndependentAtomCopy.rowAdjacency blockAdjacency i j (label z) := by
      filter_upwards [hpx, hpy] with z hz hw
      simp only [IndependentAtomCopy.rowAdjacency, hz.1, hw.1, hpi, hpj]
    rw [integral_congr_ae hyrow, integral_congr_ae harow] at hbound
    exact hbound
  have hrect : 0 < (μ.prod μ) ((label ⁻¹' {i}) ×ˢ (label ⁻¹' {j})) := by
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (hpos i).ne' (hpos j).ne')
  obtain ⟨p, hp, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hrect.ne'
    (ae_restrict_of_ae hall)
  exact he hp.1 hp.2
end Erdos1017.CoveredTwoExterior
namespace Erdos1017.CappedModel
open CoveredTwoExterior
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.coveredTwoExterior_own_rows
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (x : VertexClassification.Coefficients) (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpos : ∀ i, 0 < μ (label ⁻¹' {i}))
    (hA : ∀ z w, adjacencyKernel W z w =
      if blockAdjacency (label z) (label w) = true then 1 else 0)
    (hY : ∀ z w, chargeKernel W z w = blockCharge x (label z) (label w)) :
    let a := μ.real (label ⁻¹' {0})
    let b := μ.real (label ⁻¹' {1})
    let c1 := μ.real (label ⁻¹' {2})
    let c2 := μ.real (label ⁻¹' {3})
    let e := μ.real (label ⁻¹' {4})
    let ν := 2 * (c - m * d)
    let γ := ν + m - m * a
    ν = (1 - m) * b ∧
      ν = a + c1 * x 0 + c2 * x 1 + e * x 2 - m * (1 - b) ∧
      ν = b * x 0 - c2 * x 3 - e * x 4 - m * (1 - a - c1) ∧
      ν = b * x 1 - c1 * x 3 - e * x 5 - m * (1 - a - c2) ∧
      γ = b * x 2 - c1 * x 4 - c2 * x 5 - e * x 6 ∧ 0 < γ := by
  have hrows := CoveredTwoExterior.own_row_sum hW x label hlabel hpos hA hY
  have hmass : μ.real (label ⁻¹' {0}) + μ.real (label ⁻¹' {1}) +
      μ.real (label ⁻¹' {2}) + μ.real (label ⁻¹' {3}) + μ.real (label ⁻¹' {4}) = 1 := by
    have h := CoveredTwoExterior.integral_labels (μ := μ) label hlabel (fun _ => (1 : ℝ))
    simpa [Fin.sum_univ_succ, add_assoc] using h.symm
  have hmassm := congrArg (fun z : ℝ => m * z) hmass
  have h0 := hrows 0
  have h1 := hrows 1
  have h2 := hrows 2
  have h3 := hrows 3
  have h4 := hrows 4
  simp [blockCharge, blockAdjacency, Fin.sum_univ_succ] at h0 h1 h2 h3 h4
  have hs := hW.strict_gap_structure hd hgap
  have hγ : 0 < 2 * (c - m * d) + m - m * μ.real (label ⁻¹' {0}) := by
    have hm := mul_nonpos_of_nonpos_of_nonneg hs.multiplier_neg.le
      (measureReal_nonneg (μ := μ) (s := label ⁻¹' {0}))
    linarith [hs.gamma_pos]
  exact ⟨by nlinarith only [h0], by nlinarith only [h1, hmassm],
    by nlinarith only [h2, hmassm], by nlinarith only [h3, hmassm],
    by nlinarith only [h4, hmassm], hγ⟩
theorem FullStationaryClass.coveredTwoExterior_copy_margins
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (x : VertexClassification.Coefficients) (hx : x ∈ VertexClassification.feasible)
    (label : Ω → Fin 5) (hlabel : Measurable label) (hpos : ∀ i, 0 < μ (label ⁻¹' {i}))
    (hA : ∀ z w, adjacencyKernel W z w =
      if blockAdjacency (label z) (label w) = true then 1 else 0)
    (hY : ∀ z w, chargeKernel W z w = blockCharge x (label z) (label w)) :
    let a := μ.real (label ⁻¹' {0})
    let b := μ.real (label ⁻¹' {1})
    let c1 := μ.real (label ⁻¹' {2})
    let c2 := μ.real (label ⁻¹' {3})
    let γ := 2 * (c - m * d) + m - m * a
    0 < γ ∧ γ ≤ (b - c1) * x 4 ∧ γ ≤ (b - c2) * x 5 ∧ γ ≤ b * x 6 := by
  obtain ⟨_, _, hC1, hC2, hE, hγ⟩ :=
    hW.coveredTwoExterior_own_rows hd hgap x label hlabel hpos hA hY
  have hfirst := CoveredTwoExterior.own_copy_row_bound hW hd hgap x hx label hlabel hpos
    hA hY 2 4 (by decide) (by decide) (by rfl)
  have hsecond := CoveredTwoExterior.own_copy_row_bound hW hd hgap x hx label hlabel hpos
    hA hY 3 4 (by decide) (by decide) (by rfl)
  have hthird := CoveredTwoExterior.own_copy_row_bound hW hd hgap x hx label hlabel hpos
    hA hY 4 4 (by decide) (by decide) (by rfl)
  rw [CoveredTwoExterior.integral_labels (μ := μ) label hlabel
    (IndependentAtomCopy.rowCharge blockAdjacency (blockCharge x) {1} 2 4),
    CoveredTwoExterior.integral_labels (μ := μ) label hlabel
      (IndependentAtomCopy.rowAdjacency blockAdjacency 2 4)] at hfirst
  rw [CoveredTwoExterior.integral_labels (μ := μ) label hlabel
    (IndependentAtomCopy.rowCharge blockAdjacency (blockCharge x) {1} 3 4),
    CoveredTwoExterior.integral_labels (μ := μ) label hlabel
      (IndependentAtomCopy.rowAdjacency blockAdjacency 3 4)] at hsecond
  rw [CoveredTwoExterior.integral_labels (μ := μ) label hlabel
    (IndependentAtomCopy.rowCharge blockAdjacency (blockCharge x) {1} 4 4),
    CoveredTwoExterior.integral_labels (μ := μ) label hlabel
      (IndependentAtomCopy.rowAdjacency blockAdjacency 4 4)] at hthird
  simp [IndependentAtomCopy.rowCharge, IndependentAtomCopy.rowAdjacency,
    blockCharge, blockAdjacency, Fin.sum_univ_succ] at hfirst hsecond hthird
  have hmass : μ.real (label ⁻¹' {0}) + μ.real (label ⁻¹' {1}) +
      μ.real (label ⁻¹' {2}) + μ.real (label ⁻¹' {3}) + μ.real (label ⁻¹' {4}) = 1 := by
    have h := CoveredTwoExterior.integral_labels (μ := μ) label hlabel (fun _ => (1 : ℝ))
    simpa [Fin.sum_univ_succ, add_assoc] using h.symm
  have hmassm := congrArg (fun z : ℝ => m * z) hmass
  exact ⟨hγ, by nlinarith only [hfirst, hC1, hE, hmassm],
    by nlinarith only [hsecond, hC2, hE, hmassm],
    by nlinarith only [hthird, hE, hmassm]⟩
end Erdos1017.CappedModel
end
end
-- CoveredTwoExteriorSmoothWGate
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CoveredTwoExterior
open CappedModel VertexClassification
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m : ℝ}
theorem no_smoothW_five_region (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hepsilon : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → CappedModel.objective V - benchmark (density V) ≤
        CappedModel.objective W - benchmark (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i}))
    (x₀ : Coefficients) (hx₀ : x₀ ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x₀ (label p.1) (label p.2)) : False := by
  let a := μ.real (label ⁻¹' {0})
  let b := μ.real (label ⁻¹' {1})
  let c1 := μ.real (label ⁻¹' {2})
  let c2 := μ.real (label ⁻¹' {3})
  let e := μ.real (label ⁻¹' {4})
  have hpos (i : Fin 5) : 0 < μ.real (label ⁻¹' {i}) :=
    ENNReal.toReal_pos (hpositive i).ne' (measure_ne_top _ _)
  have hb : 0 < b := hpos 1
  have hc1 : 0 < c1 := hpos 2
  have hc2 : 0 < c2 := hpos 3
  have he : 0 < e := hpos 4
  have hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hmax (x : Coefficients) (hx : x ∈ feasible) :
      TwoHeadVertexComparison.objective b c1 c2 e x ≤ c - a * b := by
    have h := block_objective_le_full_optimum W hopt label hlabel
      (Eventually.of_forall (fun p => (hmom p).1)) x hx
    rwa [hW.objective_eq] at h
  have hvalue : TwoHeadVertexComparison.objective b c1 c2 e x₀ = c - a * b := by
    have hi := block_physicalObjective (μ := μ) label hlabel x₀
    have ho : FiniteCappedSamplingCost.physicalObjective μ
        (fun v w => blockCharge x₀ (label v) (label w)) = CappedModel.objective W := by
      unfold CappedModel.objective FiniteCappedSamplingCost.physicalObjective
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
    rw [ho, hW.objective_eq] at hi
    change TwoHeadVertexComparison.objective b c1 c2 e x₀ = c - a * b
    linarith only [hi]
  apply TwoHeadVertexComparison.no_optimal_face_with_strict_repeat hb hc1 hc2 he
    ⟨x₀, hx₀, hvalue⟩ hmax
  · intro x hx
    obtain ⟨V, m', hV, hmomV, _, _⟩ := exists_active_block_fullStationaryClass W hW.full hopt
      hphysical (by rwa [hW.density_eq]) (by rwa [hW.density_eq, hW.objective_eq])
      label hlabel hpositive (blockCharge x₀) (Eventually.of_forall hmom) x hx.1
      (by simpa only [hW.objective_eq] using hx.2)
    have hV' : FullStationaryClass d c V m' := by
      rwa [hW.density_eq, hW.objective_eq] at hV
    have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
        FullFeasible T → CappedModel.objective T - benchmark (density T) ≤
          CappedModel.objective V - benchmark (density V) := by
      intro ν _ T hT
      simpa only [hW.objective_eq, hW.density_eq, hV'.objective_eq, hV'.density_eq] using
        hglobal ν T hT
    obtain ⟨_, _, hell, _, _, _⟩ :=
      hV'.smoothW_contact_parameters hd hgap hepsilon hactive hglobalV
    have hA (z w : Ω) : adjacencyKernel V z w =
        if blockAdjacency (label z) (label w) = true then 1 else 0 := (hmomV (z, w)).1
    have hY (z w : Ω) : chargeKernel V z w = blockCharge x (label z) (label w) :=
      (hmomV (z, w)).2
    obtain ⟨_, _, _, _, hrow, _⟩ :=
      hV'.coveredTwoExterior_own_rows hd hgap x label hlabel hpositive hA hY
    obtain ⟨hgamma, hc1, hc2, hq⟩ :=
      hV'.coveredTwoExterior_copy_margins hd hgap x hx.1 label hlabel hpositive hA hY
    have hstars := stars_gt_own_multiplier hV' hd hgap label hlabel hpositive x hx.1 hmomV
    exact ⟨-m', 2 * (c - m' * d) + m' - m' * a, hell.1, hgamma,
      hstars.1.le, hstars.2.le, hc1, hc2, hq, hrow⟩
  · intro x hx y hy D hD hfull
    obtain ⟨V, m', hV, hmomV, _, _⟩ := exists_active_block_fullStationaryClass W hW.full hopt
      hphysical (by rwa [hW.density_eq]) (by rwa [hW.density_eq, hW.objective_eq])
      label hlabel hpositive (blockCharge x₀) (Eventually.of_forall hmom) x hx.1
      (by simpa only [hW.objective_eq] using hx.2)
    have hV' : FullStationaryClass d c V m' := by
      rwa [hW.density_eq, hW.objective_eq] at hV
    have hnot := no_affordable_repeat hV' hd hgap label hlabel hpositive x hx.1 hmomV
    by_contra hbound
    have hbound : D ≤ x 3 := le_of_not_gt hbound
    rcases hy with hy | hy
    · subst y
      exact hnot (Or.inl ⟨D, hD, hbound, hfull⟩)
    · subst y
      exact hnot (Or.inr ⟨D, hD, by simpa [VertexRepeat.swap] using hbound, hfull⟩)
end Erdos1017.CoveredTwoExterior
end
end
-- SelectedCoveredTwoExteriorCounts
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem coveredTwoBoundaryEntry_feasible (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    S.coveredTwoBoundaryEntry r a z1 ∈ VertexClassification.feasible := by
  let label := S.coveredTwoBoundaryLabel r a z1
  let T : Fin 4 → Set Ω := fun i => label ⁻¹' {i.succ}
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hlabel := S.measurable_coveredTwoBoundaryLabel r a z1
  have hpos5 :=
    S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms
      (hE.trans_le (measure_mono sdiff_subset))
  have hT (i : Fin 4) : MeasurableSet (T i) := hlabel (measurableSet_singleton i.succ)
  have hpos (i : Fin 4) : 0 < μ (T i) := hpos5 i.succ
  obtain ⟨_, hB, hC1, hC2, hD⟩ :=
    S.coveredTwoBoundaryLabel_fibers r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms
  have hroot : T 0 = {x | S.ρ x = r.val} := hB
  have hout (i : Fin 4) (hi : i ≠ 0) (x : Ω) (hx : x ∈ T i) : S.ρ x ≠ r.val := by
    fin_cases i
    · exact False.elim (hi rfl)
    · change x ∈ label ⁻¹' {2} at hx
      rw [hC1] at hx
      exact fun he => hz1r (Subtype.ext (hx.symm.trans he))
    · change x ∈ label ⁻¹' {3} at hx
      rw [hC2] at hx
      exact fun he => hz2r (Subtype.ext (hx.symm.trans he))
    · change x ∈ label ⁻¹' {4} at hx
      rw [hD] at hx
      exact S.row_ne_atom_of_mem_diffuse x hx r
  have hs := hW.strict_gap_structure hd hgap
  have heY := PhysicalRepresentative.charge_ae_eq W m hs.strict_support
  have heG := PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support
  have hg :=
    S.ae_covered_two_boundary_graph r a z1 z2 hW hd hgap hpair hzero hR
      hz1r hz1a hz2r hz2a hz12 hatoms
  have hcoef (i j : Fin 4) : FiniteArity.regionPairCharge μ Y T i j =
      S.coveredTwoBoundaryCoefficient r a z1 i.succ j.succ := by
    exact integral_congr_ae
      ((cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le heY)
  have havg (i j : Fin 4) (h : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ T i → p.2 ∈ T j → 0 ≤ Y p.1 p.2) :
      0 ≤ FiniteArity.regionPairCharge μ Y T i j := by
    apply integral_nonneg_of_ae
    filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le h,
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (hT i)),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (hT j))] with p hp hi hj
    exact hp hi hj
  have hstar (j : Fin 4) (hj : j ≠ 0) :
      0 ≤ FiniteArity.regionPairCharge μ Y T 0 j := by
    apply havg
    filter_upwards [S.ae_root_charge r hW hd hgap,
      Measure.quasiMeasurePreserving_snd.ae
        (S.ae_rootChargeRow_pos_of_zero_body r hW hd hgap hzero)] with p hp ht hx hy
    rw [hroot] at hx
    exact (hp hx).trans_ge (ht (hout j hj p.2 hy)).le
  have hbody (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
      FiniteArity.regionPairCharge μ Y T i j ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
        (S.zero_body_ae_charge_nonpositive r hzero),
      (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le heY,
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (hT i)),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (hT j))] with p hp he hx hy
    exact he.trans_le (hp (hout i hi p.1 hx) (hout j hj p.2 hy))
  refine ⟨?_, ?_⟩
  · intro i
    have h01 := hstar 1 (by decide)
    have h02 := hstar 2 (by decide)
    have h03 := hstar 3 (by decide)
    have h12 := hbody 1 2 (by decide) (by decide)
    have h13 := hbody 1 3 (by decide) (by decide)
    have h23 := hbody 2 3 (by decide) (by decide)
    have h33 := hbody 3 3 (by decide) (by decide)
    rw [hcoef] at h01 h02 h03 h12 h13 h23 h33
    fin_cases i
    · exact h01
    · exact h02
    · exact h03
    · exact neg_nonneg.mpr h12
    · exact neg_nonneg.mpr h13
    · exact neg_nonneg.mpr h23
    · exact neg_nonneg.mpr h33
  · rintro ⟨⟨s1, s2⟩, n⟩
    let k : Fin 4 → ℕ := ![1, if s1 then 1 else 0, if s2 then 1 else 0, n]
    have hclique (i j : Fin 4)
        (hij : CoveredTwoExterior.blockAdjacency i.succ j.succ = true) :
        ∀ᵐ p ∂μ.prod μ, p.1 ∈ T i → p.2 ∈ T j → A p.1 p.2 = true := by
      filter_upwards [hg, heG] with p hp he hx hy
      change label p.1 = i.succ at hx
      change label p.2 = j.succ at hy
      change W.moment CappedColor.adjacency p =
        (if CoveredTwoExterior.blockAdjacency (label p.1) (label p.2) = true then 1 else 0) at hp
      rw [hx, hy, hij] at hp
      cases ha : A p.1 p.2 <;> simp_all [A]
    have ht := FiniteArity.conditional_multiplicity_average_le_one T hT hpos A Y
      (PhysicalRepresentative.measurable_charge W m) 3 (PhysicalRepresentative.charge_bound W m)
      k (PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic _)
      (fun i hi => by
        fin_cases i
        · simp [k] at hi
        · cases s1 <;> simp [k] at hi
        · cases s2 <;> simp [k] at hi
        · exact hclique 3 3 rfl)
      (fun i j hij _ _ => by
        apply hclique
        fin_cases i <;> fin_cases j <;> simp_all [CoveredTwoExterior.blockAdjacency])
    change FiniteArity.multiplicityCharge (FiniteArity.regionPairCharge μ Y T) k ≤ 1 at ht
    have he : (FiniteArity.regionPairCharge μ Y T) =
        fun i j => S.coveredTwoBoundaryCoefficient r a z1 i.succ j.succ :=
      funext (fun i => funext (hcoef i))
    rw [he] at ht
    simp_rw [S.coveredTwoBoundaryEntry_table r a z1 z2 hW hd hgap hpair hzero hR hE
      hz1r hz1a hz2r hz2a hz12 hatoms] at ht
    cases s1 <;> cases s2 <;>
      simp [FiniteArity.multiplicityCharge, k, Fin.sum_univ_succ,
        CoveredTwoExterior.blockCharge, VertexClassification.test, VertexClassification.constant,
        VertexClassification.slope] at ht ⊢ <;> nlinarith only [ht]
theorem exists_covered_two_exterior_entry (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    S.coveredTwoBoundaryEntry r a z1 ∈ VertexClassification.feasible ∧
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if CoveredTwoExterior.blockAdjacency
            (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2) = true
            then 1 else 0) ∧
        V.moment CappedColor.charge p = CoveredTwoExterior.blockCharge
          (S.coveredTwoBoundaryEntry r a z1)
          (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2)) ∧
      (∀ p, ∀ᵐ w ∂V.kernel p,
        CappedColor.charge w = conditionalCharge V p * CappedColor.adjacency w) ∧
      ∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d) := by
  obtain ⟨V, hV, hmom, hrow, hphysical⟩ :=
    S.exists_covered_two_boundary_stationary_average r a z1 z2 hW hd hgap hpair hzero hR hE
      hz1r hz1a hz2r hz2a hz12 hatoms
  refine ⟨S.coveredTwoBoundaryEntry_feasible r a z1 z2 hW hd hgap hpair hzero hR hE
    hz1r hz1a hz2r hz2a hz12 hatoms,
    V, hV, ?_, hphysical, hrow⟩
  intro p
  exact ⟨(hmom p).1, (hmom p).2.trans
    (S.coveredTwoBoundaryEntry_table r a z1 z2 hW hd hgap hpair hzero hR hE
      hz1r hz1a hz2r hz2a hz12 hatoms _ _)⟩
theorem covered_two_exterior_objective (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    μ.real {v | S.ρ v = a.val} * μ.real {v | S.ρ v = r.val} +
      TwoHeadVertexComparison.objective (μ.real {v | S.ρ v = r.val})
        (μ.real {v | S.ρ v = z1.val}) (μ.real {v | S.ρ v = z2.val}) (μ.real S.D)
        (S.coveredTwoBoundaryEntry r a z1) = c := by
  obtain ⟨_, V, hV, hmom, _⟩ :=
    S.exists_covered_two_exterior_entry r a z1 z2 hW hd hgap hpair hzero hR hE
      hz1r hz1a hz2r hz2a hz12 hatoms
  have hi := CoveredTwoExterior.block_physicalObjective (μ := μ)
    (S.coveredTwoBoundaryLabel r a z1) (S.measurable_coveredTwoBoundaryLabel r a z1)
    (S.coveredTwoBoundaryEntry r a z1)
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    S.coveredTwoBoundaryLabel_fibers r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms
  rw [h0, h1, h2, h3, h4] at hi
  rw [← hi, ← hV.objective_eq]
  change (∫ p : Ω × Ω, CoveredTwoExterior.blockCharge (S.coveredTwoBoundaryEntry r a z1)
      (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2) ∂μ.prod μ) / 2 =
    (∫ p, V.moment CappedColor.charge p ∂μ.prod μ) / 2
  congr 1
  exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWTwoExterior
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_zero_body_two_exterior
    (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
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
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) : False := by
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
  exact CoveredTwoExterior.no_smoothW_five_region hV hd hgap he hactive hglobalV hphysical
    (S.coveredTwoBoundaryLabel r a z1) (S.measurable_coveredTwoBoundaryLabel r a z1)
    (S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1
      hz1r hz1a hz2r hz2a hz12 hatoms hD)
    (S.coveredTwoBoundaryEntry r a z1) hy hmom
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWRNull
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_zero_body_R_null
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
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) : False := by
  obtain ⟨hell, _, _, hratio, _⟩ :=
    S.smoothW_covered_contact_guards r a hpair.1 hW hd hgap he hactive hglobal
  have hD : 0 < μ S.D := hE.trans_le (measure_mono sdiff_subset)
  by_cases hfirst : ∃ z1 : S.I, z1 ≠ r ∧ z1 ≠ a
  · obtain ⟨z1, hz1r, hz1a⟩ := hfirst
    by_cases hsecond : ∃ z2 : S.I, z2 ≠ r ∧ z2 ≠ a ∧ z2 ≠ z1
    · obtain ⟨z2, hz2r, hz2a, hz21⟩ := hsecond
      have hatoms := S.covered_boundary_atoms_eq_four false r a z1 z2 hW hd hgap hpair
        hzero hD (by simpa using hR) hell.1 hratio
        (Ne.symm hz1r) (Ne.symm hz1a) (Ne.symm hz2r) (Ne.symm hz2a) (Ne.symm hz21)
      exact S.no_smoothW_zero_body_two_exterior r a z1 z2 hW hd hgap he hactive hglobal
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
      exact S.no_smoothW_zero_body_one_exterior r a z1 hW hd hgap he hactive hglobal
        hpair hzero hR hE hz1r hz1a hatoms
  · have hatoms : ∀ u : S.I, u = r ∨ u = a := by
      intro u
      by_cases hur : u = r
      · exact Or.inl hur
      have hua : u = a := by
        by_contra hn
        exact hfirst ⟨u, hur, hn⟩
      exact Or.inr hua
    exact S.no_smoothW_zero_body_zero_exterior r a hW hd hgap he hactive hglobal
      hpair hzero hR hE hatoms
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredCoefficientTests
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem coveredCoefficient_tuple_le_one (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    {n : ℕ} (v : Fin n → S.I ⊕ Bool) (hv : FiniteArity.TupleClique (S.coveredGraph r a) v) :
    FiniteArity.tupleCharge (S.coveredCoefficient a) v ≤ 1 := by
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  have hgraph : ∀ᵐ p ∂μ.prod μ,
      A p.1 p.2 = S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) := by
    filter_upwards [S.ae_covered_graph r a hW hd hgap hpair hzero,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs] with p hg hp
    change W.moment CappedColor.adjacency p = _ at hg
    have he := hp.symm.trans hg
    cases hA : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
      cases hH : S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) <;>
      simp_all [A]
  have ht := FiniteArity.conditional_clique_average_le_one
    (fun i : Fin n => S.coveredLabel a ⁻¹' {v i})
    (fun i => (S.measurable_coveredLabel a) (measurableSet_singleton (v i)))
    (fun i => S.coveredLabel_fibers_positive a hR hE (v i)) A Y
    (PhysicalRepresentative.measurable_charge W m) 3 (PhysicalRepresentative.charge_bound W m)
    (PhysicalRepresentative.full_feasible W hW.full m hs hW.deterministic n)
    (fun i j hij => hgraph.mono (fun p hp hx hy => by
      change S.coveredLabel a p.1 = v i at hx
      change S.coveredLabel a p.2 = v j at hy
      rw [hp, hx, hy]
      exact hv i j hij))
  have heq : (fun i j : Fin n => if i = j then 0 else S.coveredCoefficient a (v i) (v j)) =
      (fun i j => if i = j then 0 else ∫ p, Y p.1 p.2
        ∂(cond μ (S.coveredLabel a ⁻¹' {v i})).prod (cond μ (S.coveredLabel a ⁻¹' {v j}))) := by
    funext i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false, coveredCoefficient, FiniteArity.regionPairCharge]
      apply integral_congr_ae
      exact (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
        ((PhysicalRepresentative.charge_ae_eq W m hs).mono (fun _ h => h.symm))
  change FiniteArity.pairCharge Finset.univ
    (fun i j : Fin n => if i = j then 0 else S.coveredCoefficient a (v i) (v j)) ≤ 1
  rw [heq]
  exact ht
theorem coveredCoefficient_triangle (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (i j k : S.I ⊕ Bool)
    (hij : S.coveredGraph r a i j = true) (hik : S.coveredGraph r a i k = true)
    (hjk : S.coveredGraph r a j k = true) :
    S.coveredCoefficient a i j + S.coveredCoefficient a i k + S.coveredCoefficient a j k ≤ 1 := by
  have hclique : FiniteArity.TupleClique (S.coveredGraph r a) ![i, j, k] := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp at * <;>
      first | exact hij | exact hik | exact hjk |
        simpa only [S.coveredGraph_symm r a] using hij |
        simpa only [S.coveredGraph_symm r a] using hik |
        simpa only [S.coveredGraph_symm r a] using hjk
  have ht := S.coveredCoefficient_tuple_le_one r a hW hd hgap hpair hzero hR hE
    ![i, j, k] hclique
  have heq : FiniteArity.tupleCharge (S.coveredCoefficient a) ![i, j, k] =
      S.coveredCoefficient a i j + S.coveredCoefficient a i k + S.coveredCoefficient a j k := by
    simp [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
      Fin.sum_univ_succ, S.coveredCoefficient_symm a j i,
      S.coveredCoefficient_symm a k i, S.coveredCoefficient_symm a k j]
    ring
  rwa [heq] at ht
theorem coveredCoefficient_present_gt_m (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (i j : S.I ⊕ Bool)
    (hjoined : S.coveredGraph r a i j = true) : m < S.coveredCoefficient a i j := by
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  obtain ⟨V, hV, hmom, _, _⟩ :=
    S.exists_covered_stationary_average r a hW hd hgap hpair hzero hR hE
  let ν := (cond μ (S.coveredLabel a ⁻¹' {i})).prod (cond μ (S.coveredLabel a ⁻¹' {j}))
  let : IsProbabilityMeasure (cond μ (S.coveredLabel a ⁻¹' {i})) :=
    cond_isProbabilityMeasure (S.coveredLabel_fibers_positive a hR hE i).ne'
  let : IsProbabilityMeasure (cond μ (S.coveredLabel a ⁻¹' {j})) :=
    cond_isProbabilityMeasure (S.coveredLabel_fibers_positive a hR hE j).ne'
  have hac : ν ≪ μ.prod μ := cond_absolutelyContinuous.prod cond_absolutelyContinuous
  have hlabels : ∀ᵐ p ∂ν, S.coveredLabel a p.1 = i ∧ S.coveredLabel a p.2 = j :=
    (Measure.quasiMeasurePreserving_fst.ae
      (ae_cond_mem ((S.measurable_coveredLabel a) (measurableSet_singleton i)))).and
      (Measure.quasiMeasurePreserving_snd.ae
        (ae_cond_mem ((S.measurable_coveredLabel a) (measurableSet_singleton j))))
  obtain ⟨p, hp, hstrict⟩ := (hlabels.and (hac.ae_le (hV.strict_gap_structure hd hgap).strict_support)).exists
  have hG : V.moment CappedColor.adjacency p = 1 := by
    rw [(hmom p).1, hp.1, hp.2, hjoined]
    rfl
  have hM : 0 < shiftedMoment V m p := by
    by_contra hnot
    rw [ite_eq_right hnot, hG] at hstrict
    norm_num at hstrict
  rw [shiftedMoment_eq, hG, (hmom p).2] at hM
  change 0 < S.coveredCoefficient a (S.coveredLabel a p.1) (S.coveredLabel a p.2) - m * 1 at hM
  rw [hp.1, hp.2] at hM
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredRepresentedRepeat
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem covered_repeat_witness_of_model (S : SelectedHighLowStructure W m) (r a : S.I)
    (V : Model Ω μ) {d c : ℝ} (hV : FullStationaryClass d c V m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = S.coveredCoefficient a
        (S.coveredLabel a p.1) (S.coveredLabel a p.2))
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (u : S.I) (hru : r ≠ u) (hell : 1 / 2 < -m)
    (Good : ∀ n, (Fin n → Ω) → Prop)
    (hGood : ∀ n, ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Good n v) :
    ∃ n, 2 ≤ n ∧ ∃ v : Fin n → Ω,
      FiniteArity.TupleClique (FiniteArity.completeAdjacency
        (PhysicalRepresentative.adjacency V m) {x | S.ρ x = u.val}) v ∧ Good n v ∧
      ∃ T : Finset (Fin n), T ⊆ Finset.univ.filter (fun i => S.ρ (v i) = u.val) ∧
        T.card = 2 ∧ 1 < FiniteArity.pairCharge
          (T ∪ Finset.univ.filter (fun i => S.ρ (v i) ≠ u.val))
          (fun i j => if i = j then 0 else FiniteArity.completeCharge
            (PhysicalRepresentative.adjacency V m) (PhysicalRepresentative.charge V m)
            {x | S.ρ x = u.val} (-m) (v i) (v j)) ∧
        -m < ∑ i ∈ Finset.univ.filter (fun i => S.ρ (v i) ≠ u.val),
          S.coveredCoefficient a (Sum.inl u) (S.coveredLabel a (v i)) := by
  have hlabel (k : S.I) (x : Ω) (hx : S.ρ x = k.val) :
      S.coveredLabel a x = Sum.inl k := (S.coveredLabel_eq_inl_iff a k x).mpr hx
  have hind (k : S.I) : ∀ p : Ω × Ω, S.ρ p.1 = k.val → S.ρ p.2 = k.val →
      adjacencyKernel V p.1 p.2 = 0 := by
    intro p hx hy
    change V.moment CappedColor.adjacency p = 0
    rw [(hmom p).1, hlabel k p.1 hx, hlabel k p.2 hy]
    simp [coveredGraph]
  have hbody : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      chargeKernel V p.1 p.2 ≤ 0 := by
    filter_upwards with p hx hy
    change V.moment CappedColor.charge p ≤ 0
    rw [(hmom p).2]
    exact S.coveredCoefficient_nonpositive r a hzero _ _
      (fun he => hx ((S.coveredLabel_eq_inl_iff a r p.1).mp he))
      (fun he => hy ((S.coveredLabel_eq_inl_iff a r p.2).mp he))
  have hdisj : Disjoint {x | S.ρ x = r.val} {x | S.ρ x = u.val} := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hru (Subtype.ext (hx.symm.trans hy))
  have hD := (S.hfibers u.val u.property).1
  have hindD : ∀ᵐ p ∂(μ.restrict {x | S.ρ x = u.val}).prod
      (μ.restrict {x | S.ρ x = u.val}), adjacencyKernel V p.1 p.2 = 0 := by
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' (hD.prod hD)).mpr
    exact Eventually.of_forall (fun p hp => hind u p hp.1 hp.2)
  have hrow : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → chargeKernel V p.1 p.2 =
      S.coveredCoefficient a (Sum.inl u) (S.coveredLabel a p.2) := by
    filter_upwards with p hx
    change V.moment CappedColor.charge p = _
    rw [(hmom p).2, hlabel u p.1 hx]
  simpa only [mem_ofPred_eq] using exists_two_copy_witness_of_independent V hV hd hgap
    {x | S.ρ x = r.val} {x | S.ρ x = u.val} hdisj hD
    (S.hfibers u.val u.property).2.1 hindD (Eventually.of_forall (hind r)) hbody
    (fun y => S.coveredCoefficient a (Sum.inl u) (S.coveredLabel a y)) hrow hell Good hGood
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredCoefficientContextShape
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem exists_covered_coefficient_context (S : SelectedHighLowStructure W m) (r a u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hell : 1 / 2 < -m)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hru : r ≠ u) :
    ∃ (n : ℕ) (E : Finset (Fin n)) (q : Fin n → S.I ⊕ Bool) (Z : Fin n → Fin n → ℝ),
      (∀ i, Z i i = 0) ∧ (∀ i j, Z i j = Z j i) ∧
      (∀ i ∈ E, ∀ j ∈ E, i ≠ j → Z i j = S.coveredCoefficient a (q i) (q j)) ∧
      1 < FiniteArity.pairCharge E Z +
        2 * (∑ i ∈ E, S.coveredCoefficient a (Sum.inl u) (q i)) + m ∧
      (∃ b ∈ E, q b = Sum.inl r ∧ ∀ i ∈ E, q i = Sum.inl r → i = b) ∧
      (E.filter (fun i => q i ≠ Sum.inl r)).card ≤ 1 ∧
      ∀ i ∈ E, q i = Sum.inl r ∨ ∃ flag : Bool, q i = Sum.inr flag := by
  obtain ⟨V, hV, hmom, _, _⟩ :=
    S.exists_covered_stationary_average r a hW hd hgap hpair hzero hR hE
  let A := PhysicalRepresentative.adjacency V m
  let Y := PhysicalRepresentative.charge V m
  let P : Ω × Ω → Prop := fun p =>
    A p.1 p.2 = S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) ∧
    Y p.1 p.2 = S.coveredCoefficient a (S.coveredLabel a p.1) (S.coveredLabel a p.2)
  have hP : ∀ᵐ p ∂μ.prod μ, P p := by
    filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq V m
      (hV.strict_gap_structure hd hgap).strict_support,
      PhysicalRepresentative.charge_ae_eq V m
        (hV.strict_gap_structure hd hgap).strict_support] with p hp hy
    constructor
    · have he := hp.symm.trans (hmom p).1
      cases hA : A p.1 p.2 <;>
        cases hH : S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) <;>
        simp_all [A]
    · exact hy.trans (hmom p).2
  let Good : ∀ n, (Fin n → Ω) → Prop := fun _ v => ∀ i j, i ≠ j → P (v i, v j)
  have hGood (n : ℕ) : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Good n v :=
    FiniteArity.ae_all_pairs μ n P hP
  obtain ⟨n, _, cfg, hclique, hgood, T, hTC, hcard, hbad, hincidence⟩ :=
    S.covered_repeat_witness_of_model r a V hV hd hgap hmom hzero u hru hell Good hGood
  let E := Finset.univ.filter (fun i : Fin n => S.ρ (cfg i) ≠ u.val)
  let q := fun i : Fin n => S.coveredLabel a (cfg i)
  let Z := fun i j : Fin n => if i = j then 0 else
    FiniteArity.completeCharge A Y {x | S.ρ x = u.val} (-m) (cfg i) (cfg j)
  let w := fun i : Fin n => S.coveredCoefficient a (Sum.inl u) (q i)
  have hp (i j : Fin n) (hij : i ≠ j) :
      A (cfg i) (cfg j) = S.coveredGraph r a (q i) (q j) ∧
      Y (cfg i) (cfg j) = S.coveredCoefficient a (q i) (q j) := hgood i j hij
  have hE' (i : Fin n) (hi : i ∈ E) : S.ρ (cfg i) ≠ u.val := (Finset.mem_filter.mp hi).2
  have hT (i : Fin n) (hi : i ∈ T) : S.ρ (cfg i) = u.val :=
    (Finset.mem_filter.mp (hTC hi)).2
  have hlabel (i : Fin n) : q i = Sum.inl u ↔ S.ρ (cfg i) = u.val :=
    S.coveredLabel_eq_inl_iff a u (cfg i)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hvU := hT v hv
  have hne (i : Fin n) (hi : i ∈ E) : v ≠ i := fun he => hE' i hi (he ▸ hvU)
  have hjoin (i : Fin n) (hi : i ∈ E) :
      S.coveredGraph r a (Sum.inl u) (q i) = true := by
    have hDD : ¬(cfg v ∈ {x | S.ρ x = u.val} ∧ cfg i ∈ {x | S.ρ x = u.val}) :=
      fun h => hE' i hi h.2
    have hc : A (cfg v) (cfg i) = true := by
      simpa only [FiniteArity.completeAdjacency, ite_eq_right hDD] using hclique v i (hne i hi)
    rw [(hp v i (hne i hi)).1, (hlabel v).mpr hvU] at hc
    exact hc
  have hroot : ∀ i ∈ E, ∀ j ∈ E, q i = Sum.inl r → q j = Sum.inl r → i = j := by
    intro i hi j _ hiR hjR
    by_contra hij
    have hz := (hp i j hij).1
    rw [hiR, hjR] at hz
    have hDD : ¬(cfg i ∈ {x | S.ρ x = u.val} ∧ cfg j ∈ {x | S.ρ x = u.val}) :=
      fun h => hE' i hi h.1
    have hc : A (cfg i) (cfg j) = true := by
      simpa only [FiniteArity.completeAdjacency, ite_eq_right hDD] using hclique i j hij
    have hzfalse : A (cfg i) (cfg j) = false := by simpa [coveredGraph] using hz
    rw [hc] at hzfalse
    contradiction
  have hstar (i : Fin n) (_hi : i ∈ E) (_hiR : q i = Sum.inl r) : w i ≤ 1 :=
    (S.coveredCoefficient_mem a hR hE (Sum.inl u) (q i)).2
  have hbody (i : Fin n) (hi : i ∈ E) (hiR : q i ≠ Sum.inl r) :
      w i ≤ -(1 + m) / 2 := by
    have huR : (Sum.inl u : S.I ⊕ Bool) ≠ Sum.inl r := by simp [Ne.symm hru]
    have hp := S.coveredCoefficient_penalty_gt_half_delta r a hW hd hgap hpair hzero
      hR hE hratio (Sum.inl u) (q i) huR hiR (hjoin i hi)
    dsimp [w]
    linarith
  have hm : -m < 1 := S.ell_lt_one_of_exterior_atom r u hru hW hd hgap hzero
  have hell0 : 0 < -m := by linarith
  obtain ⟨b, hb, hbR⟩ := FiniteArity.exists_root_of_incidence_pos E
    {i | q i = Sum.inl r} w
    (fun i hi hn => (hbody i hi hn).trans (by linarith)) (hell0.trans hincidence)
  change q b = Sum.inl r at hbR
  have hsmall := FiniteArity.nonroot_card_le_one_of_incidence_gt E
    {i | q i = Sum.inl r} w (-m) ⟨hell0, hm⟩ hroot hstar
    (by intro i hi hn; have h := hbody i hi hn; linarith) hincidence
  have hunique {i : Fin n} (hi : i ∈ E) (hiR : q i = Sum.inl r) : i = b :=
    hroot i hi b hb hiR hbR
  have hEeq {j : Fin n} (hj : j ∈ E) (hjR : q j ≠ Sum.inl r) : E = {b, j} := by
    ext i
    constructor
    · intro hi
      by_cases hiR : q i = Sum.inl r
      · simp [hunique hi hiR]
      · have he := Finset.card_le_one.mp hsmall i (Finset.mem_filter.mpr ⟨hi, hiR⟩)
          j (Finset.mem_filter.mpr ⟨hj, hjR⟩)
        simp [he]
    · intro hi
      rcases Finset.mem_insert.mp hi with he | he
      · exact he ▸ hb
      · exact (Finset.mem_singleton.mp he) ▸ hj
  have hclasses : ∀ j ∈ E, q j = Sum.inl r ∨ ∃ flag : Bool, q j = Sum.inr flag := by
    intro j hj
    by_cases hjR : q j = Sum.inl r
    · exact Or.inl hjR
    right
    cases hqj : q j with
    | inr flag => exact ⟨flag, rfl⟩
    | inl k =>
      have hkr : k ≠ r := fun he => hjR (hqj.trans (congrArg Sum.inl he))
      have hku : k ≠ u := fun he => hE' j hj ((hlabel j).mp (hqj.trans (congrArg Sum.inl he)))
      have hkb : S.coveredGraph r a (Sum.inl r) (Sum.inl k) = true := by
        simp [coveredGraph, Ne.symm hkr, hpair.1]
      have hub : S.coveredGraph r a (Sum.inl r) (Sum.inl u) = true := by
        simp [coveredGraph, hru, hpair.1]
      have huk := hjoin j hj
      rw [hqj] at huk
      have htri := S.coveredCoefficient_triangle r a hW hd hgap hpair hzero hR hE
        (Sum.inl r) (Sum.inl u) (Sum.inl k) hub hkb huk
      have hfloor := S.coveredCoefficient_root_atom_gt r a k (Ne.symm hkr) hW hd hgap hzero
      have hsum : (∑ i ∈ E, w i) =
          S.coveredCoefficient a (Sum.inl r) (Sum.inl u) +
          S.coveredCoefficient a (Sum.inl u) (Sum.inl k) := by
        rw [hEeq hj hjR]
        have hjb : j ≠ b := fun he => hjR (he ▸ hbR)
        simp [Ne.symm hjb, w, hbR, hqj,
          S.coveredCoefficient_symm a (Sum.inl u) (Sum.inl r)]
      change -m < ∑ i ∈ E, w i at hincidence
      rw [hsum] at hincidence
      exfalso
      linarith
  have hdiag (i : Fin n) : Z i i = 0 := by simp [Z]
  have hsym (i j : Fin n) : Z i j = Z j i := by
    by_cases hij : i = j
    · simp [Z, hij]
    · simp only [Z, hij, Ne.symm hij, ite_false, FiniteArity.completeCharge,
        PhysicalRepresentative.adjacency_symm V m (cfg i) (cfg j),
        PhysicalRepresentative.charge_symm V m (cfg i) (cfg j), A, Y]
      congr 1
      exact propext (by tauto)
  have hentries (i : Fin n) (hi : i ∈ E) (j : Fin n) (_hj : j ∈ E) (hij : i ≠ j) :
      Z i j = S.coveredCoefficient a (q i) (q j) := by
    simp only [Z, hij, ite_false, FiniteArity.completeCharge, hE' i hi,
      Set.mem_ofPred_eq, false_and, ite_false]
    exact (hp i j hij).2
  have hdisj : Disjoint T E := by
    apply Finset.disjoint_left.mpr
    exact fun i hi he => hE' i he (hT i hi)
  have hcell (i : Fin n) (hi : i ∈ T) (j : Fin n) (hj : j ∈ T) (hij : i ≠ j) :
      Z i j = -(-m) := by
    have hz := (hp i j hij).1
    rw [(hlabel i).mpr (hT i hi), (hlabel j).mpr (hT j hj)] at hz
    have hA : A (cfg i) (cfg j) = false := by simpa [coveredGraph] using hz
    simp [Z, hij, FiniteArity.completeCharge, hT i hi, hT j hj, hA]
  have hrow (i : Fin n) (hi : i ∈ T) (j : Fin n) (hj : j ∈ E) : Z i j = w j := by
    have hij : i ≠ j := fun he => hE' j hj (he ▸ hT i hi)
    simp only [Z, hij, ite_false, FiniteArity.completeCharge, Set.mem_ofPred_eq,
      hE' j hj, and_false, false_and, ite_false]
    rw [(hp i j hij).2, (hlabel i).mpr (hT i hi)]
  have hformula := FiniteArity.pairCharge_homogeneous_cell T E hdisj Z hdiag hsym (-m) w hcell hrow
  change 1 < FiniteArity.pairCharge (T ∪ E) Z at hbad
  rw [hformula, hcard] at hbad
  norm_num at hbad
  refine ⟨n, E, q, Z, hdiag, hsym, hentries, ?_, ⟨b, hb, hbR, ?_⟩, hsmall, hclasses⟩
  · change 1 < FiniteArity.pairCharge E Z + 2 * (∑ i ∈ E, w i) + m
    linarith
  · exact fun i hi hiR => hunique hi hiR
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CappedMaskedZeroCompletion
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.FiniteArity
def maskAdjacency {Ω : Type*} (A : Ω → Ω → Bool) (s : Set (Ω × Ω))
    [DecidablePred (· ∈ s)] (x y : Ω) : Bool :=
  if (x, y) ∈ s then true else A x y
def maskCharge {Ω : Type*} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (s : Set (Ω × Ω)) [DecidablePred (· ∈ s)] (m : ℝ) (x y : Ω) : ℝ :=
  if (x, y) ∈ s ∧ A x y = false then m else Y x y
end Erdos1017.FiniteArity
namespace Erdos1017.CappedModel.MaskedZeroCompletion
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def missing (W : Model Ω μ) (m : ℝ) (s : Set (Ω × Ω)) [DecidablePred (· ∈ s)]
    (p : Ω × Ω) : ℝ :=
  if p ∈ s ∧ PhysicalRepresentative.adjacency W m p.1 p.2 = false then 1 else 0
def probability (W : Model Ω μ) (m : ℝ) (s : Set (Ω × Ω))
    [DecidablePred (· ∈ s)] (t : unitInterval) (p : Ω × Ω) : unitInterval :=
  if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else if p ∈ s then t else 0
def completedCharge (W : Model Ω μ) (m : ℝ) (s : Set (Ω × Ω))
    [DecidablePred (· ∈ s)] (p : Ω × Ω) : ℝ :=
  FiniteArity.maskCharge (PhysicalRepresentative.adjacency W m)
    (PhysicalRepresentative.charge W m) s m p.1 p.2
variable (W : Model Ω μ) (m : ℝ) (s : Set (Ω × Ω)) [DecidablePred (· ∈ s)]
theorem measurable_missing (hs : MeasurableSet s) : Measurable (missing W m s) :=
  measurable_const.ite (hs.inter (measurableSet_eq_fun
    (PhysicalRepresentative.measurable_adjacency W m) measurable_const)) measurable_const
theorem missing_mem (p : Ω × Ω) : missing W m s p ∈ Icc (0 : ℝ) 1 := by
  unfold missing
  split_ifs <;> norm_num
theorem measurable_probability (hs : MeasurableSet s) (t : unitInterval) :
    Measurable (probability W m s t) :=
  measurable_const.ite (measurableSet_eq_fun
    (PhysicalRepresentative.measurable_adjacency W m) measurable_const)
    (measurable_const.ite hs measurable_const)
theorem measurable_completedCharge (hs : MeasurableSet s) :
    Measurable (completedCharge W m s) :=
  measurable_const.ite (hs.inter (measurableSet_eq_fun
    (PhysicalRepresentative.measurable_adjacency W m) measurable_const))
    (PhysicalRepresentative.measurable_charge W m)
theorem completedCharge_mem (hm : m ∈ Icc (-3 : ℝ) 1) (p : Ω × Ω) :
    completedCharge W m s p ∈ Icc (-3 : ℝ) 1 := by
  unfold completedCharge FiniteArity.maskCharge
  split_ifs
  · exact hm
  · exact PhysicalRepresentative.charge_mem_Icc W m p.1 p.2
def charge (hm : m ∈ Icc (-3 : ℝ) 1) (p : Ω × Ω) : Icc (-3 : ℝ) 1 :=
  ⟨completedCharge W m s p, completedCharge_mem W m s hm p⟩
theorem probability_symm (hsym : ∀ p : Ω × Ω, p.swap ∈ s ↔ p ∈ s)
    (t : unitInterval) (p : Ω × Ω) : probability W m s t p.swap = probability W m s t p := by
  rcases p with ⟨x, y⟩
  have hmask : (y, x) ∈ s ↔ (x, y) ∈ s := hsym (x, y)
  simp only [probability, Prod.swap, PhysicalRepresentative.adjacency_symm W m y x, hmask]
theorem completedCharge_symm (hsym : ∀ p : Ω × Ω, p.swap ∈ s ↔ p ∈ s)
    (p : Ω × Ω) : completedCharge W m s p.swap = completedCharge W m s p := by
  rcases p with ⟨x, y⟩
  have hmask : (y, x) ∈ s ↔ (x, y) ∈ s := hsym (x, y)
  simp only [completedCharge, FiniteArity.maskCharge, Prod.swap,
    PhysicalRepresentative.adjacency_symm W m y x,
    PhysicalRepresentative.charge_symm W m y x, hmask]
theorem measurable_charge (hs : MeasurableSet s) (hm : m ∈ Icc (-3 : ℝ) 1) :
    Measurable (charge W m s hm) := (measurable_completedCharge W m s hs).subtype_mk
theorem charge_symm (hsym : ∀ p : Ω × Ω, p.swap ∈ s ↔ p ∈ s)
    (hm : m ∈ Icc (-3 : ℝ) 1) (p : Ω × Ω) :
    charge W m s hm p.swap = charge W m s hm p :=
  Subtype.ext (completedCharge_symm W m s hsym p)
def model (hs : MeasurableSet s) (hsym : ∀ p : Ω × Ω, p.swap ∈ s ↔ p ∈ s)
    (hm : m ∈ Icc (-3 : ℝ) 1) (t : unitInterval) : Model Ω μ :=
  ScalarModel.model (probability W m s t) (charge W m s hm)
    (measurable_probability W m s hs t)
    (measurable_charge W m s hs hm)
    (Eventually.of_forall (probability_symm W m s hsym t))
    (Eventually.of_forall (charge_symm W m s hsym hm))
theorem probability_eq (t : unitInterval) (p : Ω × Ω) :
    (probability W m s t p : ℝ) =
      (if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else 0) +
        (t : ℝ) * missing W m s p := by
  cases ha : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
    by_cases hp : p ∈ s <;> simp [probability, missing, ha, hp]
theorem probability_mul_charge (t : unitInterval) (p : Ω × Ω) :
    (probability W m s t p : ℝ) * completedCharge W m s p =
      PhysicalRepresentative.charge W m p.1 p.2 + m * (t : ℝ) * missing W m s p := by
  cases ha : PhysicalRepresentative.adjacency W m p.1 p.2
  · have hy := PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2 ha
    by_cases hp : p ∈ s
    all_goals simp [probability, missing, completedCharge, FiniteArity.maskCharge, ha, hp, hy]
    ring
  · simp [probability, missing, completedCharge, FiniteArity.maskCharge, ha]
theorem adjacency_moment_ae_eq (hs : MeasurableSet s)
    (hsym : ∀ p : Ω × Ω, p.swap ∈ s ↔ p ∈ s) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) (t : unitInterval) :
    ∀ᵐ p ∂μ.prod μ, (model W m s hs hsym hm t).moment CappedColor.adjacency p =
      W.moment CappedColor.adjacency p + (t : ℝ) * missing W m s p := by
  filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m hsupport] with p hp
  unfold model
  rw [ScalarModel.adjacency_moment, probability_eq, hp]
theorem charge_moment_ae_eq (hs : MeasurableSet s)
    (hsym : ∀ p : Ω × Ω, p.swap ∈ s ↔ p ∈ s) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) (t : unitInterval) :
    ∀ᵐ p ∂μ.prod μ, (model W m s hs hsym hm t).moment CappedColor.charge p =
      W.moment CappedColor.charge p + m * (t : ℝ) * missing W m s p := by
  filter_upwards [PhysicalRepresentative.charge_ae_eq W m hsupport] with p hp
  unfold model
  rw [ScalarModel.charge_moment]
  change (probability W m s t p : ℝ) * completedCharge W m s p = _
  rw [probability_mul_charge, hp]
  rfl
theorem shifted_moment_ae_eq (hs : MeasurableSet s)
    (hsym : ∀ p : Ω × Ω, p.swap ∈ s ↔ p ∈ s) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) (t : unitInterval) :
    ∀ᵐ p ∂μ.prod μ, shiftedMoment (model W m s hs hsym hm t) m p = shiftedMoment W m p := by
  filter_upwards [adjacency_moment_ae_eq W m s hs hsym hm hsupport t,
    charge_moment_ae_eq W m s hs hsym hm hsupport t] with p ha hy
  rw [shiftedMoment_eq, shiftedMoment_eq, ha, hy]
  ring
variable [IsProbabilityMeasure μ]
def missingMass : ℝ := (∫ p, missing W m s p ∂μ.prod μ) / 2
theorem integrable_missing (hs : MeasurableSet s) : Integrable (missing W m s) (μ.prod μ) := by
  apply Integrable.of_bound (measurable_missing W m s hs).aestronglyMeasurable 1
  exact Eventually.of_forall (fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (missing_mem W m s p).1]
    exact (missing_mem W m s p).2)
omit [IsProbabilityMeasure μ] in
theorem missingMass_nonneg : 0 ≤ missingMass W m s :=
  div_nonneg (integral_nonneg (fun p => (missing_mem W m s p).1)) (by norm_num)
theorem fullFeasible_model (hs : MeasurableSet s)
    (hsym : ∀ p : Ω × Ω, p.swap ∈ s ↔ p ∈ s) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hcap : ∀ n, 2 ≤ n → FiniteArity.FeasibleOrder μ
      (FiniteArity.maskAdjacency (PhysicalRepresentative.adjacency W m) s)
      (FiniteArity.maskCharge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) s m) n) (t : unitInterval) :
    FullFeasible (model W m s hs hsym hm t) := by
  apply ScalarModel.fullFeasible_model
    (probability W m s t) (charge W m s hm)
    (measurable_probability W m s hs t) (measurable_charge W m s hs hm)
    (Eventually.of_forall (probability_symm W m s hsym t))
    (Eventually.of_forall (charge_symm W m s hsym hm))
    (FiniteArity.maskAdjacency (PhysicalRepresentative.adjacency W m) s)
  · filter_upwards with p hp
    by_cases hps : p ∈ s
    · simp [FiniteArity.maskAdjacency, hps] at hp
    · simp only [FiniteArity.maskAdjacency, hps, ite_false] at hp
      simp [probability, hps, hp]
  · exact hcap
theorem density_model (hs : MeasurableSet s)
    (hsym : ∀ p : Ω × Ω, p.swap ∈ s ↔ p ∈ s) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) (t : unitInterval) :
    density (model W m s hs hsym hm t) = density W + (t : ℝ) * missingMass W m s := by
  have ha := integrable_bounded_moment W CappedColor.adjacency
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
  unfold density missingMass
  rw [integral_congr_ae (adjacency_moment_ae_eq W m s hs hsym hm hsupport t),
    integral_add ha ((integrable_missing W m s hs).const_mul _), integral_const_mul]
  ring
theorem objective_model (hs : MeasurableSet s)
    (hsym : ∀ p : Ω × Ω, p.swap ∈ s ↔ p ∈ s) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) (t : unitInterval) :
    objective (model W m s hs hsym hm t) = objective W + m * (t : ℝ) * missingMass W m s := by
  have hy := integrable_bounded_moment W CappedColor.charge
    CappedColor.continuous_charge.measurable.stronglyMeasurable 3 (fun c => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
        (CappedColor.charge_mem c).2.trans (by norm_num)⟩)
  unfold objective missingMass
  rw [integral_congr_ae (charge_moment_ae_eq W m s hs hsym hm hsupport t),
    integral_add hy ((integrable_missing W m s hs).const_mul _), integral_const_mul]
  ring
theorem ae_complete_of_missingMass_eq_zero (hs : MeasurableSet s)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hzero : missingMass W m s = 0) :
    ∀ᵐ p ∂μ.prod μ, p ∈ s → W.moment CappedColor.adjacency p = 1 := by
  have hi : (∫ p, missing W m s p ∂μ.prod μ) = 0 := by
    unfold missingMass at hzero
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun p => (missing_mem W m s p).1))
    (integrable_missing W m s hs)).mp hi
  filter_upwards [hz, PhysicalRepresentative.adjacency_moment_ae_eq W m hsupport]
    with p hp hmoment hps
  cases hA : PhysicalRepresentative.adjacency W m p.1 p.2
  · simp [missing, hps, hA] at hp
  · simpa only [hA, ite_true] using hmoment
end Erdos1017.CappedModel.MaskedZeroCompletion
end
end
