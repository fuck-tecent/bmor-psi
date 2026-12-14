import Conjectures.Erdos.P1017.Part037

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedCoveredFourRegion
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredFourCode (S : SelectedHighLowStructure W m) (a : S.I) : S.I ⊕ Bool → Fin 4
  | Sum.inl u => if u = a then 0 else 1
  | Sum.inr true => 2
  | Sum.inr false => 3
def coveredFourLabel (S : SelectedHighLowStructure W m) (a : S.I) (x : Ω) : Fin 4 :=
  S.coveredFourCode a (S.coveredLabel a x)
def coveredFourIndex (S : SelectedHighLowStructure W m) (r a : S.I) : Fin 4 → S.I ⊕ Bool :=
  ![Sum.inl a, Sum.inl r, Sum.inr true, Sum.inr false]
theorem coveredFourCode_index (S : SelectedHighLowStructure W m) (r a : S.I)
    (hra : r ≠ a) (i : Fin 4) :
    S.coveredFourCode a (S.coveredFourIndex r a i) = i := by
  fin_cases i <;> simp [coveredFourCode, coveredFourIndex, hra]
theorem coveredFourIndex_code (S : SelectedHighLowStructure W m) (r a : S.I)
    (hatoms : ∀ u : S.I, u = r ∨ u = a) (i : S.I ⊕ Bool) :
    S.coveredFourIndex r a (S.coveredFourCode a i) = i := by
  cases i with
  | inl u =>
    by_cases hua : u = a
    · simp [coveredFourCode, coveredFourIndex, hua]
    · have hur := (hatoms u).resolve_right hua
      rw [coveredFourCode, ite_eq_right hua]
      simpa only [coveredFourIndex, Matrix.cons_val_one, Matrix.cons_val_zero] using
        congrArg Sum.inl hur.symm
  | inr b => cases b <;> rfl
theorem measurable_coveredFourLabel (S : SelectedHighLowStructure W m) (a : S.I) :
    Measurable (S.coveredFourLabel a) := by
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  exact (measurable_of_countable (S.coveredFourCode a)).comp (S.measurable_coveredLabel a)
theorem coveredFourLabel_fibers (S : SelectedHighLowStructure W m) (r a : S.I)
    (hra : r ≠ a) (hatoms : ∀ u : S.I, u = r ∨ u = a) :
    (S.coveredFourLabel a ⁻¹' {0}) = {x | S.ρ x = a.val} ∧
    (S.coveredFourLabel a ⁻¹' {1}) = {x | S.ρ x = r.val} ∧
    (S.coveredFourLabel a ⁻¹' {2}) = S.D ∩ S.rootNeighborhood a ∧
    (S.coveredFourLabel a ⁻¹' {3}) = S.D \ S.rootNeighborhood a := by
  have he (i : Fin 4) : S.coveredFourLabel a ⁻¹' {i} =
      S.coveredLabel a ⁻¹' {S.coveredFourIndex r a i} := by
    ext x
    change S.coveredFourCode a (S.coveredLabel a x) = i ↔
      S.coveredLabel a x = S.coveredFourIndex r a i
    constructor
    · intro h
      rw [← S.coveredFourIndex_code r a hatoms (S.coveredLabel a x), h]
    · intro h
      rw [h, S.coveredFourCode_index r a hra]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he 0]; exact S.coveredLabel_fiber_inl a a
  · rw [he 1]; exact S.coveredLabel_fiber_inl a r
  · rw [he 2]; exact S.coveredLabel_fiber_true a
  · rw [he 3]; exact S.coveredLabel_fiber_false a
theorem coveredFourLabel_fibers_positive (S : SelectedHighLowStructure W m) (r a : S.I)
    (hra : r ≠ a) (hatoms : ∀ u : S.I, u = r ∨ u = a)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (i : Fin 4) :
    0 < μ (S.coveredFourLabel a ⁻¹' {i}) := by
  obtain ⟨h0, h1, h2, h3⟩ := S.coveredFourLabel_fibers r a hra hatoms
  fin_cases i
  · change 0 < μ (S.coveredFourLabel a ⁻¹' {0})
    rw [h0]; exact (S.hfibers a.val a.property).2.1
  · change 0 < μ (S.coveredFourLabel a ⁻¹' {1})
    rw [h1]; exact (S.hfibers r.val r.property).2.1
  · change 0 < μ (S.coveredFourLabel a ⁻¹' {2})
    rwa [h2]
  · change 0 < μ (S.coveredFourLabel a ⁻¹' {3})
    rwa [h3]
theorem coveredGraph_fourIndex (S : SelectedHighLowStructure W m) (r a : S.I)
    (hra : r ≠ a) (i j : Fin 4) :
    S.coveredGraph r a (S.coveredFourIndex r a i) (S.coveredFourIndex r a j) =
      TwoAtomCountGate.blockAdjacency i j := by
  fin_cases i <;> fin_cases j <;>
    simp [coveredGraph, coveredFourIndex, TwoAtomCountGate.blockAdjacency, hra, Ne.symm hra]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ae_covered_four_graph (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hatoms : ∀ u : S.I, u = r ∨ u = a) :
    ∀ᵐ p ∂μ.prod μ, PhysicalRepresentative.adjacency W m p.1 p.2 =
      TwoAtomCountGate.blockAdjacency (S.coveredFourLabel a p.1) (S.coveredFourLabel a p.2) := by
  filter_upwards [S.ae_covered_graph r a hW hd hgap hpair hzero,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support] with p hg hp
  have he (x : Ω) : S.coveredLabel a x =
      S.coveredFourIndex r a (S.coveredFourLabel a x) :=
    (S.coveredFourIndex_code r a hatoms (S.coveredLabel a x)).symm
  rw [he p.1, he p.2, S.coveredGraph_fourIndex r a hpair.1] at hg
  change W.moment CappedColor.adjacency p = _ at hg
  have hh := hp.symm.trans hg
  cases h0 : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
    cases h1 : TwoAtomCountGate.blockAdjacency (S.coveredFourLabel a p.1)
      (S.coveredFourLabel a p.2) <;> simp_all
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredConditionalCounts
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem region_average_nonnegative
    (Y : Ω → Ω → ℝ) (T : Fin 3 → Set Ω) (hT : ∀ i, MeasurableSet (T i))
    (i j : Fin 3)
    (h : ∀ᵐ p ∂μ.prod μ, p.1 ∈ T i → p.2 ∈ T j → 0 ≤ Y p.1 p.2) :
    0 ≤ FiniteArity.regionPairCharge μ Y T i j := by
  apply integral_nonneg_of_ae
  have hac : (cond μ (T i)).prod (cond μ (T j)) ≪ μ.prod μ :=
    cond_absolutelyContinuous.prod cond_absolutelyContinuous
  filter_upwards [hac.ae_le h,
    Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (hT i)),
    Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (hT j))] with p hp hi hj
  exact hp hi hj
theorem conditional_rooted_coefficients_of_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (R E : Set Ω) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hRpos : 0 < μ R) (hEpos : 0 < μ E) (hRD : R ⊆ S.D) (hED : E ⊆ S.D) :
    let x := FiniteArity.rootedRegionCoefficients μ (PhysicalRepresentative.charge W m)
      ![{x | S.ρ x = r.val}, R, E]
    (∀ i, 0 ≤ x i) ∧ ∀ k l : ℕ,
      x 0 * k + x 1 * l - x 2 * k * ((k : ℝ) - 1) / 2 -
        x 3 * l * ((l : ℝ) - 1) / 2 - x 4 * k * l ≤ 1 := by
  let T : Fin 3 → Set Ω := ![{x | S.ρ x = r.val}, R, E]
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hT : ∀ i, MeasurableSet (T i) := by
    intro i
    fin_cases i
    · exact (S.hfibers r.val r.property).1
    · exact hR
    · exact hE
  have hpos : ∀ i, 0 < μ (T i) := by
    intro i
    fin_cases i
    · exact (S.hfibers r.val r.property).2.1
    · exact hRpos
    · exact hEpos
  have hTD : ∀ i, i ≠ 0 → T i ⊆ S.D := by
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · exact hRD
    · exact hED
  have hs := hW.strict_gap_structure hd hgap
  have hu := S.ae_root_universal_of_zero_body r hW hd hgap hzero
  have hus := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hu
  have hDD : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D → A p.1 p.2 = true := by
    filter_upwards [S.hDcomplete,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support] with p hc hm hx hy
    have hG := hc hx hy
    cases he : PhysicalRepresentative.adjacency W m p.1 p.2 <;> simp_all [A]
  have hclique : ∀ i j : Fin 3, (i ≠ 0 ∨ j ≠ 0) → ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ T i → p.2 ∈ T j → A p.1 p.2 = true := by
    intro i j hij
    filter_upwards [hu, hus, hDD] with p hu hs hd hx hy
    by_cases hi : i = 0
    · have hj : j ≠ 0 := by simpa [hi] using hij
      have hxR : S.ρ p.1 = r.val := by simpa [hi, T] using hx
      exact (hu hxR).mpr (S.row_ne_atom_of_mem_diffuse p.2 (hTD j hj hy) r)
    · by_cases hj : j = 0
      · have hyR : S.ρ p.2 = r.val := by simpa [hj, T] using hy
        exact (PhysicalRepresentative.adjacency_symm W m p.1 p.2).trans
          ((hs hyR).mpr (S.row_ne_atom_of_mem_diffuse p.1 (hTD i hi hx) r))
      · exact hd (hTD i hi hx) (hTD j hj hy)
  have hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → p.2 ∈ S.D → 0 ≤ Y p.1 p.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      Measure.quasiMeasurePreserving_snd.ae (S.ae_rootChargeRow_pos_of_zero_body r hW hd hgap hzero)]
      with p hp ht hx hy
    exact (hp hx).trans_ge (ht (S.row_ne_atom_of_mem_diffuse p.2 hy r)).le
  have hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D → Y p.1 p.2 ≤ 0 := by
    filter_upwards [S.zero_body_ae_charge_nonpositive r hzero,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hb he hx hy
    exact he.trans_le (hb (S.row_ne_atom_of_mem_diffuse p.1 hx r)
      (S.row_ne_atom_of_mem_diffuse p.2 hy r))
  have hroot (j : Fin 3) (hj : j ≠ 0) : 0 ≤ FiniteArity.regionPairCharge μ Y T 0 j :=
    region_average_nonnegative Y T hT 0 j (hstar.mono (fun p hp hx hy => hp hx (hTD j hj hy)))
  have hpenalty (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) :
      0 ≤ -FiniteArity.regionPairCharge μ Y T i j := by
    have hneg := region_average_nonnegative (fun x y => -Y x y) T hT i j
      (hbody.mono (fun p hp hx hy => neg_nonneg.mpr (hp (hTD i hi hx) (hTD j hj hy))))
    simpa only [FiniteArity.regionPairCharge, integral_neg] using hneg
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact hroot 1 (by decide)
    · exact hroot 2 (by decide)
    · exact hpenalty 1 1 (by decide) (by decide)
    · exact hpenalty 2 2 (by decide) (by decide)
    · exact hpenalty 1 2 (by decide) (by decide)
  · exact FiniteArity.rooted_region_count_le_one μ T hT hpos A Y
      (PhysicalRepresentative.measurable_charge W m) (PhysicalRepresentative.charge_symm W m)
      3 (PhysicalRepresentative.charge_bound W m)
      (PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic) hclique
theorem covered_region_coefficients_of_zero_body
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hRpos : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hEpos : 0 < μ (S.D \ S.rootNeighborhood a)) :
    let x := FiniteArity.rootedRegionCoefficients μ (PhysicalRepresentative.charge W m)
      ![{x | S.ρ x = r.val}, S.D ∩ S.rootNeighborhood a, S.D \ S.rootNeighborhood a]
    (∀ i, 0 ≤ x i) ∧ ∀ k l : ℕ,
      x 0 * k + x 1 * l - x 2 * k * ((k : ℝ) - 1) / 2 -
        x 3 * l * ((l : ℝ) - 1) / 2 - x 4 * k * l ≤ 1 := by
  exact S.conditional_rooted_coefficients_of_zero_body r hW hd hgap hzero
    (S.D ∩ S.rootNeighborhood a) (S.D \ S.rootNeighborhood a)
    (S.hD.inter (S.measurableSet_rootNeighborhood a))
    (S.hD.diff (S.measurableSet_rootNeighborhood a)) hRpos hEpos
    inter_subset_left sdiff_subset
theorem conditional_rooted_penalty_mass_bounds
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (R E : Set Ω) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hRpos : 0 < μ R) (hEpos : 0 < μ E) (hRD : R ⊆ S.D) (hED : E ⊆ S.D) :
    let x := FiniteArity.rootedRegionCoefficients μ (PhysicalRepresentative.charge W m)
      ![{x | S.ρ x = r.val}, R, E]
    ∀ i : Fin 5, 2 ≤ i.val →
      2 * (c - m * d) + m ≤ μ.real {x | S.ρ x = r.val} * x i := by
  dsimp only
  let b := μ.real {x | S.ρ x = r.val}
  let γ := 2 * (c - m * d) + m
  let Y := PhysicalRepresentative.charge W m
  have hfloor : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D → γ ≤ -b * Y p.1 p.2 := by
    filter_upwards [S.ae_body_penalty_mass_lower_of_zero_body r hW hd hgap hzero,
      S.hDcomplete, PhysicalRepresentative.charge_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support] with p hf hc he hx hy
    have h := hf (S.row_ne_atom_of_mem_diffuse p.1 hx r)
      (S.row_ne_atom_of_mem_diffuse p.2 hy r) (hc hx hy)
    change γ ≤ -b * PhysicalRepresentative.charge W m p.1 p.2
    rw [he]
    exact h
  have havg (C D : Set Ω) (hC : MeasurableSet C) (hD : MeasurableSet D)
      (hCpos : 0 < μ C) (hDpos : 0 < μ D) (hCD : C ⊆ S.D) (hDD : D ⊆ S.D) :
      γ ≤ b * (-(∫ p, Y p.1 p.2 ∂(cond μ C).prod (cond μ D))) := by
    let ν := (cond μ C).prod (cond μ D)
    let : IsProbabilityMeasure (cond μ C) := cond_isProbabilityMeasure hCpos.ne'
    let : IsProbabilityMeasure (cond μ D) := cond_isProbabilityMeasure hDpos.ne'
    let : IsProbabilityMeasure ν := inferInstance
    have hac : ν ≪ μ.prod μ := cond_absolutelyContinuous.prod cond_absolutelyContinuous
    have hYint : Integrable (fun p : Ω × Ω => Y p.1 p.2) ν := Integrable.of_bound
      (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
      (Eventually.of_forall (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2))
    have hpoint : ∀ᵐ p ∂ν, γ ≤ -b * Y p.1 p.2 := by
        filter_upwards [hac.ae_le hfloor,
          Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem hC),
          Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem hD)] with p hp hx hy
        exact hp (hCD hx) (hDD hy)
    have hi := integral_mono_ae (integrable_const (μ := ν) γ) (hYint.const_mul (-b)) hpoint
    rw [integral_const, integral_const_mul] at hi
    simpa [ν, neg_mul, mul_neg] using hi
  intro i hi
  fin_cases i
  · norm_num at hi
  · norm_num at hi
  · exact havg R R hR hR hRpos hRpos hRD hRD
  · exact havg E E hE hE hEpos hEpos hED hED
  · exact havg R E hR hE hRpos hEpos hRD hED
theorem conditional_rooted_penalties_gt_half_delta
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (R E : Set Ω) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hRpos : 0 < μ R) (hEpos : 0 < μ E) (hRD : R ⊆ S.D) (hED : E ⊆ S.D)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m)) :
    let x := FiniteArity.rootedRegionCoefficients μ (PhysicalRepresentative.charge W m)
      ![{x | S.ρ x = r.val}, R, E]
    ∀ i : Fin 5, 2 ≤ i.val → (1 + m) / 2 < x i := by
  dsimp only
  have hb : 0 < μ.real {x | S.ρ x = r.val} := ENNReal.toReal_pos
    (S.hfibers r.val r.property).2.1.ne' (measure_ne_top _ _)
  have hp := S.conditional_rooted_penalty_mass_bounds r hW hd hgap hzero
    R E hR hE hRpos hEpos hRD hED
  intro i hi
  have he := hp i hi
  nlinarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredFourRegionEntry
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredEntry (S : SelectedHighLowStructure W m) (r a : S.I) :
    TwoAtomCountGate.Coefficients :=
  ![S.coveredCoefficient a (Sum.inl r) (Sum.inr true),
    S.coveredCoefficient a (Sum.inl r) (Sum.inr false),
    -S.coveredCoefficient a (Sum.inr true) (Sum.inr true),
    -S.coveredCoefficient a (Sum.inr false) (Sum.inr false),
    -S.coveredCoefficient a (Sum.inr true) (Sum.inr false)]
theorem coveredCoefficient_saturated (S : SelectedHighLowStructure W m) (r a : S.I)
    (hpair : S.IsSaturatedAtomPair r a) :
    S.coveredCoefficient a (Sum.inl r) (Sum.inl a) = 1 := by
  let I := {x | S.ρ x = r.val}
  let A := {x | S.ρ x = a.val}
  let : IsProbabilityMeasure (cond μ I) :=
    cond_isProbabilityMeasure (S.hfibers r.val r.property).2.1.ne'
  let : IsProbabilityMeasure (cond μ A) :=
    cond_isProbabilityMeasure (S.hfibers a.val a.property).2.1.ne'
  unfold coveredCoefficient FiniteArity.regionPairCharge
  dsimp only
  rw [S.coveredLabel_fiber_inl a r, S.coveredLabel_fiber_inl a a]
  have he : (fun p : Ω × Ω => chargeKernel W p.1 p.2) =ᵐ[(cond μ I).prod (cond μ A)]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le hpair.2,
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (S.hfibers r.val r.property).1),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (S.hfibers a.val a.property).1)]
      with p hp hx hy
    exact hp hx hy
  rw [integral_congr_ae he]
  simp
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem coveredCoefficient_root_row (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (j : S.I ⊕ Bool) :
    S.coveredCoefficient a (Sum.inl r) j =
      ∫ y, S.rootChargeRow r y ∂cond μ (S.coveredLabel a ⁻¹' {j}) := by
  let I := {x | S.ρ x = r.val}
  let T := S.coveredLabel a ⁻¹' {j}
  let : IsProbabilityMeasure (cond μ I) :=
    cond_isProbabilityMeasure (S.hfibers r.val r.property).2.1.ne'
  let : IsProbabilityMeasure (cond μ T) :=
    cond_isProbabilityMeasure (S.coveredLabel_fibers_positive a hR hE j).ne'
  have hi : Integrable (Function.uncurry (PhysicalRepresentative.charge W m))
      ((cond μ I).prod (cond μ T)) := Integrable.of_bound
    (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
    (Eventually.of_forall (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2))
  unfold coveredCoefficient FiniteArity.regionPairCharge
  dsimp only
  rw [S.coveredLabel_fiber_inl a r]
  have he : (fun p : Ω × Ω => PhysicalRepresentative.charge W m p.1 p.2)
      =ᵐ[(cond μ I).prod (cond μ T)] (fun p => chargeKernel W p.1 p.2) :=
    (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
      (PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support)
  rw [← integral_congr_ae he]
  exact integral_prod_symm _ hi
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem coveredCoefficient_head_R (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) :
    S.coveredCoefficient a (Sum.inl a) (Sum.inr true) =
      -S.coveredCoefficient a (Sum.inl r) (Sum.inr true) := by
  let A := {x | S.ρ x = a.val}
  let R := S.D ∩ S.rootNeighborhood a
  let : IsProbabilityMeasure (cond μ A) :=
    cond_isProbabilityMeasure (S.hfibers a.val a.property).2.1.ne'
  let : IsProbabilityMeasure (cond μ R) := cond_isProbabilityMeasure hR.ne'
  have hcancel := S.ae_saturated_head_charge_cancel_of_zero_body r a hW hd hgap
    (S.root_neutral_of_zero_body r hW hd hgap hzero) hpair hzero
  have he : (fun p : Ω × Ω => chargeKernel W p.1 p.2) =ᵐ[(cond μ A).prod (cond μ R)]
      (fun p => -S.rootChargeRow r p.2) := by
    filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le hcancel,
      (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
        (S.ae_original_root_adjacency a hW hd hgap),
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (S.hfibers a.val a.property).1),
      Measure.quasiMeasurePreserving_snd.ae
        (ae_cond_mem (S.hD.inter (S.measurableSet_rootNeighborhood a)))] with p hc hg hx hy
    have hG : adjacencyKernel W p.1 p.2 = 1 := by simpa [hy.2] using hg hx
    have hh := hc hx (S.row_ne_atom_of_mem_diffuse p.2 hy.1 r) hG
    linarith
  rw [S.coveredCoefficient_root_row r a hW hd hgap hR hE (Sum.inr true)]
  unfold coveredCoefficient FiniteArity.regionPairCharge
  dsimp only
  rw [S.coveredLabel_fiber_inl a a, S.coveredLabel_fiber_true a]
  rw [integral_congr_ae he, integral_neg, integral_fun_snd]
  simp [R]
omit [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
theorem coveredEntry_h_pos (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) : 0 < S.coveredEntry r a 0 := by
  change 0 < S.coveredCoefficient a (Sum.inl r) (Sum.inr true)
  rw [S.coveredCoefficient_root_row r a hW hd hgap hR hE (Sum.inr true),
    S.coveredLabel_fiber_true a]
  let R := S.D ∩ S.rootNeighborhood a
  let : IsProbabilityMeasure (cond μ R) := cond_isProbabilityMeasure hR.ne'
  have hi : Integrable (S.rootChargeRow r) (cond μ R) := Integrable.of_bound
    (S.measurable_rootChargeRow r).aestronglyMeasurable 3 (Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(S.rootChargeRow_mem_Icc r y).1,
        (S.rootChargeRow_mem_Icc r y).2.trans (by norm_num)⟩))
  have hp : ∀ᵐ y ∂cond μ R, 0 < S.rootChargeRow r y := by
    filter_upwards [cond_absolutelyContinuous.ae_le
      (S.ae_rootChargeRow_pos_of_zero_body r hW hd hgap hzero),
      ae_cond_mem (S.hD.inter (S.measurableSet_rootNeighborhood a))] with y hy hm
    exact hy (S.row_ne_atom_of_mem_diffuse y hm.1 r)
  by_contra hn
  have hz : (∫ y, S.rootChargeRow r y ∂cond μ R) = 0 :=
    le_antisymm (le_of_not_gt hn) (integral_nonneg_of_ae (hp.mono (fun _ h => h.le)))
  have he := (integral_eq_zero_iff_of_nonneg_ae (hp.mono (fun _ h => h.le)) hi).mp hz
  obtain ⟨y, hy, he⟩ := (hp.and he).exists
  exact (ne_of_gt hy) he
theorem coveredEntry_table (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (i j : Fin 4) :
    S.coveredCoefficient a (S.coveredFourIndex r a i) (S.coveredFourIndex r a j) =
      TwoAtomCountGate.blockCharge (S.coveredEntry r a) i j := by
  obtain ⟨V, _, hmom, _, _⟩ :=
    S.exists_covered_stationary_average r a hW hd hgap hpair hzero hR hE
  have hz (u v : S.I ⊕ Bool) (huv : S.coveredGraph r a u v = false) :
      S.coveredCoefficient a u v = 0 := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero
      (S.coveredLabel_fibers_positive a hR hE u).ne'
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero
      (S.coveredLabel_fibers_positive a hR hE v).ne'
    have hG := (hmom (x, y)).1
    change S.coveredLabel a x = u at hx
    change S.coveredLabel a y = v at hy
    rw [hx, hy, huv] at hG
    simp only [Bool.false_eq_true, ↓reduceIte] at hG
    have hY := (hmom (x, y)).2
    change V.moment CappedColor.charge (x, y) =
      S.coveredCoefficient a (S.coveredLabel a x) (S.coveredLabel a y) at hY
    rw [hx, hy] at hY
    have hlo := neg_three_adjacency_moment_le_charge V (x, y)
    have hhi := charge_moment_le_adjacency V (x, y)
    rw [hG, hY] at hlo hhi
    linarith
  have hAA := hz (Sum.inl a) (Sum.inl a) (by simp [coveredGraph])
  have hBB := hz (Sum.inl r) (Sum.inl r) (by simp [coveredGraph])
  have hAE := hz (Sum.inl a) (Sum.inr false) (by simp [coveredGraph])
  have hEA := (S.coveredCoefficient_symm a (Sum.inr false) (Sum.inl a)).trans hAE
  have hBA := S.coveredCoefficient_saturated r a hpair
  have hAB := (S.coveredCoefficient_symm a (Sum.inl a) (Sum.inl r)).trans hBA
  have hAR := S.coveredCoefficient_head_R r a hW hd hgap hpair hzero hR hE
  have hRA := (S.coveredCoefficient_symm a (Sum.inr true) (Sum.inl a)).trans hAR
  have hRB := S.coveredCoefficient_symm a (Sum.inr true) (Sum.inl r)
  have hEB := S.coveredCoefficient_symm a (Sum.inr false) (Sum.inl r)
  have hER := S.coveredCoefficient_symm a (Sum.inr false) (Sum.inr true)
  fin_cases i <;> fin_cases j <;>
    simp [coveredFourIndex, TwoAtomCountGate.blockCharge, coveredEntry,
      hAA, hBB, hAE, hEA, hBA, hAB, hAR, hRA, hRB, hEB, hER]
omit [BorelSpace Ω] in
theorem coveredEntry_eq_rooted_coefficients (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    S.coveredEntry r a = FiniteArity.rootedRegionCoefficients μ
      (PhysicalRepresentative.charge W m)
      ![{x | S.ρ x = r.val}, S.D ∩ S.rootNeighborhood a, S.D \ S.rootNeighborhood a] := by
  have he (T U : Set Ω) :
      (∫ p, chargeKernel W p.1 p.2 ∂(cond μ T).prod (cond μ U)) =
        ∫ p, PhysicalRepresentative.charge W m p.1 p.2 ∂(cond μ T).prod (cond μ U) := by
    apply integral_congr_ae
    exact (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
      ((PhysicalRepresentative.charge_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support).mono (fun _ hp => hp.symm))
  funext i
  fin_cases i <;>
    simp [coveredEntry, coveredCoefficient, FiniteArity.rootedRegionCoefficients,
      FiniteArity.regionPairCharge, S.coveredLabel_fiber_inl, S.coveredLabel_fiber_true,
      S.coveredLabel_fiber_false, he]
omit [BorelSpace Ω] in
theorem coveredEntry_feasible (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) :
    S.coveredEntry r a ∈ TwoAtomCountGate.feasible := by
  rw [S.coveredEntry_eq_rooted_coefficients r a hW hd hgap]
  obtain ⟨hn, ht⟩ := S.covered_region_coefficients_of_zero_body r a hW hd hgap hzero hR hE
  apply TwoAtomCountGate.mem_feasible_of_nonnegative _ hn
  intro k l
  simpa only [TwoAtomCountGate.countTest_apply] using ht k l
theorem coveredEntry_block_mem (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (i j : Fin 4) :
    TwoAtomCountGate.blockCharge (S.coveredEntry r a) i j ∈ Icc (-3 : ℝ) 1 := by
  rw [← S.coveredEntry_table r a hW hd hgap hpair hzero hR hE i j]
  exact S.coveredCoefficient_mem a hR hE _ _
omit [BorelSpace Ω] in
theorem coveredEntry_nonnegative (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (i : Fin 5) : 0 ≤ S.coveredEntry r a i := by
  rw [S.coveredEntry_eq_rooted_coefficients r a hW hd hgap]
  exact (S.covered_region_coefficients_of_zero_body r a hW hd hgap hzero hR hE).1 i
theorem exists_covered_four_region_entry (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if TwoAtomCountGate.blockAdjacency
            (S.coveredFourLabel a p.1) (S.coveredFourLabel a p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p = TwoAtomCountGate.blockCharge (S.coveredEntry r a)
          (S.coveredFourLabel a p.1) (S.coveredFourLabel a p.2)) ∧
      (∀ p, ∀ᵐ z ∂V.kernel p,
        CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z) ∧
      0 < S.coveredEntry r a 0 ∧ S.coveredEntry r a ∈ TwoAtomCountGate.feasible ∧
      TwoAtomCountGate.objective (μ.real {v | S.ρ v = a.val})
        (μ.real {v | S.ρ v = r.val}) (μ.real (S.D ∩ S.rootNeighborhood a))
        (μ.real (S.D \ S.rootNeighborhood a)) (S.coveredEntry r a) = c := by
  obtain ⟨V, hV, hmom, _, hphysical⟩ :=
    S.exists_covered_stationary_average r a hW hd hgap hpair hzero hR hE
  have he (x : Ω) : S.coveredLabel a x =
      S.coveredFourIndex r a (S.coveredFourLabel a x) :=
    (S.coveredFourIndex_code r a hatoms (S.coveredLabel a x)).symm
  have htable (p : Ω × Ω) := S.coveredEntry_table r a hW hd hgap hpair hzero hR hE
    (S.coveredFourLabel a p.1) (S.coveredFourLabel a p.2)
  have hmom' (p : Ω × Ω) :
      V.moment CappedColor.adjacency p =
        (if TwoAtomCountGate.blockAdjacency
          (S.coveredFourLabel a p.1) (S.coveredFourLabel a p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = TwoAtomCountGate.blockCharge (S.coveredEntry r a)
        (S.coveredFourLabel a p.1) (S.coveredFourLabel a p.2) := by
    have hg := (hmom p).1
    rw [he p.1, he p.2, S.coveredGraph_fourIndex r a hpair.1] at hg
    have hy := (hmom p).2
    change V.moment CappedColor.charge p =
      S.coveredCoefficient a (S.coveredLabel a p.1) (S.coveredLabel a p.2) at hy
    rw [he p.1, he p.2, htable p] at hy
    exact ⟨hg, hy⟩
  refine ⟨V, hV, hmom', hphysical, S.coveredEntry_h_pos r a hW hd hgap hzero hR hE,
    S.coveredEntry_feasible r a hW hd hgap hzero hR hE, ?_⟩
  have hi := TwoAtomCountGate.block_physicalObjective
    (μ := μ) (S.coveredFourLabel a) (S.measurable_coveredFourLabel a) (S.coveredEntry r a)
  obtain ⟨h0, h1, h2, h3⟩ := S.coveredFourLabel_fibers r a hpair.1 hatoms
  dsimp only at hi
  rw [h0, h1, h2, h3] at hi
  rw [← hi, ← hV.objective_eq]
  change (∫ p : Ω × Ω, TwoAtomCountGate.blockCharge (S.coveredEntry r a)
    (S.coveredFourLabel a p.1) (S.coveredFourLabel a p.2) ∂μ.prod μ) / 2 =
      (∫ p, V.moment CappedColor.charge p ∂μ.prod μ) / 2
  congr 1
  exact integral_congr_ae (Eventually.of_forall (fun p => (hmom' p).2.symm))
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredTwoNeighborEntry
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
theorem coveredTwoNeighborCoefficient_countable (S : SelectedHighLowStructure W m)
    (r a z1 z2 : S.I) (hra : r ≠ a) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) (i j : Fin 5) :
    S.coveredTwoBoundaryCoefficient r a z1 i j = S.coveredCountableBoundaryCoefficient
      (S.coveredTwoNeighborIndex r a z1 z2 i) (S.coveredTwoNeighborIndex r a z1 z2 j) := by
  unfold coveredTwoBoundaryCoefficient coveredCountableBoundaryCoefficient FiniteArity.regionPairCharge
  dsimp only
  rw [S.coveredTwoNeighborIndex_fibers r a z1 z2 hra hz1r hz1a hz2r hz2a hz12 hatoms i,
    S.coveredTwoNeighborIndex_fibers r a z1 z2 hra hz1r hz1a hz2r hz2a hz12 hatoms j]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_covered_two_neighbor_stationary_average (S : SelectedHighLowStructure W m)
    (r a z1 z2 : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0) (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if CoveredTwoExteriorNeighbor.blockAdjacency
            (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2) = true
          then 1 else 0) ∧
        V.moment CappedColor.charge p = S.coveredTwoBoundaryCoefficient r a z1
          (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2)) ∧
      (∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d)) ∧
      ∀ p, ∀ᵐ z ∂V.kernel p,
        CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z := by
  obtain ⟨V, hV, hmom, hrow, hphysical⟩ :=
    S.exists_covered_countable_boundary_stationary_average true r a hW hd hgap hpair hzero
      (hR.trans_le (measure_mono inter_subset_left)) (by simpa using hE)
  refine ⟨V, hV, ?_, hrow, hphysical⟩
  intro p
  have hx := S.coveredTwoNeighborIndex_label r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms p.1
  have hy := S.coveredTwoNeighborIndex_label r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms p.2
  have hg := (hmom p).1
  rw [hx, hy, S.coveredGraph_twoNeighborIndex r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12] at hg
  have hc := (hmom p).2
  rw [hx, hy, ← S.coveredTwoNeighborCoefficient_countable r a z1 z2 hpair.1
    hz1r hz1a hz2r hz2a hz12 hatoms] at hc
  exact ⟨hg, hc⟩
omit [BorelSpace Ω] in
private theorem countable_root_diffuse_coefficient (S : SelectedHighLowStructure W m)
    (k : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hD : 0 < μ S.D) :
    S.coveredCountableBoundaryCoefficient (Sum.inl k) (Sum.inr ()) =
      ∫ y, S.rootChargeRow k y ∂cond μ S.D := by
  let I := {x | S.ρ x = k.val}
  let : IsProbabilityMeasure (cond μ I) := cond_isProbabilityMeasure (S.hfibers k.val k.property).2.1.ne'
  let : IsProbabilityMeasure (cond μ S.D) := cond_isProbabilityMeasure hD.ne'
  have hi : Integrable (Function.uncurry (PhysicalRepresentative.charge W m))
      ((cond μ I).prod (cond μ S.D)) := Integrable.of_bound
    (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
    (Eventually.of_forall (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2))
  unfold coveredCountableBoundaryCoefficient FiniteArity.regionPairCharge
  dsimp only
  rw [S.coveredCountableBoundaryLabel_fiber_inl k, S.coveredCountableBoundaryLabel_fiber_inr]
  have he : (fun p : Ω × Ω => PhysicalRepresentative.charge W m p.1 p.2)
      =ᵐ[(cond μ I).prod (cond μ S.D)] (fun p => chargeKernel W p.1 p.2) :=
    (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
      (PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support)
  rw [← integral_congr_ae he]
  exact integral_prod_symm _ hi
theorem coveredTwoNeighborCoefficient_head_R (S : SelectedHighLowStructure W m)
    (r a z1 z2 : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0) (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    S.coveredTwoBoundaryCoefficient r a z1 0 4 = -S.coveredTwoBoundaryCoefficient r a z1 1 4 := by
  have hD := hR.trans_le (measure_mono inter_subset_left)
  rw [S.coveredTwoNeighborCoefficient_countable r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms,
    S.coveredTwoNeighborCoefficient_countable r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms]
  change S.coveredCountableBoundaryCoefficient (Sum.inl a) (Sum.inr ()) =
    -S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inr ())
  rw [countable_root_diffuse_coefficient S r hW hd hgap hD]
  let A := {x | S.ρ x = a.val}
  let : IsProbabilityMeasure (cond μ A) := cond_isProbabilityMeasure (S.hfibers a.val a.property).2.1.ne'
  let : IsProbabilityMeasure (cond μ S.D) := cond_isProbabilityMeasure hD.ne'
  have hc := S.ae_saturated_head_charge_cancel_of_zero_body r a hW hd hgap
    (S.root_neutral_of_zero_body r hW hd hgap hzero) hpair hzero
  have he : (fun p : Ω × Ω => chargeKernel W p.1 p.2) =ᵐ[(cond μ A).prod (cond μ S.D)]
      (fun p => -S.rootChargeRow r p.2) := by
    filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le hc,
      (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
        (S.ae_original_root_adjacency a hW hd hgap),
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (S.hfibers a.val a.property).1),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem S.hD),
      Measure.quasiMeasurePreserving_snd.ae (cond_absolutelyContinuous.ae_le
        (measure_eq_zero_iff_ae_notMem.mp hE))] with p hp hg hx hy hn
    have hN : p.2 ∈ S.rootNeighborhood a := by by_contra hnot; exact hn ⟨hy, hnot⟩
    have hG : adjacencyKernel W p.1 p.2 = 1 := by simpa [hN] using hg hx
    have hh := hp hx (S.row_ne_atom_of_mem_diffuse p.2 hy r) hG
    linarith
  unfold coveredCountableBoundaryCoefficient FiniteArity.regionPairCharge
  dsimp only
  rw [S.coveredCountableBoundaryLabel_fiber_inl a, S.coveredCountableBoundaryLabel_fiber_inr,
    integral_congr_ae he, integral_neg, integral_fun_snd]
  simp
theorem coveredTwoNeighborEntry_table (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0) (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) (i j : Fin 5) :
    S.coveredTwoBoundaryCoefficient r a z1 i j =
      CoveredTwoExteriorNeighbor.blockCharge (S.coveredTwoBoundaryEntry r a z1) i j := by
  have hpos := S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1
    hz1r hz1a hz2r hz2a hz12 hatoms (hR.trans_le (measure_mono inter_subset_left))
  obtain ⟨V, _, hmom, _⟩ := S.exists_covered_two_neighbor_stationary_average r a z1 z2
    hW hd hgap hpair hzero hE hR hz1r hz1a hz2r hz2a hz12 hatoms
  have hz (u v : Fin 5) (huv : CoveredTwoExteriorNeighbor.blockAdjacency u v = false) :
      S.coveredTwoBoundaryCoefficient r a z1 u v = 0 := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (hpos u).ne'
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (hpos v).ne'
    have hG := (hmom (x, y)).1
    have hY := (hmom (x, y)).2
    change S.coveredTwoBoundaryLabel r a z1 x = u at hx
    change S.coveredTwoBoundaryLabel r a z1 y = v at hy
    rw [hx, hy, huv] at hG
    simp only [Bool.false_eq_true, ↓reduceIte] at hG
    rw [hx, hy] at hY
    have hlo := neg_three_adjacency_moment_le_charge V (x, y)
    have hhi := charge_moment_le_adjacency V (x, y)
    rw [hG, hY] at hlo hhi
    linarith
  have hBA : S.coveredTwoBoundaryCoefficient r a z1 1 0 = 1 := by
    rw [S.coveredTwoNeighborCoefficient_countable r a z1 z2 hpair.1
      hz1r hz1a hz2r hz2a hz12 hatoms]
    change S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl a) = 1
    rw [S.coveredCountableBoundaryCoefficient_atoms a r a]
    exact S.coveredCoefficient_saturated r a hpair
  have hAB := (S.coveredTwoBoundaryCoefficient_symm r a z1 0 1).trans hBA
  have hAR := S.coveredTwoNeighborCoefficient_head_R r a z1 z2 hW hd hgap hpair hzero hE hR
    hz1r hz1a hz2r hz2a hz12 hatoms
  have hRA := S.coveredTwoBoundaryCoefficient_symm r a z1 4 0
  have hAA := hz 0 0 rfl
  have hBB := hz 1 1 rfl
  have hCC := hz 2 2 rfl
  have hZZ := hz 3 3 rfl
  have hAC := hz 0 2 rfl
  have hCA := hz 2 0 rfl
  have hAZ := hz 0 3 rfl
  have hZA := hz 3 0 rfl
  have h21 := S.coveredTwoBoundaryCoefficient_symm r a z1 2 1
  have h31 := S.coveredTwoBoundaryCoefficient_symm r a z1 3 1
  have h41 := S.coveredTwoBoundaryCoefficient_symm r a z1 4 1
  have h32 := S.coveredTwoBoundaryCoefficient_symm r a z1 3 2
  have h42 := S.coveredTwoBoundaryCoefficient_symm r a z1 4 2
  have h43 := S.coveredTwoBoundaryCoefficient_symm r a z1 4 3
  fin_cases i <;> fin_cases j <;>
    simp_all [CoveredTwoExteriorNeighbor.blockCharge, coveredTwoBoundaryEntry]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredTwoNeighborCounts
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
theorem coveredTwoNeighborEntry_feasible (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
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
      (hR.trans_le (measure_mono inter_subset_left))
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
    S.ae_covered_two_neighbor_graph r a z1 z2 hW hd hgap hpair hzero hE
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
        (hij : CoveredTwoExteriorNeighbor.blockAdjacency i.succ j.succ = true) :
        ∀ᵐ p ∂μ.prod μ, p.1 ∈ T i → p.2 ∈ T j → A p.1 p.2 = true := by
      filter_upwards [hg, heG] with p hp he hx hy
      change label p.1 = i.succ at hx
      change label p.2 = j.succ at hy
      change W.moment CappedColor.adjacency p =
        (if CoveredTwoExteriorNeighbor.blockAdjacency (label p.1) (label p.2) = true then 1 else 0) at hp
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
        fin_cases i <;> fin_cases j <;> simp_all [CoveredTwoExteriorNeighbor.blockAdjacency])
    change FiniteArity.multiplicityCharge (FiniteArity.regionPairCharge μ Y T) k ≤ 1 at ht
    have he : (FiniteArity.regionPairCharge μ Y T) =
        fun i j => S.coveredTwoBoundaryCoefficient r a z1 i.succ j.succ :=
      funext (fun i => funext (hcoef i))
    rw [he] at ht
    simp_rw [S.coveredTwoNeighborEntry_table r a z1 z2 hW hd hgap hpair hzero hE hR
      hz1r hz1a hz2r hz2a hz12 hatoms] at ht
    cases s1 <;> cases s2 <;>
      simp [FiniteArity.multiplicityCharge, k, Fin.sum_univ_succ,
        CoveredTwoExteriorNeighbor.blockCharge, VertexClassification.test, VertexClassification.constant,
        VertexClassification.slope] at ht ⊢ <;> nlinarith only [ht]
theorem exists_covered_two_neighbor_entry (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    S.coveredTwoBoundaryEntry r a z1 ∈ VertexClassification.feasible ∧
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if CoveredTwoExteriorNeighbor.blockAdjacency
            (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2) = true
            then 1 else 0) ∧
        V.moment CappedColor.charge p = CoveredTwoExteriorNeighbor.blockCharge
          (S.coveredTwoBoundaryEntry r a z1)
          (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2)) ∧
      (∀ p, ∀ᵐ w ∂V.kernel p,
        CappedColor.charge w = conditionalCharge V p * CappedColor.adjacency w) ∧
      ∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d) := by
  obtain ⟨V, hV, hmom, hrow, hphysical⟩ :=
    S.exists_covered_two_neighbor_stationary_average r a z1 z2 hW hd hgap hpair hzero hE hR
      hz1r hz1a hz2r hz2a hz12 hatoms
  refine ⟨S.coveredTwoNeighborEntry_feasible r a z1 z2 hW hd hgap hpair hzero hE hR
    hz1r hz1a hz2r hz2a hz12 hatoms,
    V, hV, ?_, hphysical, hrow⟩
  intro p
  exact ⟨(hmom p).1, (hmom p).2.trans
    (S.coveredTwoNeighborEntry_table r a z1 z2 hW hd hgap hpair hzero hE hR
      hz1r hz1a hz2r hz2a hz12 hatoms _ _)⟩
theorem covered_two_neighbor_objective (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    μ.real {v | S.ρ v = a.val} * μ.real {v | S.ρ v = r.val} +
      CoveredTwoExteriorNeighbor.objective (μ.real {v | S.ρ v = a.val})
        (μ.real {v | S.ρ v = r.val})
        (μ.real {v | S.ρ v = z1.val}) (μ.real {v | S.ρ v = z2.val}) (μ.real S.D)
        (S.coveredTwoBoundaryEntry r a z1) = c := by
  obtain ⟨_, V, hV, hmom, _⟩ :=
    S.exists_covered_two_neighbor_entry r a z1 z2 hW hd hgap hpair hzero hE hR
      hz1r hz1a hz2r hz2a hz12 hatoms
  have hi := CoveredTwoExteriorNeighbor.block_physicalObjective (μ := μ)
    (S.coveredTwoBoundaryLabel r a z1) (S.measurable_coveredTwoBoundaryLabel r a z1)
    (S.coveredTwoBoundaryEntry r a z1)
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    S.coveredTwoBoundaryLabel_fibers r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms
  rw [h0, h1, h2, h3, h4] at hi
  rw [← hi, ← hV.objective_eq]
  change (∫ p : Ω × Ω, CoveredTwoExteriorNeighbor.blockCharge (S.coveredTwoBoundaryEntry r a z1)
      (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2) ∂μ.prod μ) / 2 =
    (∫ p, V.moment CappedColor.charge p ∂μ.prod μ) / 2
  congr 1
  exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
theorem covered_two_neighbor_head_mass_lt (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    μ.real {x | S.ρ x = a.val} < μ.real {x | S.ρ x = r.val} := by
  obtain ⟨hx, V, hV, hmom, _⟩ :=
    S.exists_covered_two_neighbor_entry r a z1 z2 hW hd hgap hpair hzero hE hR
      hz1r hz1a hz2r hz2a hz12 hatoms
  have hpos := S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1
    hz1r hz1a hz2r hz2a hz12 hatoms (hR.trans_le (measure_mono inter_subset_left))
  have hab := CoveredTwoExteriorNeighbor.a_lt_b_of_fullStationaryClass hV hd hgap
    (S.coveredTwoBoundaryLabel r a z1) (S.measurable_coveredTwoBoundaryLabel r a z1)
    hpos (S.coveredTwoBoundaryEntry r a z1) hx hmom
  obtain ⟨h0, h1, _⟩ := S.coveredTwoBoundaryLabel_fibers r a z1 z2 hpair.1
    hz1r hz1a hz2r hz2a hz12 hatoms
  rwa [h0, h1] at hab
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWTwoNeighbor
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_zero_body_two_neighbor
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
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) : False := by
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
  exact CoveredTwoExteriorNeighbor.no_smoothW_five_region hV hd hgap he hactive hglobalV hphysical
    (S.coveredTwoBoundaryLabel r a z1) (S.measurable_coveredTwoBoundaryLabel r a z1)
    (S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1
      hz1r hz1a hz2r hz2a hz12 hatoms hD)
    (S.coveredTwoBoundaryEntry r a z1) hy hmom
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredNeighborMultipartite
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
local instance : MeasurableSpace (Option (Fin 2)) := ⊤
def coveredNeighborCode (S : SelectedHighLowStructure W m) (r : S.I) :
    S.I ⊕ Bool → Option (Fin 2)
  | Sum.inl u => some (if u = r then 0 else 1)
  | Sum.inr _ => none
def coveredNeighborLabel (S : SelectedHighLowStructure W m) (r a : S.I) (x : Ω) :
    Option (Fin 2) := S.coveredNeighborCode r (S.coveredLabel a x)
theorem measurable_coveredNeighborLabel (S : SelectedHighLowStructure W m) (r a : S.I) :
    Measurable (S.coveredNeighborLabel r a) := by
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  exact (measurable_of_countable (S.coveredNeighborCode r)).comp (S.measurable_coveredLabel a)
def coveredNeighborPart (S : SelectedHighLowStructure W m) (r a : S.I) (x : Ω) :
    Option (Fin 2) ⊕ Ω :=
  if S.coveredNeighborLabel r a x = none then Sum.inr x
  else Sum.inl (S.coveredNeighborLabel r a x)
theorem measurable_coveredNeighborPart (S : SelectedHighLowStructure W m) (r a : S.I) :
    Measurable (S.coveredNeighborPart r a) := by
  exact Measurable.ite ((S.measurable_coveredNeighborLabel r a) (measurableSet_singleton none))
    measurable_inr (measurable_inl.comp (S.measurable_coveredNeighborLabel r a))
theorem coveredNeighborLabel_root_fiber (S : SelectedHighLowStructure W m) (r a : S.I) :
    S.coveredNeighborLabel r a ⁻¹' {some 0} = {x | S.ρ x = r.val} := by
  have hc (i : S.I ⊕ Bool) : S.coveredNeighborCode r i = some 0 ↔ i = Sum.inl r := by
    cases i with
    | inl u => by_cases h : u = r <;> simp [coveredNeighborCode, h]
    | inr b => simp [coveredNeighborCode]
  ext x
  exact (hc (S.coveredLabel a x)).trans (S.coveredLabel_eq_inl_iff a r x)
theorem coveredNeighborLabel_merged_fiber (S : SelectedHighLowStructure W m) (r a : S.I) :
    S.coveredNeighborLabel r a ⁻¹' {some 1} = {x | S.ρ x ∈ S.I ∧ S.ρ x ≠ r.val} := by
  have hc (i : S.I ⊕ Bool) : S.coveredNeighborCode r i = some 1 ↔
      ∃ u : S.I, u ≠ r ∧ i = Sum.inl u := by
    cases i with
    | inl u => by_cases h : u = r <;> simp [coveredNeighborCode, h]
    | inr b => simp [coveredNeighborCode]
  ext x
  change S.coveredNeighborCode r (S.coveredLabel a x) = some 1 ↔ _
  rw [hc]
  constructor
  · rintro ⟨u, hu, hx⟩
    have he := (S.coveredLabel_eq_inl_iff a u x).mp hx
    exact ⟨he.symm ▸ u.property, fun h => hu (Subtype.ext (he.symm.trans h))⟩
  · rintro ⟨hin, hne⟩
    let u : S.I := ⟨S.ρ x, hin⟩
    refine ⟨u, fun h => hne (congrArg Subtype.val h), ?_⟩
    exact (S.coveredLabel_eq_inl_iff a u x).mpr rfl
theorem coveredNeighborLabel_dust_fiber (S : SelectedHighLowStructure W m) (r a : S.I) :
    S.coveredNeighborLabel r a ⁻¹' {none} = S.D := by
  have hc (i : S.I ⊕ Bool) : S.coveredNeighborCode r i = none ↔ ∃ b, i = Sum.inr b := by
    cases i <;> simp [coveredNeighborCode]
  ext x
  change S.coveredNeighborCode r (S.coveredLabel a x) = none ↔ x ∈ S.D
  rw [hc]
  simp [S.coveredLabel_eq_inr_iff]
private theorem neighbor_part_ne_iff (S : SelectedHighLowStructure W m) (r a : S.I)
    {x y : Ω} (hxy : x ≠ y) :
    S.coveredNeighborPart r a x ≠ S.coveredNeighborPart r a y ↔
      S.coveredNeighborLabel r a x ≠ S.coveredNeighborLabel r a y ∨
        S.coveredNeighborLabel r a x = none := by
  cases hx : S.coveredNeighborLabel r a x <;>
    cases hy : S.coveredNeighborLabel r a y <;>
      simp [coveredNeighborPart, hx, hy, hxy]
private theorem coveredGraph_eq_neighborCode (S : SelectedHighLowStructure W m) (r a z : S.I)
    (hra : r ≠ a) (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z)
    (i j : S.I ⊕ Bool) (hi : i ≠ Sum.inr false) (hj : j ≠ Sum.inr false) :
    (if S.coveredGraph r a i j = true then (1 : ℝ) else 0) =
      if S.coveredNeighborCode r i ≠ S.coveredNeighborCode r j ∨
        S.coveredNeighborCode r i = none then 1 else 0 := by
  cases i with
  | inl u =>
    cases j with
    | inl v =>
      rcases hatoms u with hu | hu | hu <;>
        rcases hatoms v with hv | hv | hv <;>
          rw [hu, hv] <;> by_cases hzr : z = r <;> by_cases hza : z = a <;>
            simp_all [coveredGraph, coveredNeighborCode] <;> first
            | exact Ne.symm hra
            | exact Ne.symm hzr
    | inr b => cases b <;> simp_all [coveredGraph, coveredNeighborCode]
  | inr b =>
    cases j with
    | inl u => cases b <;> simp_all [coveredGraph, coveredNeighborCode]
    | inr c => cases b <;> cases c <;> simp_all [coveredGraph, coveredNeighborCode]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ae_coveredNeighbor_support (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if S.coveredNeighborLabel r a p.1 ≠ S.coveredNeighborLabel r a p.2 ∨
        S.coveredNeighborLabel r a p.1 = none then 1 else 0 := by
  have hn : ∀ᵐ x ∂μ, S.coveredLabel a x ≠ Sum.inr false := by
    change ∀ᵐ x ∂μ, x ∉ (S.coveredLabel a ⁻¹' {Sum.inr false})
    rw [S.coveredLabel_fiber_false]
    apply measure_eq_zero_iff_ae_notMem.mp
    exact hE
  filter_upwards [S.ae_covered_graph r a hW hd hgap hpair hzero,
    Measure.quasiMeasurePreserving_fst.ae hn,
    Measure.quasiMeasurePreserving_snd.ae hn] with p hp hi hj
  change adjacencyKernel W p.1 p.2 = _
  rw [hp]
  exact S.coveredGraph_eq_neighborCode r a z hpair.1 hatoms _ _ hi hj
theorem ae_coveredNeighbor_partition_support (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ w ∂W.kernel p,
      CappedColor.adjacency w = 1 ↔
        S.coveredNeighborPart r a p.1 ≠ S.coveredNeighborPart r a p.2 := by
  filter_upwards [S.ae_coveredNeighbor_support r a z hW hd hgap hpair hzero hE hatoms,
    HalfGraphMultipartite.ae_coordinates_ne (μ := μ)] with p hp hne
  simp only [← S.neighbor_part_ne_iff r a hne] at hp
  by_cases hpart : S.coveredNeighborPart r a p.1 ≠ S.coveredNeighborPart r a p.2
  · rw [ite_eq_left hpart] at hp
    filter_upwards [ae_adjacency_one_of_moment_one W p hp] with w hw
    exact ⟨fun _ => hpart, fun _ => hw⟩
  · rw [ite_eq_right hpart] at hp
    filter_upwards [ae_adjacency_zero_of_moment_zero W p hp] with w hw
    exact iff_of_false (by simp [hw]) hpart
theorem coveredNeighbor_objective_le_benchmark
    (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    objective W ≤ benchmark (density W) :=
  objective_le_benchmark_of_partition_support W hW.full (S.coveredNeighborPart r a)
    (S.ae_coveredNeighbor_partition_support r a z hW hd hgap hpair hzero hE hatoms)
theorem not_coveredNeighbor_boundary (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) : False := by
  have h := S.coveredNeighbor_objective_le_benchmark r a z hW hd hgap hpair hzero hE hatoms
  rw [hW.objective_eq, hW.density_eq] at h
  exact (not_le_of_gt hgap) h
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredBoundaryRepresentedRepeat
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem covered_boundary_repeat_witness_of_model (S : SelectedHighLowStructure W m)
    (mode : Bool) (r a : S.I)
    (V : Model Ω μ) {d c : ℝ} (hV : FullStationaryClass d c V m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if S.coveredCountableBoundaryGraph mode r a
          (S.coveredCountableBoundaryLabel p.1) (S.coveredCountableBoundaryLabel p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = S.coveredCountableBoundaryCoefficient
        (S.coveredCountableBoundaryLabel p.1) (S.coveredCountableBoundaryLabel p.2))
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
          S.coveredCountableBoundaryCoefficient (Sum.inl u) (S.coveredCountableBoundaryLabel (v i)) := by
  have hlabel (k : S.I) (x : Ω) (hx : S.ρ x = k.val) :
      S.coveredCountableBoundaryLabel x = Sum.inl k := (S.coveredCountableBoundaryLabel_eq_inl_iff k x).mpr hx
  have hind (k : S.I) : ∀ p : Ω × Ω, S.ρ p.1 = k.val → S.ρ p.2 = k.val →
      adjacencyKernel V p.1 p.2 = 0 := by
    intro p hx hy
    change V.moment CappedColor.adjacency p = 0
    rw [(hmom p).1, hlabel k p.1 hx, hlabel k p.2 hy]
    simp [coveredCountableBoundaryGraph, coveredBoundaryExpand, coveredGraph]
  have hbody : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      chargeKernel V p.1 p.2 ≤ 0 := by
    filter_upwards with p hx hy
    change V.moment CappedColor.charge p ≤ 0
    rw [(hmom p).2]
    exact S.coveredCountableBoundaryCoefficient_nonpositive r hzero _ _
      (fun he => hx ((S.coveredCountableBoundaryLabel_eq_inl_iff r p.1).mp he))
      (fun he => hy ((S.coveredCountableBoundaryLabel_eq_inl_iff r p.2).mp he))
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
      S.coveredCountableBoundaryCoefficient (Sum.inl u) (S.coveredCountableBoundaryLabel p.2) := by
    filter_upwards with p hx
    change V.moment CappedColor.charge p = _
    rw [(hmom p).2, hlabel u p.1 hx]
  simpa only [mem_ofPred_eq] using exists_two_copy_witness_of_independent V hV hd hgap
    {x | S.ρ x = r.val} {x | S.ρ x = u.val} hdisj hD
    (S.hfibers u.val u.property).2.1 hindD (Eventually.of_forall (hind r)) hbody
    (fun y => S.coveredCountableBoundaryCoefficient (Sum.inl u) (S.coveredCountableBoundaryLabel y)) hrow hell Good hGood
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- FiniteRepeatContextShape
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.FiniteArity
theorem exists_root_of_incidence_pos {α : Type*} [DecidableEq α]
    (E : Finset α) (R : Set α) (w : α → ℝ)
    (hbody : ∀ a ∈ E, a ∉ R → w a ≤ 0) (hpositive : 0 < ∑ a ∈ E, w a) :
    ∃ a ∈ E, a ∈ R := by
  by_contra hnot
  have hsum : (∑ a ∈ E, w a) ≤ 0 := Finset.sum_nonpos
    (fun a ha => hbody a ha (fun haR => hnot ⟨a, ha, haR⟩))
  linarith
theorem nonroot_card_le_one_of_incidence_gt {α : Type*} [DecidableEq α]
    (E : Finset α) (R : Set α) [DecidablePred (· ∈ R)] (w : α → ℝ)
    (ell : ℝ) (hell : ell ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : ∀ a ∈ E, ∀ b ∈ E, a ∈ R → b ∈ R → a = b)
    (hstar : ∀ a ∈ E, a ∈ R → w a ≤ 1)
    (hbody : ∀ a ∈ E, a ∉ R → w a ≤ -(1 - ell) / 2)
    (hincidence : ell < ∑ a ∈ E, w a) :
    (E.filter (fun a => a ∉ R)).card ≤ 1 := by
  classical
  have hnonpos (a : α) (ha : a ∈ E) (haR : a ∉ R) : w a ≤ 0 :=
    (hbody a ha haR).trans (by linarith [hell.2])
  obtain ⟨r, hr, hrR⟩ := exists_root_of_incidence_pos E R w hnonpos
    (hell.1.trans hincidence)
  by_contra hnot
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show
    1 < (E.filter (fun a => a ∉ R)).card by omega)
  obtain ⟨haE, haR⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbE, hbR⟩ := Finset.mem_filter.mp hb
  have har : a ≠ r := fun he => haR (he ▸ hrR)
  have hbr : b ≠ r := fun he => hbR (he ▸ hrR)
  have hsum : (∑ i ∈ E, w i) ≤ ∑ i ∈ E,
      ((if i = r then (1 : ℝ) else 0) +
        (if i = a then -(1 - ell) / 2 else 0) +
        (if i = b then -(1 - ell) / 2 else 0)) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hir : i = r
    · subst i
      simpa [Ne.symm har, Ne.symm hbr] using hstar r hr hrR
    · by_cases hia : i = a
      · subst i
        simpa [har, hab] using hbody a haE haR
      · by_cases hib : i = b
        · subst i
          simpa [hbr, Ne.symm hab] using hbody b hbE hbR
        · simp only [hir, hia, hib, ite_false, add_zero]
          exact hnonpos i hi (fun hiR => hir (hroot i hi r hr hiR hrR))
  simp only [Finset.sum_add_distrib] at hsum
  simp [hr, haE, hbE] at hsum
  linarith
end Erdos1017.FiniteArity
end
end
-- SelectedHomogeneousRepeatWitness
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem exists_two_copy_completion_witness_with_good
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (Good : ∀ n, (Fin n → Ω) → Prop)
    (hGood : ∀ n, ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Good n v) :
    let A := PhysicalRepresentative.adjacency W m
    let Y := PhysicalRepresentative.charge W m
    let D := {x | S.ρ x = u.val}
    ∃ n, 2 ≤ n ∧ ∃ v : Fin n → Ω,
      FiniteArity.TupleClique (FiniteArity.completeAdjacency A D) v ∧
      Good n v ∧
      ∃ T : Finset (Fin n), T ⊆ Finset.univ.filter (fun i => v i ∈ D) ∧ T.card = 2 ∧
        1 < FiniteArity.pairCharge (T ∪ Finset.univ.filter (fun i => v i ∉ D))
          (fun i j => if i = j then 0 else FiniteArity.completeCharge A Y D (-m) (v i) (v j)) ∧
        -m < ∑ i ∈ Finset.univ.filter (fun i => v i ∉ D), S.rootChargeRow u (v i) := by
  let Y := PhysicalRepresentative.charge W m
  let R := {x | S.ρ x = r.val}
  let D := {x | S.ρ x = u.val}
  have hs := hW.strict_gap_structure hd hgap
  have hdisj : Disjoint R D := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hru (Subtype.ext (hx.symm.trans hy))
  have hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → Y p.1 p.2 ≤ 0 := by
    filter_upwards [S.zero_body_ae_charge_nonpositive r hzero,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hb he hx hy
    exact he.trans_le (hb hx hy)
  obtain ⟨n, hn, hpositive⟩ := S.exists_positive_completion_violation u hW hd hgap
  have hgood := FiniteArity.ae_two_copy_subset_of_homogeneous_completion μ
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.charge W m)
    (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.charge_symm W m)
    (fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2)
    {x | S.ρ x = r.val} {x | S.ρ x = u.val} hdisj (-m) hell (S.rootChargeRow u)
    (S.ae_root_fiber_physical_independent r hW hd hgap)
    (S.ae_root_fiber_physical_independent u hW hd hgap) hbody
    (S.ae_root_charge u hW hd hgap)
    (PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic) n
  obtain ⟨v, hv, htest⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpositive.ne'
    (ae_restrict_of_ae (hgood.and (hGood n)))
  obtain ⟨T, hTD, hcard, hbad, hincidence⟩ := htest.1 hv.1 hv.2
  exact ⟨n, hn, v, hv.1, htest.2, T, hTD, hcard, hbad, hincidence⟩
theorem exists_two_copy_completion_witness
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    let A := PhysicalRepresentative.adjacency W m
    let Y := PhysicalRepresentative.charge W m
    let D := {x | S.ρ x = u.val}
    ∃ n, 2 ≤ n ∧ ∃ v : Fin n → Ω,
      FiniteArity.TupleClique (FiniteArity.completeAdjacency A D) v ∧
      ∃ T : Finset (Fin n), T ⊆ Finset.univ.filter (fun i => v i ∈ D) ∧ T.card = 2 ∧
        1 < FiniteArity.pairCharge (T ∪ Finset.univ.filter (fun i => v i ∉ D))
          (fun i j => if i = j then 0 else FiniteArity.completeCharge A Y D (-m) (v i) (v j)) ∧
        -m < ∑ i ∈ Finset.univ.filter (fun i => v i ∉ D), S.rootChargeRow u (v i) := by
  obtain ⟨n, hn, v, hclique, _, T, hTD, hcard, hbad, hincidence⟩ :=
    S.exists_two_copy_completion_witness_with_good r u hru hW hd hgap hell hzero
      (fun _ _ => True) (fun _ => Eventually.of_forall (fun _ => True.intro))
  exact ⟨n, hn, v, hclique, T, hTD, hcard, hbad, hincidence⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedRepeatContextShape
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ell_lt_one_of_exterior_atom
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) : -m < 1 := by
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers u.val u.property).2.1.ne'
    (S.ae_rootChargeRow_gt_of_zero_body r u hru hW hd hgap hzero)
  exact hx.trans_le (S.rootChargeRow_mem_Icc r x).2
theorem exists_small_exterior_completion_witness
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 / 2 < -m)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (Good : ∀ n, (Fin n → Ω) → Prop)
    (hGood : ∀ n, ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Good n v) :
    let A := PhysicalRepresentative.adjacency W m
    let Y := PhysicalRepresentative.charge W m
    let D := {x | S.ρ x = u.val}
    ∃ n, 2 ≤ n ∧ ∃ v : Fin n → Ω,
      FiniteArity.TupleClique (FiniteArity.completeAdjacency A D) v ∧ Good n v ∧
      ∃ T : Finset (Fin n), T ⊆ Finset.univ.filter (fun i => v i ∈ D) ∧ T.card = 2 ∧
        1 < FiniteArity.pairCharge (T ∪ Finset.univ.filter (fun i => v i ∉ D))
          (fun i j => if i = j then 0 else FiniteArity.completeCharge A Y D (-m) (v i) (v j)) ∧
        -m < ∑ i ∈ Finset.univ.filter (fun i => v i ∉ D), S.rootChargeRow u (v i) ∧
        (∃ b ∈ Finset.univ.filter (fun i => v i ∉ D), S.ρ (v b) = r.val) ∧
        ((Finset.univ.filter (fun i => v i ∉ D)).filter
          (fun i => S.ρ (v i) ≠ r.val)).card ≤ 1 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hs := hW.strict_gap_structure hd hgap
  have hpenalty : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      A p.1 p.2 = true → Y p.1 p.2 ≤ -(1 + m) / 2 := by
    filter_upwards [S.ae_body_penalty_gt_half_delta_of_zero_body r hW hd hgap hzero hratio,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hp hG hY hx hy hA
    have hG1 : adjacencyKernel W p.1 p.2 = 1 := by
      change PhysicalRepresentative.adjacency W m p.1 p.2 = true at hA
      change W.moment CappedColor.adjacency p = 1
      simpa only [hA, ite_true] using hG
    have h := hp hx hy hG1
    change Y p.1 p.2 = chargeKernel W p.1 p.2 at hY
    linarith
  let P : Ω × Ω → Prop := fun p =>
    (S.ρ p.1 = r.val → S.ρ p.2 = r.val → A p.1 p.2 = false) ∧
    (S.ρ p.1 = u.val → Y p.1 p.2 = S.rootChargeRow u p.2) ∧
    (S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val → A p.1 p.2 = true →
      Y p.1 p.2 ≤ -(1 + m) / 2)
  have hP : ∀ᵐ p ∂μ.prod μ, P p :=
    (S.ae_root_fiber_physical_independent r hW hd hgap).and
      ((S.ae_root_charge u hW hd hgap).and hpenalty)
  let Q : ∀ n, (Fin n → Ω) → Prop := fun n v =>
    (∀ i j : Fin n, i ≠ j → P (v i, v j)) ∧ Good n v
  have hQ (n : ℕ) : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Q n v :=
    (FiniteArity.ae_all_pairs μ n P hP).and (hGood n)
  obtain ⟨n, hn, v, hclique, hgood, T, hTC, hcard, hbad, hincidence⟩ :=
    S.exists_two_copy_completion_witness_with_good r u hru hW hd hgap hell hzero Q hQ
  let E := Finset.univ.filter (fun i : Fin n => S.ρ (v i) ≠ u.val)
  have hE (i : Fin n) (hi : i ∈ E) : S.ρ (v i) ≠ u.val := (Finset.mem_filter.mp hi).2
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have haU : S.ρ (v a) = u.val := (Finset.mem_filter.mp (hTC ha)).2
  have haR : S.ρ (v a) ≠ r.val := fun he => hru (Subtype.ext (he.symm.trans haU))
  have hne (i : Fin n) (hi : i ∈ E) : a ≠ i := fun he => hE i hi (he ▸ haU)
  have hroot : ∀ i ∈ E, ∀ j ∈ E, S.ρ (v i) = r.val → S.ρ (v j) = r.val → i = j := by
    intro i hi j _hj hiR hjR
    by_contra hij
    have hz := (hgood.1 i j hij).1 hiR hjR
    change PhysicalRepresentative.adjacency W m (v i) (v j) = false at hz
    have hDD : ¬(v i ∈ {x | S.ρ x = u.val} ∧ v j ∈ {x | S.ρ x = u.val}) :=
      fun h => hE i hi h.1
    have hc := hclique i j hij
    simp only [FiniteArity.completeAdjacency, ite_eq_right hDD, hz] at hc
    contradiction
  have hstar (i : Fin n) (hi : i ∈ E) (_hiR : S.ρ (v i) = r.val) :
      S.rootChargeRow u (v i) ≤ 1 := by
    rw [← (hgood.1 a i (hne i hi)).2.1 haU]
    exact (PhysicalRepresentative.charge_mem_Icc W m (v a) (v i)).2
  have hbody (i : Fin n) (hi : i ∈ E) (hiR : S.ρ (v i) ≠ r.val) :
      S.rootChargeRow u (v i) ≤ -(1 + m) / 2 := by
    have hDD : ¬(v a ∈ {x | S.ρ x = u.val} ∧ v i ∈ {x | S.ρ x = u.val}) :=
      fun h => hE i hi h.2
    have hc : A (v a) (v i) = true := by
      simpa only [FiniteArity.completeAdjacency, ite_eq_right hDD] using hclique a i (hne i hi)
    rw [← (hgood.1 a i (hne i hi)).2.1 haU]
    exact (hgood.1 a i (hne i hi)).2.2 haR hiR hc
  have hm : -m < 1 := S.ell_lt_one_of_exterior_atom r u hru hW hd hgap hzero
  have hell0 : 0 < -m := by linarith
  have hbody' (i : Fin n) (hi : i ∈ E) (hiR : S.ρ (v i) ≠ r.val) :
      S.rootChargeRow u (v i) ≤ 0 := (hbody i hi hiR).trans (by linarith)
  have hrootExists := FiniteArity.exists_root_of_incidence_pos E
    {i | S.ρ (v i) = r.val} (fun i => S.rootChargeRow u (v i)) hbody'
    (hell0.trans hincidence)
  have hsmall := FiniteArity.nonroot_card_le_one_of_incidence_gt E
    {i | S.ρ (v i) = r.val} (fun i => S.rootChargeRow u (v i)) (-m) ⟨hell0, hm⟩
    hroot hstar (by
      intro i hi hiR
      have h := hbody i hi hiR
      nlinarith) hincidence
  exact ⟨n, hn, v, hclique, hgood.2, T, hTC, hcard, hbad, hincidence, hrootExists, hsmall⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredBoundaryContextShape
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
theorem exists_covered_boundary_coefficient_context (S : SelectedHighLowStructure W m)
    (mode : Bool) (r a u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hD : 0 < μ S.D)
    (hnull : μ (if mode = true then S.D \ S.rootNeighborhood a
      else S.D ∩ S.rootNeighborhood a) = 0)
    (hell : 1 / 2 < -m)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hru : r ≠ u) :
    ∃ (n : ℕ) (E : Finset (Fin n)) (q : Fin n → S.I ⊕ Unit) (Z : Fin n → Fin n → ℝ),
      (∀ i, Z i i = 0) ∧ (∀ i j, Z i j = Z j i) ∧
      (∀ i ∈ E, ∀ j ∈ E, i ≠ j → Z i j = S.coveredCountableBoundaryCoefficient (q i) (q j)) ∧
      1 < FiniteArity.pairCharge E Z +
        2 * (∑ i ∈ E, S.coveredCountableBoundaryCoefficient (Sum.inl u) (q i)) + m ∧
      (∃ b ∈ E, q b = Sum.inl r ∧ ∀ i ∈ E, q i = Sum.inl r → i = b) ∧
      (E.filter (fun i => q i ≠ Sum.inl r)).card ≤ 1 ∧
      ∀ i ∈ E, q i = Sum.inl r ∨ ∃ flag : Unit, q i = Sum.inr flag := by
  obtain ⟨V, hV, hmom, _, _⟩ :=
    S.exists_covered_countable_boundary_stationary_average mode r a hW hd hgap hpair
      hzero hD hnull
  let A := PhysicalRepresentative.adjacency V m
  let Y := PhysicalRepresentative.charge V m
  let P : Ω × Ω → Prop := fun p =>
    A p.1 p.2 = S.coveredCountableBoundaryGraph mode r a
          (S.coveredCountableBoundaryLabel p.1) (S.coveredCountableBoundaryLabel p.2) ∧
    Y p.1 p.2 = S.coveredCountableBoundaryCoefficient
      (S.coveredCountableBoundaryLabel p.1) (S.coveredCountableBoundaryLabel p.2)
  have hP : ∀ᵐ p ∂μ.prod μ, P p := by
    filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq V m
      (hV.strict_gap_structure hd hgap).strict_support,
      PhysicalRepresentative.charge_ae_eq V m
        (hV.strict_gap_structure hd hgap).strict_support] with p hp hy
    constructor
    · have he := hp.symm.trans (hmom p).1
      cases hA : A p.1 p.2 <;>
        cases hH : S.coveredCountableBoundaryGraph mode r a
          (S.coveredCountableBoundaryLabel p.1) (S.coveredCountableBoundaryLabel p.2) <;>
        simp_all [A]
    · exact hy.trans (hmom p).2
  let Good : ∀ n, (Fin n → Ω) → Prop := fun _ v => ∀ i j, i ≠ j → P (v i, v j)
  have hGood (n : ℕ) : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Good n v :=
    FiniteArity.ae_all_pairs μ n P hP
  obtain ⟨n, _, cfg, hclique, hgood, T, hTC, hcard, hbad, hincidence⟩ :=
    S.covered_boundary_repeat_witness_of_model mode r a V hV hd hgap hmom hzero u hru
      hell Good hGood
  let E := Finset.univ.filter (fun i : Fin n => S.ρ (cfg i) ≠ u.val)
  let q := fun i : Fin n => S.coveredCountableBoundaryLabel (cfg i)
  let Z := fun i j : Fin n => if i = j then 0 else
    FiniteArity.completeCharge A Y {x | S.ρ x = u.val} (-m) (cfg i) (cfg j)
  let w := fun i : Fin n => S.coveredCountableBoundaryCoefficient (Sum.inl u) (q i)
  have hp (i j : Fin n) (hij : i ≠ j) :
      A (cfg i) (cfg j) = S.coveredCountableBoundaryGraph mode r a (q i) (q j) ∧
      Y (cfg i) (cfg j) = S.coveredCountableBoundaryCoefficient (q i) (q j) := hgood i j hij
  have hE' (i : Fin n) (hi : i ∈ E) : S.ρ (cfg i) ≠ u.val := (Finset.mem_filter.mp hi).2
  have hT (i : Fin n) (hi : i ∈ T) : S.ρ (cfg i) = u.val :=
    (Finset.mem_filter.mp (hTC hi)).2
  have hlabel (i : Fin n) : q i = Sum.inl u ↔ S.ρ (cfg i) = u.val :=
    S.coveredCountableBoundaryLabel_eq_inl_iff u (cfg i)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hvU := hT v hv
  have hne (i : Fin n) (hi : i ∈ E) : v ≠ i := fun he => hE' i hi (he ▸ hvU)
  have hjoin (i : Fin n) (hi : i ∈ E) :
      S.coveredCountableBoundaryGraph mode r a (Sum.inl u) (q i) = true := by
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
    have hzfalse : A (cfg i) (cfg j) = false := by
      simpa [coveredCountableBoundaryGraph, coveredBoundaryExpand, coveredGraph] using hz
    rw [hc] at hzfalse
    contradiction
  have hstar (i : Fin n) (_hi : i ∈ E) (_hiR : q i = Sum.inl r) : w i ≤ 1 :=
    (S.coveredCountableBoundaryCoefficient_mem hD (Sum.inl u) (q i)).2
  have hbody (i : Fin n) (hi : i ∈ E) (hiR : q i ≠ Sum.inl r) :
      w i ≤ -(1 + m) / 2 := by
    have huR : (Sum.inl u : S.I ⊕ Unit) ≠ Sum.inl r := by simp [Ne.symm hru]
    have hp := S.coveredCountableBoundaryCoefficient_penalty_gt_half_delta mode r a hW hd hgap hpair hzero
      hD hnull hratio (Sum.inl u) (q i) huR hiR (hjoin i hi)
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
  have hclasses : ∀ j ∈ E, q j = Sum.inl r ∨ ∃ flag : Unit, q j = Sum.inr flag := by
    intro j hj
    by_cases hjR : q j = Sum.inl r
    · exact Or.inl hjR
    right
    cases hqj : q j with
    | inr flag => exact ⟨flag, rfl⟩
    | inl k =>
      have hkr : k ≠ r := fun he => hjR (hqj.trans (congrArg Sum.inl he))
      have hku : k ≠ u := fun he => hE' j hj ((hlabel j).mp (hqj.trans (congrArg Sum.inl he)))
      have hkb : S.coveredCountableBoundaryGraph mode r a (Sum.inl r) (Sum.inl k) = true := by
        simp [coveredCountableBoundaryGraph, coveredBoundaryExpand, coveredGraph, Ne.symm hkr, hpair.1]
      have hub : S.coveredCountableBoundaryGraph mode r a (Sum.inl r) (Sum.inl u) = true := by
        simp [coveredCountableBoundaryGraph, coveredBoundaryExpand, coveredGraph, hru, hpair.1]
      have huk := hjoin j hj
      rw [hqj] at huk
      have htri := S.coveredCountableBoundaryCoefficient_triangle mode r a hW hd hgap hpair hzero hD hnull
        (Sum.inl r) (Sum.inl u) (Sum.inl k) hub hkb huk
      have hfloor := S.coveredCountableBoundaryCoefficient_root_atom_gt r a k (Ne.symm hkr) hW hd hgap hzero
      have hsum : (∑ i ∈ E, w i) =
          S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u) +
          S.coveredCountableBoundaryCoefficient (Sum.inl u) (Sum.inl k) := by
        rw [hEeq hj hjR]
        have hjb : j ≠ b := fun he => hjR (he ▸ hbR)
        simp [Ne.symm hjb, w, hbR, hqj,
          S.coveredCountableBoundaryCoefficient_symm (Sum.inl u) (Sum.inl r)]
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
      Z i j = S.coveredCountableBoundaryCoefficient (q i) (q j) := by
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
    have hA : A (cfg i) (cfg j) = false := by
      simpa [coveredCountableBoundaryGraph, coveredBoundaryExpand, coveredGraph] using hz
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
-- SelectedCoveredBoundaryRepeat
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
theorem covered_boundary_repeat_contexts (S : SelectedHighLowStructure W m)
    (mode : Bool) (r a u : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hD : 0 < μ S.D)
    (hnull : μ (if mode = true then S.D \ S.rootNeighborhood a
      else S.D ∩ S.rootNeighborhood a) = 0)
    (hell : 1 / 2 < -m)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hru : r ≠ u) :
    let t := S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u);
    -m < 2 * t - 1 ∨ -m < 2 * t - 1 +
      S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inr ()) +
        2 * S.coveredCountableBoundaryCoefficient (Sum.inl u) (Sum.inr ()) := by
  obtain ⟨n, E, q, Z, hdiag, hsym, hentries, hbad, ⟨b, hb, hbR, hroot⟩, hsmall, hclasses⟩ :=
    S.exists_covered_boundary_coefficient_context mode r a u hW hd hgap hpair hzero
      hD hnull hell hratio hru
  dsimp only
  by_cases hex : ∃ j ∈ E, q j ≠ Sum.inl r
  · obtain ⟨j, hj, hjR⟩ := hex
    have hjb : j ≠ b := fun he => hjR (he ▸ hbR)
    have hEeq : E = {b, j} := by
      ext i
      constructor
      · intro hi
        by_cases hiR : q i = Sum.inl r
        · simp [hroot i hi hiR]
        · have he := Finset.card_le_one.mp hsmall i (Finset.mem_filter.mpr ⟨hi, hiR⟩)
            j (Finset.mem_filter.mpr ⟨hj, hjR⟩)
          simp [he]
      · intro hi
        rcases Finset.mem_insert.mp hi with he | he
        · exact he ▸ hb
        · exact (Finset.mem_singleton.mp he) ▸ hj
    obtain ⟨flag, hjflag⟩ := (hclasses j hj).resolve_left hjR
    cases flag
    have hcharge : FiniteArity.pairCharge E Z =
        S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inr ()) := by
      rw [hEeq]
      simp [FiniteArity.pairCharge, FiniteArity.crossSum, Ne.symm hjb, hdiag,
        ← hsym b j, hentries b hb j hj (Ne.symm hjb), hbR, hjflag]
    have hsum : (∑ i ∈ E, S.coveredCountableBoundaryCoefficient (Sum.inl u) (q i)) =
        S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u) +
        S.coveredCountableBoundaryCoefficient (Sum.inl u) (Sum.inr ()) := by
      rw [hEeq]
      simp [Ne.symm hjb, hbR, hjflag,
        S.coveredCountableBoundaryCoefficient_symm (Sum.inl u) (Sum.inl r)]
    rw [hcharge, hsum] at hbad
    exact Or.inr (by linarith)
  · have hEeq : E = {b} := by
      ext i
      constructor
      · intro hi
        exact Finset.mem_singleton.mpr (hroot i hi (by by_contra hn; exact hex ⟨i, hi, hn⟩))
      · intro hi
        exact (Finset.mem_singleton.mp hi) ▸ hb
    have hcharge : FiniteArity.pairCharge E Z = 0 := by
      simp [hEeq, FiniteArity.pairCharge, FiniteArity.crossSum, hdiag]
    rw [hEeq] at hbad
    simp only [Finset.sum_singleton] at hbad
    rw [show FiniteArity.pairCharge {b} Z = 0 from hEeq ▸ hcharge, hbR,
      S.coveredCountableBoundaryCoefficient_symm (Sum.inl u) (Sum.inl r)] at hbad
    exact Or.inl (by linarith)
theorem covered_boundary_atoms_eq_four (S : SelectedHighLowStructure W m)
    (mode : Bool) (r a u v : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hD : 0 < μ S.D)
    (hnull : μ (if mode = true then S.D \ S.rootNeighborhood a
      else S.D ∩ S.rootNeighborhood a) = 0)
    (hell : 1 / 2 < -m)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hru : r ≠ u) (hau : a ≠ u) (hrv : r ≠ v) (hav : a ≠ v) (huv : u ≠ v) :
    ∀ w : S.I, w = r ∨ w = a ∨ w = u ∨ w = v := by
  let ξ := S.coveredCountableBoundaryCoefficient
  let bare := fun z : S.I => -m < 2 * ξ (Sum.inl r) (Sum.inl z) - 1
  let diffuse := fun z : S.I => -m < 2 * ξ (Sum.inl r) (Sum.inl z) - 1 +
    ξ (Sum.inl r) (Sum.inr ()) + 2 * ξ (Sum.inl z) (Sum.inr ())
  have hcontexts (z : S.I) (hrz : r ≠ z) : bare z ∨ diffuse z :=
    S.covered_boundary_repeat_contexts mode r a z hW hd hgap hpair hzero hD hnull hell hratio hrz
  have hsame (z w : S.I) (hrz : r ≠ z) (haz : a ≠ z) (hrw : r ≠ w) (haw : a ≠ w)
      (hzw : z ≠ w) : ¬(bare z ∧ bare w) ∧ ¬(diffuse z ∧ diffuse w) := by
    have hBz : S.coveredCountableBoundaryGraph mode r a (Sum.inl r) (Sum.inl z) = true := by
      simp [coveredCountableBoundaryGraph, coveredBoundaryExpand, coveredGraph, hrz, hpair.1]
    have hBw : S.coveredCountableBoundaryGraph mode r a (Sum.inl r) (Sum.inl w) = true := by
      simp [coveredCountableBoundaryGraph, coveredBoundaryExpand, coveredGraph, hrw, hpair.1]
    have hzwG : S.coveredCountableBoundaryGraph mode r a (Sum.inl z) (Sum.inl w) = true := by
      simp [coveredCountableBoundaryGraph, coveredBoundaryExpand, coveredGraph,
        hzw, Ne.symm haz, Ne.symm haw]
    have htri := S.coveredCountableBoundaryCoefficient_triangle mode r a hW hd hgap hpair
      hzero hD hnull (Sum.inl r) (Sum.inl z) (Sum.inl w) hBz hBw hzwG
    have hfloor := S.coveredCountableBoundaryCoefficient_present_gt_m mode r a hW hd hgap
      hpair hzero hD hnull (Sum.inl z) (Sum.inl w) hzwG
    have hclique : FiniteArity.TupleClique (S.coveredCountableBoundaryGraph mode r a)
        ![Sum.inl r, Sum.inl z, Sum.inl w, Sum.inr ()] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at * <;>
        simp [coveredCountableBoundaryGraph, coveredBoundaryExpand, coveredGraph,
          hrz, hrw, hzw, Ne.symm hrz, Ne.symm hrw, Ne.symm hzw,
          Ne.symm haz, Ne.symm haw, hpair.1]
    have ht := S.coveredCountableBoundaryCoefficient_tuple_le_one mode r a hW hd hgap hpair
      hzero hD hnull ![Sum.inl r, Sum.inl z, Sum.inl w, Sum.inr ()] hclique
    have heq : FiniteArity.tupleCharge ξ ![Sum.inl r, Sum.inl z, Sum.inl w, Sum.inr ()] =
        ξ (Sum.inl r) (Sum.inl z) + ξ (Sum.inl r) (Sum.inl w) +
          ξ (Sum.inl r) (Sum.inr ()) + ξ (Sum.inl z) (Sum.inl w) +
          ξ (Sum.inl z) (Sum.inr ()) + ξ (Sum.inl w) (Sum.inr ()) := by
      simp [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
        Fin.sum_univ_succ, ξ, S.coveredCountableBoundaryCoefficient_symm (Sum.inl z) (Sum.inl r),
        S.coveredCountableBoundaryCoefficient_symm (Sum.inl w) (Sum.inl r),
        S.coveredCountableBoundaryCoefficient_symm (Sum.inr ()) (Sum.inl r),
        S.coveredCountableBoundaryCoefficient_symm (Sum.inl w) (Sum.inl z),
        S.coveredCountableBoundaryCoefficient_symm (Sum.inr ()) (Sum.inl z),
        S.coveredCountableBoundaryCoefficient_symm (Sum.inr ()) (Sum.inl w)]
      ring
    change FiniteArity.tupleCharge ξ _ ≤ 1 at ht
    rw [heq] at ht
    change ξ (Sum.inl r) (Sum.inl z) + ξ (Sum.inl r) (Sum.inl w) +
      ξ (Sum.inl z) (Sum.inl w) ≤ 1 at htri
    change m < ξ (Sum.inl z) (Sum.inl w) at hfloor
    constructor
    · rintro ⟨hz, hw⟩
      dsimp [bare] at hz hw
      linarith
    · rintro ⟨hz, hw⟩
      dsimp [diffuse] at hz hw
      linarith
  have hpaircontexts := hsame u v hru hau hrv hav huv
  intro w
  by_cases hwr : w = r
  · exact Or.inl hwr
  by_cases hwa : w = a
  · exact Or.inr (Or.inl hwa)
  by_cases hwu : w = u
  · exact Or.inr (Or.inr (Or.inl hwu))
  by_cases hwv : w = v
  · exact Or.inr (Or.inr (Or.inr hwv))
  exfalso
  have hwucontexts := hsame w u (Ne.symm hwr) (Ne.symm hwa) hru hau hwu
  have hwvcontexts := hsame w v (Ne.symm hwr) (Ne.symm hwa) hrv hav hwv
  rcases hcontexts u hru with hu | hu <;>
    rcases hcontexts v hrv with hv | hv <;>
    rcases hcontexts w (Ne.symm hwr) with hw | hw
  · exact hpaircontexts.1 ⟨hu, hv⟩
  · exact hpaircontexts.1 ⟨hu, hv⟩
  · exact hwucontexts.1 ⟨hw, hu⟩
  · exact hwvcontexts.2 ⟨hw, hv⟩
  · exact hwvcontexts.1 ⟨hw, hv⟩
  · exact hwucontexts.2 ⟨hw, hu⟩
  · exact hpaircontexts.2 ⟨hu, hv⟩
  · exact hpaircontexts.2 ⟨hu, hv⟩
theorem exists_covered_boundary_two_label_cover (S : SelectedHighLowStructure W m)
    (mode : Bool) (r a : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hD : 0 < μ S.D)
    (hnull : μ (if mode = true then S.D \ S.rootNeighborhood a
      else S.D ∩ S.rootNeighborhood a) = 0)
    (hell : 1 / 2 < -m)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m)) :
    ∃ u v : S.I, ∀ w : S.I, w = r ∨ w = a ∨ w = u ∨ w = v := by
  by_cases hfirst : ∃ u : S.I, u ≠ r ∧ u ≠ a
  · obtain ⟨u, hur, hua⟩ := hfirst
    by_cases hsecond : ∃ v : S.I, v ≠ r ∧ v ≠ a ∧ v ≠ u
    · obtain ⟨v, hvr, hva, hvu⟩ := hsecond
      exact ⟨u, v, S.covered_boundary_atoms_eq_four mode r a u v hW hd hgap hpair hzero
        hD hnull hell hratio (Ne.symm hur) (Ne.symm hua) (Ne.symm hvr) (Ne.symm hva)
        (Ne.symm hvu)⟩
    · refine ⟨u, u, ?_⟩
      intro w
      by_cases hwr : w = r
      · exact Or.inl hwr
      by_cases hwa : w = a
      · exact Or.inr (Or.inl hwa)
      have hwu : w = u := by by_contra hn; exact hsecond ⟨w, hwr, hwa, hn⟩
      exact Or.inr (Or.inr (Or.inl hwu))
  · refine ⟨r, a, ?_⟩
    intro w
    by_cases hwr : w = r
    · exact Or.inl hwr
    have hwa : w = a := by by_contra hn; exact hfirst ⟨w, hwr, hn⟩
    exact Or.inr (Or.inl hwa)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredSmoothWContact
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem smoothW_covered_contact_guards (S : SelectedHighLowStructure W m) (r a : S.I)
    (hra : r ≠ a) {d c : ℝ} (hW : FullStationaryClass d c W m)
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
  have hsquares := S.two_originalAtomMass_sq_le_missing_density r a hra
  rw [hW.density_eq] at hsquares
  have hb : S.originalAtomMass r < 1 / 2 := by
    by_contra h
    have hlarge : 1 / 2 ≤ S.originalAtomMass r := le_of_not_gt h
    nlinarith only [hsquares, hmissing, hlarge, sq_nonneg (S.originalAtomMass a)]
  have hproduct := mul_nonneg (sub_nonneg.mpr hb.le)
    (show 0 ≤ 1 + m by linarith [hell.2])
  have hbonus : S.originalAtomMass r * (1 + m) < 2 * (2 * (c - m * d) + m) := by
    nlinarith only [hproduct, hdelta, hgamma]
  have hg : 0 < 2 * (c - m * d) + m := by linarith only [hgamma]
  exact ⟨hell, hg, hb, hbonus, (div_lt_iff₀ hg).mpr (by nlinarith only [hbonus])⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWENull
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_zero_body_E_null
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
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a)) : False := by
  obtain ⟨hell, _, _, hratio, _⟩ :=
    S.smoothW_covered_contact_guards r a hpair.1 hW hd hgap he hactive hglobal
  have hD : 0 < μ S.D := hR.trans_le (measure_mono inter_subset_left)
  by_cases hfirst : ∃ z1 : S.I, z1 ≠ r ∧ z1 ≠ a
  · obtain ⟨z1, hz1r, hz1a⟩ := hfirst
    by_cases hsecond : ∃ z2 : S.I, z2 ≠ r ∧ z2 ≠ a ∧ z2 ≠ z1
    · obtain ⟨z2, hz2r, hz2a, hz21⟩ := hsecond
      have hatoms := S.covered_boundary_atoms_eq_four true r a z1 z2 hW hd hgap hpair
        hzero hD (by simpa using hE) hell.1 hratio
        (Ne.symm hz1r) (Ne.symm hz1a) (Ne.symm hz2r) (Ne.symm hz2a) (Ne.symm hz21)
      exact S.no_smoothW_zero_body_two_neighbor r a z1 z2 hW hd hgap he hactive hglobal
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
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredOneExteriorScalar
section
noncomputable section
namespace Erdos1017.CoveredOneExterior
def repeatCharge (t v d q D : ℝ) (r n : ℕ) : ℝ :=
  (r : ℝ) * t + (n : ℝ) * v - D * (r : ℝ) * ((r : ℝ) - 1) / 2 -
    d * (r : ℝ) * (n : ℝ) - q * (n : ℝ) * ((n : ℝ) - 1) / 2
theorem integer_family_repeat_feasible (j k : ℕ) (hj : 0 < j) (hkj : k ≤ j)
    (r n : ℕ) :
    repeatCharge (1 - (k : ℝ) * ((k : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)))
      (2 * (j : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)))
      (2 * ((j : ℝ) - k) / ((j : ℝ) * ((j : ℝ) + 1)))
      (2 / ((j : ℝ) * ((j : ℝ) + 1)))
      (2 * ((j : ℝ) - k) ^ 2 / ((j : ℝ) * ((j : ℝ) + 1))) r n ≤ 1 := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hJ : 0 < (j : ℝ) * ((j : ℝ) + 1) := by positivity
  have hcast : ((j - k : ℕ) : ℝ) = (j : ℝ) - k := by
    exact Nat.cast_sub hkj
  have hgap := TightCounts.gap_nonneg j (n + (j - k) * r)
  push_cast at hgap
  rw [hcast] at hgap
  apply (mul_le_mul_iff_of_pos_right hJ).mp
  unfold repeatCharge
  field_simp [ne_of_gt hJ]
  nlinarith only [hgap]
theorem integer_family_row_contradiction (j k : ℕ) (hk : 1 ≤ k) (hkj : k < j)
    {ell b e : ℝ} (hell : 1 / 2 < ell) (hb : 0 < b)
    (hfirst : (k : ℝ) * b ≤ e)
    (hrow : b * ((k : ℝ) * ((k : ℝ) + 1)) =
      e * ((j : ℝ) * ((j : ℝ) + 1) * ell - 2 * ((j : ℝ) - k)))
    (hrepeat : ell < 2 * ((j : ℝ) - k) ^ 2 / ((j : ℝ) * ((j : ℝ) + 1))) : False := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hjr : (k : ℝ) < j := by exact_mod_cast hkj
  have hj0 : (0 : ℝ) < j := by linarith
  have hJ : 0 < (j : ℝ) * ((j : ℝ) + 1) := by positivity
  have hrep := (lt_div_iff₀ hJ).mp hrepeat
  rcases le_or_gt j (2 * k) with hhalf | hhalf
  · have hhalf' : (j : ℝ) ≤ 2 * k := by exact_mod_cast hhalf
    have hprod := mul_nonneg
      (show 0 ≤ (j : ℝ) - 2 * ((j : ℝ) - k) by linarith)
      (show 0 ≤ (j : ℝ) + 2 * ((j : ℝ) - k) by linarith)
    have hslope := mul_pos (show 0 < ell - 1 / 2 by linarith) hJ
    nlinarith only [hrep, hprod, hslope, hjr, hkr]
  · have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
    have he : 0 < e := by nlinarith [mul_pos (show (0 : ℝ) < k by linarith) hb]
    have hK : 0 < b * ((k : ℝ) * ((k : ℝ) + 1)) := by positivity
    have hden : 0 < (j : ℝ) * ((j : ℝ) + 1) * ell - 2 * ((j : ℝ) - k) := by
      exact (pos_iff_pos_of_mul_pos (hrow ▸ hK)).mp he
    have hmul := mul_le_mul_of_nonneg_right hfirst hden.le
    rw [← hrow] at hmul
    have hcancel : (k : ℝ) *
        ((j : ℝ) * ((j : ℝ) + 1) * ell - 2 * ((j : ℝ) - k)) ≤
        (k : ℝ) * ((k : ℝ) + 1) := by
      apply (mul_le_mul_iff_of_pos_left hb).mp
      nlinarith only [hmul]
    have hbound : (j : ℝ) * ((j : ℝ) + 1) * ell ≤ 2 * j - k + 1 := by
      have hc := (mul_le_mul_iff_of_pos_left (show (0 : ℝ) < k by linarith)).mp hcancel
      linarith only [hc]
    have hquadratic := mul_nonneg (show (0 : ℝ) ≤ j by linarith)
      (show 0 ≤ (j : ℝ) - 3 by linarith)
    have hslope := mul_pos (show 0 < ell - 1 / 2 by linarith) hJ
    nlinarith only [hbound, hquadratic, hslope, hkr]
theorem contradiction_of_stationary_row (j k : ℕ) (hk : 1 ≤ k) (hkj : k < j)
    {t d ell b e : ℝ} (hell : 1 / 2 < ell) (hb : 0 < b)
    (hfirst : (k : ℝ) * b ≤ e)
    (ht : t = 1 - (k : ℝ) * ((k : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)))
    (hd : d = 2 * ((j : ℝ) - k) / ((j : ℝ) * ((j : ℝ) + 1)))
    (hrow : b * (1 - t) = e * (ell - d))
    (hrepeat : ell < 2 * ((j : ℝ) - k) ^ 2 / ((j : ℝ) * ((j : ℝ) + 1))) : False := by
  have hj : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hJ : (j : ℝ) * ((j : ℝ) + 1) ≠ 0 := by positivity
  have hscaled : b * ((k : ℝ) * ((k : ℝ) + 1)) =
      e * ((j : ℝ) * ((j : ℝ) + 1) * ell - 2 * ((j : ℝ) - k)) := by
    rw [ht, hd] at hrow
    field_simp [hJ] at hrow
    nlinarith only [hrow]
  exact integer_family_row_contradiction j k hk hkj hell hb hfirst hscaled hrepeat
end Erdos1017.CoveredOneExterior
end
end
-- CoveredOneExteriorVertex
section
noncomputable section
open Filter Set
open scoped Topology BigOperators Classical
namespace Erdos1017.CoveredOneExterior
abbrev Coefficients := Fin 4 → ℝ
def constant (s : Bool) : Coefficients →ₗ[ℝ] ℝ :=
  if s then LinearMap.proj 0 else 0
def slope (s : Bool) : Coefficients →ₗ[ℝ] ℝ :=
  (LinearMap.proj 1 : Coefficients →ₗ[ℝ] ℝ) - if s then LinearMap.proj 2 else 0
def test (s : Bool) (n : ℕ) : Coefficients →ₗ[ℝ] ℝ :=
  constant s + (n : ℝ) • slope s -
    ((n : ℝ) * ((n : ℝ) - 1) / 2) • (LinearMap.proj 3 : Coefficients →ₗ[ℝ] ℝ)
def feasible : Set Coefficients :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ s n, test s n x ≤ 1}
theorem test_eq_value (x : Coefficients) (s : Bool) (n : ℕ) :
    test s n x = TightCounts.value (constant s x) (slope s x) (x 3) n := by
  simp only [test, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, TightCounts.value]
  ring
theorem local_finiteness (x : Coefficients) (hx : ∀ i, 0 < x i) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x,
      (∀ i, 0 < y i) ∧ ∀ s n, N ≤ n → test s n y < 1 := by
  have hstate (s : Bool) : ∃ N : ℕ, ∀ᶠ y in 𝓝 x,
      ∀ n : ℕ, N ≤ n → test s n y < 1 := by
    let M := |constant s x| + |slope s x| + 1
    have hM : 0 < M := by dsimp [M]; positivity
    obtain ⟨N, hN⟩ := VertexClassification.uniform_tail M (x 3 / 2) hM (half_pos (hx 3))
    have hC : ∀ᶠ y in 𝓝 x, constant s y < M :=
      (constant s).continuous_of_finiteDimensional.continuousAt.eventually_lt_const (by
        dsimp [M]
        have := le_abs_self (constant s x)
        have := abs_nonneg (slope s x)
        linarith)
    have hS : ∀ᶠ y in 𝓝 x, slope s y < M :=
      (slope s).continuous_of_finiteDimensional.continuousAt.eventually_lt_const (by
        dsimp [M]
        have := le_abs_self (slope s x)
        have := abs_nonneg (constant s x)
        linarith)
    have hP : ∀ᶠ y in 𝓝 x, x 3 / 2 < y 3 :=
      (continuous_apply 3).continuousAt.eventually_const_lt (by linarith [hx 3])
    refine ⟨N, ?_⟩
    filter_upwards [hC, hS, hP] with y hC hS hP
    intro n hn
    rw [test_eq_value]
    exact hN _ _ _ hC.le hS.le hP.le n hn
  choose N hN using hstate
  have htail := Filter.eventually_all.mpr hN
  have hpos : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i :=
    Filter.eventually_all.mpr (fun i => (continuous_apply i).continuousAt.eventually_const_lt (hx i))
  refine ⟨Finset.univ.sup N, ?_⟩
  filter_upwards [htail, hpos] with y hy hpos
  exact ⟨hpos, fun s n hn => hy s n ((Finset.le_sup (Finset.mem_univ s)).trans hn)⟩
theorem four_active_tests (x : Coefficients) (hvertex : x ∈ feasible.extremePoints ℝ)
    (hx : ∀ i, 0 < x i) :
    ∃ N : ℕ, 4 ≤ Nat.card {i : Bool × Fin N // test i.1 i.2.val x = 1} := by
  obtain ⟨N, hN⟩ := local_finiteness x hx
  let L : Bool × Fin N → Coefficients →L[ℝ] ℝ :=
    fun i => (test i.1 i.2.val).toContinuousLinearMap
  have hlocal : ∃ U ∈ 𝓝 x, ∀ y ∈ U, (∀ i, L i y ≤ 1) → y ∈ feasible := by
    refine ⟨{y | (∀ i, 0 < y i) ∧ ∀ s n, N ≤ n → test s n y < 1}, hN, ?_⟩
    intro y hy htests
    refine ⟨fun i => (hy.1 i).le, ?_⟩
    intro s n
    by_cases hn : n < N
    · exact htests (s, ⟨n, hn⟩)
    · exact (hy.2 s n (Nat.le_of_not_gt hn)).le
  have hcard := PolyhedralVertex.finrank_le_active_card feasible x L hvertex
    (fun i => hvertex.1.2 i.1 i.2.val) hlocal
  refine ⟨N, ?_⟩
  simpa [L, Module.finrank_pi_fintype] using hcard
def tightCounts (x : Coefficients) (N : ℕ) (s : Bool) : Finset ℕ :=
  (Finset.range N).filter fun n => test s n x = 1
theorem tightCounts_card_le_two (x : Coefficients) (hx : x ∈ feasible)
    (hq : 0 < x 3) (N : ℕ) (s : Bool) : (tightCounts x N s).card ≤ 2 := by
  let T := tightCounts x N s
  by_cases hT : T.Nonempty
  · let k := T.min' hT
    have hk : k ∈ T := Finset.min'_mem T hT
    have hsub : T ⊆ {k, k + 1} := by
      intro n hn
      have hkn : k ≤ n := Finset.min'_le T n hn
      by_cases heq : k = n
      · simp [← heq]
      · have hadj := TightCounts.tight_counts_adjacent (constant s x) (slope s x)
          (x 3) hq (fun m => by rw [← test_eq_value]; exact hx.2 s m)
          k n (lt_of_le_of_ne hkn heq)
          (by rw [← test_eq_value]; exact (Finset.mem_filter.mp hk).2)
          (by rw [← test_eq_value]; exact (Finset.mem_filter.mp hn).2)
        simp [hadj]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · simp [T, Finset.not_nonempty_iff_eq_empty.mp hT]
theorem active_card_eq_sum (x : Coefficients) (N : ℕ) :
    Nat.card {i : Bool × Fin N // test i.1 i.2.val x = 1} =
      ∑ s : Bool, (tightCounts x N s).card := by
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun s (n : Fin N) => test s n.val x = 1)), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  let e : {n : Fin N // test s n.val x = 1} ≃
      {n : ℕ // n ∈ tightCounts x N s} :=
    { toFun := fun n => ⟨n.val.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr n.val.isLt, n.property⟩⟩
      invFun := fun n => ⟨⟨n.val, Finset.mem_range.mp (Finset.mem_filter.mp n.property).1⟩,
        (Finset.mem_filter.mp n.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e
theorem adjacent_contacts_of_vertex (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (hx : ∀ i, 0 < x i) (s : Bool) :
    ∃ k : ℕ, test s k x = 1 ∧ test s (k + 1) x = 1 := by
  obtain ⟨N, hN⟩ := four_active_tests x hvertex hx
  rw [active_card_eq_sum, Fintype.sum_bool] at hN
  have hfalse := tightCounts_card_le_two x hvertex.1 (hx 3) N false
  have htrue := tightCounts_card_le_two x hvertex.1 (hx 3) N true
  have hcard : (tightCounts x N s).card = 2 := by cases s <;> omega
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  have ha : test s a x = 1 := by
    have : a ∈ tightCounts x N s := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  have hb : test s b x = 1 := by
    have : b ∈ tightCounts x N s := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  have hadj (m n : ℕ) (hmn : m < n) (hm : test s m x = 1) (hn : test s n x = 1) :
      n = m + 1 :=
    TightCounts.tight_counts_adjacent _ _ _ (hx 3)
      (fun l => by rw [← test_eq_value]; exact hvertex.1.2 s l) m n hmn
      (by rwa [← test_eq_value]) (by rwa [← test_eq_value])
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact ⟨a, ha, by simpa [hadj a b hab ha hb] using hb⟩
  · exact ⟨b, hb, by simpa [hadj b a hba hb ha] using ha⟩
theorem integer_family_of_vertex (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (hx : ∀ i, 0 < x i) (ht : x 0 < 1) :
    ∃ j k : ℕ, 1 ≤ k ∧ k < j ∧
      x 3 = 2 / ((j : ℝ) * ((j : ℝ) + 1)) ∧
      x 1 = 2 * (j : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) ∧
      x 0 = 1 - (k : ℝ) * ((k : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) ∧
      x 2 = 2 * ((j : ℝ) - k) / ((j : ℝ) * ((j : ℝ) + 1)) ∧
      (∀ n, test false n x = 1 ↔ n = j ∨ n = j + 1) ∧
      (∀ n, test true n x = 1 ↔ n = k ∨ n = k + 1) := by
  obtain ⟨j, hj, hj1⟩ := adjacent_contacts_of_vertex x hvertex hx false
  obtain ⟨k, hk, hk1⟩ := adjacent_contacts_of_vertex x hvertex hx true
  have hs0 := TightCounts.slope_of_adjacent_tight _ _ _ j
    (by rwa [← test_eq_value]) (by rwa [← test_eq_value])
  have hs1 := TightCounts.slope_of_adjacent_tight _ _ _ k
    (by rwa [← test_eq_value]) (by rwa [← test_eq_value])
  simp [slope] at hs0 hs1
  have hjpos : 0 < j := by
    by_contra h
    have hj0 : j = 0 := by omega
    simp [hj0, test_eq_value, constant, slope, TightCounts.value] at hj
  have hkpos : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    simp [hk0, test_eq_value, constant, slope, TightCounts.value] at hk
    linarith
  have hjr : (0 : ℝ) < j := by exact_mod_cast hjpos
  have hJ : (j : ℝ) * ((j : ℝ) + 1) ≠ 0 := by positivity
  have hq : x 3 * ((j : ℝ) * ((j : ℝ) + 1)) = 2 := by
    simp only [test_eq_value, TightCounts.value] at hj
    simp [constant, slope] at hj
    nlinarith only [hj, hs0]
  have hqe : x 3 = 2 / ((j : ℝ) * ((j : ℝ) + 1)) := (eq_div_iff hJ).mpr hq
  have hjk : k < j := by
    have hr : (k : ℝ) < j := by nlinarith [hx 2, hx 3]
    exact_mod_cast hr
  have hv : x 1 = 2 * (j : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) := by
    rw [hs0, hqe]
    ring
  have ht' : x 0 = 1 - (k : ℝ) * ((k : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) := by
    simp only [test_eq_value, TightCounts.value] at hk
    simp [constant, slope] at hk
    rw [hqe] at hs1 hk
    field_simp [hJ] at hs1 hk ⊢
    nlinarith only [hs1, hk]
  have hd : x 2 = 2 * ((j : ℝ) - k) / ((j : ℝ) * ((j : ℝ) + 1)) := by
    rw [hqe] at hs1
    rw [hv] at hs1
    field_simp [hJ] at hs1 ⊢
    nlinarith only [hs1]
  refine ⟨j, k, hkpos, hjk, hqe, hv, ht', hd, ?_, ?_⟩
  · intro n
    have hmax := TightCounts.integer_slope_maximum_iff (constant false x) (slope false x)
      (x 3) (hx 3) j n (by simpa [slope] using hs0)
    simpa only [← test_eq_value, hj] using hmax
  · intro n
    have hmax := TightCounts.integer_slope_maximum_iff (constant true x) (slope true x)
      (x 3) (hx 3) k n (by simpa [slope] using hs1)
    simpa only [← test_eq_value, hk] using hmax
end Erdos1017.CoveredOneExterior
end
end
-- CoveredOneExteriorFace
section
noncomputable section
open Set
open scoped Topology BigOperators Classical
namespace Erdos1017.CoveredOneExterior
def objective (b x e : ℝ) : Coefficients →ₗ[ℝ] ℝ :=
  (b * x) • (LinearMap.proj 0 : Coefficients →ₗ[ℝ] ℝ) +
    (b * e) • (LinearMap.proj 1 : Coefficients →ₗ[ℝ] ℝ) -
    (x * e) • (LinearMap.proj 2 : Coefficients →ₗ[ℝ] ℝ) -
    (e ^ 2 / 2) • (LinearMap.proj 3 : Coefficients →ₗ[ℝ] ℝ)
theorem objective_apply (b x e : ℝ) (y : Coefficients) :
    objective b x e y = b * x * y 0 + b * e * y 1 - x * e * y 2 - e ^ 2 * y 3 / 2 := by
  simp only [objective, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  ring
def optimalFace (b x e V : ℝ) : Set Coefficients :=
  {y ∈ feasible | objective b x e y = V}
theorem feasible_isClosed : IsClosed feasible := by
  unfold feasible
  simp_rw [ofPred_and, ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_iInter (fun i : Fin 4 =>
      isClosed_le continuous_const (continuous_apply i : Continuous (fun y : Coefficients => y i)))
  · exact isClosed_iInter (fun s => isClosed_iInter (fun n =>
      isClosed_le (test s n).continuous_of_finiteDimensional continuous_const))
theorem optimalFace_isClosed (b x e V : ℝ) : IsClosed (optimalFace b x e V) :=
  feasible_isClosed.inter (isClosed_eq (objective b x e).continuous_of_finiteDimensional
    continuous_const)
theorem root_star_bounds {y : Coefficients} (hy : y ∈ feasible) :
    y 0 ≤ 1 ∧ y 1 ≤ 1 := by
  constructor
  · simpa [test_eq_value, constant, slope, TightCounts.value] using hy.2 true 0
  · simpa [test_eq_value, constant, slope, TightCounts.value] using hy.2 false 1
theorem optimalFace_isCompact {b x e V : ℝ} (hb : 0 < b) (hx : 0 < x) (he : 0 < e) :
    IsCompact (optimalFace b x e V) := by
  let B := b * x + b * e - V
  let upper : Coefficients := ![1, 1, B / (x * e), 2 * B / e ^ 2]
  apply (isCompact_Icc : IsCompact (Icc (0 : Coefficients) upper)).of_isClosed_subset
    (optimalFace_isClosed b x e V)
  intro y hy
  have hstar := root_star_bounds hy.1
  have hpen2 := mul_nonneg (show 0 ≤ x * e by positivity) (hy.1.1 2)
  have hpen3 := mul_nonneg (sq_nonneg e) (hy.1.1 3)
  have hstar0 := mul_le_mul_of_nonneg_left hstar.1 (show 0 ≤ b * x by positivity)
  have hstar1 := mul_le_mul_of_nonneg_left hstar.2 (show 0 ≤ b * e by positivity)
  have hobj := hy.2
  rw [objective_apply] at hobj
  refine ⟨hy.1.1, ?_⟩
  intro i
  fin_cases i
  · exact hstar.1
  · exact hstar.2
  · change y 2 ≤ B / (x * e)
    apply (le_div_iff₀ (show 0 < x * e by positivity)).mpr
    dsimp only [B]
    nlinarith only [hobj, hstar0, hstar1, hpen3]
  · change y 3 ≤ 2 * B / e ^ 2
    apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
    dsimp only [B]
    nlinarith only [hobj, hstar0, hstar1, hpen2]
theorem optimalFace_isExposed (b x e V : ℝ)
    (hmax : ∀ y ∈ feasible, objective b x e y ≤ V) :
    IsExposed ℝ feasible (optimalFace b x e V) := by
  rintro ⟨z, hz⟩
  refine ⟨(objective b x e).toContinuousLinearMap, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hye⟩
    refine ⟨hy, ?_⟩
    intro w hw
    change objective b x e w ≤ objective b x e y
    rw [hye]
    exact hmax w hw
  · rintro ⟨hy, hym⟩
    refine ⟨hy, le_antisymm (hmax y hy) ?_⟩
    have h := hym z hz.1
    change objective b x e z ≤ objective b x e y at h
    rwa [hz.2] at h
theorem exists_optimal_vertex {b x e V : ℝ} (hb : 0 < b) (hx : 0 < x) (he : 0 < e)
    (hne : (optimalFace b x e V).Nonempty)
    (hmax : ∀ y ∈ feasible, objective b x e y ≤ V) :
    ∃ y ∈ feasible.extremePoints ℝ, objective b x e y = V := by
  obtain ⟨y, hy⟩ := (optimalFace_isCompact hb hx he (V := V)).extremePoints_nonempty hne
  exact ⟨y, (optimalFace_isExposed b x e V hmax).isExtreme.extremePoints_subset_extremePoints hy,
    hy.1.2⟩
end Erdos1017.CoveredOneExterior
end
end
