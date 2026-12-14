import Conjectures.Erdos.P1017.Part036

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CountableConditionalAveraging
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.ConditionalAveraging
variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
  [Countable ι] [DiscreteMeasurableSpace ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem cond_prod_rectangle (s t : Set Ω) :
    (cond μ s).prod (cond μ t) = cond (μ.prod μ) (s ×ˢ t) := by
  simp only [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, Measure.prod_restrict, Measure.prod_prod]
  rw [ENNReal.mul_inv (Or.inr (measure_ne_top μ t)) (Or.inl (measure_ne_top μ s)),
    mul_comm ((μ t)⁻¹) ((μ s)⁻¹)]
def charge (q : Ω → ι) (Y : Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  FiniteArity.regionPairCharge μ Y (fun i => q ⁻¹' {i}) (q x) (q y)
omit [IsProbabilityMeasure μ] in
theorem measurable_charge (q : Ω → ι) (hq : Measurable q) (Y : Ω → Ω → ℝ) :
    Measurable (Function.uncurry (charge (μ := μ) q Y)) := by
  change Measurable (fun p : Ω × Ω =>
    FiniteArity.regionPairCharge μ Y (fun i => q ⁻¹' {i}) (q p.1) (q p.2))
  have hcoeff : Measurable (fun p : ι × ι =>
      FiniteArity.regionPairCharge μ Y (fun i => q ⁻¹' {i}) p.1 p.2) :=
    measurable_of_countable _
  have hQ : Measurable (fun p : Ω × Ω => (q p.1, q p.2)) :=
    (hq.comp measurable_fst).prodMk (hq.comp measurable_snd)
  simpa only [Function.comp_def] using hcoeff.comp hQ
omit [MeasurableSpace ι] [Countable ι] [DiscreteMeasurableSpace ι]
  [IsProbabilityMeasure μ] in
theorem charge_symm (q : Ω → ι) (Y : Ω → Ω → ℝ)
    (hYsym : ∀ x y, Y x y = Y y x) (x y : Ω) :
    charge (μ := μ) q Y x y = charge (μ := μ) q Y y x :=
  FiniteArity.regionPairCharge_symm μ Y hYsym _ _ _
theorem charge_eq_condExp (q : Ω → ι) (hq : Measurable q)
    (hpos : ∀ i, 0 < μ (q ⁻¹' {i})) (Y : Ω → Ω → ℝ)
    (hY : Integrable (Function.uncurry Y) (μ.prod μ)) (p : Ω × Ω) :
    charge (μ := μ) q Y p.1 p.2 =
      ((μ.prod μ)[Function.uncurry Y |
        (inferInstance : MeasurableSpace (ι × ι)).comap (fun z : Ω × Ω => (q z.1, q z.2))]) p := by
  let Q := fun z : Ω × Ω => (q z.1, q z.2)
  have hQ : Measurable Q := (hq.comp measurable_fst).prodMk (hq.comp measurable_snd)
  have hfiber : Q ⁻¹' {Q p} = (q ⁻¹' {q p.1}) ×ˢ (q ⁻¹' {q p.2}) := by
    ext z
    simp [Q]
  have hp : (μ.prod μ) (Q ⁻¹' {Q p}) ≠ 0 := by
    rw [hfiber, Measure.prod_prod]
    exact mul_ne_zero (hpos _).ne' (hpos _).ne'
  have he := PhysicalPartitionAverages.fiberAverage_eq_condExp (μ.prod μ) Q hQ hY p hp
  rw [hfiber, setAverage_eq'] at he
  change (∫ z, Function.uncurry Y z ∂cond (μ.prod μ)
    ((q ⁻¹' {q p.1}) ×ˢ (q ⁻¹' {q p.2}))) = _ at he
  rw [← cond_prod_rectangle] at he
  exact he
theorem integral_charge (q : Ω → ι) (hq : Measurable q)
    (hpos : ∀ i, 0 < μ (q ⁻¹' {i})) (Y : Ω → Ω → ℝ)
    (hY : Integrable (Function.uncurry Y) (μ.prod μ)) :
    (∫ p, charge (μ := μ) q Y p.1 p.2 ∂μ.prod μ) = ∫ p, Y p.1 p.2 ∂μ.prod μ := by
  have hQ : Measurable (fun z : Ω × Ω => (q z.1, q z.2)) :=
    (hq.comp measurable_fst).prodMk (hq.comp measurable_snd)
  rw [integral_congr_ae (Eventually.of_forall (charge_eq_condExp q hq hpos Y hY))]
  exact integral_condExp hQ.comap_le
theorem tupleCharge_le_one (q : Ω → ι) (hq : Measurable q)
    (hpos : ∀ i, 0 < μ (q ⁻¹' {i})) (H : ι → ι → Bool)
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hA : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = H (q p.1) (q p.2))
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    {n : ℕ} (v : Fin n → Ω) (hv : FiniteArity.TupleClique (fun x y => H (q x) (q y)) v) :
    FiniteArity.tupleCharge (charge (μ := μ) q Y) v ≤ 1 := by
  exact FiniteArity.conditional_clique_average_le_one (fun i => q ⁻¹' {q (v i)})
    (fun i => hq (measurableSet_singleton _)) (fun i => hpos _) A Y hY B hbound (hfull n)
    (fun i j hij => hA.mono (fun p hp hx hy => by
      change q p.1 = q (v i) at hx
      change q p.2 = q (v j) at hy
      rw [hp, hx, hy]
      exact hv i j hij))
theorem full_scalar_tests (q : Ω → ι) (hq : Measurable q)
    (hpos : ∀ i, 0 < μ (q ⁻¹' {i})) (H : ι → ι → Bool)
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hA : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = H (q p.1) (q p.2))
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) (n : ℕ) :
    FiniteArity.FeasibleOrder μ (fun x y => H (q x) (q y)) (charge (μ := μ) q Y) n :=
  Eventually.of_forall (fun v hv => tupleCharge_le_one q hq hpos H A Y hY B hbound hA hfull v hv)
omit [MeasurableSpace ι] [Countable ι] [DiscreteMeasurableSpace ι] in
theorem charge_mem_Icc (q : Ω → ι) (hpos : ∀ i, 0 < μ (q ⁻¹' {i}))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (hbound : ∀ x y, Y x y ∈ Icc (-3 : ℝ) 1) (x y : Ω) :
    charge (μ := μ) q Y x y ∈ Icc (-3 : ℝ) 1 := by
  let σ := cond μ (q ⁻¹' {q x})
  let τ := cond μ (q ⁻¹' {q y})
  let : IsProbabilityMeasure σ := cond_isProbabilityMeasure (hpos _).ne'
  let : IsProbabilityMeasure τ := cond_isProbabilityMeasure (hpos _).ne'
  have hi : Integrable (Function.uncurry Y) (σ.prod τ) := Integrable.of_bound
    hY.aestronglyMeasurable 3 (Eventually.of_forall (fun p => by
      have hp := hbound p.1 p.2
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨hp.1, hp.2.trans (by norm_num)⟩))
  change (∫ p, Y p.1 p.2 ∂σ.prod τ) ∈ Icc (-3 : ℝ) 1
  constructor
  · have h := integral_mono_ae (integrable_const (-3 : ℝ)) hi
      (Eventually.of_forall (fun p => (hbound p.1 p.2).1))
    simpa only [Function.uncurry, integral_const, probReal_univ, one_smul] using h
  · have h := integral_mono_ae hi (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun p => (hbound p.1 p.2).2))
    simpa only [Function.uncurry, integral_const, probReal_univ, one_smul] using h
theorem charge_zero_of_nonedge (q : Ω → ι) (hq : Measurable q)
    (H : ι → ι → Bool) (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hA : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = H (q p.1) (q p.2))
    (hzero : ∀ x y, A x y = false → Y x y = 0) (x y : Ω)
    (hH : H (q x) (q y) = false) : charge (μ := μ) q Y x y = 0 := by
  apply integral_eq_zero_of_ae
  have hac : (cond μ (q ⁻¹' {q x})).prod (cond μ (q ⁻¹' {q y})) ≪ μ.prod μ :=
    cond_absolutelyContinuous.prod cond_absolutelyContinuous
  filter_upwards [hac.ae_le hA,
    Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (hq (measurableSet_singleton _))),
    Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (hq (measurableSet_singleton _)))]
    with p hp hx hy
  apply hzero
  change q p.1 = q x at hx
  change q p.2 = q y at hy
  rwa [hp, hx, hy]
omit [MeasurableSpace ι] [Countable ι] [DiscreteMeasurableSpace ι] in
theorem charge_congr_ae (q : Ω → ι) (Y Z : Ω → Ω → ℝ)
    (h : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Z p.1 p.2) (x y : Ω) :
    charge (μ := μ) q Y x y = charge (μ := μ) q Z x y := by
  apply integral_congr_ae
  exact (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le h
end Erdos1017.ConditionalAveraging
end
end
-- CappedConditionalAveraging
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel
variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
  [Countable ι] [DiscreteMeasurableSpace ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem exists_full_conditional_average (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → ι) (hq : Measurable q) (hpos : ∀ i, 0 < μ (q ⁻¹' {i}))
    (H : ι → ι → Bool) (hHsym : ∀ i j, H i j = H j i)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if H (q p.1) (q p.2) = true then 1 else 0) :
    ∃ V : Model Ω μ, FullFeasible V ∧ density V = density W ∧ objective V = objective W ∧
      ∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p = (if H (q p.1) (q p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p =
          ConditionalAveraging.charge (μ := μ) q (chargeKernel W) p.1 p.2 := by
  let G := fun p : Ω × Ω => H (q p.1) (q p.2)
  have hG : Measurable G := by
    have hH : Measurable (Function.uncurry H) := measurable_of_countable _
    have hQ : Measurable (fun p : Ω × Ω => (q p.1, q p.2)) :=
      (hq.comp measurable_fst).prodMk (hq.comp measurable_snd)
    exact hH.comp hQ
  have hGsym (x y : Ω) : G (x, y) = G (y, x) := hHsym _ _
  let Y := fun x y => BinaryRepresentative.charge W G (x, y)
  have hY : Measurable (Function.uncurry Y) := BinaryRepresentative.measurable_charge W G hG
  have hYsym : ∀ x y, Y x y = Y y x := BinaryRepresentative.charge_symm W G hGsym
  have hYbox : ∀ x y, Y x y ∈ Icc (-3 : ℝ) 1 := fun x y =>
    BinaryRepresentative.charge_mem_Icc W G (x, y)
  have hYbound : ∀ x y, ‖Y x y‖ ≤ 3 := by
    intro x y
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(hYbox x y).1, (hYbox x y).2.trans (by norm_num)⟩
  have hYeq : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = chargeKernel W p.1 p.2 :=
    BinaryRepresentative.charge_ae_eq W G hsupport
  let P : Ω × Ω → unitInterval := fun p => if G p = true then 1 else 0
  have hP : Measurable P := Measurable.ite (hG (measurableSet_singleton true))
    measurable_const measurable_const
  have hPsym : ∀ᵐ p ∂μ.prod μ, P p.swap = P p := Eventually.of_forall (fun p => by
    dsimp only [P, Prod.swap]
    rw [hGsym p.2 p.1])
  let Z : Ω × Ω → Icc (-3 : ℝ) 1 := fun p =>
    ⟨ConditionalAveraging.charge (μ := μ) q Y p.1 p.2,
      ConditionalAveraging.charge_mem_Icc q hpos Y hY hYbox p.1 p.2⟩
  have hZ : Measurable Z := (ConditionalAveraging.measurable_charge q hq Y).subtype_mk
  have hZsym : ∀ᵐ p ∂μ.prod μ, Z p.swap = Z p := Eventually.of_forall (fun p =>
    Subtype.ext (ConditionalAveraging.charge_symm q Y hYsym p.2 p.1))
  let V := ScalarModel.model P Z hP hZ hPsym hZsym
  have hfull : FullFeasible V := by
    apply ScalarModel.fullFeasible_model P Z hP hZ hPsym hZsym
      (fun x y => H (q x) (q y))
    · exact Eventually.of_forall (fun p hp => by simp [P, G, hp])
    · intro n _
      exact ConditionalAveraging.full_scalar_tests q hq hpos H (fun x y => G (x, y)) Y hY 3 hYbound
        (Eventually.of_forall (fun _ => rfl)) (BinaryRepresentative.full_feasible W hW G hsupport) n
  have hcharge (p : Ω × Ω) : V.moment CappedColor.charge p =
      ConditionalAveraging.charge (μ := μ) q Y p.1 p.2 := by
    change (ScalarModel.model P Z hP hZ hPsym hZsym).moment CappedColor.charge p = _
    rw [ScalarModel.charge_moment]
    by_cases hp : G p = true
    · simp [P, hp, Z]
    · have hzero := ConditionalAveraging.charge_zero_of_nonedge (μ := μ) q hq H
        (fun x y => G (x, y)) Y (Eventually.of_forall (fun _ => rfl))
        (fun x y hx => BinaryRepresentative.charge_zero W G (x, y) hx) p.1 p.2
        (Bool.eq_false_iff.mpr hp)
      simpa [P, hp, Z] using hzero.symm
  have hadj (p : Ω × Ω) : V.moment CappedColor.adjacency p =
      if H (q p.1) (q p.2) = true then 1 else 0 := by
    change (ScalarModel.model P Z hP hZ hPsym hZsym).moment CappedColor.adjacency p = _
    rw [ScalarModel.adjacency_moment]
    dsimp only [P, G]
    split_ifs <;> rfl
  refine ⟨V, hfull, ?_, ?_, ?_⟩
  · unfold density
    congr 1
    apply integral_congr_ae
    exact hsupport.mono (fun p hp => (hadj p).trans hp.symm)
  · have hi : Integrable (Function.uncurry Y) (μ.prod μ) := Integrable.of_bound
      hY.aestronglyMeasurable 3 (Eventually.of_forall (fun p => hYbound p.1 p.2))
    unfold objective
    congr 1
    calc
      _ = ∫ p, ConditionalAveraging.charge (μ := μ) q Y p.1 p.2 ∂μ.prod μ :=
        integral_congr_ae (Eventually.of_forall hcharge)
      _ = ∫ p, Y p.1 p.2 ∂μ.prod μ := ConditionalAveraging.integral_charge q hq hpos Y hi
      _ = _ := integral_congr_ae hYeq
  · intro p
    exact ⟨hadj p, (hcharge p).trans (ConditionalAveraging.charge_congr_ae q Y (chargeKernel W) hYeq _ _)⟩
end Erdos1017.CappedModel
end
end
-- ConditionalAveragingRows
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.ConditionalAveraging
variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
  [Countable ι] [DiscreteMeasurableSpace ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem integral_fiber_average (q : Ω → ι) (hq : Measurable q)
    (hpos : ∀ i, 0 < μ (q ⁻¹' {i})) (f : Ω → ℝ) (hf : Integrable f μ) :
    (∫ x, (∫ y, f y ∂cond μ (q ⁻¹' {q x})) ∂μ) = ∫ x, f x ∂μ := by
  have he (x : Ω) := PhysicalPartitionAverages.fiberAverage_eq_condExp
    μ q hq hf x (hpos _).ne'
  simp only [setAverage_eq'] at he
  change ∀ x, (∫ y, f y ∂cond μ (q ⁻¹' {q x})) = _ at he
  rw [integral_congr_ae (Eventually.of_forall he)]
  exact integral_condExp hq.comap_le
theorem integral_charge_row (q : Ω → ι) (hq : Measurable q)
    (hpos : ∀ i, 0 < μ (q ⁻¹' {i})) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (B : ℝ)
    (hbound : ∀ x y, ‖Y x y‖ ≤ B) (x : Ω) :
    (∫ y, charge (μ := μ) q Y x y ∂μ) =
      ∫ z, (∫ y, Y z y ∂μ) ∂cond μ (q ⁻¹' {q x}) := by
  let σ := cond μ (q ⁻¹' {q x})
  let : IsProbabilityMeasure σ := cond_isProbabilityMeasure (hpos _).ne'
  have hi : Integrable (Function.uncurry Y) (σ.prod μ) := Integrable.of_bound
    hY.aestronglyMeasurable B (Eventually.of_forall (fun p => hbound p.1 p.2))
  have he (y : Ω) : charge (μ := μ) q Y x y =
      ∫ w, (∫ z, Y z w ∂σ) ∂cond μ (q ⁻¹' {q y}) := by
    let τ := cond μ (q ⁻¹' {q y})
    let : IsProbabilityMeasure τ := cond_isProbabilityMeasure (hpos _).ne'
    have hi' : Integrable (Function.uncurry Y) (σ.prod τ) := Integrable.of_bound
      hY.aestronglyMeasurable B (Eventually.of_forall (fun p => hbound p.1 p.2))
    exact integral_prod_symm _ hi'
  rw [integral_congr_ae (Eventually.of_forall he)]
  have hf : Integrable (fun w => ∫ z, Y z w ∂σ) μ := hi.integral_prod_right
  exact (integral_fiber_average q hq hpos _ hf).trans (integral_integral_swap hi).symm
theorem integral_charge_row_eq (q : Ω → ι) (hq : Measurable q)
    (hpos : ∀ i, 0 < μ (q ⁻¹' {i})) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (B : ℝ)
    (hbound : ∀ x y, ‖Y x y‖ ≤ B) (s : ι → ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, Y x y ∂μ) = s (q x)) (x : Ω) :
    (∫ y, charge (μ := μ) q Y x y ∂μ) = s (q x) := by
  rw [integral_charge_row q hq hpos Y hY B hbound]
  let : IsProbabilityMeasure (cond μ (q ⁻¹' {q x})) :=
    cond_isProbabilityMeasure (hpos _).ne'
  calc
    _ = ∫ _, s (q x) ∂cond μ (q ⁻¹' {q x}) := by
      apply integral_congr_ae
      filter_upwards [cond_absolutelyContinuous.ae_le hrow,
        ae_cond_mem (hq (measurableSet_singleton (q x)))] with z hz hzx
      change q z = q x at hzx
      rw [hz, hzx]
    _ = _ := by simp
end Erdos1017.ConditionalAveraging
end
end
-- CappedConditionalAveragingStationarity
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel
variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
  [Countable ι] [DiscreteMeasurableSpace ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem conditional_average_adjacency (W : Model Ω μ)
    (q : Ω → ι) (hq : Measurable q) (hpos : ∀ i, 0 < μ (q ⁻¹' {i}))
    (H : ι → ι → Bool)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if H (q p.1) (q p.2) = true then 1 else 0) (x y : Ω) :
    ConditionalAveraging.charge (μ := μ) q (adjacencyKernel W) x y =
      if H (q x) (q y) = true then 1 else 0 := by
  let σ := cond μ (q ⁻¹' {q x})
  let τ := cond μ (q ⁻¹' {q y})
  let : IsProbabilityMeasure σ := cond_isProbabilityMeasure (hpos _).ne'
  let : IsProbabilityMeasure τ := cond_isProbabilityMeasure (hpos _).ne'
  have he : ∀ᵐ p ∂σ.prod τ, adjacencyKernel W p.1 p.2 =
      if H (q x) (q y) = true then 1 else 0 := by
    filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le hsupport,
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (hq (measurableSet_singleton (q x)))),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (hq (measurableSet_singleton (q y))))]
      with p hp hx hy
    change q p.1 = q x at hx
    change q p.2 = q y at hy
    simpa only [adjacencyKernel, hx, hy] using hp
  change (∫ p, adjacencyKernel W p.1 p.2 ∂σ.prod τ) = _
  rw [integral_congr_ae he]
  simp
omit [MeasurableSpace ι] [Countable ι] [DiscreteMeasurableSpace ι] in
theorem conditional_average_shifted (W : Model Ω μ) (m : ℝ)
    (q : Ω → ι) (hpos : ∀ i, 0 < μ (q ⁻¹' {i})) (x y : Ω) :
    ConditionalAveraging.charge (μ := μ) q (shiftedKernel W m) x y =
      ConditionalAveraging.charge (μ := μ) q (chargeKernel W) x y -
        m * ConditionalAveraging.charge (μ := μ) q (adjacencyKernel W) x y := by
  let σ := (cond μ (q ⁻¹' {q x})).prod (cond μ (q ⁻¹' {q y}))
  let : IsProbabilityMeasure (cond μ (q ⁻¹' {q x})) := cond_isProbabilityMeasure (hpos _).ne'
  let : IsProbabilityMeasure (cond μ (q ⁻¹' {q y})) := cond_isProbabilityMeasure (hpos _).ne'
  have hac : σ ≪ μ.prod μ := cond_absolutelyContinuous.prod cond_absolutelyContinuous
  have hY : Integrable (fun p : Ω × Ω => chargeKernel W p.1 p.2) σ :=
    Integrable.of_bound ((chargeKernel_measurable W).mono_ac hac) 3 (hac.ae_le (chargeKernel_bound W))
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) σ :=
    Integrable.of_bound ((adjacencyKernel_measurable W).mono_ac hac) 1 (hac.ae_le (adjacencyKernel_bound W))
  change (∫ p, shiftedKernel W m p.1 p.2 ∂σ) =
    (∫ p, chargeKernel W p.1 p.2 ∂σ) - m * ∫ p, adjacencyKernel W p.1 p.2 ∂σ
  simp_rw [shiftedKernel, shiftedMoment_eq]
  exact (integral_sub hY (hG.const_mul m)).trans (by rw [integral_const_mul])
theorem exists_full_conditional_average_stationary
    (W : Model Ω μ) (hW : FullFeasible W) (m ν : ℝ)
    (hstationary : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (q : Ω → ι) (hq : Measurable q) (hpos : ∀ i, 0 < μ (q ⁻¹' {i}))
    (H : ι → ι → Bool) (hHsym : ∀ i j, H i j = H j i)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if H (q p.1) (q p.2) = true then 1 else 0) :
    ∃ V : Model Ω μ, FullFeasible V ∧ density V = density W ∧ objective V = objective W ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p = (if H (q p.1) (q p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p =
          ConditionalAveraging.charge (μ := μ) q (chargeKernel W) p.1 p.2) ∧
      ∀ x, (∫ y, shiftedKernel V m x y ∂μ) = ν := by
  obtain ⟨V, hfull, hd, hc, hmom⟩ :=
    exists_full_conditional_average W hW q hq hpos H hHsym hsupport
  refine ⟨V, hfull, hd, hc, hmom, ?_⟩
  have hM : Measurable (Function.uncurry (shiftedKernel W m)) :=
    (W.stronglyMeasurable_moment (continuous_shiftedColor m).measurable.stronglyMeasurable).measurable
  have hbound (x y : Ω) : ‖shiftedKernel W m x y‖ ≤ 3 + ‖m‖ := by
    have h := norm_integral_le_of_norm_le_const (μ := W.kernel (x, y))
      (Eventually.of_forall (shiftedColor_norm_le m))
    simpa only [shiftedKernel, shiftedMoment, DecoratedKernel.moment, probReal_univ, mul_one] using h
  have hrow (x : Ω) := ConditionalAveraging.integral_charge_row_eq q hq hpos
    (shiftedKernel W m) hM (3 + ‖m‖) hbound (fun _ => ν) hstationary x
  intro x
  calc
    _ = ∫ y, ConditionalAveraging.charge (μ := μ) q (shiftedKernel W m) x y ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by
        rw [conditional_average_shifted W m q hpos x y,
          conditional_average_adjacency W q hq hpos H hsupport x y]
        change shiftedMoment V m (x, y) = _
        rw [shiftedMoment_eq, (hmom (x, y)).1, (hmom (x, y)).2])
    _ = ν := hrow x
end Erdos1017.CappedModel
end
end
-- StationaryMultiplierUniqueness
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem stationary_multiplier_unique (W : Model Ω μ) (m₁ m₂ ν₁ ν₂ : ℝ)
    (hdegree : ¬∃ a : ℝ, ∀ᵐ x ∂μ, (∫ y, adjacencyKernel W x y ∂μ) = a)
    (hrow₁ : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m₁ x y ∂μ) = ν₁)
    (hrow₂ : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m₂ x y ∂μ) = ν₂) :
    m₁ = m₂ ∧ ν₁ = ν₂ := by
  have hI₁ : Integrable (fun p : Ω × Ω => shiftedKernel W m₁ p.1 p.2) (μ.prod μ) :=
    integrable_shiftedMoment W m₁
  have hI₂ : Integrable (fun p : Ω × Ω => shiftedKernel W m₂ p.1 p.2) (μ.prod μ) :=
    integrable_shiftedMoment W m₂
  have hdiff : ∀ᵐ x ∂μ, (m₂ - m₁) * (∫ y, adjacencyKernel W x y ∂μ) = ν₁ - ν₂ := by
    filter_upwards [hrow₁, hrow₂, hI₁.prod_right_ae, hI₂.prod_right_ae] with x hr₁ hr₂ hi₁ hi₂
    calc
      _ = ∫ y, shiftedKernel W m₁ x y - shiftedKernel W m₂ x y ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall (fun y => by
          change (m₂ - m₁) * W.moment CappedColor.adjacency (x, y) =
            shiftedMoment W m₁ (x, y) - shiftedMoment W m₂ (x, y)
          rw [shiftedMoment_eq, shiftedMoment_eq]
          ring)
      _ = _ := by rw [integral_sub hi₁ hi₂, hr₁, hr₂]
  have hm : m₁ = m₂ := by
    by_contra hnot
    have hnonzero : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hnot)
    apply hdegree
    refine ⟨(ν₁ - ν₂) / (m₂ - m₁), ?_⟩
    filter_upwards [hdiff] with x hx
    apply (eq_div_iff hnonzero).mpr
    linarith
  obtain ⟨x, hx⟩ := hdiff.exists
  rw [hm, sub_self, zero_mul] at hx
  exact ⟨hm, by linarith⟩
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.multiplier_eq_of_stationary
    {W : Model Ω μ} {d c m n ν : ℝ} (hW : FullStationaryClass d c W n)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν) :
    m = n ∧ ν = 2 * (c - n * d) :=
  stationary_multiplier_unique W m n ν _
    (hW.strict_gap_structure hd hgap).nonconstant_degree hrow hW.stationary
theorem fullStationaryClass_of_recorded_rows (W : Model Ω μ)
    (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < objective W) (m ν : ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν) :
    FullStationaryClass (density W) (objective W) W m ∧
      ν = 2 * (objective W - m * density W) := by
  obtain ⟨n, hn⟩ := exists_same_model_fullStationaryClass W hW hopt hphysical hd hgap
  obtain ⟨hm, hν⟩ := hn.multiplier_eq_of_stationary hd hgap hrow
  subst n
  exact ⟨hn, hν⟩
end Erdos1017.CappedModel
end
end
-- SelectedCoveredBoundaryAverage
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredCountableBoundaryLabel (S : SelectedHighLowStructure W m) (x : Ω) : S.I ⊕ Unit :=
  if h : S.ρ x ∈ S.I then Sum.inl ⟨S.ρ x, h⟩ else Sum.inr ()
def coveredBoundaryExpand (S : SelectedHighLowStructure W m) (mode : Bool) :
    S.I ⊕ Unit → S.I ⊕ Bool
  | Sum.inl u => Sum.inl u
  | Sum.inr _ => Sum.inr mode
def coveredCountableBoundaryGraph (S : SelectedHighLowStructure W m) (mode : Bool)
    (r a : S.I) (i j : S.I ⊕ Unit) : Bool :=
  S.coveredGraph r a (S.coveredBoundaryExpand mode i) (S.coveredBoundaryExpand mode j)
def coveredCountableBoundaryCoefficient (S : SelectedHighLowStructure W m)
    (i j : S.I ⊕ Unit) : ℝ :=
  FiniteArity.regionPairCharge μ (chargeKernel W)
    (fun k => S.coveredCountableBoundaryLabel ⁻¹' {k}) i j
theorem coveredCountableBoundaryLabel_eq_inl_iff (S : SelectedHighLowStructure W m)
    (u : S.I) (x : Ω) :
    S.coveredCountableBoundaryLabel x = Sum.inl u ↔ S.ρ x = u.val := by
  by_cases hx : S.ρ x ∈ S.I
  · simp only [coveredCountableBoundaryLabel, hx, ↓reduceDIte, Sum.inl.injEq, Subtype.ext_iff]
  · simp only [coveredCountableBoundaryLabel, hx, ↓reduceDIte, reduceCtorEq, false_iff]
    exact fun he => hx (he.symm ▸ u.property)
theorem coveredCountableBoundaryLabel_eq_inr_iff (S : SelectedHighLowStructure W m)
    (x : Ω) : S.coveredCountableBoundaryLabel x = Sum.inr () ↔ x ∈ S.D := by
  have hD : x ∈ S.D ↔ S.ρ x ∉ S.I := by
    rw [S.hDeq]
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h hi; exact h ⟨S.ρ x, hi, rfl⟩
    · rintro h ⟨u, hu, he⟩; exact h (he ▸ hu)
  by_cases hx : S.ρ x ∈ S.I <;> simp [coveredCountableBoundaryLabel, hx, hD]
theorem measurable_coveredCountableBoundaryLabel (S : SelectedHighLowStructure W m) :
    @Measurable Ω (S.I ⊕ Unit) _ ⊤ S.coveredCountableBoundaryLabel := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let : MeasurableSpace (S.I ⊕ Unit) := ⊤
  let : Countable S.I := S.hI.to_subtype
  let s := {x | S.ρ x ∈ S.I}
  have hs : MeasurableSet s := S.hρ.measurable S.hI.measurableSet
  have hr : Measurable (fun x : s => (Sum.inl (⟨S.ρ x, x.property⟩ : S.I) : S.I ⊕ Unit)) :=
    (measurable_of_countable (Sum.inl : S.I → S.I ⊕ Unit)).comp
      ((S.hρ.measurable.comp measurable_subtype_coe).subtype_mk)
  have hd : Measurable (fun _ : (sᶜ : Set Ω) => (Sum.inr () : S.I ⊕ Unit)) := measurable_const
  convert hr.dite hd hs using 1
  funext x
  by_cases hx : S.ρ x ∈ S.I <;> simp [coveredCountableBoundaryLabel, s, hx]
theorem coveredCountableBoundaryLabel_fibers_positive (S : SelectedHighLowStructure W m)
    (hD : 0 < μ S.D) (i : S.I ⊕ Unit) :
    0 < μ (S.coveredCountableBoundaryLabel ⁻¹' {i}) := by
  cases i with
  | inl u =>
    have he : S.coveredCountableBoundaryLabel ⁻¹' {Sum.inl u} = {x | S.ρ x = u.val} := by
      ext x
      exact S.coveredCountableBoundaryLabel_eq_inl_iff u x
    rw [he]
    exact (S.hfibers u.val u.property).2.1
  | inr u =>
    cases u
    have he : S.coveredCountableBoundaryLabel ⁻¹' {Sum.inr ()} = S.D := by
      ext x
      exact S.coveredCountableBoundaryLabel_eq_inr_iff x
    rwa [he]
theorem coveredCountableBoundaryGraph_symm (S : SelectedHighLowStructure W m)
    (mode : Bool) (r a : S.I) (i j : S.I ⊕ Unit) :
    S.coveredCountableBoundaryGraph mode r a i j =
      S.coveredCountableBoundaryGraph mode r a j i := S.coveredGraph_symm r a _ _
theorem coveredBoundaryExpand_label (S : SelectedHighLowStructure W m) (a : S.I)
    (mode : Bool) (x : Ω) (hx : S.coveredLabel a x ≠ Sum.inr (!mode)) :
    S.coveredLabel a x = S.coveredBoundaryExpand mode (S.coveredCountableBoundaryLabel x) := by
  generalize hq : S.coveredLabel a x = i
  cases i with
  | inl u =>
    rw [(S.coveredCountableBoundaryLabel_eq_inl_iff u x).mpr
      ((S.coveredLabel_eq_inl_iff a u x).mp hq)]
    rfl
  | inr b =>
    rw [(S.coveredCountableBoundaryLabel_eq_inr_iff x).mpr
      ((S.coveredLabel_eq_inr_iff a x b).mp hq).1]
    have hb : b = mode := by cases b <;> cases mode <;> simp_all
    simp [coveredBoundaryExpand, hb]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ae_covered_countable_boundary_graph (S : SelectedHighLowStructure W m)
    (mode : Bool) (r a : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hnull : μ (if mode = true then S.D \ S.rootNeighborhood a
      else S.D ∩ S.rootNeighborhood a) = 0) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if S.coveredCountableBoundaryGraph mode r a
        (S.coveredCountableBoundaryLabel p.1) (S.coveredCountableBoundaryLabel p.2) = true
      then 1 else 0 := by
  have hn : ∀ᵐ x ∂μ, S.coveredLabel a x ≠ Sum.inr (!mode) := by
    change ∀ᵐ x ∂μ, x ∉ (S.coveredLabel a ⁻¹' {Sum.inr (!mode)})
    apply measure_eq_zero_iff_ae_notMem.mp
    cases mode
    · simpa only [Bool.not_false, S.coveredLabel_fiber_true,
        Bool.false_eq_true, ite_false] using hnull
    · simpa only [Bool.not_true, S.coveredLabel_fiber_false, ite_true] using hnull
  filter_upwards [S.ae_covered_graph r a hW hd hgap hpair hzero,
    Measure.quasiMeasurePreserving_fst.ae hn,
    Measure.quasiMeasurePreserving_snd.ae hn] with p hp h1 h2
  rw [S.coveredBoundaryExpand_label a mode p.1 h1,
    S.coveredBoundaryExpand_label a mode p.2 h2] at hp
  exact hp
theorem exists_covered_countable_boundary_stationary_average (S : SelectedHighLowStructure W m)
    (mode : Bool) (r a : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hD : 0 < μ S.D)
    (hnull : μ (if mode = true then S.D \ S.rootNeighborhood a
      else S.D ∩ S.rootNeighborhood a) = 0) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if S.coveredCountableBoundaryGraph mode r a
            (S.coveredCountableBoundaryLabel p.1) (S.coveredCountableBoundaryLabel p.2) = true
          then 1 else 0) ∧
        V.moment CappedColor.charge p = S.coveredCountableBoundaryCoefficient
          (S.coveredCountableBoundaryLabel p.1) (S.coveredCountableBoundaryLabel p.2)) ∧
      (∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d)) ∧
      ∀ p, ∀ᵐ z ∂V.kernel p,
        CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z := by
  let : MeasurableSpace (S.I ⊕ Unit) := ⊤
  let : Countable S.I := S.hI.to_subtype
  obtain ⟨U, hfull, hdU, hcU, hmom, hrow⟩ := exists_full_conditional_average_stationary
    W hW.full m (2 * (c - m * d)) hW.stationary S.coveredCountableBoundaryLabel
    S.measurable_coveredCountableBoundaryLabel (S.coveredCountableBoundaryLabel_fibers_positive hD)
    (S.coveredCountableBoundaryGraph mode r a) (S.coveredCountableBoundaryGraph_symm mode r a)
    (S.ae_covered_countable_boundary_graph mode r a hW hd hgap hpair hzero hnull)
  let V := averaged U
  have hVfull : FullFeasible V := fun n => feasible_averaged U (hfull n)
  have hdV : density V = d := (density_averaged U).trans (hdU.trans hW.density_eq)
  have hcV : objective V = c := (objective_averaged U).trans (hcU.trans hW.objective_eq)
  have hopt : objective V = FractionalGraph.densityLimit (density V) := by
    rw [hcV, hdV]
    exact hW.optimal
  have hVrow (x : Ω) : (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d) := by
    convert hrow x using 1
    apply integral_congr_ae
    filter_upwards with y
    simp only [V, shiftedKernel, shiftedMoment_eq, charge_moment_averaged,
      adjacency_moment_averaged]
  have hphysical (p : Ω × Ω) : ∀ᵐ z ∂V.kernel p,
      CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z := by
    change ∀ᵐ z ∂(averaged U).kernel p,
      CappedColor.charge z = conditionalCharge (averaged U) p * CappedColor.adjacency z
    rw [conditionalCharge_averaged]
    exact averaged_deterministic U p
  have hdV' : density V ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdV ▸ hd
  have hgapV : benchmark (density V) < objective V := by rw [hdV, hcV]; exact hgap
  obtain ⟨hclass, _⟩ := fullStationaryClass_of_recorded_rows V hVfull hopt hphysical hdV' hgapV
    m (2 * (c - m * d)) (Eventually.of_forall hVrow)
  rw [hdV, hcV] at hclass
  refine ⟨V, hclass, ?_, hVrow, hphysical⟩
  intro p
  exact ⟨(adjacency_moment_averaged U p).trans (hmom p).1,
    (charge_moment_averaged U p).trans (hmom p).2⟩
theorem coveredCountableBoundaryCoefficient_tuple_le_one (S : SelectedHighLowStructure W m)
    (mode : Bool) (r a : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hD : 0 < μ S.D)
    (hnull : μ (if mode = true then S.D \ S.rootNeighborhood a
      else S.D ∩ S.rootNeighborhood a) = 0)
    {n : ℕ} (v : Fin n → S.I ⊕ Unit)
    (hv : FiniteArity.TupleClique (S.coveredCountableBoundaryGraph mode r a) v) :
    FiniteArity.tupleCharge S.coveredCountableBoundaryCoefficient v ≤ 1 := by
  let : MeasurableSpace (S.I ⊕ Unit) := ⊤
  let : Countable S.I := S.hI.to_subtype
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  have hg : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 =
      S.coveredCountableBoundaryGraph mode r a
        (S.coveredCountableBoundaryLabel p.1) (S.coveredCountableBoundaryLabel p.2) := by
    filter_upwards [S.ae_covered_countable_boundary_graph mode r a hW hd hgap hpair hzero hnull,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs] with p hp hphys
    have he := hphys.symm.trans hp
    cases hA : A p.1 p.2 <;>
      cases hH : S.coveredCountableBoundaryGraph mode r a
        (S.coveredCountableBoundaryLabel p.1) (S.coveredCountableBoundaryLabel p.2) <;>
      simp_all [A]
  have ht := FiniteArity.conditional_clique_average_le_one
    (fun i : Fin n => S.coveredCountableBoundaryLabel ⁻¹' {v i})
    (fun i => S.measurable_coveredCountableBoundaryLabel (measurableSet_singleton (v i)))
    (fun i => S.coveredCountableBoundaryLabel_fibers_positive hD (v i)) A Y
    (PhysicalRepresentative.measurable_charge W m) 3 (PhysicalRepresentative.charge_bound W m)
    (PhysicalRepresentative.full_feasible W hW.full m hs hW.deterministic n)
    (fun i j hij => hg.mono (fun p hp hx hy => by
      change S.coveredCountableBoundaryLabel p.1 = v i at hx
      change S.coveredCountableBoundaryLabel p.2 = v j at hy
      rw [hp, hx, hy]
      exact hv i j hij))
  have heq : (fun i j : Fin n => if i = j then 0 else
      S.coveredCountableBoundaryCoefficient (v i) (v j)) =
      (fun i j => if i = j then 0 else ∫ p, Y p.1 p.2
        ∂(cond μ (S.coveredCountableBoundaryLabel ⁻¹' {v i})).prod
          (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {v j}))) := by
    funext i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false, coveredCountableBoundaryCoefficient, FiniteArity.regionPairCharge]
      apply integral_congr_ae
      exact (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
        ((PhysicalRepresentative.charge_ae_eq W m hs).mono (fun _ h => h.symm))
  change FiniteArity.pairCharge Finset.univ
    (fun i j : Fin n => if i = j then 0 else S.coveredCountableBoundaryCoefficient (v i) (v j)) ≤ 1
  rw [heq]
  exact ht
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredAveraging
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
theorem exists_covered_conditional_average
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) :
    ∃ V : Model Ω μ, FullFeasible V ∧ density V = d ∧ objective V = c ∧
      objective V = FractionalGraph.densityLimit (density V) ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p =
          ConditionalAveraging.charge (μ := μ) (S.coveredLabel a) (chargeKernel W) p.1 p.2) ∧
      ∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d) := by
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  have hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) = true then 1 else 0 :=
    S.ae_covered_graph r a hW hd hgap hpair hzero
  obtain ⟨V, hfull, hdV, hcV, hmom, hrow⟩ := exists_full_conditional_average_stationary
    W hW.full m (2 * (c - m * d)) hW.stationary (S.coveredLabel a)
    (S.measurable_coveredLabel a) (S.coveredLabel_fibers_positive a hR hE)
    (S.coveredGraph r a) (S.coveredGraph_symm r a) hsupport
  have hdV' := hdV.trans hW.density_eq
  have hcV' := hcV.trans hW.objective_eq
  refine ⟨V, hfull, hdV', hcV', ?_, hmom, hrow⟩
  rw [hcV', hdV']
  exact hW.optimal
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredDeterministicAveraging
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
theorem exists_covered_deterministic_average
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) :
    ∃ V : Model Ω μ, FullFeasible V ∧ density V = d ∧ objective V = c ∧
      objective V = FractionalGraph.densityLimit (density V) ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p =
          ConditionalAveraging.charge (μ := μ) (S.coveredLabel a) (chargeKernel W) p.1 p.2) ∧
      (∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d)) ∧
      ∀ p, ∀ᵐ z ∂V.kernel p,
        CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z := by
  obtain ⟨V, hfull, hdV, hcV, hopt, hmom, hrow⟩ :=
    S.exists_covered_conditional_average r a hW hd hgap hpair hzero hR hE
  refine ⟨averaged V, fun n => feasible_averaged V (hfull n),
    (density_averaged V).trans hdV, (objective_averaged V).trans hcV, ?_, ?_, ?_, ?_⟩
  · rwa [objective_averaged, density_averaged]
  · intro p
    exact ⟨(adjacency_moment_averaged V p).trans (hmom p).1,
      (charge_moment_averaged V p).trans (hmom p).2⟩
  · intro x
    convert hrow x using 1
    apply integral_congr_ae
    filter_upwards with y
    simp only [shiftedKernel, shiftedMoment_eq, charge_moment_averaged, adjacency_moment_averaged]
  · intro p
    rw [conditionalCharge_averaged]
    exact averaged_deterministic V p
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredStationaryAveraging
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem exists_covered_stationary_average
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p =
          ConditionalAveraging.charge (μ := μ) (S.coveredLabel a) (chargeKernel W) p.1 p.2) ∧
      (∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d)) ∧
      ∀ p, ∀ᵐ z ∂V.kernel p,
        CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z := by
  obtain ⟨V, hfull, hdV, hcV, hopt, hmom, hrow, hphysical⟩ :=
    S.exists_covered_deterministic_average r a hW hd hgap hpair hzero hR hE
  have hdV' : density V ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdV ▸ hd
  have hgapV : benchmark (density V) < objective V := by
    rw [hdV, hcV]
    exact hgap
  obtain ⟨hclass, _⟩ := fullStationaryClass_of_recorded_rows V hfull hopt hphysical hdV' hgapV
    m (2 * (c - m * d)) (Eventually.of_forall hrow)
  rw [hdV, hcV] at hclass
  exact ⟨V, hclass, hmom, hrow, hphysical⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredRepeatWitness
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.FiniteArity
theorem exists_positive_violation_of_not_all_feasible
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hnot : ¬∀ n, 2 ≤ n → FeasibleOrder μ A Y n) :
    ∃ n, 2 ≤ n ∧ 0 < (Measure.pi (fun _ : Fin n => μ))
      {v | TupleClique A v ∧ 1 < tupleCharge Y v} := by
  classical
  push Not at hnot
  obtain ⟨n, hn, hbad⟩ := hnot
  refine ⟨n, hn, pos_iff_ne_zero.mpr ?_⟩
  intro hz
  apply hbad
  have hgood := (measure_eq_zero_iff_ae_notMem).mp hz
  filter_upwards [hgood] with v hv hc
  exact le_of_not_gt (fun hgt => hv ⟨hc, hgt⟩)
end Erdos1017.FiniteArity
namespace Erdos1017.CoveredRepeat
theorem two_copy_violation_of_repeat {ell base incidence : ℝ} {r : ℕ}
    (hell : 1 / 2 < ell) (hr : 2 ≤ r) (hincidence : incidence ≤ 1)
    (hbad : 1 < base + r * incidence - ell * r * ((r : ℝ) - 1) / 2) :
    1 < base + 2 * incidence - ell := by
  by_cases heq : r = 2
  · subst r
    norm_num at hbad
    linarith
  have hr3 : 3 ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
  have hell0 : 0 ≤ ell := by linarith
  have hmul := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ r + 1 by linarith) hell0
  have hfactor : incidence - ell * ((r : ℝ) + 1) / 2 ≤ 0 := by linarith
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (r : ℝ) - 2 by linarith) hfactor
  have he : base + r * incidence - ell * r * ((r : ℝ) - 1) / 2 =
      base + 2 * incidence - ell +
        ((r : ℝ) - 2) * (incidence - ell * ((r : ℝ) + 1) / 2) := by ring
  rw [he] at hbad
  linarith
theorem incidence_gt_of_two_copy_violation {ell base incidence : ℝ}
    (hold : base + incidence ≤ 1)
    (hbad : 1 < base + 2 * incidence - ell) : ell < incidence := by
  linarith
end Erdos1017.CoveredRepeat
end
end
-- SelectedCoveredRepeatWitness
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem exists_positive_completion_violation
    (S : SelectedHighLowStructure W m) (u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    let D := {x | S.ρ x = u.val}
    ∃ n, 2 ≤ n ∧ 0 < (Measure.pi (fun _ : Fin n => μ))
      {v | FiniteArity.TupleClique
          (FiniteArity.completeAdjacency (PhysicalRepresentative.adjacency W m) D) v ∧
        1 < FiniteArity.tupleCharge
          (FiniteArity.completeCharge (PhysicalRepresentative.adjacency W m)
            (PhysicalRepresentative.charge W m) D (-m)) v} := by
  classical
  let D := {x | S.ρ x = u.val}
  have hD : MeasurableSet D := (S.hfibers u.val u.property).1
  have hs := hW.strict_gap_structure hd hgap
  apply FiniteArity.exists_positive_violation_of_not_all_feasible μ
  intro hcap
  obtain ⟨v, hL, hQ⟩ := hW.exists_transverse_positive_direction hd hgap
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hmass := ZeroCompletion.missingMass_eq_zero_of_full_optimum W hopt m
    (2 * (c - m * d)) hW.multiplier_mem hs.strict_support hW.stationary
    v hL hQ D hD hcap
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
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredRepeatCompression
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.FiniteArity
theorem pairCharge_homogeneous_cell {α : Type*} [DecidableEq α]
    (D E : Finset α) (hdisj : Disjoint D E) (Y : α → α → ℝ)
    (hdiag : ∀ a, Y a a = 0) (hsym : ∀ a b, Y a b = Y b a)
    (ell : ℝ) (w : α → ℝ)
    (hcell : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Y a b = -ell)
    (hrow : ∀ a ∈ D, ∀ b ∈ E, Y a b = w b) :
    pairCharge (D ∪ E) Y = pairCharge E Y + D.card * (∑ b ∈ E, w b) -
      ell * D.card * ((D.card : ℝ) - 1) / 2 := by
  have hinner (a : α) (ha : a ∈ D) :
      (∑ b ∈ D, Y a b) = ((D.card : ℝ) - 1) * (-ell) := by
    calc
      _ = ∑ b ∈ D, ((-ell) - (if b = a then -ell else 0)) := by
        apply Finset.sum_congr rfl
        intro b hb
        by_cases heq : b = a
        · subst b
          simp [hdiag]
        · rw [hcell a ha b hb (Ne.symm heq)]
          simp [heq]
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp [ha]
        ring
  have hcharge : pairCharge D Y =
      -ell * D.card * ((D.card : ℝ) - 1) / 2 := by
    unfold pairCharge crossSum
    rw [Finset.sum_congr rfl (fun a ha => hinner a ha)]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hcross : crossSum D E Y = D.card * (∑ b ∈ E, w b) := by
    unfold crossSum
    have he (a : α) (ha : a ∈ D) : (∑ b ∈ E, Y a b) = ∑ b ∈ E, w b :=
      Finset.sum_congr rfl (fun b hb => hrow a ha b hb)
    rw [Finset.sum_congr rfl (fun a ha => he a ha)]
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hreverse : crossSum E D Y = crossSum D E Y := by
    unfold crossSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    exact hsym b a
  rw [pairCharge_union D E hdisj, hcharge, hreverse, hcross]
  ring
theorem exists_two_copy_violating_subset {α : Type*} [DecidableEq α]
    (D E : Finset α) (hdisj : Disjoint D E) (Y : α → α → ℝ)
    (hdiag : ∀ a, Y a a = 0) (hsym : ∀ a b, Y a b = Y b a)
    (ell : ℝ) (w : α → ℝ) (hell : 1 / 2 < ell)
    (hcell : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Y a b = -ell)
    (hrow : ∀ a ∈ D, ∀ b ∈ E, Y a b = w b)
    (hincidence : (∑ b ∈ E, w b) ≤ 1)
    (hsmall : ∀ T ⊆ D, T.card ≤ 1 → pairCharge (T ∪ E) Y ≤ 1)
    (hbad : 1 < pairCharge (D ∪ E) Y) :
    ∃ T ⊆ D, T.card = 2 ∧ 1 < pairCharge (T ∪ E) Y ∧ ell < ∑ b ∈ E, w b := by
  have hr : 2 ≤ D.card := by
    by_contra hnot
    exact (not_lt_of_ge (hsmall D Finset.Subset.rfl (by omega))) hbad
  have hformula := pairCharge_homogeneous_cell D E hdisj Y hdiag hsym ell w hcell hrow
  rw [hformula] at hbad
  have htwo := CoveredRepeat.two_copy_violation_of_repeat hell hr hincidence hbad
  obtain ⟨T, hTD, hT⟩ := Finset.exists_subset_card_eq hr
  have hdisjT : Disjoint T E := hdisj.mono_left hTD
  have hformulaT := pairCharge_homogeneous_cell T E hdisjT Y hdiag hsym ell w
    (fun a ha b hb hab => hcell a (hTD ha) b (hTD hb) hab)
    (fun a ha b hb => hrow a (hTD ha) b hb)
  have hTbad : 1 < pairCharge (T ∪ E) Y := by
    rw [hformulaT, hT]
    norm_num
    linarith
  have hnonempty : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hnonempty
  have hsingle := hsmall {a} (by simpa using ha) (by simp)
  have hformulaOne := pairCharge_homogeneous_cell {a} E
    (hdisj.mono_left (show {a} ⊆ D by simpa using ha)) Y hdiag hsym ell w
    (fun x hx y hy hxy => by
      simp only [Finset.mem_singleton] at hx hy
      exact False.elim (hxy (hx.trans hy.symm)))
    (fun x hx b hb => by
      have hxa : x = a := Finset.mem_singleton.mp hx
      subst x
      exact hrow a ha b hb)
  rw [hformulaOne] at hsingle
  simp only [Finset.card_singleton, Nat.cast_one, one_mul, sub_self, mul_zero,
    zero_div, sub_zero] at hsingle
  exact ⟨T, hTD, hT, hTbad, CoveredRepeat.incidence_gt_of_two_copy_violation hsingle htwo⟩
theorem incidence_le_one_of_single_root {α : Type*} [DecidableEq α]
    (E : Finset α) (R : Set α) (w : α → ℝ)
    (hroot : ∀ a ∈ E, ∀ b ∈ E, a ∈ R → b ∈ R → a = b)
    (hstar : ∀ a ∈ E, a ∈ R → w a ≤ 1)
    (hbody : ∀ a ∈ E, a ∉ R → w a ≤ 0) : (∑ a ∈ E, w a) ≤ 1 := by
  classical
  by_cases hex : ∃ r ∈ E, r ∈ R
  · obtain ⟨r, hr, hrR⟩ := hex
    calc
      _ ≤ ∑ a ∈ E, (if a = r then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro a ha
        by_cases heq : a = r
        · subst a
          simpa using hstar r hr hrR
        · simp only [heq, ite_false]
          exact hbody a ha (fun haR => heq (hroot a ha r hr haR hrR))
      _ = 1 := by simp [hr]
  · have hnonpos : (∑ a ∈ E, w a) ≤ 0 := Finset.sum_nonpos
      (fun a ha => hbody a ha (fun haR => hex ⟨a, ha, haR⟩))
    exact hnonpos.trans zero_le_one
end Erdos1017.FiniteArity
end
end
-- HomogeneousCompletionWitness
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.FiniteArity
theorem ae_two_copy_subset_of_homogeneous_completion
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (hupper : ∀ x y, Y x y ≤ 1)
    (R D : Set Ω) [DecidablePred (· ∈ D)]
    (hdisj : Disjoint R D) (ell : ℝ) (hell : 1 / 2 < ell)
    (w : Ω → ℝ)
    (hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → A p.1 p.2 = false)
    (hcell : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → Y p.1 p.2 ≤ 0)
    (hrow : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → Y p.1 p.2 = w p.2)
    (hfull : ∀ n, FeasibleOrder μ A Y n) (n : ℕ) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      TupleClique (completeAdjacency A D) v →
      1 < tupleCharge (completeCharge A Y D ell) v →
      ∃ T : Finset (Fin n), T ⊆ Finset.univ.filter (fun i => v i ∈ D) ∧ T.card = 2 ∧
        1 < pairCharge (T ∪ Finset.univ.filter (fun i => v i ∉ D))
          (fun i j => if i = j then 0 else completeCharge A Y D ell (v i) (v j)) ∧
        ell < ∑ i ∈ Finset.univ.filter (fun i => v i ∉ D), w (v i) := by
  have hpairs := ae_all_pairs μ n _ (hroot.and (hcell.and (hbody.and hrow)))
  have hsub := ae_all_subtuples μ n n
    (fun _ v => TupleClique A v → tupleCharge Y v ≤ 1) (fun k _ => hfull k)
  filter_upwards [hpairs, hsub] with v hp hv hclique hbad
  let C := Finset.univ.filter (fun i : Fin n => v i ∈ D)
  let E := Finset.univ.filter (fun i : Fin n => v i ∉ D)
  let Z := completeCharge A Y D ell
  let z (i j : Fin n) : ℝ := if i = j then 0 else Z (v i) (v j)
  have hCE : Disjoint C E := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  have hCEuniv : C ∪ E = Finset.univ := by
    ext i
    simp [C, E]
    tauto
  have hC (i : Fin n) (hi : i ∈ C) : v i ∈ D := (Finset.mem_filter.mp hi).2
  have hE (i : Fin n) (hi : i ∈ E) : v i ∉ D := (Finset.mem_filter.mp hi).2
  have hsep {x : Ω} (hx : x ∈ D) : x ∉ R := fun hr => Set.disjoint_left.mp hdisj hr hx
  have hnot {i j : Fin n} (hi : i ∈ C) (hj : j ∈ E) : i ≠ j := by
    intro heq
    exact hE j hj (heq ▸ hC i hi)
  have hzsym (i j : Fin n) : z i j = z j i := by
    by_cases hij : i = j
    · simp [z, hij]
    · simp only [z, hij, Ne.symm hij, ite_false, Z, completeCharge,
        hAsym (v i) (v j), hYsym (v i) (v j)]
      congr 1
      exact propext (by tauto)
  have hsmall (T : Finset (Fin n)) (_hTC : T ⊆ C) (hcard : T.card ≤ 1) :
      pairCharge (T ∪ E) z ≤ 1 := by
    let U := T ∪ E
    have hsingle {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U)
        (hiD : v i ∈ D) (hjD : v j ∈ D) : i = j := by
      have hiT : i ∈ T := (Finset.mem_union.mp hi).resolve_right (fun he => hE i he hiD)
      have hjT : j ∈ T := (Finset.mem_union.mp hj).resolve_right (fun he => hE j he hjD)
      exact Finset.card_le_one.mp hcard i hiT j hjT
    let e := (U.orderEmbOfFin rfl).toEmbedding
    have he (i : Fin U.card) : e i ∈ U := U.orderEmbOfFin_mem rfl i
    have hn : U.card ≤ n := by simpa using Finset.card_le_univ U
    have hold : TupleClique A (fun i => v (e i)) := by
      intro i j hij
      have heij : e i ≠ e j := fun heq => hij (e.injective heq)
      have hDD : ¬(v (e i) ∈ D ∧ v (e j) ∈ D) :=
        fun h => heij (hsingle (he i) (he j) h.1 h.2)
      simpa only [completeAdjacency, ite_eq_right hDD] using hclique (e i) (e j) heij
    have ht := hv U.card hn e hold
    rw [tupleCharge_subtuple, Finset.map_orderEmbOfFin_univ U rfl] at ht
    convert ht using 1
    unfold pairCharge crossSum
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i = j
    · simp [z, hij]
    · simp only [z, hij, ite_false, Z, completeCharge]
      rw [ite_eq_right (fun h => hij (hsingle hi hj h.1 h.2.1))]
  have hbad' : 1 < pairCharge (C ∪ E) z := by
    rw [hCEuniv]
    exact hbad
  have hCpos : C.Nonempty := by
    by_contra hempty
    have hz := hsmall C Finset.Subset.rfl (by simp [Finset.not_nonempty_iff_eq_empty.mp hempty])
    linarith
  obtain ⟨a, ha⟩ := hCpos
  have hrootUnique : ∀ i ∈ E, ∀ j ∈ E, v i ∈ R → v j ∈ R → i = j := by
    intro i hi j _hj hiR hjR
    by_contra hij
    have hz := (hp i j hij).1 hiR hjR
    have hDD : ¬(v i ∈ D ∧ v j ∈ D) := fun h => hE i hi h.1
    have ht := hclique i j hij
    simp only [completeAdjacency, ite_eq_right hDD, hz] at ht
    contradiction
  have hincidence : (∑ i ∈ E, w (v i)) ≤ 1 := by
    apply incidence_le_one_of_single_root E (v ⁻¹' R) (fun i => w (v i)) hrootUnique
    · intro i hi _
      rw [← (hp a i (hnot ha hi)).2.2.2 (hC a ha)]
      exact hupper (v a) (v i)
    · intro i hi hiR
      rw [← (hp a i (hnot ha hi)).2.2.2 (hC a ha)]
      exact (hp a i (hnot ha hi)).2.2.1 (hsep (hC a ha)) hiR
  exact exists_two_copy_violating_subset C E hCE z (fun i => by simp [z]) hzsym ell
    (fun i => w (v i)) hell
    (fun i hi j hj hij => by
      have hz := (hp i j hij).2.1 (hC i hi) (hC j hj)
      simp [z, Z, completeCharge, hij, hC i hi, hC j hj, hz])
    (fun i hi j hj => by
      have hij := hnot hi hj
      simp only [z, hij, ite_false, Z, completeCharge, hE j hj, and_false, false_and]
      exact (hp i j hij).2.2.2 (hC i hi)) hincidence hsmall hbad'
end Erdos1017.FiniteArity
end
end
-- FullIndependentCompletionWitness
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem exists_positive_completion_violation_of_independent
    (W : Model Ω μ) {m d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (D : Set Ω) [DecidablePred (· ∈ D)] (hD : MeasurableSet D) (hpos : 0 < μ D)
    (hind : ∀ᵐ p ∂(μ.restrict D).prod (μ.restrict D), adjacencyKernel W p.1 p.2 = 0) :
    ∃ n, 2 ≤ n ∧ 0 < (Measure.pi (fun _ : Fin n => μ))
      {v | FiniteArity.TupleClique
          (FiniteArity.completeAdjacency (PhysicalRepresentative.adjacency W m) D) v ∧
        1 < FiniteArity.tupleCharge
          (FiniteArity.completeCharge (PhysicalRepresentative.adjacency W m)
            (PhysicalRepresentative.charge W m) D (-m)) v} := by
  have hs := hW.strict_gap_structure hd hgap
  apply FiniteArity.exists_positive_violation_of_not_all_feasible μ
  intro hcap
  obtain ⟨v, hL, hQ⟩ := hW.exists_transverse_positive_direction hd hgap
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hmass := ZeroCompletion.missingMass_eq_zero_of_full_optimum W hopt m
    (2 * (c - m * d)) hW.multiplier_mem hs.strict_support hW.stationary
    v hL hQ D hD hcap
  have hcomplete := ZeroCompletion.ae_complete_of_missingMass_eq_zero W m D hD
    hs.strict_support hmass
  rw [Measure.prod_restrict] at hind
  have hind' := (ae_restrict_iff' (hD.prod hD)).mp hind
  have hfalse : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → False := by
    filter_upwards [hcomplete, hind'] with p hc hi hx hy
    have he := hc hx hy
    have hz := hi ⟨hx, hy⟩
    change W.moment CappedColor.adjacency p = 0 at hz
    linarith
  obtain ⟨x, hx, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hfalse))
  obtain ⟨y, hy, hxy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae hrow)
  exact hxy hx hy
theorem exists_two_copy_witness_of_independent
    (W : Model Ω μ) {m d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (R D : Set Ω) [DecidablePred (· ∈ D)] (hdisj : Disjoint R D)
    (hD : MeasurableSet D) (hpos : 0 < μ D)
    (hind : ∀ᵐ p ∂(μ.restrict D).prod (μ.restrict D), adjacencyKernel W p.1 p.2 = 0)
    (hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → adjacencyKernel W p.1 p.2 = 0)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → chargeKernel W p.1 p.2 ≤ 0)
    (w : Ω → ℝ) (hrow : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → chargeKernel W p.1 p.2 = w p.2)
    (hell : 1 / 2 < -m) (Good : ∀ n, (Fin n → Ω) → Prop)
    (hGood : ∀ n, ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Good n v) :
    ∃ n, 2 ≤ n ∧ ∃ v : Fin n → Ω,
      FiniteArity.TupleClique
        (FiniteArity.completeAdjacency (PhysicalRepresentative.adjacency W m) D) v ∧
      Good n v ∧ ∃ T : Finset (Fin n), T ⊆ Finset.univ.filter (fun i => v i ∈ D) ∧
        T.card = 2 ∧ 1 < FiniteArity.pairCharge (T ∪ Finset.univ.filter (fun i => v i ∉ D))
          (fun i j => if i = j then 0 else FiniteArity.completeCharge
            (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.charge W m)
            D (-m) (v i) (v j)) ∧
        -m < ∑ i ∈ Finset.univ.filter (fun i => v i ∉ D), w (v i) := by
  have hs := hW.strict_gap_structure hd hgap
  have hind' := hind
  rw [Measure.prod_restrict] at hind'
  have hcell := (ae_restrict_iff' (hD.prod hD)).mp hind'
  have hphysical : ∀ᵐ p ∂μ.prod μ,
      (p.1 ∈ R → p.2 ∈ R → PhysicalRepresentative.adjacency W m p.1 p.2 = false) ∧
      (p.1 ∈ D → p.2 ∈ D → PhysicalRepresentative.adjacency W m p.1 p.2 = false) ∧
      (p.1 ∉ R → p.2 ∉ R → PhysicalRepresentative.charge W m p.1 p.2 ≤ 0) ∧
      (p.1 ∈ D → PhysicalRepresentative.charge W m p.1 p.2 = w p.2) := by
    filter_upwards [hroot, hcell, hbody, hrow,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hr hc hb hw hG hY
    have hzero (hz : adjacencyKernel W p.1 p.2 = 0) :
        PhysicalRepresentative.adjacency W m p.1 p.2 = false := by
      change W.moment CappedColor.adjacency p = 0 at hz
      rw [hz] at hG
      cases hA : PhysicalRepresentative.adjacency W m p.1 p.2
      · rfl
      · simp only [hA, ite_true] at hG
        norm_num at hG
    exact ⟨fun hx hy => hzero (hr hx hy), fun hx hy => hzero (hc ⟨hx, hy⟩),
      fun hx hy => hY.trans_le (hb hx hy), fun hx => hY.trans (hw hx)⟩
  obtain ⟨n, hn, hpositive⟩ := exists_positive_completion_violation_of_independent W hW hd hgap
    D hD hpos hind
  have hgood := FiniteArity.ae_two_copy_subset_of_homogeneous_completion μ
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.charge W m)
    (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.charge_symm W m)
    (fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2)
    R D hdisj (-m) hell w (hphysical.mono (fun _ h => h.1))
    (hphysical.mono (fun _ h => h.2.1)) (hphysical.mono (fun _ h => h.2.2.1))
    (hphysical.mono (fun _ h => h.2.2.2))
    (PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic) n
  obtain ⟨v, hv, htest⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpositive.ne'
    (ae_restrict_of_ae (hgood.and (hGood n)))
  obtain ⟨T, hTD, hcard, hbad, hincidence⟩ := htest.1 hv.1 hv.2
  exact ⟨n, hn, v, hv.1, htest.2, T, hTD, hcard, hbad, hincidence⟩
end Erdos1017.CappedModel
end
end
-- CoveredConditionalRepeat
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredCoefficient (S : SelectedHighLowStructure W m) (a : S.I)
    (i j : S.I ⊕ Bool) : ℝ :=
  FiniteArity.regionPairCharge μ (chargeKernel W)
    (fun k => S.coveredLabel a ⁻¹' {k}) i j
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_covered_average_repeat_witnesses
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hell : 1 / 2 < -m)
    (Good : ∀ n, (Fin n → Ω) → Prop)
    (hGood : ∀ n, ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Good n v) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if S.coveredGraph r a (S.coveredLabel a p.1) (S.coveredLabel a p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p = S.coveredCoefficient a
          (S.coveredLabel a p.1) (S.coveredLabel a p.2)) ∧
      ∀ u : S.I, r ≠ u →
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
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  obtain ⟨V, hV, hmom, _, _⟩ :=
    S.exists_covered_stationary_average r a hW hd hgap hpair hzero hR hE
  have hcharge (x y : Ω) : chargeKernel V x y =
      S.coveredCoefficient a (S.coveredLabel a x) (S.coveredLabel a y) := (hmom (x, y)).2
  have hlabel (u : S.I) (x : Ω) (hx : S.ρ x = u.val) :
      S.coveredLabel a x = Sum.inl u := (S.coveredLabel_eq_inl_iff a u x).mpr hx
  have hind (u : S.I) : ∀ p : Ω × Ω, S.ρ p.1 = u.val → S.ρ p.2 = u.val →
      adjacencyKernel V p.1 p.2 = 0 := by
    intro p hx hy
    change V.moment CappedColor.adjacency p = 0
    rw [(hmom p).1, hlabel u p.1 hx, hlabel u p.2 hy]
    simp [coveredGraph]
  have hbody : ∀ p : Ω × Ω, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      chargeKernel V p.1 p.2 ≤ 0 := by
    intro p hx hy
    rw [hcharge]
    let q := S.coveredLabel a
    have hqx : q p.1 ≠ Sum.inl r := fun he => hx ((S.coveredLabel_eq_inl_iff a r p.1).mp he)
    have hqy : q p.2 ≠ Sum.inl r := fun he => hy ((S.coveredLabel_eq_inl_iff a r p.2).mp he)
    have hfx : MeasurableSet (q ⁻¹' {q p.1}) :=
      (S.measurable_coveredLabel a) (measurableSet_singleton _)
    have hfy : MeasurableSet (q ⁻¹' {q p.2}) :=
      (S.measurable_coveredLabel a) (measurableSet_singleton _)
    have hac : (cond μ (q ⁻¹' {q p.1})).prod (cond μ (q ⁻¹' {q p.2})) ≪ μ.prod μ :=
      cond_absolutelyContinuous.prod cond_absolutelyContinuous
    apply integral_nonpos_of_ae
    filter_upwards [hac.ae_le (S.zero_body_ae_charge_nonpositive r hzero),
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem hfx),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem hfy)] with z hz hzx hzy
    have heqx : q z.1 = q p.1 := hzx
    have heqy : q z.2 = q p.2 := hzy
    exact hz (fun he => hqx (heqx.symm.trans (hlabel r z.1 he)))
      (fun he => hqy (heqy.symm.trans (hlabel r z.2 he)))
  refine ⟨V, hV, fun p => ⟨(hmom p).1, (hmom p).2⟩, ?_⟩
  intro u hru
  have hD := (S.hfibers u.val u.property).1
  have hpos := (S.hfibers u.val u.property).2.1
  have hdisj : Disjoint {x | S.ρ x = r.val} {x | S.ρ x = u.val} := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hru (Subtype.ext (hx.symm.trans hy))
  have hindD : ∀ᵐ p ∂(μ.restrict {x | S.ρ x = u.val}).prod
      (μ.restrict {x | S.ρ x = u.val}), adjacencyKernel V p.1 p.2 = 0 := by
    have hglobal : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → S.ρ p.2 = u.val →
        adjacencyKernel V p.1 p.2 = 0 := Eventually.of_forall (hind u)
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' (hD.prod hD)).mpr
    exact hglobal.mono (fun _ hp h => hp h.1 h.2)
  have hrow : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → chargeKernel V p.1 p.2 =
      S.coveredCoefficient a (Sum.inl u) (S.coveredLabel a p.2) := by
    filter_upwards with p hx
    rw [hcharge, hlabel u p.1 hx]
  simpa only [mem_ofPred_eq] using exists_two_copy_witness_of_independent V hV hd hgap
    {x | S.ρ x = r.val} {x | S.ρ x = u.val} hdisj hD hpos hindD
    (Eventually.of_forall (hind r)) (Eventually.of_forall hbody)
    (fun y => S.coveredCoefficient a (Sum.inl u) (S.coveredLabel a y)) hrow hell Good hGood
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredPairCopy
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_covered_copy_objective_le_densityLimit_ac
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ μ → ∀ t : unitInterval,
        FiniteCappedSamplingCost.physicalObjective (universalMeasure ν t)
            (IndependentAtomCopy.markedCharge (PhysicalRepresentative.adjacency W m)
              (PhysicalRepresentative.charge W m) {x | S.ρ x = r.val} p.1 p.2) ≤
          FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity
            (universalMeasure ν t)
            (IndependentAtomCopy.markedAdjacency
              (PhysicalRepresentative.adjacency W m) p.1 p.2)) := by
  have hbody : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      PhysicalRepresentative.charge W m p.1 p.2 ≤ 0 := by
    filter_upwards [S.zero_body_ae_charge_nonpositive r hzero,
      PhysicalRepresentative.charge_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support] with p hb he hx hy
    exact he.trans_le (hb hx hy)
  exact IndependentAtomCopy.ae_covered_copy_objective_le_densityLimit_ac
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.adjacency_symm W m)
    (PhysicalRepresentative.measurable_adjacency W m) (PhysicalRepresentative.charge W m)
    (PhysicalRepresentative.measurable_charge W m) (PhysicalRepresentative.charge_symm W m)
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1 3 (by norm_num)
    (PhysicalRepresentative.charge_bound W m)
    (S.ae_root_fiber_physical_independent r hW hd hgap) hbody
    (PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic)
theorem ae_covered_copy_shifted_row_le_stationary (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ,
      S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      (∫ z, IndependentAtomCopy.rowCharge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) {x | S.ρ x = r.val} p.1 p.2 z ∂μ) -
        m * (∫ z, IndependentAtomCopy.rowAdjacency
          (PhysicalRepresentative.adjacency W m) p.1 p.2 z ∂μ) ≤ 2 * (c - m * d) := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = r.val}
  have hA := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hI := (S.hfibers r.val r.property).1
  have hbound := PhysicalRepresentative.charge_bound W m
  have hYzero := PhysicalRepresentative.charge_zero_of_nonedge W m
  have hstructure := hW.strict_gap_structure hd hgap
  obtain ⟨u, hu⟩ : ∃ u : Variation.WeightDirections μ,
      0 < Variation.weightFirstVariation (adjacencyOperator W) u := by
    have hex : ∃ u, Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0 := by
      by_contra h
      push Not at h
      exact hstructure.regular (LinearMap.ext h)
    obtain ⟨u, hu⟩ := hex
    rcases lt_or_gt_of_ne hu with hu | hu
    · exact ⟨-u, by simpa using neg_pos.mpr hu⟩
    · exact ⟨u, hu⟩
  have hm := firstVariation_identity_of_shifted_zero W m
    (shiftedFirstVariation_zero_of_stationary W m (2 * (c - m * d)) hW.stationary)
  have hmfirst := LinearMap.congr_fun hm u
  simp only [LinearMap.smul_apply, smul_eq_mul] at hmfirst
  let ε := 1 / (‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  have hεeq : ε * (‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [S.ae_covered_copy_objective_le_densityLimit_ac r hW hd hgap hzero]
    with p hp hxI hyI hxy
  let arow := IndependentAtomCopy.rowAdjacency A p.1 p.2
  let yrow := IndependentAtomCopy.rowCharge A Y I p.1 p.2
  have ha : StronglyMeasurable arow :=
    (IndependentAtomCopy.measurable_rowAdjacency A hA p.1 p.2).stronglyMeasurable
  have hy : StronglyMeasurable yrow :=
    (IndependentAtomCopy.measurable_rowCharge A hA Y hY I hI p.1 p.2).stronglyMeasurable
  have habound : ∀ z, ‖arow z‖ ≤ 1 := by
    intro z
    dsimp only [arow, IndependentAtomCopy.rowAdjacency]
    split_ifs <;> norm_num
  have hybound : ∀ z, ‖yrow z‖ ≤ 9 := by
    intro z
    simpa only [show (3 : ℝ) * 3 = 9 by norm_num] using
      IndependentAtomCopy.rowCharge_bound A Y I 3 (by norm_num) hbound p.1 p.2 z
  let a := (∫ z, arow z ∂μ) - 2 * d
  let b := Variation.weightFirstVariation (adjacencyOperator W) u / 2
  let b₂ := Variation.weightSecondVariation (adjacencyOperator W) u u / 2
  let a₁ := ∫ z, arow z * Variation.directionToL2 u z ∂μ
  let C := (∫ z, yrow z ∂μ) - 2 * c
  let B := Variation.weightFirstVariation (chargeOperator W) u / 2
  let B₂ := Variation.weightSecondVariation (chargeOperator W) u u / 2
  let C₁ := ∫ z, yrow z * Variation.directionToL2 u z ∂μ
  have hsign : C - m * a ≤ 0 := by
    apply Variation.copy_mass_sign_of_local_max a (-d) b a₁ b₂ C (-c) B C₁ B₂ m
      (by dsimp only [b]; linarith) (by dsimp only [B, b]; linarith) ε hε
    intro τ s hτ hτε hs hroot
    have hnorm : ‖s • u‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_right hs.le (norm_nonneg u)
      nlinarith [norm_nonneg u]
    let ν := weightedMeasure (μ := μ) (Variation.vertexWeight (s • u))
    let : IsProbabilityMeasure ν := weightedMeasure_probability
      ((Lp.memLp (Variation.vertexWeight (s • u))).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative _ hnorm) (Variation.vertexWeight_integral _)
    have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
    have hden := IndependentAtomCopy.density_marked_mass (μ := ν) A hA p.1 p.2 τ hτ
    have hcost := IndependentAtomCopy.objective_marked_mass (μ := ν)
      A hA Y hY I hI 3 (by norm_num) hbound p.1 p.2 hYzero τ hτ
    have hdold := physicalDensity_vertexWeight_curve W m hstructure.strict_support u s hnorm
    have hcold := physicalObjective_vertexWeight_curve W m hstructure.strict_support u s hnorm
    have harow := integral_vertexWeight_curve u s hnorm arow ha 1 habound
    have hyrow := integral_vertexWeight_curve u s hnorm yrow hy 9 hybound
    rw [hW.density_eq] at hdold
    rw [hW.objective_eq] at hcold
    change FiniteCappedSamplingCost.physicalDensity ν A = _ at hdold
    change FiniteCappedSamplingCost.physicalObjective ν Y = _ at hcold
    change (∫ z, arow z ∂ν) = _ at harow
    change (∫ z, yrow z ∂ν) = _ at hyrow
    change FiniteCappedSamplingCost.physicalDensity _ _ =
      (FiniteCappedSamplingCost.physicalDensity ν A + τ * ∫ z, arow z ∂ν) / (1 + τ) ^ 2 at hden
    change FiniteCappedSamplingCost.physicalObjective _ _ =
      (FiniteCappedSamplingCost.physicalObjective ν Y + τ * ∫ z, yrow z ∂ν) / (1 + τ) ^ 2 at hcost
    rw [hdold, harow] at hden
    rw [hcold, hyrow] at hcost
    have hdeneq : FiniteCappedSamplingCost.physicalDensity
        (universalMeasure ν (universalFraction τ hτ))
        (IndependentAtomCopy.markedAdjacency A p.1 p.2) = d := by
      rw [hden]
      apply (div_eq_iff (by positivity : (1 + τ) ^ 2 ≠ 0)).mpr
      dsimp only [a, b, b₂, a₁] at hroot
      nlinarith only [hroot]
    have hmax := hp hxI hyI hxy ν hac (universalFraction τ hτ)
    change FiniteCappedSamplingCost.physicalObjective _
      (IndependentAtomCopy.markedCharge A Y I p.1 p.2) ≤ _ at hmax
    rw [hdeneq, ← hW.optimal, hcost] at hmax
    have hmul := (div_le_iff₀ (by positivity : 0 < (1 + τ) ^ 2)).mp hmax
    dsimp only [C, B, B₂, C₁]
    nlinarith only [hmul]
  change (∫ z, yrow z ∂μ) - m * (∫ z, arow z ∂μ) ≤ _
  dsimp only [C, a] at hsign
  linarith
theorem ae_zero_body_copy_inequality (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      μ.real {x | S.ρ x = r.val} * PhysicalRepresentative.charge W m p.1 p.2 +
        (2 * (c - m * d) + m) - m * μ.real
          (IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.1 ∩
            IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.2) ≤
        (∫ z in IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.1,
          PhysicalRepresentative.charge W m p.2 z ∂μ) +
        (∫ z in IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.2,
          PhysicalRepresentative.charge W m p.1 z ∂μ) := by
  have hN := S.root_neutral_of_zero_body r hW hd hgap hzero
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = r.val}
  have huniversal := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.neutral_atom_physical_adjacency r hW hd hgap hN)
  have hrow : ∀ᵐ x ∂μ, S.ρ x ≠ r.val → ∀ᵐ z ∂μ, z ∈ I → A x z = true := by
    filter_upwards [Measure.ae_ae_of_ae_prod huniversal] with x hx hxr
    filter_upwards [hx] with z hz hzr
    change PhysicalRepresentative.adjacency W m x z = true
    rw [PhysicalRepresentative.adjacency_symm W m]
    exact (hz hzr).mpr hxr
  have hflat := S.ae_physical_shifted_stationary hW hd hgap
  filter_upwards [S.ae_covered_copy_shifted_row_le_stationary r hW hd hgap hzero,
    Measure.quasiMeasurePreserving_fst.ae hrow, Measure.quasiMeasurePreserving_snd.ae hrow,
    Measure.quasiMeasurePreserving_fst.ae hflat, Measure.quasiMeasurePreserving_snd.ae hflat]
    with p hp hx hy hfx hfy hpx hpy hA
  have hcommon : ∀ᵐ z ∂μ, z ∈ I → A p.1 z = true ∧ A p.2 z = true := by
    filter_upwards [hx hpx, hy hpy] with z hx hy hi
    exact ⟨hx hi, hy hi⟩
  have he := IndependentAtomCopy.integrated_row_inventory A
    (PhysicalRepresentative.measurable_adjacency W m) Y
    (PhysicalRepresentative.measurable_charge W m) I (S.hfibers r.val r.property).1
    3 (by norm_num) (PhysicalRepresentative.charge_bound W m)
    (PhysicalRepresentative.charge_zero_of_nonedge W m) m p.1 p.2 hcommon
  have hb := hp hpx hpy hA
  change (∫ z, IndependentAtomCopy.rowCharge A Y I p.1 p.2 z ∂μ) -
    m * (∫ z, IndependentAtomCopy.rowAdjacency A p.1 p.2 z ∂μ) ≤ _ at hb
  rw [hfx, hfy] at he
  dsimp only [I, A, Y] at he hb
  linarith only [he, hb]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredCopyBonuses
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_missing_row_integrals_nonpositive_of_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      (∫ z in IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.1,
        PhysicalRepresentative.charge W m p.2 z ∂μ) ≤ 0 ∧
      (∫ z in IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.2,
        PhysicalRepresentative.charge W m p.1 z ∂μ) ≤ 0 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hbody : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val → Y p.1 p.2 ≤ 0 := by
    filter_upwards [S.zero_body_ae_charge_nonpositive r hzero,
      PhysicalRepresentative.charge_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support] with p hb he hx hy
    exact he.trans_le (hb hx hy)
  have huniversal := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_root_universal_of_zero_body r hW hd hgap hzero)
  have hrow : ∀ᵐ x ∂μ, S.ρ x ≠ r.val →
      ∀ᵐ z ∂μ, (S.ρ z = r.val → A x z = true) ∧ (S.ρ z ≠ r.val → Y x z ≤ 0) := by
    filter_upwards [Measure.ae_ae_of_ae_prod huniversal, Measure.ae_ae_of_ae_prod hbody]
      with x hu hb hx
    filter_upwards [hu, hb] with z hz hc
    refine ⟨?_, hc hx⟩
    intro hr
    exact (PhysicalRepresentative.adjacency_symm W m x z).trans ((hz hr).mpr hx)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrow,
    Measure.quasiMeasurePreserving_snd.ae hrow] with p hx hy hpx hpy
  have hbound (x y : Ω)
      (hx : ∀ᵐ z ∂μ, (S.ρ z = r.val → A x z = true) ∧ (S.ρ z ≠ r.val → Y x z ≤ 0))
      (hy : ∀ᵐ z ∂μ, (S.ρ z = r.val → A y z = true) ∧ (S.ρ z ≠ r.val → Y y z ≤ 0)) :
      (∫ z in IndependentAtomCopy.missingSection A x, Y y z ∂μ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae hx, ae_restrict_of_ae hy,
      ae_restrict_mem (IndependentAtomCopy.measurableSet_missingSection A
        (PhysicalRepresentative.measurable_adjacency W m) x)] with z hz hw hm
    apply hw.2
    intro hr
    have ht := hz.1 hr
    change A x z = false at hm
    exact Bool.noConfusion (ht.symm.trans hm)
  exact ⟨hbound p.1 p.2 (hx hpx) (hy hpy), hbound p.2 p.1 (hy hpy) (hx hpx)⟩
theorem ae_body_penalty_common_missing_lower_of_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      2 * (c - m * d) + m - m * μ.real
        (IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.1 ∩
          IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.2) ≤
        -μ.real {x | S.ρ x = r.val} * PhysicalRepresentative.charge W m p.1 p.2 := by
  filter_upwards [S.ae_zero_body_copy_inequality r hW hd hgap hzero,
    S.ae_missing_row_integrals_nonpositive_of_zero_body r hW hd hgap hzero]
    with p hc hi hx hy hA
  have h := hc hx hy hA
  obtain ⟨h₁, h₂⟩ := hi hx hy
  linarith
theorem ae_body_penalty_mass_lower_of_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      adjacencyKernel W p.1 p.2 = 1 →
      2 * (c - m * d) + m ≤ -μ.real {x | S.ρ x = r.val} * chargeKernel W p.1 p.2 := by
  have hs := hW.strict_gap_structure hd hgap
  filter_upwards [S.ae_body_penalty_common_missing_lower_of_zero_body r hW hd hgap hzero,
    PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
    PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hb ha hy hx hyy hG
  have hA : PhysicalRepresentative.adjacency W m p.1 p.2 = true := by
    change W.moment CappedColor.adjacency p = 1 at hG
    cases h : PhysicalRepresentative.adjacency W m p.1 p.2 <;> simp_all
  have h := hb hx hyy hA
  rw [hy] at h
  have hn := mul_nonpos_of_nonpos_of_nonneg hs.multiplier_neg.le
    (ENNReal.toReal_nonneg (a := μ
      (IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.1 ∩
        IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.2)))
  dsimp only [Measure.real] at h ⊢
  linarith
theorem ae_body_penalty_gt_half_delta_of_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m)) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      adjacencyKernel W p.1 p.2 = 1 → (1 + m) / 2 < -chargeKernel W p.1 p.2 := by
  have hb : 0 < μ.real {x | S.ρ x = r.val} := ENNReal.toReal_pos
    (S.hfibers r.val r.property).2.1.ne' (measure_ne_top _ _)
  filter_upwards [S.ae_body_penalty_mass_lower_of_zero_body r hW hd hgap hzero]
    with p hp hx hy hG
  have he := hp hx hy hG
  nlinarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredCoefficientBounds
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem integral_gt_of_ae_gt {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] (f : α → ℝ) (hf : Integrable f ν)
    (a : ℝ) (hgt : ∀ᵐ x ∂ν, a < f x) : a < ∫ x, f x ∂ν := by
  have hi : Integrable (fun x => f x - a) ν := hf.sub (integrable_const a)
  have hpos : ∀ᵐ x ∂ν, 0 < f x - a := hgt.mono (fun _ h => sub_pos.mpr h)
  by_contra hnot
  have hzero : (∫ x, f x - a ∂ν) = 0 := by
    have hnonneg := integral_nonneg_of_ae (hpos.mono (fun _ h => h.le))
    rw [integral_sub hf (integrable_const a), integral_const, probReal_univ,
      one_smul] at hnonneg ⊢
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono (fun _ h => h.le)) hi).mp hzero
  obtain ⟨x, hx, he⟩ := (hpos.and hz).exists
  exact (ne_of_gt hx) he
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
omit [IsProbabilityMeasure μ] in
private theorem raw_charge_mem (W : Model Ω μ) (x y : Ω) :
    chargeKernel W x y ∈ Icc (-3 : ℝ) 1 := by
  have ha := adjacency_moment_mem W (x, y)
  have hlo := neg_three_adjacency_moment_le_charge W (x, y)
  have hhi := charge_moment_le_adjacency W (x, y)
  change W.moment CappedColor.charge (x, y) ∈ Icc (-3 : ℝ) 1
  constructor <;> linarith [ha.1, ha.2]
private theorem conditional_charge_integrable (S : SelectedHighLowStructure W m)
    (a : S.I) (i j : S.I ⊕ Bool) :
    Integrable (Function.uncurry (chargeKernel W))
      ((cond μ (S.coveredLabel a ⁻¹' {i})).prod (cond μ (S.coveredLabel a ⁻¹' {j}))) := by
  apply Integrable.of_bound
    (W.stronglyMeasurable_moment
      CappedColor.continuous_charge.measurable.stronglyMeasurable).aestronglyMeasurable 3
  exact Eventually.of_forall (fun p => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(raw_charge_mem W p.1 p.2).1,
      (raw_charge_mem W p.1 p.2).2.trans (by norm_num)⟩)
private theorem ae_conditional_labels (S : SelectedHighLowStructure W m) (a : S.I)
    (i j : S.I ⊕ Bool) :
    ∀ᵐ p ∂(cond μ (S.coveredLabel a ⁻¹' {i})).prod (cond μ (S.coveredLabel a ⁻¹' {j})),
      S.coveredLabel a p.1 = i ∧ S.coveredLabel a p.2 = j := by
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  have hi : MeasurableSet (S.coveredLabel a ⁻¹' {i}) :=
    (S.measurable_coveredLabel a) (measurableSet_singleton i)
  have hj : MeasurableSet (S.coveredLabel a ⁻¹' {j}) :=
    (S.measurable_coveredLabel a) (measurableSet_singleton j)
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem hi)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem hj))
theorem coveredCoefficient_mem (S : SelectedHighLowStructure W m) (a : S.I)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (i j : S.I ⊕ Bool) :
    S.coveredCoefficient a i j ∈ Icc (-3 : ℝ) 1 := by
  let : IsProbabilityMeasure (cond μ (S.coveredLabel a ⁻¹' {i})) :=
    cond_isProbabilityMeasure (S.coveredLabel_fibers_positive a hR hE i).ne'
  let : IsProbabilityMeasure (cond μ (S.coveredLabel a ⁻¹' {j})) :=
    cond_isProbabilityMeasure (S.coveredLabel_fibers_positive a hR hE j).ne'
  have hi := conditional_charge_integrable S a i j
  constructor
  · have h := integral_mono_ae (integrable_const (-3 : ℝ)) hi
      (Eventually.of_forall (fun p => (raw_charge_mem W p.1 p.2).1))
    simp only [integral_const, probReal_univ, one_smul] at h
    unfold coveredCoefficient FiniteArity.regionPairCharge
    dsimp only [Function.uncurry] at h ⊢
    linarith
  · have h := integral_mono_ae hi (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun p => (raw_charge_mem W p.1 p.2).2))
    simp only [integral_const, probReal_univ, one_smul] at h
    unfold coveredCoefficient FiniteArity.regionPairCharge
    dsimp only [Function.uncurry] at h ⊢
    linarith
theorem coveredCoefficient_symm (S : SelectedHighLowStructure W m) (a : S.I)
    (i j : S.I ⊕ Bool) : S.coveredCoefficient a i j = S.coveredCoefficient a j i := by
  unfold coveredCoefficient FiniteArity.regionPairCharge
  rw [← integral_prod_swap (fun p : Ω × Ω => chargeKernel W p.1 p.2)]
  apply integral_congr_ae
  exact (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
    (W.moment_symm CappedColor.charge)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem coveredCoefficient_root_atom_gt (S : SelectedHighLowStructure W m)
    (r a u : S.I) (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    -m < S.coveredCoefficient a (Sum.inl r) (Sum.inl u) := by
  let ν := (cond μ (S.coveredLabel a ⁻¹' {Sum.inl r})).prod
    (cond μ (S.coveredLabel a ⁻¹' {Sum.inl u}))
  have hfr := S.coveredLabel_fiber_inl a r
  have hfu := S.coveredLabel_fiber_inl a u
  let : IsProbabilityMeasure (cond μ (S.coveredLabel a ⁻¹' {Sum.inl r})) :=
    cond_isProbabilityMeasure (by rw [hfr]; exact (S.hfibers r.val r.property).2.1.ne')
  let : IsProbabilityMeasure (cond μ (S.coveredLabel a ⁻¹' {Sum.inl u})) :=
    cond_isProbabilityMeasure (by rw [hfu]; exact (S.hfibers u.val u.property).2.1.ne')
  have hac : ν ≪ μ.prod μ := cond_absolutelyContinuous.prod cond_absolutelyContinuous
  have hfloor := (ae_restrict_iff' (S.hfibers u.val u.property).1).mp
    (S.ae_rootChargeRow_gt_of_zero_body r u hru hW hd hgap hzero)
  have hpair : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = u.val →
      -m < chargeKernel W p.1 p.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support,
      Measure.quasiMeasurePreserving_snd.ae hfloor] with p hr hy hf hx hu
    have he := hr hx
    rw [hy] at he
    rw [he]
    exact hf hu
  have hgt : ∀ᵐ p ∂ν, -m < chargeKernel W p.1 p.2 := by
    have hmr : MeasurableSet (S.coveredLabel a ⁻¹' {Sum.inl r}) := by
      rw [hfr]
      exact (S.hfibers r.val r.property).1
    have hmu : MeasurableSet (S.coveredLabel a ⁻¹' {Sum.inl u}) := by
      rw [hfu]
      exact (S.hfibers u.val u.property).1
    filter_upwards [hac.ae_le hpair,
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem hmr),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem hmu)] with p hp hx hy
    exact hp ((S.coveredLabel_eq_inl_iff a r p.1).mp hx)
      ((S.coveredLabel_eq_inl_iff a u p.2).mp hy)
  exact integral_gt_of_ae_gt (Function.uncurry (chargeKernel W))
    (conditional_charge_integrable S a (Sum.inl r) (Sum.inl u)) (-m) hgt
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem coveredCoefficient_nonpositive (S : SelectedHighLowStructure W m)
    (r a : S.I)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (i j : S.I ⊕ Bool) (hi : i ≠ Sum.inl r) (hj : j ≠ Sum.inl r) :
    S.coveredCoefficient a i j ≤ 0 := by
  have hac : (cond μ (S.coveredLabel a ⁻¹' {i})).prod
      (cond μ (S.coveredLabel a ⁻¹' {j})) ≪ μ.prod μ :=
    cond_absolutelyContinuous.prod cond_absolutelyContinuous
  apply integral_nonpos_of_ae
  filter_upwards [hac.ae_le (S.zero_body_ae_charge_nonpositive r hzero),
    ae_conditional_labels S a i j] with p hp hlabels
  apply hp
  · intro hx
    exact hi (hlabels.1.symm.trans ((S.coveredLabel_eq_inl_iff a r p.1).mpr hx))
  · intro hy
    exact hj (hlabels.2.symm.trans ((S.coveredLabel_eq_inl_iff a r p.2).mpr hy))
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem coveredCoefficient_penalty_gt_half_delta (S : SelectedHighLowStructure W m)
    (r a : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (i j : S.I ⊕ Bool) (hi : i ≠ Sum.inl r) (hj : j ≠ Sum.inl r)
    (hjoined : S.coveredGraph r a i j = true) :
    (1 + m) / 2 < -S.coveredCoefficient a i j := by
  let ν := (cond μ (S.coveredLabel a ⁻¹' {i})).prod (cond μ (S.coveredLabel a ⁻¹' {j}))
  let : IsProbabilityMeasure (cond μ (S.coveredLabel a ⁻¹' {i})) :=
    cond_isProbabilityMeasure (S.coveredLabel_fibers_positive a hR hE i).ne'
  let : IsProbabilityMeasure (cond μ (S.coveredLabel a ⁻¹' {j})) :=
    cond_isProbabilityMeasure (S.coveredLabel_fibers_positive a hR hE j).ne'
  have hac : ν ≪ μ.prod μ := cond_absolutelyContinuous.prod cond_absolutelyContinuous
  have hgt : ∀ᵐ p ∂ν, (1 + m) / 2 < -chargeKernel W p.1 p.2 := by
    filter_upwards [hac.ae_le (S.ae_body_penalty_gt_half_delta_of_zero_body r hW hd hgap hzero hratio),
      hac.ae_le (S.ae_covered_graph r a hW hd hgap hpair hzero),
      ae_conditional_labels S a i j] with p hp hg hlabels
    have hx : S.ρ p.1 ≠ r.val := fun he =>
      hi (hlabels.1.symm.trans ((S.coveredLabel_eq_inl_iff a r p.1).mpr he))
    have hy : S.ρ p.2 ≠ r.val := fun he =>
      hj (hlabels.2.symm.trans ((S.coveredLabel_eq_inl_iff a r p.2).mpr he))
    have hG : adjacencyKernel W p.1 p.2 = 1 := by
      rw [hg, hlabels.1, hlabels.2, hjoined]
      rfl
    exact hp hx hy hG
  have h := integral_gt_of_ae_gt (fun p : Ω × Ω => -chargeKernel W p.1 p.2)
    (conditional_charge_integrable S a i j).neg ((1 + m) / 2) hgt
  rw [integral_neg] at h
  exact h
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredBoundaryCoefficientBounds
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
theorem coveredCountableBoundaryLabel_fiber_inl (S : SelectedHighLowStructure W m) (u : S.I) :
    S.coveredCountableBoundaryLabel ⁻¹' {Sum.inl u} = {x | S.ρ x = u.val} := by
  ext x
  exact S.coveredCountableBoundaryLabel_eq_inl_iff u x
theorem coveredCountableBoundaryLabel_fiber_inr (S : SelectedHighLowStructure W m) :
    S.coveredCountableBoundaryLabel ⁻¹' {Sum.inr ()} = S.D := by
  ext x
  exact S.coveredCountableBoundaryLabel_eq_inr_iff x
theorem coveredCountableBoundaryCoefficient_atoms (S : SelectedHighLowStructure W m)
    (a u v : S.I) :
    S.coveredCountableBoundaryCoefficient (Sum.inl u) (Sum.inl v) =
      S.coveredCoefficient a (Sum.inl u) (Sum.inl v) := by
  unfold coveredCountableBoundaryCoefficient coveredCoefficient FiniteArity.regionPairCharge
  dsimp only
  rw [S.coveredCountableBoundaryLabel_fiber_inl u, S.coveredCountableBoundaryLabel_fiber_inl v,
    S.coveredLabel_fiber_inl a u, S.coveredLabel_fiber_inl a v]
theorem coveredCountableBoundaryCoefficient_symm (S : SelectedHighLowStructure W m)
    (i j : S.I ⊕ Unit) :
    S.coveredCountableBoundaryCoefficient i j = S.coveredCountableBoundaryCoefficient j i := by
  unfold coveredCountableBoundaryCoefficient FiniteArity.regionPairCharge
  rw [← integral_prod_swap (fun p : Ω × Ω => chargeKernel W p.1 p.2)]
  apply integral_congr_ae
  exact (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
    (W.moment_symm CappedColor.charge)
private theorem boundary_labels (S : SelectedHighLowStructure W m) (i j : S.I ⊕ Unit) :
    ∀ᵐ p ∂(cond μ (S.coveredCountableBoundaryLabel ⁻¹' {i})).prod
      (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {j})),
      S.coveredCountableBoundaryLabel p.1 = i ∧ S.coveredCountableBoundaryLabel p.2 = j := by
  let : MeasurableSpace (S.I ⊕ Unit) := ⊤
  let : Countable S.I := S.hI.to_subtype
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem
    (S.measurable_coveredCountableBoundaryLabel (measurableSet_singleton i)))).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem
      (S.measurable_coveredCountableBoundaryLabel (measurableSet_singleton j))))
private theorem boundary_charge_integrable (S : SelectedHighLowStructure W m)
    (i j : S.I ⊕ Unit) : Integrable (Function.uncurry (chargeKernel W))
      ((cond μ (S.coveredCountableBoundaryLabel ⁻¹' {i})).prod
        (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {j}))) := by
  apply Integrable.of_bound
    (W.stronglyMeasurable_moment
      CappedColor.continuous_charge.measurable.stronglyMeasurable).aestronglyMeasurable 3
  exact Eventually.of_forall (fun p => by
    have hG := adjacency_moment_mem W p
    have hlo := neg_three_adjacency_moment_le_charge W p
    have hhi := charge_moment_le_adjacency W p
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    change -3 ≤ W.moment CappedColor.charge p ∧ W.moment CappedColor.charge p ≤ 3
    constructor <;> linarith [hG.1, hG.2])
private theorem integral_gt_of_boundary_ae_gt {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] (f : α → ℝ) (hf : Integrable f ν)
    (a : ℝ) (hgt : ∀ᵐ x ∂ν, a < f x) : a < ∫ x, f x ∂ν := by
  have hi : Integrable (fun x => f x - a) ν := hf.sub (integrable_const a)
  have hp : ∀ᵐ x ∂ν, 0 < f x - a := hgt.mono (fun _ h => sub_pos.mpr h)
  by_contra hnot
  have hz : (∫ x, f x - a ∂ν) = 0 := by
    have hn := integral_nonneg_of_ae (hp.mono (fun _ h => h.le))
    rw [integral_sub hf (integrable_const a), integral_const, probReal_univ, one_smul] at hn ⊢
    linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae (hp.mono (fun _ h => h.le)) hi).mp hz
  obtain ⟨x, hx, hzero⟩ := (hp.and he).exists
  exact (ne_of_gt hx) hzero
theorem coveredCountableBoundaryCoefficient_mem (S : SelectedHighLowStructure W m)
    (hD : 0 < μ S.D) (i j : S.I ⊕ Unit) :
    S.coveredCountableBoundaryCoefficient i j ∈ Icc (-3 : ℝ) 1 := by
  let : IsProbabilityMeasure (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {i})) :=
    cond_isProbabilityMeasure (S.coveredCountableBoundaryLabel_fibers_positive hD i).ne'
  let : IsProbabilityMeasure (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {j})) :=
    cond_isProbabilityMeasure (S.coveredCountableBoundaryLabel_fibers_positive hD j).ne'
  have hi := boundary_charge_integrable S i j
  have hlo (p : Ω × Ω) : -3 ≤ chargeKernel W p.1 p.2 := by
    have hG := adjacency_moment_mem W p
    have h := neg_three_adjacency_moment_le_charge W p
    change -3 ≤ W.moment CappedColor.charge p
    linarith [hG.2]
  have hhi (p : Ω × Ω) : chargeKernel W p.1 p.2 ≤ 1 :=
    (charge_moment_le_adjacency W p).trans (adjacency_moment_mem W p).2
  constructor
  · have h := integral_mono_ae (integrable_const (-3 : ℝ)) hi (Eventually.of_forall hlo)
    simp only [integral_const, probReal_univ, one_smul] at h
    unfold coveredCountableBoundaryCoefficient FiniteArity.regionPairCharge
    dsimp only [Function.uncurry] at h ⊢
    linarith
  · have h := integral_mono_ae hi (integrable_const (1 : ℝ)) (Eventually.of_forall hhi)
    simp only [integral_const, probReal_univ, one_smul] at h
    unfold coveredCountableBoundaryCoefficient FiniteArity.regionPairCharge
    dsimp only [Function.uncurry] at h ⊢
    linarith
theorem coveredCountableBoundaryCoefficient_nonpositive (S : SelectedHighLowStructure W m)
    (r : S.I)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (i j : S.I ⊕ Unit) (hi : i ≠ Sum.inl r) (hj : j ≠ Sum.inl r) :
    S.coveredCountableBoundaryCoefficient i j ≤ 0 := by
  apply integral_nonpos_of_ae
  filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
      (S.zero_body_ae_charge_nonpositive r hzero), boundary_labels S i j] with p hp hl
  apply hp
  · intro hx
    exact hi (hl.1.symm.trans ((S.coveredCountableBoundaryLabel_eq_inl_iff r p.1).mpr hx))
  · intro hy
    exact hj (hl.2.symm.trans ((S.coveredCountableBoundaryLabel_eq_inl_iff r p.2).mpr hy))
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem coveredCountableBoundaryCoefficient_root_atom_gt (S : SelectedHighLowStructure W m)
    (r a u : S.I) (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    -m < S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl u) := by
  rw [S.coveredCountableBoundaryCoefficient_atoms a r u]
  exact S.coveredCoefficient_root_atom_gt r a u hru hW hd hgap hzero
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem coveredCountableBoundaryCoefficient_present_gt_m (S : SelectedHighLowStructure W m)
    (mode : Bool) (r a : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hD : 0 < μ S.D)
    (hnull : μ (if mode = true then S.D \ S.rootNeighborhood a
      else S.D ∩ S.rootNeighborhood a) = 0)
    (i j : S.I ⊕ Unit) (hjoined : S.coveredCountableBoundaryGraph mode r a i j = true) :
    m < S.coveredCountableBoundaryCoefficient i j := by
  let : MeasurableSpace (S.I ⊕ Unit) := ⊤
  let : Countable S.I := S.hI.to_subtype
  obtain ⟨V, hV, hmom, _, _⟩ :=
    S.exists_covered_countable_boundary_stationary_average mode r a hW hd hgap hpair hzero hD hnull
  let ν := (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {i})).prod
    (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {j}))
  let : IsProbabilityMeasure (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {i})) :=
    cond_isProbabilityMeasure (S.coveredCountableBoundaryLabel_fibers_positive hD i).ne'
  let : IsProbabilityMeasure (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {j})) :=
    cond_isProbabilityMeasure (S.coveredCountableBoundaryLabel_fibers_positive hD j).ne'
  have hac : ν ≪ μ.prod μ := cond_absolutelyContinuous.prod cond_absolutelyContinuous
  obtain ⟨p, hp, hs⟩ := ((boundary_labels S i j).and
    (hac.ae_le (hV.strict_gap_structure hd hgap).strict_support)).exists
  have hG : V.moment CappedColor.adjacency p = 1 := by
    rw [(hmom p).1, hp.1, hp.2, hjoined]
    rfl
  have hM : 0 < shiftedMoment V m p := by
    by_contra hnot
    rw [ite_eq_right hnot, hG] at hs
    norm_num at hs
  rw [shiftedMoment_eq, hG, (hmom p).2, hp.1, hp.2] at hM
  linarith
theorem coveredCountableBoundaryCoefficient_penalty_gt_half_delta
    (S : SelectedHighLowStructure W m) (mode : Bool) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hD : 0 < μ S.D)
    (hnull : μ (if mode = true then S.D \ S.rootNeighborhood a
      else S.D ∩ S.rootNeighborhood a) = 0)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (i j : S.I ⊕ Unit) (hi : i ≠ Sum.inl r) (hj : j ≠ Sum.inl r)
    (hjoined : S.coveredCountableBoundaryGraph mode r a i j = true) :
    (1 + m) / 2 < -S.coveredCountableBoundaryCoefficient i j := by
  let ν := (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {i})).prod
    (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {j}))
  let : IsProbabilityMeasure (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {i})) :=
    cond_isProbabilityMeasure (S.coveredCountableBoundaryLabel_fibers_positive hD i).ne'
  let : IsProbabilityMeasure (cond μ (S.coveredCountableBoundaryLabel ⁻¹' {j})) :=
    cond_isProbabilityMeasure (S.coveredCountableBoundaryLabel_fibers_positive hD j).ne'
  have hac : ν ≪ μ.prod μ := cond_absolutelyContinuous.prod cond_absolutelyContinuous
  have hgt : ∀ᵐ p ∂ν, (1 + m) / 2 < -chargeKernel W p.1 p.2 := by
    filter_upwards [hac.ae_le (S.ae_body_penalty_gt_half_delta_of_zero_body r hW hd hgap hzero hratio),
      hac.ae_le (S.ae_covered_countable_boundary_graph mode r a hW hd hgap hpair hzero hnull),
      boundary_labels S i j] with p hp hg hl
    have hx : S.ρ p.1 ≠ r.val := fun he => hi
      (hl.1.symm.trans ((S.coveredCountableBoundaryLabel_eq_inl_iff r p.1).mpr he))
    have hy : S.ρ p.2 ≠ r.val := fun he => hj
      (hl.2.symm.trans ((S.coveredCountableBoundaryLabel_eq_inl_iff r p.2).mpr he))
    have hG : adjacencyKernel W p.1 p.2 = 1 := by
      change W.moment CappedColor.adjacency p = 1
      rw [hg, hl.1, hl.2, hjoined]
      rfl
    exact hp hx hy hG
  have h := integral_gt_of_boundary_ae_gt (fun p : Ω × Ω => -chargeKernel W p.1 p.2)
    (boundary_charge_integrable S i j).neg ((1 + m) / 2) hgt
  rw [integral_neg] at h
  exact h
theorem coveredCountableBoundaryCoefficient_triangle (S : SelectedHighLowStructure W m)
    (mode : Bool) (r a : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hD : 0 < μ S.D)
    (hnull : μ (if mode = true then S.D \ S.rootNeighborhood a
      else S.D ∩ S.rootNeighborhood a) = 0)
    (i j k : S.I ⊕ Unit)
    (hij : S.coveredCountableBoundaryGraph mode r a i j = true)
    (hik : S.coveredCountableBoundaryGraph mode r a i k = true)
    (hjk : S.coveredCountableBoundaryGraph mode r a j k = true) :
    S.coveredCountableBoundaryCoefficient i j + S.coveredCountableBoundaryCoefficient i k +
      S.coveredCountableBoundaryCoefficient j k ≤ 1 := by
  have hc : FiniteArity.TupleClique (S.coveredCountableBoundaryGraph mode r a) ![i, j, k] := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp at * <;>
      first | exact hij | exact hik | exact hjk |
        simpa only [S.coveredCountableBoundaryGraph_symm mode r a] using hij |
        simpa only [S.coveredCountableBoundaryGraph_symm mode r a] using hik |
        simpa only [S.coveredCountableBoundaryGraph_symm mode r a] using hjk
  have ht := S.coveredCountableBoundaryCoefficient_tuple_le_one mode r a hW hd hgap hpair
    hzero hD hnull ![i, j, k] hc
  have heq : FiniteArity.tupleCharge S.coveredCountableBoundaryCoefficient ![i, j, k] =
      S.coveredCountableBoundaryCoefficient i j + S.coveredCountableBoundaryCoefficient i k +
      S.coveredCountableBoundaryCoefficient j k := by
    simp [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
      Fin.sum_univ_succ, S.coveredCountableBoundaryCoefficient_symm j i,
      S.coveredCountableBoundaryCoefficient_symm k i, S.coveredCountableBoundaryCoefficient_symm k j]
    ring
  rwa [heq] at ht
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredTwoNeighborPartition
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredTwoNeighborIndex (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I) :
    Fin 5 → S.I ⊕ Unit := ![Sum.inl a, Sum.inl r, Sum.inl z1, Sum.inl z2, Sum.inr ()]
theorem coveredTwoNeighborIndex_fibers (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    (hra : r ≠ a) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a)
    (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) (i : Fin 5) :
    S.coveredTwoBoundaryLabel r a z1 ⁻¹' {i} =
      S.coveredCountableBoundaryLabel ⁻¹' {S.coveredTwoNeighborIndex r a z1 z2 i} := by
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    S.coveredTwoBoundaryLabel_fibers r a z1 z2 hra hz1r hz1a hz2r hz2a hz12 hatoms
  fin_cases i
  · exact h0.trans (S.coveredCountableBoundaryLabel_fiber_inl a).symm
  · exact h1.trans (S.coveredCountableBoundaryLabel_fiber_inl r).symm
  · exact h2.trans (S.coveredCountableBoundaryLabel_fiber_inl z1).symm
  · exact h3.trans (S.coveredCountableBoundaryLabel_fiber_inl z2).symm
  · exact h4.trans S.coveredCountableBoundaryLabel_fiber_inr.symm
theorem coveredTwoNeighborIndex_label (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    (hra : r ≠ a) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a)
    (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) (x : Ω) :
    S.coveredCountableBoundaryLabel x = S.coveredTwoNeighborIndex r a z1 z2
      (S.coveredTwoBoundaryLabel r a z1 x) := by
  have hx : x ∈ S.coveredTwoBoundaryLabel r a z1 ⁻¹' {S.coveredTwoBoundaryLabel r a z1 x} := rfl
  rw [S.coveredTwoNeighborIndex_fibers r a z1 z2 hra hz1r hz1a hz2r hz2a hz12 hatoms] at hx
  exact hx
theorem coveredGraph_twoNeighborIndex (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    (hra : r ≠ a) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a)
    (hz12 : z1 ≠ z2) (i j : Fin 5) :
    S.coveredCountableBoundaryGraph true r a (S.coveredTwoNeighborIndex r a z1 z2 i)
      (S.coveredTwoNeighborIndex r a z1 z2 j) = CoveredTwoExteriorNeighbor.blockAdjacency i j := by
  fin_cases i <;> fin_cases j <;>
    simp [coveredCountableBoundaryGraph, coveredBoundaryExpand, coveredGraph,
      coveredTwoNeighborIndex, CoveredTwoExteriorNeighbor.blockAdjacency,
      hra, hz1r, hz1a, hz2r, hz2a, hz12,
      Ne.symm hra, Ne.symm hz1r, Ne.symm hz1a, Ne.symm hz2r, Ne.symm hz2a, Ne.symm hz12]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ae_covered_two_neighbor_graph (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hz1r : z1 ≠ r) (hz1a : z1 ≠ a) (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if CoveredTwoExteriorNeighbor.blockAdjacency
        (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2) = true
      then 1 else 0 := by
  filter_upwards [S.ae_covered_countable_boundary_graph true r a hW hd hgap hpair hzero
    (by simpa using hE)] with p hp
  rw [S.coveredTwoNeighborIndex_label r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms p.1,
    S.coveredTwoNeighborIndex_label r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms p.2,
    S.coveredGraph_twoNeighborIndex r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12] at hp
  exact hp
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredTwoExteriorEntry
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredTwoBoundaryCoefficient (S : SelectedHighLowStructure W m) (r a z1 : S.I)
    (i j : Fin 5) : ℝ :=
  FiniteArity.regionPairCharge μ (chargeKernel W)
    (fun i => S.coveredTwoBoundaryLabel r a z1 ⁻¹' {i}) i j
def coveredTwoBoundaryEntry (S : SelectedHighLowStructure W m) (r a z1 : S.I) :
    VertexClassification.Coefficients :=
  ![S.coveredTwoBoundaryCoefficient r a z1 1 2, S.coveredTwoBoundaryCoefficient r a z1 1 3,
    S.coveredTwoBoundaryCoefficient r a z1 1 4, -S.coveredTwoBoundaryCoefficient r a z1 2 3,
    -S.coveredTwoBoundaryCoefficient r a z1 2 4, -S.coveredTwoBoundaryCoefficient r a z1 3 4,
    -S.coveredTwoBoundaryCoefficient r a z1 4 4]
theorem coveredTwoBoundaryCoefficient_symm (S : SelectedHighLowStructure W m) (r a z1 : S.I)
    (i j : Fin 5) : S.coveredTwoBoundaryCoefficient r a z1 i j =
      S.coveredTwoBoundaryCoefficient r a z1 j i := by
  unfold coveredTwoBoundaryCoefficient FiniteArity.regionPairCharge
  rw [← integral_prod_swap (fun p : Ω × Ω => chargeKernel W p.1 p.2)]
  apply integral_congr_ae
  exact (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
    (W.moment_symm CappedColor.charge)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_covered_two_boundary_stationary_average
    (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if CoveredTwoExterior.blockAdjacency
            (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2) = true
            then 1 else 0) ∧
        V.moment CappedColor.charge p = S.coveredTwoBoundaryCoefficient r a z1
          (S.coveredTwoBoundaryLabel r a z1 p.1) (S.coveredTwoBoundaryLabel r a z1 p.2)) ∧
      (∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d)) ∧
      ∀ p, ∀ᵐ w ∂V.kernel p,
        CappedColor.charge w = conditionalCharge V p * CappedColor.adjacency w := by
  have hpos :=
    S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms
      (hE.trans_le (measure_mono sdiff_subset))
  obtain ⟨V, hfull, hdV, hcV, hmom, hrow⟩ := exists_full_conditional_average_stationary
    W hW.full m (2 * (c - m * d)) hW.stationary (S.coveredTwoBoundaryLabel r a z1)
    (S.measurable_coveredTwoBoundaryLabel r a z1) hpos CoveredTwoExterior.blockAdjacency
    (CoveredTwoExterior.block_properties (S.coveredTwoBoundaryEntry r a z1)).1
    (S.ae_covered_two_boundary_graph r a z1 z2 hW hd hgap hpair hzero hR
      hz1r hz1a hz2r hz2a hz12 hatoms)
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
theorem coveredTwoBoundaryEntry_table (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) (i j : Fin 5) :
    S.coveredTwoBoundaryCoefficient r a z1 i j =
      CoveredTwoExterior.blockCharge (S.coveredTwoBoundaryEntry r a z1) i j := by
  have hpos :=
    S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms
      (hE.trans_le (measure_mono sdiff_subset))
  obtain ⟨V, _, hmom, _⟩ :=
    S.exists_covered_two_boundary_stationary_average r a z1 z2 hW hd hgap hpair hzero hR hE
      hz1r hz1a hz2r hz2a hz12 hatoms
  have hz (u v : Fin 5) (huv : CoveredTwoExterior.blockAdjacency u v = false) :
      S.coveredTwoBoundaryCoefficient r a z1 u v = 0 := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (hpos u).ne'
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (hpos v).ne'
    change S.coveredTwoBoundaryLabel r a z1 x = u at hx
    change S.coveredTwoBoundaryLabel r a z1 y = v at hy
    have hG := (hmom (x, y)).1
    have hY := (hmom (x, y)).2
    rw [hx, hy, huv] at hG
    simp only [Bool.false_eq_true, ↓reduceIte] at hG
    rw [hx, hy] at hY
    have hlo := neg_three_adjacency_moment_le_charge V (x, y)
    have hhi := charge_moment_le_adjacency V (x, y)
    rw [hG, hY] at hlo hhi
    linarith
  have hBA : S.coveredTwoBoundaryCoefficient r a z1 1 0 = 1 := by
    obtain ⟨h0, h1, _⟩ :=
      S.coveredTwoBoundaryLabel_fibers r a z1 z2 hpair.1 hz1r hz1a hz2r hz2a hz12 hatoms
    let I := {x | S.ρ x = r.val}
    let A := {x | S.ρ x = a.val}
    let : IsProbabilityMeasure (cond μ I) :=
      cond_isProbabilityMeasure (S.hfibers r.val r.property).2.1.ne'
    let : IsProbabilityMeasure (cond μ A) :=
      cond_isProbabilityMeasure (S.hfibers a.val a.property).2.1.ne'
    unfold coveredTwoBoundaryCoefficient FiniteArity.regionPairCharge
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
  have hAB := (S.coveredTwoBoundaryCoefficient_symm r a z1 0 1).trans hBA
  have hAA := hz 0 0 rfl
  have hBB := hz 1 1 rfl
  have hCC := hz 2 2 rfl
  have hZZ := hz 3 3 rfl
  have hAC := hz 0 2 rfl
  have hCA := hz 2 0 rfl
  have hAZ := hz 0 3 rfl
  have hZA := hz 3 0 rfl
  have hAE := hz 0 4 rfl
  have hEA := hz 4 0 rfl
  have h21 := S.coveredTwoBoundaryCoefficient_symm r a z1 2 1
  have h31 := S.coveredTwoBoundaryCoefficient_symm r a z1 3 1
  have h41 := S.coveredTwoBoundaryCoefficient_symm r a z1 4 1
  have h32 := S.coveredTwoBoundaryCoefficient_symm r a z1 3 2
  have h42 := S.coveredTwoBoundaryCoefficient_symm r a z1 4 2
  have h43 := S.coveredTwoBoundaryCoefficient_symm r a z1 4 3
  fin_cases i <;> fin_cases j <;>
    simp_all [CoveredTwoExterior.blockCharge, coveredTwoBoundaryEntry]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
