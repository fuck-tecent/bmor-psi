import Conjectures.Erdos.P1017.Part038

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CoveredOneExteriorBlocks
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Classical
namespace Erdos1017.CoveredOneExterior
def blockAdjacency : Fin 4 → Fin 4 → Bool :=
  ![![false, true, false, false], ![true, false, true, true],
    ![false, true, false, true], ![false, true, true, true]]
def blockCharge (y : Coefficients) : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 0, 0], ![1, 0, y 0, y 1],
    ![0, y 0, 0, -y 2], ![0, y 1, -y 2, -y 3]]
theorem block_charge_properties (y : Coefficients) :
    (∀ i j, blockAdjacency i j = blockAdjacency j i) ∧
      (∀ i j, blockCharge y i j = blockCharge y j i) ∧
      ∀ i j, blockAdjacency i j = false → blockCharge y i j = 0 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [blockAdjacency, blockCharge]
def repeatedAdjacency (i j : Fin 4) : Bool :=
  if i = 2 ∧ j = 2 then true else blockAdjacency i j
def repeatedCharge (y : Coefficients) (D : ℝ) (i j : Fin 4) : ℝ :=
  if i = 2 ∧ j = 2 then -D else blockCharge y i j
private theorem repeated_tupleCharge_eq_counts (y : Coefficients) (D : ℝ)
    {n : ℕ} (v : Fin n → Fin 4) :
    let a : ℝ := PhysicalPrimal.labelCount v 0
    let b : ℝ := PhysicalPrimal.labelCount v 1
    let r : ℝ := PhysicalPrimal.labelCount v 2
    let l : ℝ := PhysicalPrimal.labelCount v 3
    FiniteArity.tupleCharge (repeatedCharge y D) v =
      a * b + b * r * y 0 + b * l * y 1 - r * l * y 2 -
        y 3 * l * (l - 1) / 2 - D * r * (r - 1) / 2 := by
  have hterm (i j : Fin n) : (if i = j then 0 else repeatedCharge y D (v i) (v j)) =
      repeatedCharge y D (v i) (v j) -
        if i = j then repeatedCharge y D (v i) (v j) else 0 := by
    by_cases hij : i = j <;> simp [hij]
  change (∑ i, ∑ j, if i = j then 0 else repeatedCharge y D (v i) (v j)) / 2 = _
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [PhysicalPrimal.sum_pairs_by_label,
    PhysicalPrimal.sum_by_label v (fun i => repeatedCharge y D i i)]
  simp [repeatedCharge, blockCharge, Fin.sum_univ_succ]
  ring
private theorem blockCharge_eq_repeated_zero (y : Coefficients) : blockCharge y = repeatedCharge y 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [repeatedCharge, blockCharge]
theorem block_tupleCharge_eq_test (y : Coefficients) {n : ℕ} (v : Fin n → Fin 4)
    (ha : PhysicalPrimal.labelCount v 0 = 0)
    (hb : PhysicalPrimal.labelCount v 1 = 1)
    (hc : PhysicalPrimal.labelCount v 2 = 1) :
    FiniteArity.tupleCharge (blockCharge y) v = test true (PhysicalPrimal.labelCount v 3) y := by
  rw [blockCharge_eq_repeated_zero, repeated_tupleCharge_eq_counts, ha, hb, hc]
  simp [test_eq_value, constant, slope, TightCounts.value]
  ring
private theorem repeated_clique_counts {n : ℕ} (v : Fin n → Fin 4)
    (hclique : FiniteArity.TupleClique repeatedAdjacency v) :
    PhysicalPrimal.labelCount v 0 ≤ 1 ∧ PhysicalPrimal.labelCount v 1 ≤ 1 ∧
      (PhysicalPrimal.labelCount v 0 = 1 →
        PhysicalPrimal.labelCount v 2 = 0 ∧ PhysicalPrimal.labelCount v 3 = 0) := by
  have hatom (a : Fin 4) (ha : a = 0 ∨ a = 1) : PhysicalPrimal.labelCount v a ≤ 1 := by
    apply PhysicalPrimal.labelCount_le_one
    intro i j hi hj
    by_contra hij
    have h := hclique i j hij
    rcases ha with rfl | rfl <;> simp [hi, hj, repeatedAdjacency, blockAdjacency] at h
  refine ⟨hatom 0 (Or.inl rfl), hatom 1 (Or.inr rfl), ?_⟩
  intro ha
  have hex : ∃ i, v i = 0 := by
    by_contra h
    push Not at h
    simp [PhysicalPrimal.labelCount, h] at ha
  obtain ⟨i, hi⟩ := hex
  have hnot (c : Fin 4) (hc : c = 2 ∨ c = 3) (j : Fin n) : v j ≠ c := by
    intro hj
    have hij : i ≠ j := by
      intro h
      rcases hc with rfl | rfl <;> simp [h, hj] at hi
    have h := hclique i j hij
    rcases hc with rfl | rfl <;> simp [hi, hj, repeatedAdjacency, blockAdjacency] at h
  constructor
  · simp [PhysicalPrimal.labelCount, hnot 2 (Or.inl rfl)]
  · simp [PhysicalPrimal.labelCount, hnot 3 (Or.inr rfl)]
theorem repeated_tupleCharge_le_one (y : Coefficients) (hy : y ∈ feasible)
    (D : ℝ) (hD : 0 ≤ D)
    (hfull : ∀ r n, repeatCharge (y 0) (y 1) (y 2) (y 3) D r n ≤ 1)
    {n : ℕ} (v : Fin n → Fin 4) (hclique : FiniteArity.TupleClique repeatedAdjacency v) :
    FiniteArity.tupleCharge (repeatedCharge y D) v ≤ 1 := by
  obtain ⟨ha, hb, hA⟩ := repeated_clique_counts v hclique
  rw [repeated_tupleCharge_eq_counts]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with ha | ha
  · rw [ha]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb
    · rw [hb]
      have hr := TightCounts.gap_nonneg 0 (PhysicalPrimal.labelCount v 2)
      have hl := TightCounts.gap_nonneg 0 (PhysicalPrimal.labelCount v 3)
      have hp := mul_nonneg (hy.1 2) (mul_nonneg
        (Nat.cast_nonneg (PhysicalPrimal.labelCount v 2)) (Nat.cast_nonneg (PhysicalPrimal.labelCount v 3)))
      have hq := mul_nonneg (hy.1 3) (by simpa using hl :
        0 ≤ (PhysicalPrimal.labelCount v 3 : ℝ) * ((PhysicalPrimal.labelCount v 3 : ℝ) - 1))
      have hD' := mul_nonneg hD (by simpa using hr :
        0 ≤ (PhysicalPrimal.labelCount v 2 : ℝ) * ((PhysicalPrimal.labelCount v 2 : ℝ) - 1))
      norm_num only [Nat.cast_zero, zero_mul, zero_add]
      nlinarith only [hp, hq, hD']
    · rw [hb]
      have h := hfull (PhysicalPrimal.labelCount v 2) (PhysicalPrimal.labelCount v 3)
      unfold repeatCharge at h
      norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul]
      nlinarith only [h]
  · obtain ⟨hr, hl⟩ := hA ha
    rw [ha, hr, hl]
    have hb' : (PhysicalPrimal.labelCount v 1 : ℝ) ≤ 1 := by exact_mod_cast hb
    norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, sub_zero, one_mul, add_zero]
    exact hb'
theorem block_tupleCharge_le_one (y : Coefficients) (hy : y ∈ feasible)
    {n : ℕ} (v : Fin n → Fin 4) (hclique : FiniteArity.TupleClique blockAdjacency v) :
    FiniteArity.tupleCharge (blockCharge y) v ≤ 1 := by
  have hclique' : FiniteArity.TupleClique repeatedAdjacency v := by
    intro i j hij
    unfold repeatedAdjacency
    split_ifs
    · rfl
    · exact hclique i j hij
  obtain ⟨ha, hb, hA⟩ := repeated_clique_counts v hclique'
  have hc : PhysicalPrimal.labelCount v 2 ≤ 1 := by
    apply PhysicalPrimal.labelCount_le_one
    intro i j hi hj
    by_contra hij
    have h := hclique i j hij
    simp [hi, hj, blockAdjacency] at h
  rw [blockCharge_eq_repeated_zero, repeated_tupleCharge_eq_counts]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with ha | ha
  · rw [ha]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb
    · rw [hb]
      have hpen := mul_nonneg (hy.1 2) (mul_nonneg
        (Nat.cast_nonneg (PhysicalPrimal.labelCount v 2)) (Nat.cast_nonneg (PhysicalPrimal.labelCount v 3)))
      have hl : 0 ≤ (PhysicalPrimal.labelCount v 3 : ℝ) *
          ((PhysicalPrimal.labelCount v 3 : ℝ) - 1) := by
        simpa using TightCounts.gap_nonneg 0 (PhysicalPrimal.labelCount v 3)
      have hq := mul_nonneg (hy.1 3) hl
      norm_num only [Nat.cast_zero, zero_mul, zero_add]
      nlinarith only [hpen, hq]
    · rw [hb]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hc | hc
      · rw [hc]
        have h := hy.2 false (PhysicalPrimal.labelCount v 3)
        simp only [test_eq_value, constant, slope, TightCounts.value, Bool.false_eq_true,
          ↓reduceIte, LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.proj_apply] at h
        norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, zero_add, one_mul, sub_zero]
        nlinarith only [h]
      · rw [hc]
        have h := hy.2 true (PhysicalPrimal.labelCount v 3)
        simp only [test_eq_value, constant, slope, TightCounts.value, ↓reduceIte,
          LinearMap.sub_apply, LinearMap.proj_apply] at h
        norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, zero_add, one_mul, sub_zero]
        nlinarith only [h]
  · obtain ⟨hr, hl⟩ := hA ha
    rw [ha, hr, hl]
    have hb' : (PhysicalPrimal.labelCount v 1 : ℝ) ≤ 1 := by exact_mod_cast hb
    norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, sub_zero, one_mul, add_zero]
    exact hb'
theorem block_full_scalar_tests (y : Coefficients) (hy : y ∈ feasible)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Fin 4) :
    ∀ n, FiniteArity.FeasibleOrder μ
      (fun a b => blockAdjacency (label a) (label b))
      (fun a b => blockCharge y (label a) (label b)) n := by
  intro n
  exact Eventually.of_forall (fun v hv => block_tupleCharge_le_one y hy (fun i => label (v i)) hv)
end Erdos1017.CoveredOneExterior
end
end
-- CoveredZeroExteriorBlocks
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CoveredZeroExterior
abbrev Coefficients := Fin 2 → ℝ
def feasible : Set Coefficients :=
  {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ ∀ n : ℕ, (n : ℝ) * y 0 - y 1 * n * (n - 1) / 2 ≤ 1}
def blockAdjacency : Fin 3 → Fin 3 → Bool :=
  ![![false, true, false], ![true, false, true], ![false, true, true]]
def blockCharge (y : Coefficients) : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1, 0], ![1, 0, y 0], ![0, y 0, -y 1]]
def objective (b e : ℝ) (y : Coefficients) : ℝ := b * e * y 0 - e ^ 2 * y 1 / 2
theorem block_properties (y : Coefficients) :
    (∀ i j, blockAdjacency i j = blockAdjacency j i) ∧
      (∀ i j, blockCharge y i j = blockCharge y j i) ∧
      ∀ i j, blockAdjacency i j = false → blockCharge y i j = 0 := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> simp [blockAdjacency, blockCharge]
theorem block_tupleCharge_le_one (y : Coefficients) (hy : y ∈ feasible)
    {n : ℕ} (v : Fin n → Fin 3) (hc : FiniteArity.TupleClique blockAdjacency v) :
    FiniteArity.tupleCharge (blockCharge y) v ≤ 1 := by
  let z : CoveredOneExterior.Coefficients := ![0, y 0, 0, y 1]
  let embed : Fin 3 → Fin 4 := ![0, 1, 3]
  have hz : z ∈ CoveredOneExterior.feasible := by
    constructor
    · intro i; fin_cases i <;> simp [z, hy.1, hy.2.1]
    · intro s k
      have h := hy.2.2 k
      cases s <;> simpa [CoveredOneExterior.test_eq_value, CoveredOneExterior.constant,
        CoveredOneExterior.slope, TightCounts.value, z, mul_comm, mul_left_comm] using h
  have hG (i j : Fin 3) :
      CoveredOneExterior.blockAdjacency (embed i) (embed j) = blockAdjacency i j := by
    fin_cases i <;> fin_cases j <;> rfl
  have hY (i j : Fin 3) :
      CoveredOneExterior.blockCharge z (embed i) (embed j) = blockCharge y i j := by
    fin_cases i <;> fin_cases j <;> rfl
  have ht := CoveredOneExterior.block_tupleCharge_le_one z hz (embed ∘ v)
    (fun i j hij => by simpa only [Function.comp_apply, hG] using hc i j hij)
  simpa only [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
    Function.comp_apply, hY] using ht
theorem block_full_scalar_tests (y : Coefficients) (hy : y ∈ feasible)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Fin 3) :
    ∀ n, FiniteArity.FeasibleOrder μ
      (fun a b => blockAdjacency (label a) (label b))
      (fun a b => blockCharge y (label a) (label b)) n := by
  intro n
  exact Eventually.of_forall (fun v hv => block_tupleCharge_le_one y hy (label ∘ v) hv)
private theorem integral_finite_labels {Ω ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι] [Fintype ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (qLabel : Ω → ι) (hq : Measurable qLabel) (f : ι → ℝ) :
    (∫ x, f (qLabel x) ∂μ) = ∑ i, μ.real (qLabel ⁻¹' {i}) * f i := by
  have he : (fun x => f (qLabel x)) =
      fun x => ∑ i, (qLabel ⁻¹' {i}).indicator (fun _ => f i) x := by
    funext x
    simp [Set.indicator_apply]
  rw [he, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hq (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hq (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
private theorem integral_finite_label_pairs {Ω ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι] [Fintype ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (qLabel : Ω → ι) (hq : Measurable qLabel) (f : ι → ι → ℝ) :
    (∫ p : Ω × Ω, f (qLabel p.1) (qLabel p.2) ∂μ.prod μ) =
      ∑ i, ∑ j, μ.real (qLabel ⁻¹' {i}) * μ.real (qLabel ⁻¹' {j}) * f i j := by
  have hi := integral_finite_labels (μ := μ.prod μ)
    (fun p : Ω × Ω => (qLabel p.1, qLabel p.2))
    ((hq.comp measurable_fst).prodMk (hq.comp measurable_snd))
    (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type] at hi
  refine hi.trans (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
  have he : (fun p : Ω × Ω => (qLabel p.1, qLabel p.2)) ⁻¹' {(i, j)} =
      (qLabel ⁻¹' {i}) ×ˢ (qLabel ⁻¹' {j}) := by
    ext p
    simp
  rw [he, measureReal_prod_prod]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem block_mass (label : Ω → Fin 3) (hlabel : Measurable label) :
    μ.real (label ⁻¹' {0}) + μ.real (label ⁻¹' {1}) + μ.real (label ⁻¹' {2}) = 1 := by
  have h := integral_finite_labels (μ := μ) label hlabel (fun _ => (1 : ℝ))
  simpa [Fin.sum_univ_succ, add_assoc] using h.symm
theorem block_physicalDensity (label : Ω → Fin 3) (hlabel : Measurable label) :
    let a := μ.real (label ⁻¹' {0})
    let b := μ.real (label ⁻¹' {1})
    let e := μ.real (label ⁻¹' {2})
    FiniteCappedSamplingCost.physicalDensity μ
      (fun v w => blockAdjacency (label v) (label w)) = a * b + b * e + e ^ 2 / 2 := by
  have h := integral_finite_label_pairs (μ := μ) label hlabel
    (fun i j => if blockAdjacency i j = true then (1 : ℝ) else 0)
  change (∫ p : Ω × Ω,
    if blockAdjacency (label p.1) (label p.2) = true then (1 : ℝ) else 0
      ∂μ.prod μ) / 2 = _
  rw [h]
  simp [blockAdjacency, Fin.sum_univ_succ]
  ring
theorem block_physicalObjective (label : Ω → Fin 3) (hlabel : Measurable label)
    (y : Coefficients) :
    let a := μ.real (label ⁻¹' {0})
    let b := μ.real (label ⁻¹' {1})
    let e := μ.real (label ⁻¹' {2})
    FiniteCappedSamplingCost.physicalObjective μ
      (fun v w => blockCharge y (label v) (label w)) = a * b + objective b e y := by
  have h := integral_finite_label_pairs (μ := μ) label hlabel (blockCharge y)
  change (∫ p : Ω × Ω, blockCharge y (label p.1) (label p.2) ∂μ.prod μ) / 2 = _
  rw [h]
  simp [blockCharge, objective, Fin.sum_univ_succ]
  ring
end Erdos1017.CoveredZeroExterior
end
end
-- SelectedCoveredZeroExteriorPartition
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredZeroBoundaryCode (S : SelectedHighLowStructure W m) (r a : S.I) : S.I ⊕ Bool → Fin 3
  | Sum.inl u => if u = a then 0 else if u = r then 1 else 2
  | Sum.inr _ => 2
def coveredZeroBoundaryLabel (S : SelectedHighLowStructure W m) (r a : S.I) (x : Ω) : Fin 3 :=
  S.coveredZeroBoundaryCode r a (S.coveredLabel a x)
def coveredZeroBoundaryIndex (S : SelectedHighLowStructure W m) (r a : S.I) :
    Fin 3 → S.I ⊕ Bool := ![Sum.inl a, Sum.inl r, Sum.inr false]
theorem measurable_coveredZeroBoundaryLabel (S : SelectedHighLowStructure W m) (r a : S.I) :
    Measurable (S.coveredZeroBoundaryLabel r a) := by
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  exact (measurable_of_countable (S.coveredZeroBoundaryCode r a)).comp (S.measurable_coveredLabel a)
theorem coveredZeroBoundaryLabel_fibers (S : SelectedHighLowStructure W m) (r a : S.I)
    (hra : r ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a) :
    (S.coveredZeroBoundaryLabel r a ⁻¹' {0}) = {x | S.ρ x = a.val} ∧
    (S.coveredZeroBoundaryLabel r a ⁻¹' {1}) = {x | S.ρ x = r.val} ∧
    (S.coveredZeroBoundaryLabel r a ⁻¹' {2}) = S.D := by
  have hc (i : S.I ⊕ Bool) :
      (S.coveredZeroBoundaryCode r a i = 0 ↔ i = Sum.inl a) ∧
      (S.coveredZeroBoundaryCode r a i = 1 ↔ i = Sum.inl r) ∧
      (S.coveredZeroBoundaryCode r a i = 2 ↔ ∃ b, i = Sum.inr b) := by
    cases i with
    | inl u =>
      rcases hatoms u with rfl | rfl <;>
        simp [coveredZeroBoundaryCode, hra, Ne.symm hra]
    | inr b => simp [coveredZeroBoundaryCode]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact (hc (S.coveredLabel a x)).1.trans (S.coveredLabel_eq_inl_iff a a x)
  · ext x
    exact (hc (S.coveredLabel a x)).2.1.trans (S.coveredLabel_eq_inl_iff a r x)
  · ext x
    change S.coveredZeroBoundaryCode r a (S.coveredLabel a x) = 2 ↔ x ∈ S.D
    rw [(hc (S.coveredLabel a x)).2.2]
    simp [S.coveredLabel_eq_inr_iff]
theorem coveredZeroBoundaryLabel_fibers_positive (S : SelectedHighLowStructure W m) (r a : S.I)
    (hra : r ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a)
    (hD : 0 < μ S.D) (i : Fin 3) : 0 < μ (S.coveredZeroBoundaryLabel r a ⁻¹' {i}) := by
  obtain ⟨h0, h1, h2⟩ := S.coveredZeroBoundaryLabel_fibers r a hra hatoms
  fin_cases i
  · change 0 < μ (S.coveredZeroBoundaryLabel r a ⁻¹' {0})
    rw [h0]; exact (S.hfibers a.val a.property).2.1
  · change 0 < μ (S.coveredZeroBoundaryLabel r a ⁻¹' {1})
    rw [h1]; exact (S.hfibers r.val r.property).2.1
  · change 0 < μ (S.coveredZeroBoundaryLabel r a ⁻¹' {2})
    rwa [h2]
theorem coveredZeroBoundaryIndex_code (S : SelectedHighLowStructure W m) (r a : S.I)
    (hra : r ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a)
    (i : S.I ⊕ Bool) (hi : i ≠ Sum.inr true) :
    S.coveredZeroBoundaryIndex r a (S.coveredZeroBoundaryCode r a i) = i := by
  cases i with
  | inl u =>
    rcases hatoms u with rfl | rfl <;>
      simp [coveredZeroBoundaryCode, coveredZeroBoundaryIndex, hra]
  | inr b => cases b <;> simp_all [coveredZeroBoundaryCode, coveredZeroBoundaryIndex]
theorem coveredGraph_zeroBoundaryIndex (S : SelectedHighLowStructure W m) (r a : S.I)
    (hra : r ≠ a) (i j : Fin 3) :
    S.coveredGraph r a (S.coveredZeroBoundaryIndex r a i) (S.coveredZeroBoundaryIndex r a j) =
      CoveredZeroExterior.blockAdjacency i j := by
  fin_cases i <;> fin_cases j <;>
    simp [coveredGraph, coveredZeroBoundaryIndex, CoveredZeroExterior.blockAdjacency,
      hra, Ne.symm hra]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ae_covered_zero_boundary_graph (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hatoms : ∀ u : S.I, u = r ∨ u = a) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if CoveredZeroExterior.blockAdjacency
        (S.coveredZeroBoundaryLabel r a p.1) (S.coveredZeroBoundaryLabel r a p.2) = true
        then 1 else 0 := by
  have hn : ∀ᵐ x ∂μ, S.coveredLabel a x ≠ Sum.inr true := by
    change ∀ᵐ x ∂μ, x ∉ (S.coveredLabel a ⁻¹' {Sum.inr true})
    rw [S.coveredLabel_fiber_true]
    apply measure_eq_zero_iff_ae_notMem.mp
    exact hR
  filter_upwards [S.ae_covered_graph r a hW hd hgap hpair hzero,
    Measure.quasiMeasurePreserving_fst.ae hn,
    Measure.quasiMeasurePreserving_snd.ae hn] with p hp h1 h2
  have he (x : Ω) (hx : S.coveredLabel a x ≠ Sum.inr true) : S.coveredLabel a x =
      S.coveredZeroBoundaryIndex r a (S.coveredZeroBoundaryLabel r a x) :=
    (S.coveredZeroBoundaryIndex_code r a hpair.1 hatoms _ hx).symm
  rw [he p.1 h1, he p.2 h2, S.coveredGraph_zeroBoundaryIndex r a hpair.1] at hp
  exact hp
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredZeroExteriorEntry
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredZeroBoundaryCoefficient (S : SelectedHighLowStructure W m) (r a : S.I)
    (i j : Fin 3) : ℝ :=
  FiniteArity.regionPairCharge μ (chargeKernel W)
    (fun i => S.coveredZeroBoundaryLabel r a ⁻¹' {i}) i j
def coveredZeroBoundaryEntry (S : SelectedHighLowStructure W m) (r a : S.I) :
    CoveredZeroExterior.Coefficients :=
  ![S.coveredZeroBoundaryCoefficient r a 1 2, -S.coveredZeroBoundaryCoefficient r a 2 2]
theorem coveredZeroBoundaryCoefficient_symm (S : SelectedHighLowStructure W m) (r a : S.I)
    (i j : Fin 3) : S.coveredZeroBoundaryCoefficient r a i j =
      S.coveredZeroBoundaryCoefficient r a j i := by
  unfold coveredZeroBoundaryCoefficient FiniteArity.regionPairCharge
  rw [← integral_prod_swap (fun p : Ω × Ω => chargeKernel W p.1 p.2)]
  apply integral_congr_ae
  exact (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
    (W.moment_symm CappedColor.charge)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_covered_zero_boundary_stationary_average
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if CoveredZeroExterior.blockAdjacency
            (S.coveredZeroBoundaryLabel r a p.1) (S.coveredZeroBoundaryLabel r a p.2) = true
            then 1 else 0) ∧
        V.moment CappedColor.charge p = S.coveredZeroBoundaryCoefficient r a
          (S.coveredZeroBoundaryLabel r a p.1) (S.coveredZeroBoundaryLabel r a p.2)) ∧
      (∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d)) ∧
      ∀ p, ∀ᵐ w ∂V.kernel p,
        CappedColor.charge w = conditionalCharge V p * CappedColor.adjacency w := by
  have hpos := S.coveredZeroBoundaryLabel_fibers_positive r a hpair.1 hatoms
    (hE.trans_le (measure_mono sdiff_subset))
  obtain ⟨V, hfull, hdV, hcV, hmom, hrow⟩ := exists_full_conditional_average_stationary
    W hW.full m (2 * (c - m * d)) hW.stationary (S.coveredZeroBoundaryLabel r a)
    (S.measurable_coveredZeroBoundaryLabel r a) hpos CoveredZeroExterior.blockAdjacency
    (CoveredZeroExterior.block_properties (S.coveredZeroBoundaryEntry r a)).1
    (S.ae_covered_zero_boundary_graph r a hW hd hgap hpair hzero hR hatoms)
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
theorem coveredZeroBoundaryEntry_table (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) (i j : Fin 3) :
    S.coveredZeroBoundaryCoefficient r a i j =
      CoveredZeroExterior.blockCharge (S.coveredZeroBoundaryEntry r a) i j := by
  have hpos := S.coveredZeroBoundaryLabel_fibers_positive r a hpair.1 hatoms
    (hE.trans_le (measure_mono sdiff_subset))
  obtain ⟨V, _, hmom, _⟩ :=
    S.exists_covered_zero_boundary_stationary_average r a hW hd hgap hpair hzero hR hE hatoms
  have hz (u v : Fin 3) (huv : CoveredZeroExterior.blockAdjacency u v = false) :
      S.coveredZeroBoundaryCoefficient r a u v = 0 := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (hpos u).ne'
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (hpos v).ne'
    change S.coveredZeroBoundaryLabel r a x = u at hx
    change S.coveredZeroBoundaryLabel r a y = v at hy
    have hG := (hmom (x, y)).1
    have hY := (hmom (x, y)).2
    rw [hx, hy, huv] at hG
    simp only [Bool.false_eq_true, ↓reduceIte] at hG
    rw [hx, hy] at hY
    have hlo := neg_three_adjacency_moment_le_charge V (x, y)
    have hhi := charge_moment_le_adjacency V (x, y)
    rw [hG, hY] at hlo hhi
    linarith
  have hBA : S.coveredZeroBoundaryCoefficient r a 1 0 = 1 := by
    obtain ⟨h0, h1, _⟩ := S.coveredZeroBoundaryLabel_fibers r a hpair.1 hatoms
    let I := {x | S.ρ x = r.val}
    let A := {x | S.ρ x = a.val}
    let : IsProbabilityMeasure (cond μ I) :=
      cond_isProbabilityMeasure (S.hfibers r.val r.property).2.1.ne'
    let : IsProbabilityMeasure (cond μ A) :=
      cond_isProbabilityMeasure (S.hfibers a.val a.property).2.1.ne'
    unfold coveredZeroBoundaryCoefficient FiniteArity.regionPairCharge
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
  have hAB := (S.coveredZeroBoundaryCoefficient_symm r a 0 1).trans hBA
  have hAA := hz 0 0 rfl
  have hBB := hz 1 1 rfl
  have hAE := hz 0 2 rfl
  have hEA := hz 2 0 rfl
  have hEB := S.coveredZeroBoundaryCoefficient_symm r a 2 1
  fin_cases i <;> fin_cases j <;>
    simp_all [CoveredZeroExterior.blockCharge, coveredZeroBoundaryEntry]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredZeroExteriorOptimal
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CoveredZeroExterior
def explicitDual (j : ℕ) : Coefficients :=
  ![2 / ((j : ℝ) + 1), 2 / ((j : ℝ) * ((j : ℝ) + 1))]
theorem explicitDual_feasible (j : ℕ) (hj : 1 ≤ j) : explicitDual j ∈ feasible := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  refine ⟨by dsimp [explicitDual]; positivity, by dsimp [explicitDual]; positivity, ?_⟩
  intro n
  have h := TightCounts.gap_nonneg j n
  change (n : ℝ) * (2 / ((j : ℝ) + 1)) -
    (2 / ((j : ℝ) * ((j : ℝ) + 1))) * n * (n - 1) / 2 ≤ 1
  have heq : (n : ℝ) * (2 / ((j : ℝ) + 1)) -
      (2 / ((j : ℝ) * ((j : ℝ) + 1))) * n * (n - 1) / 2 =
      (n : ℝ) * (2 * j + 1 - n) / ((j : ℝ) * (j + 1)) := by
    field_simp
    ring
  rw [heq]
  apply (div_le_one (mul_pos hj0 hj1)).mpr
  nlinarith
theorem exists_count_cell {b e : ℝ} (hb : 0 < b) (he : 0 < e) :
    ∃ j : ℕ, 1 ≤ j ∧ ((j : ℝ) - 1) * b ≤ e ∧ e ≤ j * b := by
  let j := ⌈e / b⌉₊
  have hj : 1 ≤ j := Nat.one_le_ceil_iff.mpr (div_pos he hb)
  have hlo := Nat.ceil_lt_add_one (div_nonneg he.le hb.le)
  have hhi := Nat.le_ceil (e / b)
  refine ⟨j, hj, ?_, ?_⟩
  · apply (le_div_iff₀ hb).mp
    dsimp only [j]
    linarith
  · exact (div_le_iff₀ hb).mp hhi
theorem objective_le_explicitDual {b e : ℝ} (he : 0 ≤ e)
    (j : ℕ) (hj : 1 ≤ j) (hlo : ((j : ℝ) - 1) * b ≤ e) (hhi : e ≤ j * b)
    (y : Coefficients) (hy : y ∈ feasible) :
    objective b e y ≤ objective b e (explicitDual j) := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  let w := b * e - e ^ 2 / j
  let z := (e ^ 2 - ((j : ℝ) - 1) * b * e) / (j + 1)
  have hw : 0 ≤ w := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hj0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hhi he]
  have hz : 0 ≤ z := by
    apply div_nonneg _ hj1.le
    nlinarith [mul_le_mul_of_nonneg_left hlo he]
  have h := add_le_add (mul_le_mul_of_nonneg_left (hy.2.2 j) hw)
    (mul_le_mul_of_nonneg_left (hy.2.2 (j + 1)) hz)
  simp only [mul_one, Nat.cast_add, Nat.cast_one] at h
  have hleft : w * ((j : ℝ) * y 0 - y 1 * j * (j - 1) / 2) +
      z * (((j : ℝ) + 1) * y 0 - y 1 * (j + 1) * ((j + 1) - 1) / 2) =
      objective b e y := by
    dsimp only [w, z, objective]
    field_simp
    ring
  have hright : w + z = objective b e (explicitDual j) := by
    dsimp only [w, z, objective, explicitDual]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  rwa [hleft, hright] at h
theorem explicitDual_box (j : ℕ) (hj : 1 ≤ j) :
    ∀ i k, blockCharge (explicitDual j) i k ∈ Icc (-3 : ℝ) 1 := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  have hv0 : 0 ≤ 2 / ((j : ℝ) + 1) := by positivity
  have hv1 : 2 / ((j : ℝ) + 1) ≤ 1 := (div_le_one hj1).mpr (by linarith)
  have hq0 : 0 ≤ 2 / ((j : ℝ) * (j + 1)) := by positivity
  have hq1 : 2 / ((j : ℝ) * (j + 1)) ≤ 1 :=
    (div_le_one (mul_pos hj0 hj1)).mpr (by nlinarith)
  intro i k
  fin_cases i <;> fin_cases k <;>
    norm_num [blockCharge, explicitDual, Set.mem_Icc] <;> constructor <;> linarith
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem exists_explicit_full_optimum [StandardBorelSpace Ω] [NullSingletonClass μ]
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (label : Ω → Fin 3) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients) (hy : y ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    ∃ j : ℕ, 1 ≤ j ∧
      ((j : ℝ) - 1) * μ.real (label ⁻¹' {1}) ≤ μ.real (label ⁻¹' {2}) ∧
      μ.real (label ⁻¹' {2}) ≤ j * μ.real (label ⁻¹' {1}) ∧
      ∃ V : Model Ω μ, FullFeasible V ∧ density V = d ∧ CappedModel.objective V = c ∧
        (∀ p : Ω × Ω,
          V.moment CappedColor.adjacency p =
            (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
          V.moment CappedColor.charge p = blockCharge (explicitDual j) (label p.1) (label p.2)) ∧
        ∀ p, ∀ᵐ z ∂V.kernel p,
          CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z := by
  let a := μ.real (label ⁻¹' {0})
  let b := μ.real (label ⁻¹' {1})
  let e := μ.real (label ⁻¹' {2})
  have hb : 0 < b := ENNReal.toReal_pos (hpositive 1).ne' (measure_ne_top _ _)
  have he : 0 < e := ENNReal.toReal_pos (hpositive 2).ne' (measure_ne_top _ _)
  obtain ⟨j, hj, hlo, hhi⟩ := exists_count_cell hb he
  obtain ⟨V, hV, hVmom, hdV, hcV, hdet⟩ := exists_boxed_finite_block_model label hlabel
    blockAdjacency (block_properties (explicitDual j)).1 (blockCharge (explicitDual j))
    (block_properties (explicitDual j)).2.1 (block_properties (explicitDual j)).2.2
    (explicitDual_box j hj)
    (block_full_scalar_tests (explicitDual j) (explicitDual_feasible j hj) μ label)
  have hD : FiniteCappedSamplingCost.physicalDensity μ
      (fun x z => blockAdjacency (label x) (label z)) = d := by
    rw [← hW.density_eq]
    unfold FiniteCappedSamplingCost.physicalDensity density
    congr 1
    exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).1.symm))
  have hC : a * b + objective b e y = c := by
    rw [← block_physicalObjective label hlabel, ← hW.objective_eq]
    unfold FiniteCappedSamplingCost.physicalObjective CappedModel.objective
    congr 1
    exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
  have hdV' : density V = d := hdV.trans hD
  have hcV' : CappedModel.objective V = c := by
    apply le_antisymm
    · have h := fullFeasible_objective_le_densityLimit V hV
      rwa [hdV', ← hW.optimal] at h
    · rw [hcV, block_physicalObjective label hlabel, ← hC]
      exact add_le_add_right (objective_le_explicitDual he.le j hj hlo hhi y hy) _
  exact ⟨j, hj, hlo, hhi, V, hV, hdV', hcV', hVmom, hdet⟩
private theorem integral_labels (label : Ω → Fin 3) (hlabel : Measurable label)
    (f : Fin 3 → ℝ) :
    (∫ z, f (label z) ∂μ) = ∑ i, μ.real (label ⁻¹' {i}) * f i := by
  have he : (fun z => f (label z)) =
      fun z => ∑ i, (label ⁻¹' {i}).indicator (fun _ => f i) z := by
    funext z
    simp [Set.indicator_apply]
  rw [he, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hlabel (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hlabel (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
private theorem block_property_of_ae (label : Ω → Fin 3)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (P : Fin 3 → Fin 3 → Prop)
    (hP : ∀ᵐ p ∂μ.prod μ, P (label p.1) (label p.2)) : ∀ i j, P i j := by
  intro i j
  obtain ⟨x, hx, hpx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive i).ne' (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hP))
  obtain ⟨z, hz, hpz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive j).ne' (ae_restrict_of_ae hpx)
  exact hx ▸ hz ▸ hpz
theorem finite_rows_of_fullStationaryClass {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (label : Ω → Fin 3) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    ∀ i, (∑ j, μ.real (label ⁻¹' {j}) *
      (blockCharge y i j - m * (if blockAdjacency i j = true then 1 else 0))) =
        2 * (c - m * d) := by
  intro i
  obtain ⟨z, hz, hstat⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive i).ne' (ae_restrict_of_ae hW.stationary)
  have hlabelz : label z = i := hz
  have heq : (∫ w, shiftedKernel W m z w ∂μ) =
      ∫ w, blockCharge y i (label w) - m *
        (if blockAdjacency i (label w) = true then 1 else 0) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun w => by
      rw [shiftedKernel, shiftedMoment_eq, (hmom (z, w)).1, (hmom (z, w)).2, hlabelz])
  rw [heq, integral_labels label hlabel (fun j => blockCharge y i j - m *
    (if blockAdjacency i j = true then 1 else 0))] at hstat
  exact hstat
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem penalty_lt_own_multiplier {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 3) (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    y 1 < -m := by
  have hfinite := block_property_of_ae label hpositive
    (fun i j => blockAdjacency i j = true → 0 < blockCharge y i j - m) (by
      filter_upwards [(hW.strict_gap_structure hd hgap).strict_support] with p hp hG
      have hpos : 0 < shiftedMoment W m p := by
        by_contra h
        simp only [(hmom p).1, hG, ite_true, h, ite_false] at hp
        norm_num at hp
      rw [shiftedMoment_eq, (hmom p).1, (hmom p).2, hG] at hpos
      simpa only [ite_true, mul_one] using hpos)
  have h := hfinite 2 2 rfl
  norm_num [blockCharge] at h
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem stationary_row_differences {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (label : Ω → Fin 3) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    μ.real (label ⁻¹' {1}) * (1 - y 0) = μ.real (label ⁻¹' {2}) * (-m - y 1) ∧
      (μ.real (label ⁻¹' {0}) - μ.real (label ⁻¹' {1})) * (1 - m) +
        μ.real (label ⁻¹' {2}) * (y 0 - m) = 0 := by
  have hrows := finite_rows_of_fullStationaryClass hW label hlabel hpositive y hmom
  have hA := hrows 0
  have hB := hrows 1
  have hE := hrows 2
  norm_num [blockCharge, blockAdjacency, Fin.sum_univ_succ] at hA hB hE
  constructor <;> nlinarith only [hA, hB, hE]
theorem exists_explicit_stationary_model {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 3) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients) (hy : y ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    ∃ j : ℕ, 1 ≤ j ∧
      ((j : ℝ) - 1) * μ.real (label ⁻¹' {1}) ≤ μ.real (label ⁻¹' {2}) ∧
      μ.real (label ⁻¹' {2}) ≤ j * μ.real (label ⁻¹' {1}) ∧
      ∃ (V : Model Ω μ) (m' : ℝ), FullStationaryClass d c V m' ∧
        (∀ p : Ω × Ω,
          V.moment CappedColor.adjacency p =
            (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
          V.moment CappedColor.charge p = blockCharge (explicitDual j) (label p.1) (label p.2)) ∧
        ∀ p, ∀ᵐ z ∂V.kernel p,
          CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z := by
  obtain ⟨j, hj, hlo, hhi, V, hV, hdV, hcV, hmomV, hdet⟩ :=
    exists_explicit_full_optimum hW label hlabel hpositive y hy hmom
  have hopt : CappedModel.objective V = FractionalGraph.densityLimit (density V) := by
    rw [hdV, hcV]; exact hW.optimal
  obtain ⟨m', hown⟩ := exists_same_model_fullStationaryClass V hV hopt hdet
    (hdV ▸ hd) (by rw [hdV, hcV]; exact hgap)
  rw [hdV, hcV] at hown
  exact ⟨j, hj, hlo, hhi, V, m', hown, hmomV, hdet⟩
end Erdos1017.CoveredZeroExterior
end
end
-- SelectedCoveredZeroExteriorCounts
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
theorem coveredZeroBoundaryEntry_feasible (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) :
    S.coveredZeroBoundaryEntry r a ∈ CoveredZeroExterior.feasible := by
  let label := S.coveredZeroBoundaryLabel r a
  let T : Fin 2 → Set Ω := fun i => label ⁻¹' {i.succ}
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hlabel := S.measurable_coveredZeroBoundaryLabel r a
  have hpos3 := S.coveredZeroBoundaryLabel_fibers_positive r a hpair.1 hatoms
    (hE.trans_le (measure_mono sdiff_subset))
  have hT (i : Fin 2) : MeasurableSet (T i) := hlabel (measurableSet_singleton i.succ)
  have hpos (i : Fin 2) : 0 < μ (T i) := hpos3 i.succ
  obtain ⟨_, hB, hD⟩ := S.coveredZeroBoundaryLabel_fibers r a hpair.1 hatoms
  have hroot : T 0 = {x | S.ρ x = r.val} := hB
  have hout (i : Fin 2) (hi : i ≠ 0) (x : Ω) (hx : x ∈ T i) : S.ρ x ≠ r.val := by
    fin_cases i
    · exact False.elim (hi rfl)
    · change x ∈ label ⁻¹' {2} at hx
      rw [hD] at hx
      exact S.row_ne_atom_of_mem_diffuse x hx r
  have hs := hW.strict_gap_structure hd hgap
  have heY := PhysicalRepresentative.charge_ae_eq W m hs.strict_support
  have heG := PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support
  have hg := S.ae_covered_zero_boundary_graph r a hW hd hgap hpair hzero hR hatoms
  have hcoef (i j : Fin 2) : FiniteArity.regionPairCharge μ Y T i j =
      S.coveredZeroBoundaryCoefficient r a i.succ j.succ := by
    exact integral_congr_ae
      ((cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le heY)
  have havg (i j : Fin 2) (h : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ T i → p.2 ∈ T j → 0 ≤ Y p.1 p.2) :
      0 ≤ FiniteArity.regionPairCharge μ Y T i j := by
    apply integral_nonneg_of_ae
    filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le h,
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (hT i)),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (hT j))] with p hp hi hj
    exact hp hi hj
  have hstar (j : Fin 2) (hj : j ≠ 0) :
      0 ≤ FiniteArity.regionPairCharge μ Y T 0 j := by
    apply havg
    filter_upwards [S.ae_root_charge r hW hd hgap,
      Measure.quasiMeasurePreserving_snd.ae
        (S.ae_rootChargeRow_pos_of_zero_body r hW hd hgap hzero)] with p hp ht hx hy
    rw [hroot] at hx
    exact (hp hx).trans_ge (ht (hout j hj p.2 hy)).le
  have hbody (i j : Fin 2) (hi : i ≠ 0) (hj : j ≠ 0) :
      FiniteArity.regionPairCharge μ Y T i j ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le
        (S.zero_body_ae_charge_nonpositive r hzero),
      (cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le heY,
      Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (hT i)),
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (hT j))] with p hp he hx hy
    exact he.trans_le (hp (hout i hi p.1 hx) (hout j hj p.2 hy))
  have h01 := hstar 1 (by decide)
  have h11 := hbody 1 1 (by decide) (by decide)
  rw [hcoef] at h01 h11
  refine ⟨h01, neg_nonneg.mpr h11, ?_⟩
  intro n
  let k : Fin 2 → ℕ := ![1, n]
  have hclique (i j : Fin 2)
      (hij : CoveredZeroExterior.blockAdjacency i.succ j.succ = true) :
      ∀ᵐ p ∂μ.prod μ, p.1 ∈ T i → p.2 ∈ T j → A p.1 p.2 = true := by
    filter_upwards [hg, heG] with p hp he hx hy
    change label p.1 = i.succ at hx
    change label p.2 = j.succ at hy
    change W.moment CappedColor.adjacency p =
      (if CoveredZeroExterior.blockAdjacency (label p.1) (label p.2) = true then 1 else 0) at hp
    rw [hx, hy, hij] at hp
    cases ha : A p.1 p.2 <;> simp_all [A]
  have ht := FiniteArity.conditional_multiplicity_average_le_one T hT hpos A Y
    (PhysicalRepresentative.measurable_charge W m) 3 (PhysicalRepresentative.charge_bound W m)
    k (PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic _)
    (fun i hi => by
      fin_cases i
      · simp [k] at hi
      · exact hclique 1 1 rfl)
    (fun i j hij _ _ => by
      apply hclique
      fin_cases i <;> fin_cases j <;> simp_all [CoveredZeroExterior.blockAdjacency])
  change FiniteArity.multiplicityCharge (FiniteArity.regionPairCharge μ Y T) k ≤ 1 at ht
  have he : (FiniteArity.regionPairCharge μ Y T) =
      fun i j => S.coveredZeroBoundaryCoefficient r a i.succ j.succ :=
    funext (fun i => funext (hcoef i))
  rw [he] at ht
  simp_rw [S.coveredZeroBoundaryEntry_table r a hW hd hgap hpair hzero hR hE hatoms] at ht
  simp [coveredZeroBoundaryEntry,
    FiniteArity.multiplicityCharge, k, Fin.sum_univ_two,
    CoveredZeroExterior.blockCharge] at ht ⊢
  nlinarith only [ht]
theorem exists_covered_zero_exterior_entry (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) :
    S.coveredZeroBoundaryEntry r a ∈ CoveredZeroExterior.feasible ∧
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if CoveredZeroExterior.blockAdjacency
            (S.coveredZeroBoundaryLabel r a p.1) (S.coveredZeroBoundaryLabel r a p.2) = true
            then 1 else 0) ∧
        V.moment CappedColor.charge p = CoveredZeroExterior.blockCharge
          (S.coveredZeroBoundaryEntry r a)
          (S.coveredZeroBoundaryLabel r a p.1) (S.coveredZeroBoundaryLabel r a p.2)) ∧
      (∀ p, ∀ᵐ w ∂V.kernel p,
        CappedColor.charge w = conditionalCharge V p * CappedColor.adjacency w) ∧
      ∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d) := by
  obtain ⟨V, hV, hmom, hrow, hphysical⟩ :=
    S.exists_covered_zero_boundary_stationary_average r a hW hd hgap hpair hzero hR hE hatoms
  refine ⟨S.coveredZeroBoundaryEntry_feasible r a hW hd hgap hpair hzero hR hE hatoms,
    V, hV, ?_, hphysical, hrow⟩
  intro p
  exact ⟨(hmom p).1, (hmom p).2.trans
    (S.coveredZeroBoundaryEntry_table r a hW hd hgap hpair hzero hR hE hatoms _ _)⟩
theorem covered_zero_exterior_objective (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) :
    μ.real {v | S.ρ v = a.val} * μ.real {v | S.ρ v = r.val} +
      CoveredZeroExterior.objective (μ.real {v | S.ρ v = r.val})
        (μ.real S.D) (S.coveredZeroBoundaryEntry r a) = c := by
  obtain ⟨_, V, hV, hmom, _⟩ :=
    S.exists_covered_zero_exterior_entry r a hW hd hgap hpair hzero hR hE hatoms
  have hi := CoveredZeroExterior.block_physicalObjective (μ := μ)
    (S.coveredZeroBoundaryLabel r a) (S.measurable_coveredZeroBoundaryLabel r a)
    (S.coveredZeroBoundaryEntry r a)
  obtain ⟨h0, h1, h2⟩ := S.coveredZeroBoundaryLabel_fibers r a hpair.1 hatoms
  dsimp only at hi
  rw [h0, h1, h2] at hi
  rw [← hi, ← hV.objective_eq]
  change (∫ p : Ω × Ω, CoveredZeroExterior.blockCharge (S.coveredZeroBoundaryEntry r a)
      (S.coveredZeroBoundaryLabel r a p.1) (S.coveredZeroBoundaryLabel r a p.2) ∂μ.prod μ) / 2 =
    (∫ p, V.moment CappedColor.charge p ∂μ.prod μ) / 2
  congr 1
  exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
theorem exists_covered_zero_explicit_optimum (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) :
    ∃ j : ℕ, 1 ≤ j ∧
      ((j : ℝ) - 1) * μ.real {x | S.ρ x = r.val} ≤ μ.real S.D ∧
      μ.real S.D ≤ j * μ.real {x | S.ρ x = r.val} ∧
      ∃ (V : Model Ω μ) (m' : ℝ), FullStationaryClass d c V m' ∧
        (∀ p : Ω × Ω,
          V.moment CappedColor.adjacency p =
            (if CoveredZeroExterior.blockAdjacency
              (S.coveredZeroBoundaryLabel r a p.1) (S.coveredZeroBoundaryLabel r a p.2) = true
              then 1 else 0) ∧
          V.moment CappedColor.charge p = CoveredZeroExterior.blockCharge
            (CoveredZeroExterior.explicitDual j)
            (S.coveredZeroBoundaryLabel r a p.1) (S.coveredZeroBoundaryLabel r a p.2)) ∧
        ∀ p, ∀ᵐ z ∂V.kernel p,
          CappedColor.charge z = conditionalCharge V p * CappedColor.adjacency z := by
  obtain ⟨hy, U, hU, hmom, _⟩ :=
    S.exists_covered_zero_exterior_entry r a hW hd hgap hpair hzero hR hE hatoms
  have hpositive := S.coveredZeroBoundaryLabel_fibers_positive r a hpair.1 hatoms
    (hE.trans_le (measure_mono sdiff_subset))
  have h := CoveredZeroExterior.exists_explicit_stationary_model hU hd hgap
    (S.coveredZeroBoundaryLabel r a) (S.measurable_coveredZeroBoundaryLabel r a)
    hpositive (S.coveredZeroBoundaryEntry r a) hy hmom
  obtain ⟨_, hB, hD⟩ := S.coveredZeroBoundaryLabel_fibers r a hpair.1 hatoms
  rwa [hB, hD] at h
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- MixedContactIdentity
section
noncomputable section
namespace Erdos1017.MixedContactIdentity
theorem integer_contact_eq_two {j : ℕ} {b e ell : ℝ}
    (hj : 1 ≤ j) (hb : 0 < b)
    (hell : ell ∈ Set.Ioo (1 / 2 : ℝ) (2 / 3))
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
theorem profile_eq {a b e ell s : ℝ} (hs : 0 < s)
    (hmass : a + b + e = 1) (hell : ell = (s + 1) / (3 * s))
    (hrowAE : b * (1 - 2 / 3) = e * (ell - 1 / 3))
    (hrowAB : a * (1 + ell) + e * (2 / 3 + ell) = b * (1 + ell)) :
    a = (-3 * s ^ 2 + 3 * s + 1) / Benchmark.mixedDenominator s ∧
      b = (4 * s + 1) / Benchmark.mixedDenominator s ∧
      e = s * (4 * s + 1) / Benchmark.mixedDenominator s := by
  have hsne : s ≠ 0 := hs.ne'
  have hden : Benchmark.mixedDenominator s ≠ 0 :=
    (Benchmark.mixedDenominator_pos hs.le).ne'
  have he : e = s * b := by
    rw [hell] at hrowAE
    field_simp at hrowAE
    nlinarith only [hrowAE]
  have hcross : a * (4 * s + 1) = b * (-3 * s ^ 2 + 3 * s + 1) := by
    rw [hell, he] at hrowAB
    field_simp at hrowAB
    nlinarith only [hrowAB]
  have hb : b = (4 * s + 1) / Benchmark.mixedDenominator s := by
    apply (eq_div_iff hden).mpr
    dsimp only [Benchmark.mixedDenominator]
    nlinarith only [hcross, congrArg (fun x : ℝ => x * (4 * s + 1)) hmass,
      congrArg (fun x : ℝ => x * (4 * s + 1)) he]
  refine ⟨?_, hb, by rw [he, hb]; ring⟩
  rw [he, hb] at hmass
  apply (eq_div_iff hden).mpr
  field_simp at hmass
  dsimp only [Benchmark.mixedDenominator] at hmass ⊢
  nlinarith only [hmass]
theorem density_value_eq {a b e s : ℝ} (hs : 0 < s)
    (ha : a = (-3 * s ^ 2 + 3 * s + 1) / Benchmark.mixedDenominator s)
    (hb : b = (4 * s + 1) / Benchmark.mixedDenominator s)
    (he : e = s * (4 * s + 1) / Benchmark.mixedDenominator s) :
    (a ^ 2 + b ^ 2) / 2 + a * e = Benchmark.mixedDensity s ∧
      a * b + b * e * (2 / 3) - e ^ 2 / 6 = Benchmark.mixedValue s := by
  have hden : Benchmark.mixedDenominator s ≠ 0 :=
    (Benchmark.mixedDenominator_pos hs.le).ne'
  rw [ha, hb, he]
  constructor <;> simp only [Benchmark.mixedDensity, Benchmark.mixedValue] <;>
    field_simp <;> ring
end Erdos1017.MixedContactIdentity
end
end
-- SelectedSmoothWZeroExterior
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_zero_body_zero_exterior
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hepsilon : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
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
  let s := Benchmark.mixedInverse (1 / 2 - d)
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
  obtain ⟨hm, hs, hell, _⟩ :=
    hV.smoothW_contact_parameters hd hgap hepsilon hactive hglobalV
  have hs0 : 0 < s := by dsimp only [s]; linarith [hs.1]
  have hfloor := CoveredZeroExterior.penalty_lt_own_multiplier hV hd hgap label hpos
    (CoveredZeroExterior.explicitDual j) hmom
  obtain ⟨hAE, hBA⟩ := CoveredZeroExterior.stationary_row_differences hV label hlabel hpos
    (CoveredZeroExterior.explicitDual j) hmom
  have hjtwo : j = 2 := MixedContactIdentity.integer_contact_eq_two hj hb hell hfirst hfloor hAE
  subst j
  norm_num [CoveredZeroExterior.explicitDual] at hAE hBA
  have hmass : A + B + E = 1 := CoveredZeroExterior.block_mass label hlabel
  have hprofile := MixedContactIdentity.profile_eq hs0 hmass
    (show -m' = (s + 1) / (3 * s) by rw [hm, neg_neg])
    (by norm_num; exact hAE)
    (show A * (1 + -m') + E * (2 / 3 + -m') = B * (1 + -m') by
      dsimp only [A, B, E]
      nlinarith only [hBA])
  have hvalue := (MixedContactIdentity.density_value_eq hs0
    hprofile.1 hprofile.2.1 hprofile.2.2).2
  have hc : A * B + B * E * (2 / 3) - E ^ 2 / 6 = c := by
    have hi := CoveredZeroExterior.block_physicalObjective (μ := μ) label hlabel
      (CoveredZeroExterior.explicitDual 2)
    have ho : FiniteCappedSamplingCost.physicalObjective μ
        (fun x y => CoveredZeroExterior.blockCharge (CoveredZeroExterior.explicitDual 2)
          (label x) (label y)) = objective V := by
      unfold FiniteCappedSamplingCost.physicalObjective objective
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
    rw [ho, hV.objective_eq] at hi
    norm_num [CoveredZeroExterior.objective, CoveredZeroExterior.explicitDual] at hi
    dsimp only [A, B, E]
    nlinarith only [hi]
  have hbenchmark : benchmark d = Benchmark.mixedValue s := by
    simp only [Erdos1017.benchmark, not_le.mpr hd.1, ite_false, hd.2, ite_true,
      max_eq_left hactive.le]
    simp only [Benchmark.mixedCurve, not_le.mpr hepsilon.1, ite_false, hepsilon.2.le, ite_true]
    rfl
  rw [hbenchmark, ← hvalue, hc] at hgap
  exact (lt_irrefl c) hgap
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredOneExteriorBlockMoments
section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace Erdos1017.CoveredOneExterior
private theorem integral_finite_labels_local2 {Ω ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι] [Fintype ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (qLabel : Ω → ι) (hq : Measurable qLabel) (f : ι → ℝ) :
    (∫ x, f (qLabel x) ∂μ) = ∑ i, μ.real (qLabel ⁻¹' {i}) * f i := by
  have he : (fun x => f (qLabel x)) =
      fun x => ∑ i, (qLabel ⁻¹' {i}).indicator (fun _ => f i) x := by
    funext x
    simp [Set.indicator_apply]
  rw [he, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hq (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hq (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
private theorem integral_finite_label_pairs_local2 {Ω ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι] [Fintype ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (qLabel : Ω → ι) (hq : Measurable qLabel) (f : ι → ι → ℝ) :
    (∫ p : Ω × Ω, f (qLabel p.1) (qLabel p.2) ∂μ.prod μ) =
      ∑ i, ∑ j, μ.real (qLabel ⁻¹' {i}) * μ.real (qLabel ⁻¹' {j}) * f i j := by
  have hi := integral_finite_labels_local2 (μ := μ.prod μ)
    (fun p : Ω × Ω => (qLabel p.1, qLabel p.2))
    ((hq.comp measurable_fst).prodMk (hq.comp measurable_snd))
    (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type] at hi
  refine hi.trans (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
  have he : (fun p : Ω × Ω => (qLabel p.1, qLabel p.2)) ⁻¹' {(i, j)} =
      (qLabel ⁻¹' {i}) ×ˢ (qLabel ⁻¹' {j}) := by
    ext p
    simp
  rw [he, measureReal_prod_prod]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem block_physicalDensity (label : Ω → Fin 4) (hlabel : Measurable label) :
    let a := μ.real (label ⁻¹' {0})
    let b := μ.real (label ⁻¹' {1})
    let x := μ.real (label ⁻¹' {2})
    let e := μ.real (label ⁻¹' {3})
    FiniteCappedSamplingCost.physicalDensity μ
      (fun v w => blockAdjacency (label v) (label w)) =
        (1 - a ^ 2 - b ^ 2 - x ^ 2 - 2 * a * (x + e)) / 2 := by
  let a := μ.real (label ⁻¹' {0})
  let b := μ.real (label ⁻¹' {1})
  let x := μ.real (label ⁻¹' {2})
  let e := μ.real (label ⁻¹' {3})
  have hmass : a + b + x + e = 1 := by
    have hi := integral_finite_labels_local2 (μ := μ) label hlabel (fun _ => (1 : ℝ))
    simpa [Fin.sum_univ_succ, a, b, x, e, add_assoc] using hi.symm
  have hmass2 := congrArg (fun z : ℝ => z ^ 2) hmass
  have hi := integral_finite_label_pairs_local2 (μ := μ) label hlabel
    (fun i j => if blockAdjacency i j = true then (1 : ℝ) else 0)
  change (∫ p : Ω × Ω,
    if blockAdjacency (label p.1) (label p.2) = true then (1 : ℝ) else 0
      ∂μ.prod μ) / 2 = (1 - a ^ 2 - b ^ 2 - x ^ 2 - 2 * a * (x + e)) / 2
  rw [hi]
  simp [blockAdjacency, Fin.sum_univ_succ]
  dsimp only [a, b, x, e] at hmass2 ⊢
  nlinarith only [hmass2]
theorem block_physicalObjective (label : Ω → Fin 4) (hlabel : Measurable label)
    (y : Coefficients) :
    let a := μ.real (label ⁻¹' {0})
    let b := μ.real (label ⁻¹' {1})
    let x := μ.real (label ⁻¹' {2})
    let e := μ.real (label ⁻¹' {3})
    FiniteCappedSamplingCost.physicalObjective μ
      (fun v w => blockCharge y (label v) (label w)) = a * b + objective b x e y := by
  have hi := integral_finite_label_pairs_local2 (μ := μ) label hlabel (blockCharge y)
  change (∫ p : Ω × Ω, blockCharge y (label p.1) (label p.2) ∂μ.prod μ) / 2 = _
  rw [hi, objective_apply]
  simp [blockCharge, Fin.sum_univ_succ]
  ring
end Erdos1017.CoveredOneExterior
end
end
-- SelectedCoveredOneExteriorChargeBox
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CoveredOneExterior
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem block_objective_le_full_optimum (W : Model Ω μ)
    (hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W))
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hgraph : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if blockAdjacency (label p.1) (label p.2) = true then 1 else 0)
    (x : Coefficients) (hx : x ∈ feasible) :
    objective (μ.real (label ⁻¹' {1})) (μ.real (label ⁻¹' {2}))
      (μ.real (label ⁻¹' {3})) x ≤
        CappedModel.objective W - μ.real (label ⁻¹' {0}) * μ.real (label ⁻¹' {1}) := by
  have hpair : Measurable (fun p : Ω × Ω => (label p.1, label p.2)) :=
    (hlabel.comp measurable_fst).prodMk (hlabel.comp measurable_snd)
  have hG : Measurable (fun p : Ω × Ω => blockAdjacency (label p.1) (label p.2)) :=
    (measurable_of_countable (Function.uncurry blockAdjacency)).comp hpair
  have hy : Measurable (fun p : Ω × Ω => blockCharge x (label p.1) (label p.2)) :=
    (measurable_of_countable (Function.uncurry (blockCharge x))).comp hpair
  obtain ⟨hGsym, hysym, hyzero⟩ := block_charge_properties x
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun ij : Fin 4 × Fin 4 => ‖blockCharge x ij.1 ij.2‖)).bddAbove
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
  dsimp only at hc
  rw [hc] at hbound
  linarith only [hbound]
theorem active_block_charges_mem_Ioc (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < CappedModel.objective W)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y₀ : Fin 4 → Fin 4 → ℝ)
    (hentry : ∀ᵐ p ∂μ.prod μ,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = y₀ (label p.1) (label p.2))
    (x : Coefficients) (hx : x ∈ feasible)
    (hcost : objective (μ.real (label ⁻¹' {1})) (μ.real (label ⁻¹' {2}))
      (μ.real (label ⁻¹' {3})) x =
        CappedModel.objective W - μ.real (label ⁻¹' {0}) * μ.real (label ⁻¹' {1})) :
    ∀ i j, blockAdjacency i j = true → blockCharge x i j ∈ Ioc (-3 : ℝ) 1 := by
  obtain ⟨hGsym, hysym, hyzero⟩ := block_charge_properties x
  apply finite_block_charges_mem_Ioc_of_full_scalar_optimum W hW hopt hphysical hd hgap
    label hlabel hpositive blockAdjacency hGsym y₀ (blockCharge x) hentry hysym hyzero
    (block_full_scalar_tests x hx μ label)
  have hc := block_physicalObjective (μ := μ) label hlabel x
  dsimp only at hc
  exact hc.trans (by linarith only [hcost])
theorem exists_active_block_fullStationaryClass (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < CappedModel.objective W)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y₀ : Fin 4 → Fin 4 → ℝ)
    (hentry : ∀ᵐ p ∂μ.prod μ,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = y₀ (label p.1) (label p.2))
    (x : Coefficients) (hx : x ∈ feasible)
    (hcost : objective (μ.real (label ⁻¹' {1})) (μ.real (label ⁻¹' {2}))
      (μ.real (label ⁻¹' {3})) x =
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
  obtain ⟨hGsym, hysym, hyzero⟩ := block_charge_properties x
  apply exists_finite_block_fullStationaryClass_of_full_scalar_optimum W hW hopt hphysical
    hd hgap label hlabel hpositive blockAdjacency hGsym y₀ (blockCharge x) hentry hysym hyzero
    (block_full_scalar_tests x hx μ label)
  have hc := block_physicalObjective (μ := μ) label hlabel x
  dsimp only at hc
  exact hc.trans (by linarith only [hcost])
end Erdos1017.CoveredOneExterior
end
end
-- CoveredOneExteriorRepeatObstruction
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CoveredOneExterior
private theorem repeat_at_star_le_one (y : Coefficients) (hy : y ∈ feasible) (r n : ℕ) :
    repeatCharge (y 0) (y 1) (y 2) (y 3) (y 0) r n ≤ 1 := by
  by_cases hr : r = 0
  · subst r
    have h := hy.2 false n
    simpa [repeatCharge, test_eq_value, constant, slope, TightCounts.value] using h
  · have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
    have ht := mul_nonneg (hy.1 0) (TightCounts.gap_nonneg 1 r)
    norm_num only [Nat.cast_one] at ht
    have hd := mul_nonneg (hy.1 2)
      (mul_nonneg (Nat.cast_nonneg n) (by linarith : 0 ≤ (r : ℝ) - 1))
    have h := hy.2 true n
    simp only [test_eq_value, constant, slope, TightCounts.value, ite_true,
      LinearMap.sub_apply, LinearMap.proj_apply] at h
    unfold repeatCharge
    nlinarith only [h, ht, hd]
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem repeat_penalty_gt_own_multiplier {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 4) (hlabel : Measurable label) (hC : 0 < μ (label ⁻¹' {2}))
    (y : Coefficients) (hy : y ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    ∀ D : ℝ, (∀ r n, repeatCharge (y 0) (y 1) (y 2) (y 3) D r n ≤ 1) → -m < D := by
  intro D hfull
  by_contra hnot
  have hD : D ≤ -m := le_of_not_gt hnot
  have hs := hW.strict_gap_structure hd hgap
  have hell : 0 ≤ -m := (neg_pos.mpr hs.multiplier_neg).le
  have hneutral (r n : ℕ) : repeatCharge (y 0) (y 1) (y 2) (y 3) (-m) r n ≤ 1 := by
    have hgap := mul_nonneg (sub_nonneg.mpr hD) (TightCounts.gap_nonneg 0 r)
    have h := hfull r n
    unfold repeatCharge at h ⊢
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
        repeatedAdjacency (label p.1) (label p.2) ∧
      FiniteArity.completeCharge A Y C (-m) p.1 p.2 =
        repeatedCharge y (-m) (label p.1) (label p.2) := by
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
    have hc' : FiniteArity.TupleClique repeatedAdjacency (fun i => label (v i)) := by
      intro i j hij
      rw [← (hp i j hij).1]
      exact hc i j hij
    have ht := repeated_tupleCharge_le_one y hy (-m) hell hneutral (fun i => label (v i)) hc'
    have heq : FiniteArity.tupleCharge (FiniteArity.completeCharge A Y C (-m)) v =
        FiniteArity.tupleCharge (repeatedCharge y (-m)) (fun i => label (v i)) := by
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
theorem star_gt_own_multiplier {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 4) (hlabel : Measurable label) (hC : 0 < μ (label ⁻¹' {2}))
    (y : Coefficients) (hy : y ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    -m < y 0 :=
  repeat_penalty_gt_own_multiplier hW hd hgap label hlabel hC y hy hmom (y 0)
    (repeat_at_star_le_one y hy)
end Erdos1017.CoveredOneExterior
end
end
-- CoveredOneExteriorOwnRows
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CoveredOneExterior
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem integral_labels_local2 (label : Ω → Fin 4) (hlabel : Measurable label)
    (f : Fin 4 → ℝ) :
    (∫ z, f (label z) ∂μ) = ∑ i, μ.real (label ⁻¹' {i}) * f i := by
  have he : (fun z => f (label z)) =
      fun z => ∑ i, (label ⁻¹' {i}).indicator (fun _ => f i) z := by
    funext z
    simp [Set.indicator_apply]
  rw [he, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hlabel (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hlabel (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
private theorem block_property_of_ae_local2 (label : Ω → Fin 4)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (P : Fin 4 → Fin 4 → Prop)
    (hP : ∀ᵐ p ∂μ.prod μ, P (label p.1) (label p.2)) : ∀ i j, P i j := by
  intro i j
  obtain ⟨x, hx, hpx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive i).ne' (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hP))
  obtain ⟨z, hz, hpz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive j).ne' (ae_restrict_of_ae hpx)
  exact hx ▸ hz ▸ hpz
theorem finite_rows_of_fullStationaryClass {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    ∀ i, (∑ j, μ.real (label ⁻¹' {j}) *
      (blockCharge y i j - m * (if blockAdjacency i j = true then 1 else 0))) =
        2 * (c - m * d) := by
  intro i
  obtain ⟨z, hz, hstat⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive i).ne' (ae_restrict_of_ae hW.stationary)
  have hlabelz : label z = i := hz
  have heq : (∫ w, shiftedKernel W m z w ∂μ) =
      ∫ w, blockCharge y i (label w) - m *
        (if blockAdjacency i (label w) = true then 1 else 0) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun w => by
      rw [shiftedKernel, shiftedMoment_eq, (hmom (z, w)).1, (hmom (z, w)).2, hlabelz])
  rw [heq, integral_labels_local2 label hlabel (fun j => blockCharge y i j - m *
    (if blockAdjacency i j = true then 1 else 0))] at hstat
  exact hstat
theorem stationary_row_difference {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    μ.real (label ⁻¹' {1}) * (1 - y 0) =
      μ.real (label ⁻¹' {3}) * (-m - y 2) := by
  have hrows := finite_rows_of_fullStationaryClass hW label hlabel hpositive y hmom
  have hA := hrows 0
  have hC := hrows 2
  norm_num [blockCharge, blockAdjacency, Fin.sum_univ_succ] at hA hC
  nlinarith only [hA, hC]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem penalty_lt_own_multiplier {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 4) (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    y 2 < -m := by
  have hfinite := block_property_of_ae_local2 label hpositive
    (fun i j => blockAdjacency i j = true → 0 < blockCharge y i j - m) (by
      filter_upwards [(hW.strict_gap_structure hd hgap).strict_support] with p hp hG
      have hpos : 0 < shiftedMoment W m p := by
        by_contra h
        simp only [(hmom p).1, hG, ite_true, h, ite_false] at hp
        norm_num at hp
      rw [shiftedMoment_eq, (hmom p).1, (hmom p).2, hG] at hpos
      simpa only [ite_true, mul_one] using hpos)
  have h := hfinite 2 3 rfl
  norm_num [blockCharge] at h
  linarith
theorem copy_penalty_mass_bound {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients) (hy : y ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    2 * (c - m * d) + m - m * μ.real (label ⁻¹' {0}) ≤
      y 2 * (μ.real (label ⁻¹' {1}) - μ.real (label ⁻¹' {2})) := by
  let G := blockAdjacency
  let C := blockCharge y
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := label ⁻¹' {1}
  let mass (i : Fin 4) := μ.real (label ⁻¹' {i})
  let nu := 2 * (c - m * d)
  let rY (i j k : Fin 4) : ℝ :=
    if (G i k && G j k) = true then C i k + C j k + C i j * (if k = 1 then 1 else 0)
    else 0
  let rA (i j k : Fin 4) : ℝ := if (G i k && G j k) = true then 1 else 0
  have hI : MeasurableSet I := hlabel (measurableSet_singleton 1)
  have hind : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I →
      adjacencyKernel W p.1 p.2 = 0 := by
    exact Eventually.of_forall (fun p hi hj => by
      change label p.1 = 1 at hi
      change label p.2 = 1 at hj
      change W.moment CappedColor.adjacency p = 0
      simp [hmom p, hi, hj, blockAdjacency])
  have hbody : ∀ᵐ p ∂μ.prod μ,
      p.1 ∉ I → p.2 ∉ I → chargeKernel W p.1 p.2 ≤ 0 := by
    apply Eventually.of_forall
    intro p hi hj
    change label p.1 ≠ 1 at hi
    change label p.2 ≠ 1 at hj
    change W.moment CappedColor.charge p ≤ 0
    rw [(hmom p).2]
    generalize label p.1 = i at hi ⊢
    generalize label p.2 = j at hj ⊢
    fin_cases i <;> fin_cases j <;> simp_all [blockCharge, hy.1 2, hy.1 3]
  have hcopy := hW.ae_covered_copy_shifted_row_le_stationary hd hgap I hI hind hbody
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  have hrep : ∀ᵐ p ∂μ.prod μ,
      A p.1 p.2 = G (label p.1) (label p.2) ∧
        Y p.1 p.2 = C (label p.1) (label p.2) := by
    filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m hs,
      PhysicalRepresentative.charge_ae_eq W m hs] with p ha hy
    have he := ha.symm.trans (hmom p).1
    change (if A p.1 p.2 = true then (1 : ℝ) else 0) =
      (if G (label p.1) (label p.2) = true then 1 else 0) at he
    constructor
    · cases hA : A p.1 p.2 <;> cases hG : G (label p.1) (label p.2) <;> simp_all
    · exact hy.trans (hmom p).2
  have hsections := Measure.ae_ae_of_ae_prod hrep
  have hpair : ∀ᵐ p ∂μ.prod μ,
      label p.1 ≠ 1 → label p.2 ≠ 1 → G (label p.1) (label p.2) = true →
      (∑ k, mass k * rY (label p.1) (label p.2) k) -
        m * (∑ k, mass k * rA (label p.1) (label p.2) k) ≤ nu := by
    filter_upwards [hcopy, hrep, Measure.quasiMeasurePreserving_fst.ae hsections,
      Measure.quasiMeasurePreserving_snd.ae hsections] with p hp he hx hy hpx hpy hG
    have h := hp hpx hpy (he.1.trans hG)
    have hrowY : IndependentAtomCopy.rowCharge A Y I p.1 p.2 =ᵐ[μ]
        fun z => rY (label p.1) (label p.2) (label z) := by
      filter_upwards [hx, hy] with z hx hy
      change (if (A p.1 z && A p.2 z) = true then
        Y p.1 z + Y p.2 z + Y p.1 p.2 * I.indicator (fun _ => 1) z else 0) = _
      rw [hx.1, hy.1, hx.2, hy.2, he.2]
      by_cases hz : label z = 1 <;> simp [rY, I, hz]
    have hrowA : IndependentAtomCopy.rowAdjacency A p.1 p.2 =ᵐ[μ]
        fun z => rA (label p.1) (label p.2) (label z) := by
      filter_upwards [hx, hy] with z hx hy
      change (if (A p.1 z && A p.2 z) = true then (1 : ℝ) else 0) = _
      rw [hx.1, hy.1]
    change (∫ z, IndependentAtomCopy.rowCharge A Y I p.1 p.2 z ∂μ) -
      m * (∫ z, IndependentAtomCopy.rowAdjacency A p.1 p.2 z ∂μ) ≤ nu at h
    rw [integral_congr_ae hrowY, integral_congr_ae hrowA,
      integral_labels_local2 label hlabel (rY (label p.1) (label p.2)),
      integral_labels_local2 label hlabel (rA (label p.1) (label p.2))] at h
    exact h
  have hblocks := block_property_of_ae_local2 label hpositive
    (fun i j => i ≠ 1 → j ≠ 1 → G i j = true →
      (∑ k, mass k * rY i j k) - m * (∑ k, mass k * rA i j k) ≤ nu) hpair
  have hCE := hblocks 2 3 (by decide) (by decide) rfl
  have hrows := finite_rows_of_fullStationaryClass hW label hlabel hpositive y hmom
  have hC := hrows 2
  have hE := hrows 3
  have hmass : mass 0 + mass 1 + mass 2 + mass 3 = 1 := by
    have h := integral_labels_local2 (μ := μ) label hlabel (fun _ => (1 : ℝ))
    simpa [Fin.sum_univ_succ, mass, add_assoc] using h.symm
  have hMmass := congrArg (fun v : ℝ => m * v) hmass
  simp [rY, rA, G, C, blockAdjacency, blockCharge, Fin.sum_univ_succ] at hCE
  simp [blockAdjacency, blockCharge, Fin.sum_univ_succ] at hC hE
  dsimp only [mass, nu] at hCE hMmass
  nlinarith only [hCE, hC, hE, hMmass]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem own_E_charge {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    2 * (c - m * d) + m - m * μ.real (label ⁻¹' {0}) =
      μ.real (label ⁻¹' {1}) * y 1 - μ.real (label ⁻¹' {2}) * y 2 -
        μ.real (label ⁻¹' {3}) * y 3 := by
  have hE := finite_rows_of_fullStationaryClass hW label hlabel hpositive y hmom 3
  have hmass : μ.real (label ⁻¹' {0}) + μ.real (label ⁻¹' {1}) +
      μ.real (label ⁻¹' {2}) + μ.real (label ⁻¹' {3}) = 1 := by
    have h := integral_labels_local2 (μ := μ) label hlabel (fun _ => (1 : ℝ))
    simpa [Fin.sum_univ_succ, add_assoc] using h.symm
  have hm := congrArg (fun v : ℝ => m * v) hmass
  norm_num [blockCharge, blockAdjacency, Fin.sum_univ_succ] at hE
  nlinarith only [hE, hm]
theorem positive_parameters_and_star_upper {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients) (hy : y ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    0 < y 1 ∧ 0 < y 2 ∧ 0 < y 3 ∧ y 0 < 1 := by
  have hs := hW.strict_gap_structure hd hgap
  have hE := own_E_charge hW label hlabel hpositive y hmom
  have hleft : 0 < 2 * (c - m * d) + m - m * μ.real (label ⁻¹' {0}) := by
    have hprod := mul_nonpos_of_nonpos_of_nonneg hs.multiplier_neg.le
      (show 0 ≤ μ.real (label ⁻¹' {0}) from measureReal_nonneg)
    linarith only [hs.gamma_pos, hprod]
  have hcopy := copy_penalty_mass_bound hW hd hgap label hlabel hpositive y hy hmom
  have hdpos : 0 < y 2 := by
    by_contra h
    have hz : y 2 = 0 := le_antisymm (le_of_not_gt h) (hy.1 2)
    rw [hz, zero_mul] at hcopy
    linarith only [hleft, hcopy]
  have hvpos : 0 < y 1 := by
    by_contra h
    have hB := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ μ.real (label ⁻¹' {1}) from measureReal_nonneg) (le_of_not_gt h)
    have hC := mul_nonneg (show 0 ≤ μ.real (label ⁻¹' {2}) from measureReal_nonneg) (hy.1 2)
    have hQ := mul_nonneg (show 0 ≤ μ.real (label ⁻¹' {3}) from measureReal_nonneg) (hy.1 3)
    linarith only [hE, hleft, hB, hC, hQ]
  have hqpos : 0 < y 3 := by
    by_contra h
    have hqzero : y 3 = 0 := le_antisymm (le_of_not_gt h) (hy.1 3)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / y 1)
    have hlarge := (div_lt_iff₀ hvpos).mp hn
    have htest := hy.2 false n
    simp [test_eq_value, constant, slope, TightCounts.value, hqzero] at htest
    nlinarith only [hlarge, htest]
  have hrow := stationary_row_difference hW label hlabel hpositive y hmom
  have hpen := penalty_lt_own_multiplier hW hd hgap label hpositive y hmom
  have hepos : 0 < μ.real (label ⁻¹' {3}) :=
    ENNReal.toReal_pos (hpositive 3).ne' (measure_ne_top _ _)
  have hright := mul_pos hepos (sub_pos.mpr hpen)
  have ht : y 0 < 1 := by
    by_contra h
    have hbad := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ μ.real (label ⁻¹' {1}) from measureReal_nonneg)
      (sub_nonpos.mpr (le_of_not_gt h))
    linarith only [hrow, hright, hbad]
  exact ⟨hvpos, hdpos, hqpos, ht⟩
theorem own_row_parameters {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (y : Coefficients) (hy : y ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y (label p.1) (label p.2)) :
    (∀ i, 0 < y i) ∧ y 0 < 1 ∧
      μ.real (label ⁻¹' {1}) * (1 - y 0) = μ.real (label ⁻¹' {3}) * (-m - y 2) ∧
      ∀ D : ℝ, (∀ r n, repeatCharge (y 0) (y 1) (y 2) (y 3) D r n ≤ 1) → -m < D := by
  obtain ⟨hv, hdpos, hq, ht⟩ :=
    positive_parameters_and_star_upper hW hd hgap label hlabel hpositive y hy hmom
  have hstar := star_gt_own_multiplier hW hd hgap label hlabel (hpositive 2) y hy hmom
  have htpos : 0 < y 0 :=
    (neg_pos.mpr (hW.strict_gap_structure hd hgap).multiplier_neg).trans hstar
  refine ⟨?_, ht, stationary_row_difference hW label hlabel hpositive y hmom,
    repeat_penalty_gt_own_multiplier hW hd hgap label hlabel (hpositive 2) y hy hmom⟩
  intro i
  fin_cases i
  · exact htpos
  · exact hv
  · exact hdpos
  · exact hq
end Erdos1017.CoveredOneExterior
end
end
-- CoveredOneExteriorGate
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CoveredOneExterior
structure TightMomentData (y : Coefficients) (b x e : ℝ) where
  law : Measure ℕ
  finite : IsFiniteMeasure law
  integrable_count : Integrable (fun n : ℕ => (n : ℝ)) law
  mass : law.real univ = b * x
  first : (∫ n : ℕ, (n : ℝ) ∂law) = x * e
  tight : ∀ᵐ n ∂law, test true n y = 1
theorem first_moment_lower {y : Coefficients} {b x e : ℝ}
    (D : TightMomentData y b x e) (hx : 0 < x) (k : ℕ)
    (hsupport : ∀ n, test true n y = 1 → n = k ∨ n = k + 1) :
    (k : ℝ) * b ≤ e := by
  let : IsFiniteMeasure D.law := D.finite
  have hle : ∀ᵐ n : ℕ ∂D.law, (k : ℝ) ≤ (n : ℝ) := by
    filter_upwards [D.tight] with n hn
    rcases hsupport n hn with rfl | rfl
    · exact le_rfl
    · exact_mod_cast (Nat.le_succ k)
  have hmoment := integral_mono_ae (integrable_const (k : ℝ)) D.integrable_count hle
  rw [integral_const, smul_eq_mul, D.mass, D.first] at hmoment
  apply (mul_le_mul_iff_of_pos_right hx).mp
  nlinarith only [hmoment]
theorem no_optimal_face_with_own_rows_moments {b x e V : ℝ}
    (hb : 0 < b) (hx : 0 < x) (he : 0 < e)
    (hentry : (optimalFace b x e V).Nonempty)
    (hmax : ∀ y ∈ feasible, objective b x e y ≤ V)
    (hown : ∀ y ∈ optimalFace b x e V, ∃ ell,
      (∀ i, 0 < y i) ∧ y 0 < 1 ∧ 1 / 2 < ell ∧
      b * (1 - y 0) = e * (ell - y 2) ∧ Nonempty (TightMomentData y b x e) ∧
      ∀ D : ℝ, (∀ r n, repeatCharge (y 0) (y 1) (y 2) (y 3) D r n ≤ 1) → ell < D) :
    False := by
  obtain ⟨y, hy, hvalue⟩ := exists_optimal_vertex hb hx he hentry hmax
  obtain ⟨ell, hpos, ht, hell, hrow, ⟨M⟩, hrepeat⟩ := hown y ⟨hy.1, hvalue⟩
  obtain ⟨j, k, hk, hkj, hq, hv, ht', hd, _, hsupport⟩ :=
    integer_family_of_vertex y hy hpos ht
  have hfirst := first_moment_lower M hx k (fun n hn => (hsupport n).mp hn)
  have hrepeat' : ell < 2 * ((j : ℝ) - k) ^ 2 / ((j : ℝ) * ((j : ℝ) + 1)) := by
    apply hrepeat
    intro r n
    rw [ht', hv, hd, hq]
    exact integer_family_repeat_feasible j k (by omega) hkj.le r n
  exact contradiction_of_stationary_row j k hk hkj hell hb hfirst ht' hd hrow hrepeat'
end Erdos1017.CoveredOneExterior
end
end
-- PhysicalConditionalAveraging
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.PhysicalPrimal
theorem charge_uncurry_eq_tupleCharge {Ω : Type*} {n : ℕ}
    (Y : Ω → Ω → ℝ) (v : Fin n → Ω) :
    charge (Function.uncurry Y) v = FiniteArity.tupleCharge Y v := by
  have hsum : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then Y (v i) (v j) else 0) =
      ∑ ij : PairIndex n, Y (v ij.val.1) (v ij.val.2) := by
    rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
      if ij.1 ≠ ij.2 then Y (v ij.1) (v ij.2) else 0), ← Finset.sum_filter]
    exact Finset.sum_subtype (p := fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
      (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)) (by simp)
      (fun ij => Y (v ij.1) (v ij.2))
  simp only [ne_eq, ite_not] at hsum
  unfold charge FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
  exact congrArg (fun z : ℝ => z / 2) hsum.symm
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem ae_tight_of_label_tests (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (q : Ω → ι) (H : ι → ι → Bool)
    (hgraph : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = H (q p.1) (q p.2))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hzero : ∀ x y, H (q x) (q y) = false → Y x y = 0)
    (htest : ∀ n (v : Fin n → Ω),
      FiniteArity.TupleClique (fun x y => H (q x) (q y)) v → FiniteArity.tupleCharge Y v ≤ 1)
    (hη : Feasible (fun x y => A x y = true) (graphDemand μ {p | A p.1 p.2 = true}) η)
    (hcost : cost η = (∫ p, Y p.1 p.2 ∂μ.prod μ) / 2) (n : ℕ) :
    ∀ᵐ v ∂η n, charge (Function.uncurry Y) v = 1 := by
  let E := {p : Ω × Ω | A p.1 p.2 = true}
  have hE : MeasurableSet E := hA (measurableSet_singleton true)
  let : IsFiniteMeasure (graphDemand μ E) := by
    unfold graphDemand
    infer_instance
  have hi : Integrable (Function.uncurry Y) (μ.prod μ) :=
    Integrable.of_bound hY.aestronglyMeasurable B (Eventually.of_forall (fun p => hbound p.1 p.2))
  have hvalue : (∫ p, Function.uncurry Y p ∂graphDemand μ E) =
      ∫ p, Y p.1 p.2 ∂μ.prod μ := by
    rw [graphDemand, ← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hgraph] with p hp
    by_cases he : A p.1 p.2 = true
    · simp [E, he, Function.uncurry]
    · have hz := hzero p.1 p.2 (hp ▸ Bool.eq_false_iff.mpr he)
      simp [E, he, hz]
  have hlicense : ∀ᵐ p ∂graphDemand μ E, H (q p.1) (q p.2) = true := by
    filter_upwards [ae_restrict_of_ae hgraph, ae_restrict_mem hE] with p hp he
    exact hp.symm.trans he
  apply ae_tight_of_balance_and_cost_eq η (graphDemand μ E) (Function.uncurry Y)
    hη.1 hη.2.1 hη.2.2.2 hi.restrict _ _ n
  · intro k
    filter_upwards [ae_all_pairs_of_balance η (graphDemand μ E) hη.2.2.2
      (fun p => H (q p.1) (q p.2) = true) hlicense k] with v hv
    rw [charge_uncurry_eq_tupleCharge]
    exact htest k v hv
  · rw [hvalue]
    exact hcost
variable [MeasurableSpace ι] [Countable ι] [DiscreteMeasurableSpace ι]
theorem ae_tight_conditional_average (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (q : Ω → ι) (hq : Measurable q) (hpos : ∀ i, 0 < μ (q ⁻¹' {i}))
    (H : ι → ι → Bool)
    (hgraph : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = H (q p.1) (q p.2))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (hbox : ∀ x y, Y x y ∈ Icc (-3 : ℝ) 1)
    (hzero : ∀ x y, A x y = false → Y x y = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (hη : Feasible (fun x y => A x y = true) (graphDemand μ {p | A p.1 p.2 = true}) η)
    (hcost : cost η = (∫ p, Y p.1 p.2 ∂μ.prod μ) / 2) (n : ℕ) :
    ∀ᵐ v ∂η n, charge (Function.uncurry (ConditionalAveraging.charge (μ := μ) q Y)) v = 1 := by
  have hbound (x y : Ω) : ‖Y x y‖ ≤ 3 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(hbox x y).1, (hbox x y).2.trans (by norm_num)⟩
  have hi : Integrable (Function.uncurry Y) (μ.prod μ) :=
    Integrable.of_bound hY.aestronglyMeasurable 3 (Eventually.of_forall (fun p => hbound p.1 p.2))
  apply ae_tight_of_label_tests η A hA q H hgraph
    (ConditionalAveraging.charge (μ := μ) q Y) (ConditionalAveraging.measurable_charge q hq Y) 3
  · intro x y
    have hb := ConditionalAveraging.charge_mem_Icc q hpos Y hY hbox x y
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hb.1, hb.2.trans (by norm_num)⟩
  · exact ConditionalAveraging.charge_zero_of_nonedge q hq H A Y hgraph hzero
  · intro k v hv
    exact ConditionalAveraging.tupleCharge_le_one q hq hpos H A Y hY 3 hbound hgraph hfull v hv
  · exact hη
  · rw [ConditionalAveraging.integral_charge q hq hpos Y hi]
    exact hcost
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalCountMeasure
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.PhysicalPrimal
variable {Ω : Type*} [MeasurableSpace Ω]
def tupleCount {n : ℕ} (R : Set Ω) (v : Fin n → Ω) : ℕ :=
  ∑ i, if v i ∈ R then 1 else 0
omit [MeasurableSpace Ω] in
theorem tupleCount_le {n : ℕ} (R : Set Ω) (v : Fin n → Ω) : tupleCount R v ≤ n := by
  calc
    _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> simp)
    _ = n := by simp
theorem measurable_tupleCount {n : ℕ} (R : Set Ω) (hR : MeasurableSet R) :
    Measurable (tupleCount (n := n) R) := by
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (hR.preimage (measurable_pi_apply i)) measurable_const measurable_const
def countMeasure (N : ℕ) (η : Laws Ω) (R E : Set Ω) : Measure (ℕ × ℕ) :=
  ∑ n ∈ Finset.range (N + 1), (η n).map (fun v => (tupleCount R v, tupleCount E v))
instance countMeasure_finite (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)] (R E : Set Ω) :
    IsFiniteMeasure (countMeasure N η R E) := by
  unfold countMeasure
  infer_instance
theorem integrable_count_function {n : ℕ} (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (R E : Set Ω) (hR : MeasurableSet R) (hE : MeasurableSet E) (F : ℕ × ℕ → ℝ) :
    Integrable (fun v => F (tupleCount R v, tupleCount E v)) ρ := by
  let B := ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1), ‖F (k, l)‖
  have hm : Measurable (fun v : Fin n → Ω => F (tupleCount R v, tupleCount E v)) :=
    (measurable_of_countable F).comp
      ((measurable_tupleCount R hR).prodMk (measurable_tupleCount E hE))
  apply Integrable.of_bound hm.aestronglyMeasurable B
  apply Eventually.of_forall
  intro v
  have hk : tupleCount R v ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by
    have := tupleCount_le R v
    omega)
  have hl : tupleCount E v ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by
    have := tupleCount_le E v
    omega)
  exact (Finset.single_le_sum (fun l _ => norm_nonneg (F (tupleCount R v, l))) hl).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => norm_nonneg (F (k, l)))) hk)
theorem integrable_countMeasure (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (R E : Set Ω) (hR : MeasurableSet R) (hE : MeasurableSet E) (F : ℕ × ℕ → ℝ) :
    Integrable F (countMeasure N η R E) := by
  apply integrable_finsetSum_measure.mpr
  intro n _
  apply (integrable_map_measure (measurable_of_countable F).aestronglyMeasurable
    ((measurable_tupleCount R hR).prodMk (measurable_tupleCount E hE)).aemeasurable).mpr
  exact integrable_count_function (η n) R E hR hE F
theorem integral_countMeasure (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (R E : Set Ω) (hR : MeasurableSet R) (hE : MeasurableSet E) (F : ℕ × ℕ → ℝ) :
    (∫ z, F z ∂countMeasure N η R E) =
      ∑ n ∈ Finset.range (N + 1), ∫ v, F (tupleCount R v, tupleCount E v) ∂η n := by
  have hi := integrable_finsetSum_measure.mp (integrable_countMeasure N η R E hR hE F)
  rw [countMeasure, integral_finsetSum_measure hi]
  apply Finset.sum_congr rfl
  intro n _
  exact integral_map ((measurable_tupleCount R hR).prodMk
    (measurable_tupleCount E hE)).aemeasurable (measurable_of_countable F).aestronglyMeasurable
theorem countMeasure_mass (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (R E : Set Ω) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hcap : ∀ n, N < n → η n = 0) :
    (countMeasure N η R E).real univ = cost η := by
  have hi := integral_countMeasure N η R E hR hE (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one] at hi
  rw [hi, cost, tsum_eq_sum (s := Finset.range (N + 1))]
  intro n hn
  have hN : N < n := by
    simp only [Finset.mem_range] at hn
    omega
  simp [hcap n hN]
omit [MeasurableSpace Ω] in
theorem charge_indicator_rectangle {n : ℕ} (R E : Set Ω) (v : Fin n → Ω) :
    charge ((R ×ˢ E).indicator (fun _ => (1 : ℝ))) v =
      ((tupleCount R v : ℝ) * (tupleCount E v : ℝ) - (tupleCount (R ∩ E) v : ℝ)) / 2 := by
  rw [show (R ×ˢ E).indicator (fun _ => (1 : ℝ)) =
      Function.uncurry (fun x y => if x ∈ R ∧ y ∈ E then (1 : ℝ) else 0) by
    funext p
    simp [Set.indicator, mem_prod, Function.uncurry]]
  rw [charge_uncurry_eq_tupleCharge]
  unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
  congr 1
  have he (i j : Fin n) :
      (if i = j then 0 else if v i ∈ R ∧ v j ∈ E then (1 : ℝ) else 0) =
        (if v i ∈ R then (1 : ℝ) else 0) * (if v j ∈ E then (1 : ℝ) else 0) -
          (if i = j then (if v i ∈ R ∩ E then (1 : ℝ) else 0) else 0) := by
    by_cases hij : i = j <;> by_cases hi : v i ∈ R <;> by_cases hj : v j ∈ E <;>
      simp_all
  simp_rw [he]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  simp only [tupleCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
omit [MeasurableSpace Ω] in
theorem charge_indicator_self {n : ℕ} (R : Set Ω) (v : Fin n → Ω) :
    charge ((R ×ˢ R).indicator (fun _ => (1 : ℝ))) v =
      (tupleCount R v : ℝ) * ((tupleCount R v : ℝ) - 1) / 2 := by
  rw [charge_indicator_rectangle, inter_self]
  ring
omit [MeasurableSpace Ω] in
theorem charge_indicator_disjoint {n : ℕ} (R E : Set Ω) (hdis : Disjoint R E) (v : Fin n → Ω) :
    charge ((R ×ˢ E).indicator (fun _ => (1 : ℝ))) v =
      (tupleCount R v : ℝ) * (tupleCount E v : ℝ) / 2 := by
  rw [charge_indicator_rectangle, Set.disjoint_iff_inter_eq_empty.mp hdis]
  simp [tupleCount]
theorem occupation_eq_sum_of_cap (N : ℕ) (η : Laws Ω)
    (hcap : ∀ n, N < n → η n = 0) :
    occupation η = ∑ n ∈ Finset.range (N + 1), orderOccupation n (η n) := by
  ext s hs
  rw [occupation, Measure.sum_apply _ hs, Measure.finsetSum_apply]
  apply tsum_eq_sum
  intro n hn
  have hn' : N < n := by simp only [Finset.mem_range] at hn; omega
  rw [hcap n hn', orderOccupation_zero]
  rfl
theorem countMeasure_cross_moment (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (R E : Set Ω) (hR : MeasurableSet R) (hE : MeasurableSet E) (hdis : Disjoint R E)
    (hcap : ∀ n, N < n → η n = 0) (demand : Measure (Ω × Ω)) [IsFiniteMeasure demand]
    (hbalance : occupation η = demand) :
    (∫ z, (z.1 : ℝ) * (z.2 : ℝ) ∂countMeasure N η R E) = demand.real (R ×ˢ E) := by
  let Y := (R ×ˢ E).indicator (fun _ => (1 : ℝ))
  have hi : Integrable Y demand := (integrable_const 1).indicator (hR.prod hE)
  have hin (n : ℕ) : Integrable Y (orderOccupation n (η n)) := by
    apply hi.mono_measure
    rw [← hbalance]
    exact Measure.le_sum (fun k => orderOccupation k (η k)) n
  have horder (n : ℕ) : (∫ v, (tupleCount R v : ℝ) * (tupleCount E v : ℝ) ∂η n) =
      ∫ p, Y p ∂orderOccupation n (η n) := by
    have he := (integral_charge n (η n) Y (hin n)).2
    simp_rw [show ∀ v : Fin n → Ω, charge Y v =
      (tupleCount R v : ℝ) * (tupleCount E v : ℝ) / 2 from charge_indicator_disjoint R E hdis] at he
    rw [integral_div] at he
    linarith
  rw [integral_countMeasure N η R E hR hE]
  simp_rw [horder]
  rw [← integral_finsetSum_measure (fun n _ => hin n), ← occupation_eq_sum_of_cap N η hcap,
    hbalance]
  simp [Y, integral_indicator (hR.prod hE)]
theorem countMeasure_factorial_moment (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (R E : Set Ω) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hcap : ∀ n, N < n → η n = 0) (demand : Measure (Ω × Ω)) [IsFiniteMeasure demand]
    (hbalance : occupation η = demand) :
    (∫ z, (z.1 : ℝ) * ((z.1 : ℝ) - 1) ∂countMeasure N η R E) = demand.real (R ×ˢ R) := by
  let Y := (R ×ˢ R).indicator (fun _ => (1 : ℝ))
  have hi : Integrable Y demand := (integrable_const 1).indicator (hR.prod hR)
  have hin (n : ℕ) : Integrable Y (orderOccupation n (η n)) := by
    apply hi.mono_measure
    rw [← hbalance]
    exact Measure.le_sum (fun k => orderOccupation k (η k)) n
  have horder (n : ℕ) : (∫ v, (tupleCount R v : ℝ) * ((tupleCount R v : ℝ) - 1) ∂η n) =
      ∫ p, Y p ∂orderOccupation n (η n) := by
    have he := (integral_charge n (η n) Y (hin n)).2
    simp_rw [show ∀ v : Fin n → Ω, charge Y v =
      (tupleCount R v : ℝ) * ((tupleCount R v : ℝ) - 1) / 2 from charge_indicator_self R] at he
    rw [integral_div] at he
    linarith
  rw [integral_countMeasure N η R E hR hE]
  simp_rw [horder]
  rw [← integral_finsetSum_measure (fun n _ => hin n), ← occupation_eq_sum_of_cap N η hcap,
    hbalance]
  simp [Y, integral_indicator (hR.prod hR)]
omit [MeasurableSpace Ω] in
theorem tupleCount_eq_one_of_unique {n : ℕ} (I : Set Ω) (v : Fin n → Ω)
    (hroot : ∃! i, v i ∈ I) : tupleCount I v = 1 := by
  obtain ⟨i, hi, hu⟩ := hroot
  unfold tupleCount
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    have hj : v j ∉ I := fun h => hji (hu j h)
    simp [hj]
  · simp
theorem countMeasure_first_moment (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (I R E : Set Ω) (hI : MeasurableSet I) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hdis : Disjoint I R) (hroot : ∀ n, ∀ᵐ v ∂η n, ∃! i, v i ∈ I)
    (hcap : ∀ n, N < n → η n = 0) (demand : Measure (Ω × Ω)) [IsFiniteMeasure demand]
    (hbalance : occupation η = demand) :
    (∫ z, (z.1 : ℝ) ∂countMeasure N η R E) = demand.real (I ×ˢ R) := by
  let Y := (I ×ˢ R).indicator (fun _ => (1 : ℝ))
  have hi : Integrable Y demand := (integrable_const 1).indicator (hI.prod hR)
  have hin (n : ℕ) : Integrable Y (orderOccupation n (η n)) := by
    apply hi.mono_measure
    rw [← hbalance]
    exact Measure.le_sum (fun k => orderOccupation k (η k)) n
  have horder (n : ℕ) : (∫ v, (tupleCount R v : ℝ) ∂η n) =
      ∫ p, Y p ∂orderOccupation n (η n) := by
    have he := (integral_charge n (η n) Y (hin n)).2
    have heq : ∀ᵐ v ∂η n, charge Y v = (tupleCount R v : ℝ) / 2 := by
      filter_upwards [hroot n] with v hv
      rw [charge_indicator_disjoint I R hdis, tupleCount_eq_one_of_unique I v hv]
      simp
    rw [integral_congr_ae heq, integral_div] at he
    linarith
  rw [integral_countMeasure N η R E hR hE]
  simp_rw [horder]
  rw [← integral_finsetSum_measure (fun n _ => hin n), ← occupation_eq_sum_of_cap N η hcap,
    hbalance]
  simp [Y, integral_indicator (hI.prod hR)]
theorem countMeasure_second_moment (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (I R E : Set Ω) (hI : MeasurableSet I) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hdis : Disjoint I E) (hroot : ∀ n, ∀ᵐ v ∂η n, ∃! i, v i ∈ I)
    (hcap : ∀ n, N < n → η n = 0) (demand : Measure (Ω × Ω)) [IsFiniteMeasure demand]
    (hbalance : occupation η = demand) :
    (∫ z, (z.2 : ℝ) ∂countMeasure N η R E) = demand.real (I ×ˢ E) := by
  have he : (∫ z, (z.2 : ℝ) ∂countMeasure N η R E) =
      ∫ z, (z.1 : ℝ) ∂countMeasure N η E R := by
    rw [integral_countMeasure N η R E hR hE, integral_countMeasure N η E R hE hR]
  rw [he]
  exact countMeasure_first_moment N η I E R hI hE hR hdis hroot hcap demand hbalance
theorem countMeasure_second_factorial_moment (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (R E : Set Ω) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hcap : ∀ n, N < n → η n = 0) (demand : Measure (Ω × Ω)) [IsFiniteMeasure demand]
    (hbalance : occupation η = demand) :
    (∫ z, (z.2 : ℝ) * ((z.2 : ℝ) - 1) ∂countMeasure N η R E) = demand.real (E ×ˢ E) := by
  have he : (∫ z, (z.2 : ℝ) * ((z.2 : ℝ) - 1) ∂countMeasure N η R E) =
      ∫ z, (z.1 : ℝ) * ((z.1 : ℝ) - 1) ∂countMeasure N η E R := by
    rw [integral_countMeasure N η R E hR hE, integral_countMeasure N η E R hE hR]
  rw [he]
  exact countMeasure_factorial_moment N η E R hE hR hcap demand hbalance
theorem graphDemand_real_rectangle (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Set (Ω × Ω)) (R E : Set Ω) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hedge : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ E → p ∈ G) :
    (graphDemand μ G).real (R ×ˢ E) = μ.real R * μ.real E := by
  have heq : ((R ×ˢ E) ∩ G : Set (Ω × Ω)) =ᵐ[μ.prod μ] R ×ˢ E := by
    filter_upwards [hedge] with p hp
    exact ⟨fun h => h.1, fun h => ⟨h, hp h.1 h.2⟩⟩
  simp only [measureReal_def, graphDemand, Measure.restrict_apply (hR.prod hE),
    measure_congr heq, Measure.prod_prod, ENNReal.toReal_mul]
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalResidualCountMeasure
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.PhysicalPrimal
variable {Ω : Type*} [MeasurableSpace Ω]
def withoutRegion (η : Laws Ω) (A : Set Ω) : Laws Ω :=
  fun n => (η n).restrict {v | ∀ i, v i ∉ A}
theorem measurableSet_avoidsRegion {n : ℕ} (A : Set Ω) (hA : MeasurableSet A) :
    MeasurableSet {v : Fin n → Ω | ∀ i, v i ∉ A} := by
  have h := MeasurableSet.iInter (fun i : Fin n => (hA.preimage (measurable_pi_apply i)).compl)
  convert h using 1
  ext v
  simp
instance withoutRegion_finite (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)] (A : Set Ω) (n : ℕ) :
    IsFiniteMeasure (withoutRegion η A n) := by
  unfold withoutRegion
  infer_instance
theorem withoutRegion_cap (N : ℕ) (η : Laws Ω) (A : Set Ω)
    (hcap : ∀ n, N < n → η n = 0) (n : ℕ) (hn : N < n) : withoutRegion η A n = 0 := by
  simp [withoutRegion, hcap n hn]
private theorem integral_withoutRegion_countMeasure
    (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (A R E : Set Ω) (hA : MeasurableSet A) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (F : ℕ × ℕ → ℝ) :
    (∫ z, F z ∂countMeasure N (withoutRegion η A) R E) =
      ∑ n ∈ Finset.range (N + 1), ∫ v,
        {v : Fin n → Ω | ∀ i, v i ∉ A}.indicator
          (fun v => F (tupleCount R v, tupleCount E v)) v ∂η n := by
  rw [integral_countMeasure N (withoutRegion η A) R E hR hE F]
  apply Finset.sum_congr rfl
  intro n _
  exact (integral_indicator (measurableSet_avoidsRegion A hA)).symm
theorem integral_residual_add (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (A R E : Set Ω) (hA : MeasurableSet A) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (F G : ℕ × ℕ → ℝ)
    (hsplit : ∀ n, ∀ᵐ v ∂η n,
      (if ∃ i, v i ∈ A then 0 else F (tupleCount R v, tupleCount E v)) +
        G (tupleCount A v, tupleCount R v) = F (tupleCount R v, tupleCount E v)) :
    (∫ z, F z ∂countMeasure N (withoutRegion η A) R E) +
      (∫ z, G z ∂countMeasure N η A R) = ∫ z, F z ∂countMeasure N η R E := by
  rw [integral_withoutRegion_countMeasure N η A R E hA hR hE F,
    integral_countMeasure N η A R hA hR G, integral_countMeasure N η R E hR hE F,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [← integral_add ((integrable_count_function (η n) R E hR hE F).indicator
    (measurableSet_avoidsRegion A hA)) (integrable_count_function (η n) A R hA hR G)]
  apply integral_congr_ae
  filter_upwards [hsplit n] with v hv
  by_cases hh : ∃ i, v i ∈ A
  · have hn : ¬∀ i, v i ∉ A := by simpa only [not_forall, not_not] using hh
    change v ∉ {v : Fin n → Ω | ∀ i, v i ∉ A} at hn
    rw [Set.indicator_of_notMem hn]
    simpa only [hh, ↓reduceIte] using hv
  · have hn : ∀ i, v i ∉ A := by simpa only [not_exists] using hh
    change v ∈ {v : Fin n → Ω | ∀ i, v i ∉ A} at hn
    rw [Set.indicator_of_mem hn]
    simpa only [hh, ↓reduceIte] using hv
theorem integral_residual_eq (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (A R E : Set Ω) (hA : MeasurableSet A) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (F : ℕ × ℕ → ℝ)
    (hzero : ∀ n, ∀ᵐ v ∂η n, (∃ i, v i ∈ A) → F (tupleCount R v, tupleCount E v) = 0) :
    (∫ z, F z ∂countMeasure N (withoutRegion η A) R E) = ∫ z, F z ∂countMeasure N η R E := by
  have he := integral_residual_add N η A R E hA hR hE F (fun _ => 0) (by
    intro n
    filter_upwards [hzero n] with v hv
    by_cases hh : ∃ i, v i ∈ A
    · simp [hh, hv hh]
    · simp [hh])
  simpa using he
omit [MeasurableSpace Ω] in
private theorem tupleCount_zero_of_no_mem {n : ℕ} (A : Set Ω) (v : Fin n → Ω)
    (h : ¬∃ i, v i ∈ A) : tupleCount A v = 0 := by
  simp only [not_exists] at h
  simp [tupleCount, h]
theorem residual_count_moments (N : ℕ) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (I A R E : Set Ω) (hI : MeasurableSet I) (hA : MeasurableSet A)
    (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hIA : Disjoint I A) (hIR : Disjoint I R) (hIE : Disjoint I E)
    (hAR : Disjoint A R) (hRE : Disjoint R E)
    (hroot : ∀ n, ∀ᵐ v ∂η n, ∃! i, v i ∈ I)
    (hshape : ∀ n, ∀ᵐ v ∂η n, (∃ i, v i ∈ A) →
      tupleCount A v = 1 ∧ tupleCount E v = 0 ∧ tupleCount R v ≤ 1)
    (hcap : ∀ n, N < n → η n = 0) (demand : Measure (Ω × Ω)) [IsFiniteMeasure demand]
    (hbalance : occupation η = demand) :
    let θ := countMeasure N (withoutRegion η A) R E
    θ.real univ = cost η - demand.real (I ×ˢ A) ∧
      (∫ z, (z.1 : ℝ) ∂θ) = demand.real (I ×ˢ R) - demand.real (A ×ˢ R) ∧
      (∫ z, (z.2 : ℝ) ∂θ) = demand.real (I ×ˢ E) ∧
      (∫ z, (z.1 : ℝ) * ((z.1 : ℝ) - 1) ∂θ) = demand.real (R ×ˢ R) ∧
      (∫ z, (z.2 : ℝ) * ((z.2 : ℝ) - 1) ∂θ) = demand.real (E ×ˢ E) ∧
      (∫ z, (z.1 : ℝ) * (z.2 : ℝ) ∂θ) = demand.real (R ×ˢ E) := by
  have hmass := integral_residual_add N η A R E hA hR hE (fun _ => 1) (fun z => z.1) (by
    intro n
    filter_upwards [hshape n] with v hv
    by_cases hh : ∃ i, v i ∈ A
    · simp [hh, (hv hh).1]
    · simp [hh, tupleCount_zero_of_no_mem A v hh])
  simp only [integral_const, smul_eq_mul, mul_one] at hmass
  rw [countMeasure_first_moment N η I A R hI hA hR hIA hroot hcap demand hbalance,
    countMeasure_mass N η R E hR hE hcap] at hmass
  have hfirst := integral_residual_add N η A R E hA hR hE (fun z => z.1)
    (fun z => (z.1 : ℝ) * (z.2 : ℝ)) (by
      intro n
      filter_upwards [hshape n] with v hv
      by_cases hh : ∃ i, v i ∈ A
      · simp [hh, (hv hh).1]
      · simp [hh, tupleCount_zero_of_no_mem A v hh])
  rw [countMeasure_cross_moment N η A R hA hR hAR hcap demand hbalance,
    countMeasure_first_moment N η I R E hI hR hE hIR hroot hcap demand hbalance] at hfirst
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [integral_residual_eq N η A R E hA hR hE (fun z => (z.2 : ℝ)) (by
      intro n
      filter_upwards [hshape n] with v hv hh
      simp [(hv hh).2.1])]
    exact countMeasure_second_moment N η I R E hI hR hE hIE hroot hcap demand hbalance
  · rw [integral_residual_eq N η A R E hA hR hE
      (fun z => (z.1 : ℝ) * ((z.1 : ℝ) - 1)) (by
        intro n
        filter_upwards [hshape n] with v hv hh
        have hk := (hv hh).2.2
        interval_cases h : tupleCount R v <;> norm_num)]
    exact countMeasure_factorial_moment N η R E hR hE hcap demand hbalance
  · rw [integral_residual_eq N η A R E hA hR hE
      (fun z => (z.2 : ℝ) * ((z.2 : ℝ) - 1)) (by
        intro n
        filter_upwards [hshape n] with v hv hh
        simp [(hv hh).2.1])]
    exact countMeasure_second_factorial_moment N η R E hR hE hcap demand hbalance
  · rw [integral_residual_eq N η A R E hA hR hE
      (fun z => (z.1 : ℝ) * (z.2 : ℝ)) (by
        intro n
        filter_upwards [hshape n] with v hv hh
        simp [(hv hh).2.1])]
    exact countMeasure_cross_moment N η R E hR hE hRE hcap demand hbalance
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalResidualCountTightness
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.PhysicalPrimal
variable {Ω : Type*} [MeasurableSpace Ω]
theorem ae_countMeasure (N : ℕ) (η : Laws Ω) (R E : Set Ω)
    (hR : MeasurableSet R) (hE : MeasurableSet E) (P : ℕ × ℕ → Prop)
    (hP : ∀ n, ∀ᵐ v ∂η n, P (tupleCount R v, tupleCount E v)) :
    ∀ᵐ z ∂countMeasure N η R E, P z := by
  rw [countMeasure, ae_finsetSum_measure_iff]
  intro n _
  apply (ae_map_iff ((measurable_tupleCount R hR).prodMk
    (measurable_tupleCount E hE)).aemeasurable ((Set.to_countable _).measurableSet)).mpr
  exact hP n
theorem ae_residual_countMeasure (N : ℕ) (η : Laws Ω) (A R E : Set Ω)
    (hA : MeasurableSet A) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (P : ℕ × ℕ → Prop)
    (hP : ∀ n, ∀ᵐ v ∂η n, (∀ i, v i ∉ A) → P (tupleCount R v, tupleCount E v)) :
    ∀ᵐ z ∂countMeasure N (withoutRegion η A) R E, P z := by
  apply ae_countMeasure N (withoutRegion η A) R E hR hE P
  intro n
  exact (ae_restrict_iff' (measurableSet_avoidsRegion A hA)).mpr (hP n)
variable {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem ae_residual_tight_of_label_tests (N : ℕ) (η : Laws Ω)
    [∀ n, IsFiniteMeasure (η n)]
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (q : Ω → ι) (H : ι → ι → Bool)
    (hgraph : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = H (q p.1) (q p.2))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hzero : ∀ x y, H (q x) (q y) = false → Y x y = 0)
    (htest : ∀ n (v : Fin n → Ω),
      FiniteArity.TupleClique (fun x y => H (q x) (q y)) v → FiniteArity.tupleCharge Y v ≤ 1)
    (hη : Feasible (fun x y => A x y = true) (graphDemand μ {p | A p.1 p.2 = true}) η)
    (hcost : cost η = (∫ p, Y p.1 p.2 ∂μ.prod μ) / 2)
    (T R E : Set Ω) (hT : MeasurableSet T) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (I : Set Ω) (hroot : ∀ n, ∀ᵐ v ∂η n, ∃! i, v i ∈ I)
    (F : ℕ × ℕ → ℝ)
    (hcount : ∀ n (v : Fin n → Ω), (∀ i, v i ∉ T) → (∃! i, v i ∈ I) →
      FiniteArity.TupleClique (fun x y => H (q x) (q y)) v →
      FiniteArity.tupleCharge Y v = F (tupleCount R v, tupleCount E v)) :
    ∀ᵐ z ∂countMeasure N (withoutRegion η T) R E, F z = 1 := by
  have hlicense : ∀ᵐ p ∂graphDemand μ {p | A p.1 p.2 = true},
      H (q p.1) (q p.2) = true := by
    filter_upwards [ae_restrict_of_ae hgraph,
      ae_restrict_mem (hA (measurableSet_singleton true))] with p hp he
    exact hp.symm.trans he
  apply ae_residual_countMeasure N η T R E hT hR hE (fun z => F z = 1)
  intro n
  filter_upwards [ae_tight_of_label_tests η A hA q H hgraph Y hY B hbound hzero htest
    hη hcost n, ae_all_pairs_of_balance η (graphDemand μ {p | A p.1 p.2 = true})
      hη.2.2.2 (fun p => H (q p.1) (q p.2) = true) hlicense n, hroot n] with v hv hc hr ht
  rw [charge_uncurry_eq_tupleCharge, hcount n v ht hr hc] at hv
  exact hv
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalChildCountMeasure
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.PhysicalPrimal
def childCountMeasure (θ : Measure (ℕ × ℕ)) : Measure ℕ :=
  (θ.restrict {z | z.1 = 1}).map Prod.snd
instance childCountMeasure_finite (θ : Measure (ℕ × ℕ)) [IsFiniteMeasure θ] :
    IsFiniteMeasure (childCountMeasure θ) := by
  unfold childCountMeasure
  infer_instance
theorem integral_childCountMeasure (θ : Measure (ℕ × ℕ)) (F : ℕ → ℝ) :
    (∫ n, F n ∂childCountMeasure θ) = ∫ z, if z.1 = 1 then F z.2 else 0 ∂θ := by
  rw [childCountMeasure, integral_map measurable_snd.aemeasurable
    (measurable_of_countable F).aestronglyMeasurable,
    ← integral_indicator ((Set.to_countable _).measurableSet)]
  simp only [Set.indicator_apply, mem_ofPred_eq]
theorem integrable_childCountMeasure (θ : Measure (ℕ × ℕ)) (F : ℕ → ℝ)
    (hi : Integrable (fun z : ℕ × ℕ => F z.2) θ) : Integrable F (childCountMeasure θ) := by
  apply (integrable_map_measure (measurable_of_countable F).aestronglyMeasurable
    measurable_snd.aemeasurable).mpr
  exact hi.restrict
theorem childCountMeasure_mass (θ : Measure (ℕ × ℕ)) [IsFiniteMeasure θ]
    (hbool : ∀ᵐ z ∂θ, z.1 ≤ 1) :
    (childCountMeasure θ).real univ = ∫ z, (z.1 : ℝ) ∂θ := by
  have heq : (fun z : ℕ × ℕ => if z.1 = 1 then (1 : ℝ) else 0) =ᵐ[θ]
      (fun z => (z.1 : ℝ)) := by
    filter_upwards [hbool] with z hz
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz with h | h <;> simp [h]
  calc
    _ = ∫ _ : ℕ, (1 : ℝ) ∂childCountMeasure θ := by simp
    _ = ∫ z, if z.1 = 1 then (1 : ℝ) else 0 ∂θ := integral_childCountMeasure θ (fun _ => 1)
    _ = _ := integral_congr_ae heq
theorem childCountMeasure_first (θ : Measure (ℕ × ℕ))
    (hbool : ∀ᵐ z ∂θ, z.1 ≤ 1) :
    (∫ n : ℕ, (n : ℝ) ∂childCountMeasure θ) = ∫ z, (z.1 : ℝ) * (z.2 : ℝ) ∂θ := by
  rw [integral_childCountMeasure]
  apply integral_congr_ae
  filter_upwards [hbool] with z hz
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz with h | h <;> simp [h]
theorem ae_childCountMeasure (θ : Measure (ℕ × ℕ)) (P : ℕ → Prop)
    (hP : ∀ᵐ z ∂θ, z.1 = 1 → P z.2) : ∀ᵐ n ∂childCountMeasure θ, P n := by
  apply (ae_map_iff measurable_snd.aemeasurable ((Set.to_countable _).measurableSet)).mpr
  exact (ae_restrict_iff' ((Set.to_countable _).measurableSet)).mpr hP
end Erdos1017.PhysicalPrimal
end
end
