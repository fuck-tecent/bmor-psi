import Conjectures.Erdos.P1017.Part034

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CoveredTwoNeighborRepeatObstruction
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CoveredTwoExteriorNeighbor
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
theorem cross_penalty_lt_own_multiplier {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 5) (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) : x 3 < -m := by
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
  exact hcross
theorem repeat_penalties_gt_cross {d c m : ℝ} {W : Model Ω μ}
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
          x 3 < D := by
  have hc := cross_penalty_lt_own_multiplier hW hd hgap label hpositive x hmom
  intro y hy D hfull
  exact hc.trans (repeat_penalties_gt_own_multiplier hW hd hgap label hlabel hpositive x hx hmom
    y hy D hfull)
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
  have hcross := cross_penalty_lt_own_multiplier hW hd hgap label hpositive x hmom
  have hbound := repeat_penalties_gt_own_multiplier hW hd hgap label hlabel hpositive x hx hmom
  rintro (⟨D, _, hD, hfull⟩ | ⟨D, _, hD, hfull⟩)
  · have hlt := hbound x (Or.inl rfl) D hfull
    linarith
  · have hlt := hbound (VertexRepeat.swap x) (Or.inr rfl) D hfull
    have hD' : D ≤ x 3 := by simpa [VertexRepeat.swap] using hD
    linarith
end Erdos1017.CoveredTwoExteriorNeighbor
end
end
-- CoveredTwoNeighborOwnRows
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CoveredTwoExteriorNeighbor
open CappedModel VertexClassification
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem integral_labels (label : Ω → Fin 5) (hlabel : Measurable label)
    (f : Fin 5 → ℝ) :
    (∫ w, f (label w) ∂μ) = ∑ i, μ.real (label ⁻¹' {i}) * f i := by
  have heq : (fun w => f (label w)) =
      fun w => ∑ i, (label ⁻¹' {i}).indicator (fun _ => f i) w := by
    funext w
    simp [Set.indicator_apply]
  rw [heq, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hlabel (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hlabel (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
theorem finite_rows_of_fullStationaryClass {W : Model Ω μ} {m d c : ℝ}
    (hW : FullStationaryClass d c W m) (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) :
    ∀ i, (∑ j, μ.real (label ⁻¹' {j}) *
      (blockCharge x i j - m * (if blockAdjacency i j = true then 1 else 0))) =
        2 * (c - m * d) := by
  intro i
  obtain ⟨z, hz, hstat⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive i).ne' (ae_restrict_of_ae hW.stationary)
  have hlabelz : label z = i := hz
  have heq : (∫ w, shiftedKernel W m z w ∂μ) =
      ∫ w, blockCharge x i (label w) - m *
        (if blockAdjacency i (label w) = true then 1 else 0) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun w => by
      rw [shiftedKernel, shiftedMoment_eq, (hmom (z, w)).1, (hmom (z, w)).2, hlabelz])
  rw [heq, integral_labels label hlabel (fun j => blockCharge x i j - m *
    (if blockAdjacency i j = true then 1 else 0))] at hstat
  exact hstat
theorem own_R_row {W : Model Ω μ} {m d c : ℝ}
    (hW : FullStationaryClass d c W m) (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) :
    2 * (c - m * d) + m =
      (μ.real (label ⁻¹' {1}) - μ.real (label ⁻¹' {0})) * x 2 -
        μ.real (label ⁻¹' {2}) * x 4 - μ.real (label ⁻¹' {3}) * x 5 -
        μ.real (label ⁻¹' {4}) * x 6 := by
  have hR := finite_rows_of_fullStationaryClass hW label hlabel hpositive x hmom 4
  have hmass : μ.real (label ⁻¹' {0}) + μ.real (label ⁻¹' {1}) +
      μ.real (label ⁻¹' {2}) + μ.real (label ⁻¹' {3}) + μ.real (label ⁻¹' {4}) = 1 := by
    have h := integral_labels (μ := μ) label hlabel (fun _ => (1 : ℝ))
    simpa [Fin.sum_univ_succ, add_assoc] using h.symm
  have hm := congrArg (fun v : ℝ => m * v) hmass
  norm_num [blockAdjacency, blockCharge, Fin.sum_univ_succ] at hR
  nlinarith only [hR, hm]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem a_lt_b_of_fullStationaryClass {W : Model Ω μ} {m d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (hx : x ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) :
    μ.real (label ⁻¹' {0}) < μ.real (label ⁻¹' {1}) := by
  have hrow := own_R_row hW label hlabel hpositive x hmom
  have hgamma := (hW.strict_gap_structure hd hgap).gamma_pos
  have hz1 := mul_nonneg (show 0 ≤ μ.real (label ⁻¹' {2}) from measureReal_nonneg) (hx.1 4)
  have hz2 := mul_nonneg (show 0 ≤ μ.real (label ⁻¹' {3}) from measureReal_nonneg) (hx.1 5)
  have hp := mul_nonneg (show 0 ≤ μ.real (label ⁻¹' {4}) from measureReal_nonneg) (hx.1 6)
  by_contra h
  have hbad := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) (hx.1 2)
  linarith only [hrow, hgamma, hz1, hz2, hp, hbad]
end Erdos1017.CoveredTwoExteriorNeighbor
end
end
-- CoveredPairCopy
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.IndependentAtomCopy
theorem tupleCharge_covered_copy_le_one {Ω : Type*} {n : ℕ}
    (Y : Ω → Ω → ℝ) (I : Set Ω) (x y : Ω) (v : Fin n → Ω)
    (hxy : Y y x = Y x y) (hx : ∀ i, Y (v i) x = Y x (v i))
    (hy : ∀ i, Y (v i) y = Y y (v i))
    (hindependent : ∀ i j, i ≠ j → ¬(v i ∈ I ∧ v j ∈ I))
    (hbody : ∀ i j, i ≠ j → v i ∉ I → v j ∉ I → Y (v i) (v j) ≤ 0)
    (hxbody : ∀ i, v i ∉ I → Y x (v i) ≤ 0)
    (hybody : ∀ i, v i ∉ I → Y y (v i) ≤ 0)
    (hfull : FiniteArity.tupleCharge Y (Fin.cons x (Fin.cons y v)) ≤ 1) :
    FiniteArity.tupleCharge (charge Y I x y)
      (Fin.cons none (fun i => some (v i))) ≤ 1 := by
  by_cases hroot : ∃ i, v i ∈ I
  · obtain ⟨i, hi⟩ := hroot
    have hsum : (∑ j, I.indicator (fun _ => (1 : ℝ)) (v j)) = 1 := by
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · intro j _ hji
        exact indicator_of_notMem (fun hj => hindependent j i hji ⟨hj, hi⟩) _
      · simp
    rw [tupleCharge_copy_root]
    rw [FiniteArity.tupleCharge_cons _ x _ (fun i => Fin.cases hxy hx i),
      FiniteArity.tupleCharge_cons _ y _ hy] at hfull
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at hfull ⊢
    linarith
  · have hnone : ∀ i, v i ∉ I := fun i hi => hroot ⟨i, hi⟩
    have hbase : FiniteArity.tupleCharge Y v ≤ 0 := by
      unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      apply Finset.sum_nonpos
      intro i _
      apply Finset.sum_nonpos
      intro j _
      dsimp only
      split_ifs with hij
      · rfl
      · exact hbody i j hij (hnone i) (hnone j)
    rw [tupleCharge_copy_root]
    have hsum : (∑ i, (Y x (v i) + Y y (v i) +
        Y x y * I.indicator (fun _ => 1) (v i))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      rw [indicator_of_notMem (hnone i)]
      simpa using add_nonpos (hxbody i (hnone i)) (hybody i (hnone i))
    linarith
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem ae_all_covered_copy_root_tests
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (Y : Ω → Ω → ℝ) (I : Set Ω)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ I → p.2 ∉ I → Y p.1 p.2 ≤ 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    ∀ᵐ p ∂μ.prod μ, ∀ n, ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      p.1 ∉ I → p.2 ∉ I → A p.1 p.2 = true →
      FiniteArity.TupleClique A v →
      (∀ i, A p.1 (v i) = true ∧ A p.2 (v i) = true) →
      FiniteArity.tupleCharge (charge Y I p.1 p.2)
        (Fin.cons none (fun i => some (v i))) ≤ 1 := by
  have hpair : ∀ᵐ p ∂μ.prod μ,
      Y p.1 p.2 = Y p.2 p.1 ∧
      (p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false) ∧
      (p.1 ∉ I → p.2 ∉ I → Y p.1 p.2 ≤ 0) := by
    filter_upwards [hYsym, hI, hbody] with p hs hi hb
    exact ⟨hs, hi, hb⟩
  have hsections := ae_all_pair_sections
    (fun n v => (FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1) ∧
      (∀ i j, i ≠ j → Y (v i) (v j) = Y (v j) (v i) ∧
        (v i ∈ I → v j ∈ I → A (v i) (v j) = false) ∧
        (v i ∉ I → v j ∉ I → Y (v i) (v j) ≤ 0)))
    (fun n => by
      filter_upwards [hfull (n + 2), FiniteArity.ae_all_pairs μ (n + 2) _ hpair]
        with v hv hp
      exact ⟨hv, hp⟩)
  filter_upwards [hsections] with p hp n
  filter_upwards [hp n] with v hv hxI hyI hxy hc hn
  have hclique : FiniteArity.TupleClique A (Fin.cons p.1 (Fin.cons p.2 v)) := by
    apply FiniteArity.TupleClique.cons p.1
    · exact hc.cons p.2 (fun i => (hn i).2) (fun i => (hsym _ _).trans (hn i).2)
    · exact fun i => Fin.cases hxy (fun j => (hn j).1) i
    · exact fun i => Fin.cases ((hsym _ _).trans hxy) (fun j => (hsym _ _).trans (hn j).1) i
  apply tupleCharge_covered_copy_le_one Y I p.1 p.2 v
  · exact (hv.2 0 (0 : Fin (n + 1)).succ (Fin.succ_ne_zero _).symm).1.symm
  · exact fun i => (hv.2 i.succ.succ 0 (by simp)).1
  · exact fun i => (hv.2 i.succ.succ (0 : Fin (n + 1)).succ
      (fun he => Fin.succ_ne_zero i (Fin.succ_inj.mp he))).1
  · intro i j hij hboth
    have hz := (hv.2 i.succ.succ j.succ.succ (by simpa using hij)).2.1 hboth.1 hboth.2
    change A (v i) (v j) = false at hz
    rw [hc i j hij] at hz
    exact Bool.noConfusion hz
  · exact fun i j hij => (hv.2 i.succ.succ j.succ.succ (by simpa using hij)).2.2
  · exact fun i hi => (hv.2 0 i.succ.succ (Fin.succ_ne_zero _).symm).2.2 hxI hi
  · exact fun i hi => (hv.2 (0 : Fin (n + 1)).succ i.succ.succ
      (fun he => Fin.succ_ne_zero i (Fin.succ_inj.mp he).symm)).2.2 hyI hi
  · exact hv.1 hclique
theorem ae_all_covered_marked_feasibleOrder_ac
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (Y : Ω → Ω → ℝ) (I : Set Ω)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ I → p.2 ∉ I → Y p.1 p.2 ≤ 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∉ I → p.2 ∉ I → A p.1 p.2 = true →
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ μ → ∀ t : unitInterval, ∀ n,
        FiniteArity.FeasibleOrder (CappedModel.universalMeasure ν t)
          (markedAdjacency A p.1 p.2) (markedCharge A Y I p.1 p.2) n := by
  filter_upwards [ae_all_covered_copy_root_tests A hsym Y I hYsym hI hbody hfull]
    with p hp hxI hyI hxy
  intro ν _ hν t n
  have hsub := FiniteArity.ae_all_subtuples μ n n
    (fun _ v => FiniteArity.TupleClique A v →
      (∀ i, A p.1 (v i) = true ∧ A p.2 (v i) = true) →
      FiniteArity.tupleCharge (charge Y I p.1 p.2)
        (Fin.cons none (fun i => some (v i))) ≤ 1)
    (fun k _ => (hp k).mono (fun v hv => hv hxI hyI hxy))
  have hac := DecoratedKernel.pi_absolutelyContinuous hν n
  have hmp := measurePreserving_pi (fun _ : Fin n => CappedModel.universalMeasure ν t)
    (fun _ => ν) (fun _ => CappedModel.universal_fst_measurePreserving (μ := ν) t)
  filter_upwards [hmp.quasiMeasurePreserving.ae (hac.ae_le (hfull n)),
    hmp.quasiMeasurePreserving.ae (hac.ae_le hsub)] with v hv hs
  apply marked_tuple_test A Y I p.1 p.2 v hv
  intro k e
  have hk : k ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  exact hs k hk e
theorem ae_covered_copy_objective_le_densityLimit_ac
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (hYsym : ∀ x y, Y x y = Y y x)
    (I : Set Ω) (hI : MeasurableSet I) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hindependent : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ I → p.2 ∉ I → Y p.1 p.2 ≤ 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∉ I → p.2 ∉ I → A p.1 p.2 = true →
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ μ → ∀ t : unitInterval,
        FiniteCappedSamplingCost.physicalObjective (CappedModel.universalMeasure ν t)
            (markedCharge A Y I p.1 p.2) ≤
          FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity
            (CappedModel.universalMeasure ν t) (markedAdjacency A p.1 p.2)) := by
  filter_upwards [ae_all_covered_marked_feasibleOrder_ac A hsym Y I
    (Eventually.of_forall (fun p => hYsym p.1 p.2)) hindependent hbody hfull]
    with p hp hxI hyI hxy
  intro ν _ hν t
  exact FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
    _ (markedAdjacency_symm A hsym p.1 p.2) (measurable_markedAdjacency A hA p.1 p.2)
    _ (measurable_markedCharge A hA Y hY I hI p.1 p.2) (3 * B)
    (fun z => markedCharge_bound A Y I B hB hbound p.1 p.2 z.1 z.2)
    (Eventually.of_forall (fun z => markedCharge_symm A hsym Y hYsym I p.1 p.2 z.1 z.2))
    (Eventually.of_forall (fun z => markedCharge_zero_of_nonedge A Y I p.1 p.2 z.1 z.2))
    (hp hxI hyI hxy ν hν t)
end Erdos1017.IndependentAtomCopy
end
end
-- FullCoveredCopyVariation
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.ae_covered_copy_shifted_row_le_stationary
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (I : Set Ω) (hI : MeasurableSet I)
    (hind : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ I → p.2 ∈ I → adjacencyKernel W p.1 p.2 = 0)
    (hbody : ∀ᵐ p ∂μ.prod μ,
      p.1 ∉ I → p.2 ∉ I → chargeKernel W p.1 p.2 ≤ 0) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∉ I → p.2 ∉ I →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      (∫ z, IndependentAtomCopy.rowCharge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) I p.1 p.2 z ∂μ) -
        m * (∫ z, IndependentAtomCopy.rowAdjacency
          (PhysicalRepresentative.adjacency W m) p.1 p.2 z ∂μ) ≤ 2 * (c - m * d) := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hA := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hbound := PhysicalRepresentative.charge_bound W m
  have hYzero := PhysicalRepresentative.charge_zero_of_nonedge W m
  have hstructure := hW.strict_gap_structure hd hgap
  have hindependent : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false := by
    filter_upwards [hind, PhysicalRepresentative.adjacency_moment_ae_eq W m
      hstructure.strict_support] with p hp he hx hy
    have hz := hp hx hy
    change W.moment CappedColor.adjacency p = 0 at hz
    change W.moment CappedColor.adjacency p = (if A p.1 p.2 = true then 1 else 0) at he
    exact Bool.eq_false_iff.mpr (fun ha => by simp [ha, hz] at he)
  have hbodyY : ∀ᵐ p ∂μ.prod μ, p.1 ∉ I → p.2 ∉ I → Y p.1 p.2 ≤ 0 := by
    filter_upwards [hbody, PhysicalRepresentative.charge_ae_eq W m hstructure.strict_support]
      with p hp he hx hy
    change Y p.1 p.2 = chargeKernel W p.1 p.2 at he
    rw [he]
    exact hp hx hy
  have hcomparison := IndependentAtomCopy.ae_covered_copy_objective_le_densityLimit_ac
    A (PhysicalRepresentative.adjacency_symm W m) hA Y hY
    (PhysicalRepresentative.charge_symm W m) I hI 3 (by norm_num) hbound hindependent hbodyY
    (PhysicalRepresentative.full_feasible W hW.full m hstructure.strict_support hW.deterministic)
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
  filter_upwards [hcomparison]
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
end Erdos1017.CappedModel
end
end
-- CoveredTwoNeighborCopyBounds
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CoveredTwoExteriorNeighbor
open CappedModel VertexClassification
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem integral_triplet_labels (label : Ω → Fin 5) (hlabel : Measurable label)
    (f : Fin 5 → ℝ) :
    (∫ z, f (label z) ∂μ) = ∑ i, μ.real (label ⁻¹' {i}) * f i := by
  have he : (fun z => f (label z)) =
      fun z => ∑ i, (label ⁻¹' {i}).indicator (fun _ => f i) z := by
    funext z
    simp [Set.indicator_apply]
  rw [he, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hlabel (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hlabel (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
private theorem block_property_of_ae (label : Ω → Fin 5)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (P : Fin 5 → Fin 5 → Prop)
    (hP : ∀ᵐ p ∂μ.prod μ, P (label p.1) (label p.2)) : ∀ i j, P i j := by
  intro i j
  obtain ⟨x, hx, hpx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive i).ne' (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hP))
  obtain ⟨z, hz, hpz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive j).ne' (ae_restrict_of_ae hpx)
  exact hx ▸ hz ▸ hpz
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem copy_penalty_mass_bounds {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (hx : x ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) :
    2 * (c - m * d) + m ≤ μ.real (label ⁻¹' {1}) * x 6 ∧
    2 * (c - m * d) + m + μ.real (label ⁻¹' {0}) * x 2 ≤
      (μ.real (label ⁻¹' {1}) - μ.real (label ⁻¹' {2})) * x 4 ∧
    2 * (c - m * d) + m + μ.real (label ⁻¹' {0}) * x 2 ≤
      (μ.real (label ⁻¹' {1}) - μ.real (label ⁻¹' {3})) * x 5 := by
  let G := blockAdjacency
  let C := blockCharge x
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := label ⁻¹' {1}
  let mass (i : Fin 5) := μ.real (label ⁻¹' {i})
  let nu := 2 * (c - m * d)
  let rY (i j k : Fin 5) : ℝ :=
    if (G i k && G j k) = true then C i k + C j k + C i j * (if k = 1 then 1 else 0)
    else 0
  let rA (i j k : Fin 5) : ℝ := if (G i k && G j k) = true then 1 else 0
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
    fin_cases i <;> fin_cases j <;>
      simp_all [blockCharge, hx.1 2, hx.1 3, hx.1 4, hx.1 5, hx.1 6]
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
      integral_triplet_labels label hlabel (rY (label p.1) (label p.2)),
      integral_triplet_labels label hlabel (rA (label p.1) (label p.2))] at h
    exact h
  have hblocks := block_property_of_ae label hpositive
    (fun i j => i ≠ 1 → j ≠ 1 → G i j = true →
      (∑ k, mass k * rY i j k) - m * (∑ k, mass k * rA i j k) ≤ nu) hpair
  have hC1R := hblocks 2 4 (by decide) (by decide) rfl
  have hC2R := hblocks 3 4 (by decide) (by decide) rfl
  have hRR := hblocks 4 4 (by decide) (by decide) rfl
  have hrows := finite_rows_of_fullStationaryClass hW label hlabel hpositive x hmom
  have hC1 := hrows 2
  have hC2 := hrows 3
  have hR := hrows 4
  have hmass : mass 0 + mass 1 + mass 2 + mass 3 + mass 4 = 1 := by
    have h := integral_triplet_labels (μ := μ) label hlabel (fun _ => (1 : ℝ))
    simpa [Fin.sum_univ_succ, mass, add_assoc] using h.symm
  have hMmass := congrArg (fun v : ℝ => m * v) hmass
  simp [rY, rA, G, C, blockAdjacency, blockCharge, Fin.sum_univ_succ] at hC1R hC2R hRR
  simp [blockAdjacency, blockCharge, Fin.sum_univ_succ] at hC1 hC2 hR
  dsimp only [mass, nu] at hC1R hC2R hRR hMmass
  constructor
  · nlinarith only [hRR, hR, hMmass]
  constructor
  · nlinarith only [hC1R, hC1, hR, hMmass]
  · nlinarith only [hC2R, hC2, hR, hMmass]
theorem own_coefficients_pos {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (hx : x ∈ feasible)
    (hell : (1 / 2 : ℝ) < -m)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x (label p.1) (label p.2)) :
    ∀ i, 0 < x i := by
  have hgamma := (hW.strict_gap_structure hd hgap).gamma_pos
  have hrow := own_R_row hW label hlabel hpositive x hmom
  have hab := a_lt_b_of_fullStationaryClass hW hd hgap label hlabel hpositive x hx hmom
  have hz1 := mul_nonneg (show 0 ≤ μ.real (label ⁻¹' {2}) from measureReal_nonneg) (hx.1 4)
  have hz2 := mul_nonneg (show 0 ≤ μ.real (label ⁻¹' {3}) from measureReal_nonneg) (hx.1 5)
  have hp := mul_nonneg (show 0 ≤ μ.real (label ⁻¹' {4}) from measureReal_nonneg) (hx.1 6)
  have hh : 0 < x 2 := by
    by_contra h
    have hbad := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) (le_of_not_gt h)
    linarith only [hrow, hgamma, hz1, hz2, hp, hbad]
  obtain ⟨hcopyP, hcopy1, hcopy2⟩ :=
    copy_penalty_mass_bounds hW hd hgap label hlabel hpositive x hx hmom
  have hleft : 0 < 2 * (c - m * d) + m + μ.real (label ⁻¹' {0}) * x 2 := add_pos_of_pos_of_nonneg hgamma (mul_nonneg measureReal_nonneg hh.le)
  have h4 : 0 < x 4 := by
    by_contra h
    have hz : x 4 = 0 := le_antisymm (le_of_not_gt h) (hx.1 4)
    rw [hz, mul_zero] at hcopy1
    linarith only [hleft, hcopy1]
  have h5 : 0 < x 5 := by
    by_contra h
    have hz : x 5 = 0 := le_antisymm (le_of_not_gt h) (hx.1 5)
    rw [hz, mul_zero] at hcopy2
    linarith only [hleft, hcopy2]
  have h6 : 0 < x 6 := by
    by_contra h
    have hz : x 6 = 0 := le_antisymm (le_of_not_gt h) (hx.1 6)
    rw [hz, mul_zero] at hcopyP
    linarith only [hgamma, hcopyP]
  obtain ⟨ht1, ht2⟩ := stars_gt_own_multiplier hW hd hgap label hlabel hpositive x hx hmom
  have htriangle := hx.2 ((true, true), 0)
  norm_num [VertexClassification.test, VertexClassification.constant,
    VertexClassification.slope] at htriangle
  have h3 : 0 < x 3 := by linarith only [ht1, ht2, hell, htriangle]
  intro i
  fin_cases i
  · change 0 < x 0
    linarith only [ht1, hell]
  · change 0 < x 1
    linarith only [ht2, hell]
  · exact hh
  · exact h3
  · exact h4
  · exact h5
  · exact h6
end Erdos1017.CoveredTwoExteriorNeighbor
end
end
-- CoveredTwoNeighborSmoothWGate
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CoveredTwoExteriorNeighbor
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
  let u := μ.real (label ⁻¹' {4})
  have hpos (i : Fin 5) : 0 < μ.real (label ⁻¹' {i}) :=
    ENNReal.toReal_pos (hpositive i).ne' (measure_ne_top _ _)
  have hb : 0 < b := hpos 1
  have hc1 : 0 < c1 := hpos 2
  have hc2 : 0 < c2 := hpos 3
  have hu : 0 < u := hpos 4
  have hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hmax (x : Coefficients) (hx : x ∈ feasible) :
      CoveredTwoExteriorNeighbor.objective a b c1 c2 u x ≤ c - a * b := by
    have h := block_objective_le_full_optimum W hopt label hlabel
      (Eventually.of_forall (fun p => (hmom p).1)) x hx
    rwa [hW.objective_eq] at h
  have hvalue : CoveredTwoExteriorNeighbor.objective a b c1 c2 u x₀ = c - a * b := by
    have hi := block_physicalObjective (μ := μ) label hlabel x₀
    have ho : FiniteCappedSamplingCost.physicalObjective μ
        (fun v w => blockCharge x₀ (label v) (label w)) = CappedModel.objective W := by
      unfold CappedModel.objective FiniteCappedSamplingCost.physicalObjective
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
    rw [ho, hW.objective_eq] at hi
    change CoveredTwoExteriorNeighbor.objective a b c1 c2 u x₀ = c - a * b
    linarith only [hi]
  have hab : a < b :=
    a_lt_b_of_fullStationaryClass hW hd hgap label hlabel hpositive x₀ hx₀ hmom
  apply no_optimal_face_with_strict_repeat hab hb hc1 hc2 hu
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
    exact own_coefficients_pos hV' hd hgap label hlabel hpositive x hx.1 hell.1 hmomV
  · intro x hx y hy D _hD hfull
    obtain ⟨V, m', hV, hmomV, _, _⟩ := exists_active_block_fullStationaryClass W hW.full hopt
      hphysical (by rwa [hW.density_eq]) (by rwa [hW.density_eq, hW.objective_eq])
      label hlabel hpositive (blockCharge x₀) (Eventually.of_forall hmom) x hx.1
      (by simpa only [hW.objective_eq] using hx.2)
    have hV' : FullStationaryClass d c V m' := by
      rwa [hW.density_eq, hW.objective_eq] at hV
    exact repeat_penalties_gt_cross hV' hd hgap label hlabel hpositive x hx.1 hmomV
      y hy D hfull
end Erdos1017.CoveredTwoExteriorNeighbor
end
end
-- SelectedMissingNeighborhood
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
private theorem exists_missing_neighborhood_cut_side
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∃ b : Bool, ∀ᵐ x ∂μ, S.ρ x ≠ r.val → x ∉ S.rootNeighborhood r →
      (x ∈ S.Bcut ↔ b = true) := by
  have hs := hW.strict_gap_structure hd hgap
  have hpairs : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      p.2 ∉ S.rootNeighborhood r →
      (p.1 ∈ S.Bcut ∧ p.2 ∉ S.Bcut) ∨ (p.2 ∈ S.Bcut ∧ p.1 ∉ S.Bcut) := by
    filter_upwards [S.ae_root_adjacency r hW hd hgap,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
      hs.strict_support, hW.moment_mem, S.hcross] with p hr hg hsupport hmem hcross hx hy hn
    have hAf : PhysicalRepresentative.adjacency W m p.1 p.2 = false :=
      Bool.eq_false_iff.mpr (fun he => hn ((hr hx).mp he))
    have hG0 : W.moment CappedColor.adjacency p = 0 := by simpa [hAf] using hg
    have hM0 : shiftedKernel W m p.1 p.2 = 0 := by
      change shiftedMoment W m p = 0
      apply le_antisymm _ hmem.1
      by_contra hp
      have hpos : 0 < shiftedMoment W m p := lt_of_not_ge hp
      rw [ite_eq_left hpos, hG0] at hsupport
      norm_num at hsupport
    exact hcross hM0 (fun he => hy (he.symm.trans hx))
  rcases S.hfiberSide r.val (S.hfibers r.val r.property).2.1 with hside | hside
  · obtain ⟨x, hx, hxside, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers r.val r.property).2.1.ne'
      (hside.and (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpairs)))
    refine ⟨false, hrow.mono (fun y hy hne hn => ?_)⟩
    have hyNot : y ∉ S.Bcut := by
      rcases hy hx hne hn with h | h
      · exact h.2
      · exact False.elim (h.2 hxside)
    simp only [Bool.false_eq_true, iff_false]
    exact hyNot
  · obtain ⟨x, hx, hxside, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers r.val r.property).2.1.ne'
      (hside.and (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpairs)))
    refine ⟨true, hrow.mono (fun y hy hne hn => ?_)⟩
    have hyIn : y ∈ S.Bcut := by
      rcases hy hx hne hn with h | h
      · exact False.elim (hxside h.1)
      · exact h.1
    simpa using hyIn
theorem ae_missing_neighborhood_complete_mod_rows
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      p.1 ∉ S.rootNeighborhood r → p.2 ∉ S.rootNeighborhood r →
      S.ρ p.1 ≠ S.ρ p.2 → adjacencyKernel W p.1 p.2 = 1 := by
  obtain ⟨b, hb⟩ := S.exists_missing_neighborhood_cut_side r hW hd hgap
  have hs := hW.strict_gap_structure hd hgap
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    Measure.quasiMeasurePreserving_snd.ae hb, hs.strict_support, hW.moment_mem, S.hcross]
    with p hx hy hsupport hmem hcross hxR hyR hxN hyN hne
  have hbx := hx hxR hxN
  have hby := hy hyR hyN
  have hpos : 0 < shiftedMoment W m p := by
    by_contra hn
    have hM0 : shiftedKernel W m p.1 p.2 = 0 := le_antisymm (le_of_not_gt hn) hmem.1
    have h := hcross hM0 hne
    cases b <;> simp_all
  change W.moment CappedColor.adjacency p = 1
  simpa [hpos] using hsupport
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredAtomCompletion
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos1017.FiniteArity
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
theorem pairCharge_le_of_single_root_deletion {α : Type*} [DecidableEq α]
    (U : Finset α) (Y : α → α → ℝ) (R D : Set α) (ell : ℝ)
    (hdiag : ∀ i, Y i i = 0) (hsym : ∀ i j, Y i j = Y j i)
    (hdisj : ∀ a ∈ D, a ∉ R)
    (hroot : ∀ a ∈ U, ∀ b ∈ U, a ∈ R → b ∈ R → a = b)
    (hDD : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a ∈ D → b ∈ D → Y a b = -ell)
    (hstar : ∀ a ∈ U, ∀ b ∈ U, a ∈ D → b ∈ R → Y a b ≤ ell)
    (hbody : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a ∈ D → b ∉ R → Y a b ≤ 0)
    (htest : ∀ S ⊆ U, (∀ a ∈ S, ∀ b ∈ S, a ∈ D → b ∈ D → a = b) →
      pairCharge S Y ≤ 1) : pairCharge U Y ≤ 1 := by
  have hall : ∀ S : Finset α, S ⊆ U → pairCharge S Y ≤ 1 := by
    intro S
    refine Finset.strongInductionOn S ?_
    intro S ih hS
    by_cases hsingle : ∀ a ∈ S, ∀ b ∈ S, a ∈ D → b ∈ D → a = b
    · exact htest S hS hsingle
    · push Not at hsingle
      obtain ⟨a, ha, b, hb, haD, hbD, hab⟩ := hsingle
      have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have hrow : (∑ k ∈ S.erase a, Y a k) ≤ 0 := by
        by_cases hex : ∃ r ∈ S.erase a, r ∈ R
        · obtain ⟨r, hr, hrR⟩ := hex
          have hbr : b ≠ r := fun heq => hdisj b hbD (heq.symm ▸ hrR)
          calc
            _ ≤ ∑ k ∈ S.erase a, ((if k = b then -ell else 0) + (if k = r then ell else 0)) := by
              apply Finset.sum_le_sum
              intro k hk
              have hkS := Finset.mem_of_mem_erase hk
              by_cases hkb : k = b
              · subst k
                simp only [ite_true, hbr, ite_false, add_zero]
                exact (hDD a (hS ha) b (hS hb) hab haD hbD).le
              · by_cases hkr : k = r
                · subst k
                  simp only [hkb, ite_false, ite_true, zero_add]
                  exact hstar a (hS ha) r (hS hkS) haD hrR
                · simp only [hkb, hkr, ite_false, add_zero]
                  apply hbody a (hS ha) k (hS hkS) (Finset.ne_of_mem_erase hk).symm haD
                  intro hkR
                  exact hkr (hroot k (hS hkS) r (hS (Finset.mem_of_mem_erase hr)) hkR hrR)
            _ = 0 := by simp [Finset.sum_add_distrib, hb', hr]
        · apply Finset.sum_nonpos
          intro k hk
          exact hbody a (hS ha) k (hS (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk).symm haD (fun hkR => hex ⟨k, hk, hkR⟩)
      rw [pairCharge_erase S a ha Y hdiag hsym]
      have hle := ih (S.erase a) (Finset.erase_ssubset ha)
        (Finset.Subset.trans (Finset.erase_subset _ _) hS)
      linarith
  exact hall U Finset.Subset.rfl
theorem feasibleOrder_complete_of_single_root
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (R D : Set Ω) [DecidablePred (· ∈ D)] (hdisj : Disjoint R D)
    (ell : ℝ) (hell : 0 ≤ ell)
    (hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → A p.1 p.2 = false)
    (hcell : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → Y p.1 p.2 ≤ 0)
    (hstar : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ R → Y p.1 p.2 ≤ ell)
    (hfull : ∀ n, FeasibleOrder μ A Y n) (n : ℕ) :
    FeasibleOrder μ (completeAdjacency A D) (completeCharge A Y D ell) n := by
  classical
  have hpairs := ae_all_pairs μ n _ (hroot.and (hcell.and (hbody.and hstar)))
  have hsub := ae_all_subtuples μ n n
    (fun _ v => TupleClique A v → tupleCharge Y v ≤ 1) (fun r _ => hfull r)
  filter_upwards [hpairs, hsub] with v hp hv hclique
  let Z := completeCharge A Y D ell
  let z (i j : Fin n) : ℝ := if i = j then 0 else Z (v i) (v j)
  have hsep {x : Ω} (hx : x ∈ D) : x ∉ R := fun hr => Set.disjoint_left.mp hdisj hr hx
  have hZsym (x y : Ω) : Z x y = Z y x := by
    simp only [Z, completeCharge, hAsym x y, hYsym x y]
    congr 1
    exact propext (by tauto)
  have hzsym (i j : Fin n) : z i j = z j i := by
    by_cases hij : i = j
    · simp [z, hij]
    · simp [z, hij, Ne.symm hij, hZsym]
  change pairCharge Finset.univ z ≤ 1
  apply pairCharge_le_of_single_root_deletion Finset.univ z (v ⁻¹' R) (v ⁻¹' D) ell
    (fun i => by simp [z]) hzsym (fun i hi => hsep hi)
  · intro i _ j _ hi hj
    by_contra hij
    have hA := (hp i j hij).1 hi hj
    have hvi := hsep (x := v i)
    have he := hclique i j hij
    simp only [completeAdjacency] at he
    split_ifs at he with hDD
    · exact hvi hDD.1 hi
    · rw [hA] at he
      contradiction
  · intro i _ j _ hij hi hj
    change v i ∈ D at hi
    change v j ∈ D at hj
    have hA := (hp i j hij).2.1 hi hj
    simp [z, Z, completeCharge, hij, hi, hj, hA]
  · intro i _ j _ hi hj
    have hij : i ≠ j := fun he => hsep hi (he ▸ hj)
    have hnot : v j ∉ D := fun hjD => hsep hjD hj
    simpa [z, Z, completeCharge, hij, hnot] using (hp i j hij).2.2.2 hi hj
  · intro i _ j _ hij hi hj
    dsimp only [z, Z]
    rw [ite_eq_right hij]
    unfold completeCharge
    split_ifs
    · exact neg_nonpos.mpr hell
    · exact (hp i j hij).2.2.1 (hsep hi) hj
  · intro T _ hsingle
    let e := (T.orderEmbOfFin rfl).toEmbedding
    have he (i : Fin T.card) : e i ∈ T := T.orderEmbOfFin_mem rfl i
    have hn : T.card ≤ n := by simpa using Finset.card_le_univ T
    have hnot {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) :
        ¬(v i ∈ D ∧ v j ∈ D) := fun h => hij (hsingle i hi j hj h.1 h.2)
    have hold : TupleClique A (fun i => v (e i)) := by
      intro i j hij
      have heij : e i ≠ e j := fun h => hij (e.injective h)
      have h := hclique (e i) (e j) heij
      simpa only [completeAdjacency, ite_eq_right (hnot (he i) (he j) heij)] using h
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
    · simp only [z, hij, ite_false, Z, completeCharge]
      rw [ite_eq_right (fun h => hnot hi hj hij ⟨h.1, h.2.1⟩)]
end Erdos1017.FiniteArity
end
end
-- PhysicalCoverCancellation
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos1017.PhysicalPrimal
private theorem sum_pairIndex_eq_double {n : ℕ} (Y : Fin n → Fin n → ℝ)
    (hdiag : ∀ i, Y i i = 0) :
    (∑ ij : PairIndex n, Y ij.val.1 ij.val.2) = ∑ i, ∑ j, Y i j := by
  classical
  have h : (∑ ab ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2), Y ab.1 ab.2) =
      ∑ ab : PairIndex n, Y ab.val.1 ab.val.2 := Finset.sum_subtype (p := fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
    (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)) (by simp)
    (fun ij => Y ij.1 ij.2)
  rw [Finset.sum_filter] at h
  rw [← h, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp [hij, hdiag]
  · simp [hij]
theorem saturated_root_cancellation {n : ℕ} (Y : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, Y i j = Y j i) (i j : Fin n) (hij : i ≠ j)
    (hsat : Y i j = 1)
    (hbody : ∀ a b, a ≠ b → a ≠ i → b ≠ i → Y a b ≤ 0)
    (htriangle : ∀ k, k ≠ i → k ≠ j → Y i k + Y j k ≤ 0)
    (htight : (∑ ab : PairIndex n, Y ab.val.1 ab.val.2) = 2) :
    ∀ k, k ≠ i → k ≠ j → Y i k + Y j k = 0 := by
  classical
  let w (k : Fin n) : ℝ := if k = i ∨ k = j then 0 else Y i k
  let Z (a b : Fin n) : ℝ :=
    (if a = i then (if b = j then 1 else 0) else 0) +
    (if a = j then (if b = i then 1 else 0) else 0) +
    (if a = i then w b else 0) + (if b = i then w a else 0) -
    (if a = j then w b else 0) - (if b = j then w a else 0)
  have hwi : w i = 0 := by simp [w]
  have hwj : w j = 0 := by simp [w]
  have hdiag (a : Fin n) : Z a a = 0 := by
    by_cases hai : a = i
    · subst a
      simp [Z, hij, hwi]
    · by_cases haj : a = j
      · subst a
        simp [Z, hij.symm, hwj]
      · simp [Z, hai, haj]
  have hZsum : (∑ ab : PairIndex n, Z ab.val.1 ab.val.2) = 2 := by
    rw [sum_pairIndex_eq_double Z hdiag]
    simp [Z, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    norm_num
  have hbound (a b : Fin n) (hab : a ≠ b) : Y a b ≤ Z a b := by
    by_cases hai : a = i
    · subst a
      by_cases hbj : b = j
      · subst b
        simp [Z, hij, hij.symm, hwi, hwj, hsat]
      · have hbi := hab.symm
        simp [Z, hij, hbi, hbj, w]
    · by_cases hbi : b = i
      · subst b
        by_cases haj : a = j
        · subst a
          simp [Z, hij, hij.symm, hwi, hwj, ← hsym i j, hsat]
        · simp [Z, hai, haj, hij, w, hsym a i]
      · by_cases haj : a = j
        · subst a
          have hbj := hab.symm
          have ht := htriangle b hbi hbj
          simp [Z, hij.symm, hbi, hbj, w]
          linarith
        · by_cases hbj : b = j
          · subst b
            have ht := htriangle a hai haj
            have hy := hsym a j
            simp [Z, hij.symm, hai, haj, w]
            linarith
          · simpa [Z, hai, hbi, haj, hbj] using hbody a b hab hai hbi
  have heq : ∀ ab : PairIndex n, Y ab.val.1 ab.val.2 = Z ab.val.1 ab.val.2 := by
    have h := (Finset.sum_eq_sum_iff_of_le
      (fun ab (_ : ab ∈ (Finset.univ : Finset (PairIndex n))) =>
        hbound ab.val.1 ab.val.2 ab.property)).mp (htight.trans hZsum.symm)
    exact fun ab => h ab (Finset.mem_univ _)
  intro k hki hkj
  have he := heq ⟨(j, k), hkj.symm⟩
  simp [Z, hij.symm, hki, hkj, w] at he
  linarith
end Erdos1017.PhysicalPrimal
end
end
-- SelectedZeroBodyPrimal
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
theorem zero_body_ae_charge_nonpositive (S : SelectedHighLowStructure W m) (r : S.I)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val → chargeKernel W p.1 p.2 ≤ 0 := by
  apply PhysicalPrimal.ae_nonpositive_of_bodyPositiveEnergy_zero μ
    (Function.uncurry (chargeKernel W))
    (W.stronglyMeasurable_moment CappedColor.continuous_charge.measurable.stronglyMeasurable).measurable
    3 _ _ (S.hfibers r.val r.property).1 hzero
  intro p
  have ha := adjacency_moment_mem W p
  have hlo := neg_three_adjacency_moment_le_charge W p
  have hhi := charge_moment_le_adjacency W p
  change |W.moment CappedColor.charge p| ≤ 3
  apply abs_le.mpr
  constructor <;> linarith [ha.1, ha.2]
theorem UniversalPhysicalPrimal.ae_parent_meets_of_zero_body
    {S : SelectedHighLowStructure W m} {r : S.I} {c : ℝ}
    (P : S.UniversalPhysicalPrimal r c)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∃ i, S.ρ (v i) = r.val := by
  have hcover := S.zero_body_ae_charge_nonpositive r hzero
  apply PhysicalPrimal.ae_parent_meets_positive_cover P.laws _ P.feasible.2.2.2
    (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val} _ P.tight_original n
  exact ae_mono Measure.restrict_le_self hcover
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_zero_body_rooted_primal (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∃ P : S.UniversalPhysicalPrimal r c,
      (∀ n, ∀ᵐ v ∂P.laws n, ∃! i, S.ρ (v i) = r.val) ∧
      ∀ n, PhysicalRootReplacement.noRootLaw (P.laws n) {x | S.ρ x = r.val} = 0 := by
  obtain ⟨P⟩ := S.exists_universal_physical_primal r hW hd hgap hN
  refine ⟨P, ?_, ?_⟩
  · intro n
    filter_upwards [P.ae_parent_meets_of_zero_body hzero n, P.unique_root n]
      with v hv hu
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, hi, fun j hj => hu j i hj hi⟩
  · intro n
    apply PhysicalPrimal.noRootLaw_eq_zero_of_positive_cover P.laws _ P.feasible.2.2.2
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val} _ P.tight_original n
    exact ae_mono Measure.restrict_le_self (S.zero_body_ae_charge_nonpositive r hzero)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalTriangle
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem tupleCharge_three {Ω : Type*} (Y : Ω → Ω → ℝ)
    (x y z : Ω) (hsym : ∀ a b, Y a b = Y b a) :
    FiniteArity.tupleCharge Y ![x, y, z] = Y x y + Y x z + Y y z := by
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
    FiniteArity.crossSum, Fin.sum_univ_succ, hsym y x, hsym z x, hsym z y]
  ring
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_universal_root_triangle (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      S.rootChargeRow r p.1 + S.rootChargeRow r p.2 +
        PhysicalRepresentative.charge W m p.1 p.2 ≤ 1 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hs := hW.strict_gap_structure hd hgap
  have htest := PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic 3
  have hroot : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      (A p.1 p.2 = true ↔ S.ρ p.2 ≠ r.val) ∧ Y p.1 p.2 = S.rootChargeRow r p.2 := by
    filter_upwards [S.neutral_atom_physical_adjacency r hW hd hgap hN,
      S.ae_root_charge r hW hd hgap] with p ha hy hx
    exact ⟨ha hx, hy hx⟩
  have hsections := FiniteArity.ae_root_sections μ 2 _ htest
  obtain ⟨x, hx, hrow, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hroot)).and
      (ae_restrict_of_ae hsections))
  have hpairTest : ∀ᵐ p ∂μ.prod μ, FiniteArity.TupleClique A ![x, p.1, p.2] →
      FiniteArity.tupleCharge Y ![x, p.1, p.2] ≤ 1 := by
    have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
      (measurePreserving_finTwoArrow μ)
    have hvec (p : Ω × Ω) :
        Fin.cons x ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) = ![x, p.1, p.2] := by
      ext i
      fin_cases i <;> rfl
    filter_upwards [hmp.quasiMeasurePreserving.ae hsection] with p hp
    simpa only [hvec] using hp
  filter_upwards [hpairTest, Measure.quasiMeasurePreserving_fst.ae hrow,
    Measure.quasiMeasurePreserving_snd.ae hrow] with p ht hy hz hp1 hp2 hpA
  have hxy := (hy hx).1.mpr hp1
  have hxz := (hz hx).1.mpr hp2
  have hyx : A p.1 x = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hxy
  have hzx : A p.2 x = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hxz
  have hzy : A p.2 p.1 = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hpA
  have hclique : FiniteArity.TupleClique A ![x, p.1, p.2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at * <;>
      first | exact hxy | exact hxz | exact hyx | exact hpA | exact hzx | exact hzy
  have hbound := ht hclique
  rw [tupleCharge_three Y x p.1 p.2 (PhysicalRepresentative.charge_symm W m),
    (hy hx).2, (hz hx).2] at hbound
  exact hbound
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedPairEnergy
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def IsSaturatedAtomPair (S : SelectedHighLowStructure W m) (r u : S.I) : Prop :=
  r ≠ u ∧ ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = u.val →
    chargeKernel W p.1 p.2 = 1
def saturatedDirection (S : SelectedHighLowStructure W m) (r u : S.I) : Lp ℝ 2 μ :=
  KernelOperator.normalizedSetL2 {x | S.ρ x = r.val} (S.hfibers r.val r.property).1 +
    KernelOperator.normalizedSetL2 {x | S.ρ x = u.val} (S.hfibers u.val u.property).1 -
    (2 : ℝ) • Lp.const 2 μ (1 : ℝ)
theorem saturatedDirection_bounded (S : SelectedHighLowStructure W m) (r u : S.I) :
    S.saturatedDirection r u ∈ KernelOperator.boundedL2Submodule μ :=
  (KernelOperator.boundedL2Submodule μ).sub_mem
    ((KernelOperator.boundedL2Submodule μ).add_mem
      (KernelOperator.normalizedSetL2_bounded _ _) (KernelOperator.normalizedSetL2_bounded _ _))
    ((KernelOperator.boundedL2Submodule μ).smul_mem 2 Variation.constant_one_bounded)
theorem saturatedDirection_integral (S : SelectedHighLowStructure W m) (r u : S.I) :
    (∫ x, S.saturatedDirection r u x ∂μ) = 0 := by
  let one := Lp.const 2 μ (1 : ℝ)
  have hinner (k : S.I) :
      ⟪one, KernelOperator.normalizedSetL2 {x | S.ρ x = k.val}
        (S.hfibers k.val k.property).1⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral _ _ (S.hfibers k.val k.property).2.1
  rw [← KernelOperator.inner_constant_one]
  change ⟪one, _⟫ = 0
  simp only [saturatedDirection, inner_sub_right, inner_add_right, real_inner_smul_right,
    hinner r, hinner u]
  have ho : ⟪one, one⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, KernelOperator.constant_one_norm]
    norm_num
  change 1 + 1 - 2 * ⟪one, one⟫ = 0
  rw [ho]
  ring
theorem shiftedOperator_normalized_atom (S : SelectedHighLowStructure W m) (r : S.I) :
    shiftedOperator W m (KernelOperator.normalizedSetL2 {x | S.ρ x = r.val}
      (S.hfibers r.val r.property).1) = r.val :=
  KernelOperator.operator_normalizedSetL2_of_homogeneous_rows (shiftedKernel W m)
    (by positivity) (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
    ((shiftedMoment_symm W m).mono (fun _ hx => hx.symm)) _ _
    (S.hfibers r.val r.property).2.1 r.val
    ((S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.1))
theorem shiftedOperator_saturatedDirection (S : SelectedHighLowStructure W m) (r u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    shiftedOperator W m (S.saturatedDirection r u) =
      r.val + u.val - (2 * (2 * (c - m * d))) • Lp.const 2 μ (1 : ℝ) := by
  have hstationary := KernelOperator.constant_one_eigenvector_of_stationary
    (shiftedKernel W m) (by positivity) (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) _ hW.stationary
  change shiftedOperator W m (Lp.const 2 μ (1 : ℝ)) = _ at hstationary
  rw [saturatedDirection, map_sub, map_add, map_smul,
    S.shiftedOperator_normalized_atom r, S.shiftedOperator_normalized_atom u, hstationary,
    smul_smul]
theorem IsSaturatedAtomPair.shifted_block {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = u.val →
      adjacencyKernel W p.1 p.2 = 1 ∧ shiftedKernel W m p.1 p.2 = 1 - m := by
  filter_upwards [hpair.2] with p hp hr hu
  have hy := hp hr hu
  have ha : adjacencyKernel W p.1 p.2 = 1 := by
    have hupper := (adjacency_moment_mem W p).2
    have hcharge := charge_moment_le_adjacency W p
    change chargeKernel W p.1 p.2 ≤ adjacencyKernel W p.1 p.2 at hcharge
    change adjacencyKernel W p.1 p.2 ≤ 1 at hupper
    linarith
  refine ⟨ha, ?_⟩
  change shiftedMoment W m p = _
  rw [shiftedMoment_eq]
  change chargeKernel W p.1 p.2 - m * adjacencyKernel W p.1 p.2 = _
  rw [hy, ha]
  ring
private theorem homogeneous_row_eq_of_constant_rectangle
    (K : Ω → Ω → ℝ) (I J : Set Ω) (hIpos : 0 < μ I) (r : Lp ℝ 2 μ) (a : ℝ)
    (hrows : ∀ᵐ x ∂μ.restrict I, K x =ᵐ[μ] (r : Ω → ℝ))
    (hblock : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict J), K p.1 p.2 = a) :
    ∀ᵐ y ∂μ.restrict J, r y = a := by
  obtain ⟨x, _, hx, hblockx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIpos.ne'
    (hrows.and (Measure.ae_ae_of_ae_prod hblock))
  filter_upwards [ae_restrict_of_ae hx, hblockx] with y hy hz
  exact hy.symm.trans hz
omit [IsProbabilityMeasure μ] in
private theorem operator_two_head_energy
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hT : T.toLinearMap.IsSymmetric)
    (v w o : Lp ℝ 2 μ) (hv : ⟪T v, v⟫ = 0) (hw : ⟪T w, w⟫ = 0) :
    ⟪T (v + w - (2 : ℝ) • o), v + w - (2 : ℝ) • o⟫ =
      2 * ⟪T v, w⟫ - 4 * ⟪T o, v + w⟫ + 4 * ⟪T o, o⟫ := by
  have hvw : ⟪T w, v⟫ = ⟪T v, w⟫ := (hT w v).trans (real_inner_comm _ _)
  have hvo : ⟪T v, o⟫ = ⟪T o, v⟫ := (hT v o).trans (real_inner_comm _ _)
  have hwo : ⟪T w, o⟫ = ⟪T o, w⟫ := (hT w o).trans (real_inner_comm _ _)
  simp only [map_sub, map_add, map_smul, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hv, hw, hvw, hvo, hwo]
  ring
private theorem shiftedOperator_symmetric (W : Model Ω μ) (m : ℝ) :
    (shiftedOperator W m).toLinearMap.IsSymmetric :=
  KernelOperator.operator_symmetric (shiftedKernel W m) (by positivity)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
    ((shiftedMoment_symm W m).mono (fun _ hx => hx.symm))
theorem IsSaturatedAtomPair.row_on_other {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) :
    (r.val : Ω → ℝ) =ᵐ[μ.restrict {x | S.ρ x = u.val}] fun _ => 1 - m := by
  apply homogeneous_row_eq_of_constant_rectangle (shiftedKernel W m)
    {x | S.ρ x = r.val} {x | S.ρ x = u.val} (S.hfibers r.val r.property).2.1 r.val (1 - m)
    ((S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.1))
  filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      hpair.shifted_block,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (S.hfibers r.val r.property).1),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (S.hfibers u.val u.property).1)]
    with p hp hr hu
  exact (hp hr hu).2
private theorem normalized_atom_inner_one (S : SelectedHighLowStructure W m) (r : S.I) :
    ⟪Lp.const 2 μ (1 : ℝ), KernelOperator.normalizedSetL2 {x | S.ρ x = r.val}
      (S.hfibers r.val r.property).1⟫ = 1 := by
  rw [KernelOperator.inner_constant_one]
  exact KernelOperator.normalizedSetL2_integral _ _ (S.hfibers r.val r.property).2.1
theorem row_integral_of_stationary (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    (∫ x, r.val x ∂μ) = 2 * (c - m * d) := by
  have hstationary := KernelOperator.constant_one_eigenvector_of_stationary
    (shiftedKernel W m) (by positivity) (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) _ hW.stationary
  change shiftedOperator W m (Lp.const 2 μ (1 : ℝ)) = _ at hstationary
  have hsym := shiftedOperator_symmetric W m
  have heq := hsym (Lp.const 2 μ (1 : ℝ))
    (KernelOperator.normalizedSetL2 {x | S.ρ x = r.val} (S.hfibers r.val r.property).1)
  change ⟪shiftedOperator W m (Lp.const 2 μ (1 : ℝ)), _⟫ =
    ⟪Lp.const 2 μ (1 : ℝ), shiftedOperator W m _⟫ at heq
  rw [hstationary, S.shiftedOperator_normalized_atom r, real_inner_smul_left,
    S.normalized_atom_inner_one r, mul_one, KernelOperator.inner_constant_one] at heq
  exact heq.symm
theorem IsSaturatedAtomPair.shifted_energy {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ⟪shiftedOperator W m (S.saturatedDirection r u), S.saturatedDirection r u⟫ =
      2 * (1 - m - 2 * (2 * (c - m * d))) := by
  let v : Lp ℝ 2 μ :=
    KernelOperator.normalizedSetL2 {x | S.ρ x = r.val} (S.hfibers r.val r.property).1
  let w : Lp ℝ 2 μ :=
    KernelOperator.normalizedSetL2 {x | S.ρ x = u.val} (S.hfibers u.val u.property).1
  let o := Lp.const 2 μ (1 : ℝ)
  have hv : ⟪shiftedOperator W m v, v⟫ = 0 := by
    rw [show shiftedOperator W m v = r.val from S.shiftedOperator_normalized_atom r,
      real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers r.val r.property).2.1 r.val 0 (S.root_row_zero_on_fiber r)
  have hw : ⟪shiftedOperator W m w, w⟫ = 0 := by
    rw [show shiftedOperator W m w = u.val from S.shiftedOperator_normalized_atom u,
      real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers u.val u.property).2.1 u.val 0 (S.root_row_zero_on_fiber u)
  have hvw : ⟪shiftedOperator W m v, w⟫ = 1 - m := by
    rw [show shiftedOperator W m v = r.val from S.shiftedOperator_normalized_atom r,
      real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers u.val u.property).2.1 r.val (1 - m) hpair.row_on_other
  have hTo : shiftedOperator W m o = (2 * (c - m * d)) • o :=
    KernelOperator.constant_one_eigenvector_of_stationary (shiftedKernel W m) (by positivity)
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m) _ hW.stationary
  have hoo : ⟪o, o⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, KernelOperator.constant_one_norm]
    norm_num
  have hov : ⟪o, v⟫ = 1 := S.normalized_atom_inner_one r
  have how : ⟪o, w⟫ = 1 := S.normalized_atom_inner_one u
  change ⟪shiftedOperator W m (v + w - (2 : ℝ) • o), v + w - (2 : ℝ) • o⟫ = _
  rw [operator_two_head_energy _ (shiftedOperator_symmetric W m) v w o hv hw,
    hvw, hTo]
  simp only [real_inner_smul_left, inner_add_right, hov, how, hoo]
  ring
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedZeroBodyCancellation
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem UniversalPhysicalPrimal.ae_saturated_head_cancellation
    {S : SelectedHighLowStructure W m} {r u : S.I} {d c : ℝ}
    (P : S.UniversalPhysicalPrimal r c) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpair : S.IsSaturatedAtomPair r u)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∀ a b, a ≠ b → S.ρ (v a) = u.val → S.ρ (v b) ≠ r.val →
      PhysicalRepresentative.charge W m (v a) (v b) + S.rootChargeRow r (v b) = 0 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let E : Set (Ω × Ω) := {p | A p.1 p.2 = true}
  let pairGood (p : Ω × Ω) : Prop :=
    (S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val → Y p.1 p.2 ≤ 0) ∧
    (S.ρ p.1 = r.val → Y p.1 p.2 = S.rootChargeRow r p.2) ∧
    (S.ρ p.1 = r.val → S.ρ p.2 = u.val → Y p.1 p.2 = 1) ∧
    (S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val → A p.1 p.2 = true →
      S.rootChargeRow r p.1 + S.rootChargeRow r p.2 + Y p.1 p.2 ≤ 1)
  have hgood : ∀ᵐ p ∂μ.prod μ, pairGood p := by
    filter_upwards [S.zero_body_ae_charge_nonpositive r hzero,
      S.ae_root_charge r hW hd hgap, hpair.2,
      PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support,
      S.ae_universal_root_triangle r hW hd hgap hN] with p hb hr hs he ht
    refine ⟨?_, hr, ?_, ht⟩
    · intro hx hy
      exact he.trans_le (hb hx hy)
    · intro hx hy
      exact he.trans (hs hx hy)
  have hparent := PhysicalPrimal.ae_all_pairs_of_balance P.laws
    (PhysicalPrimal.graphDemand μ E) P.feasible.2.2.2 pairGood
    (ae_mono Measure.restrict_le_self hgood) n
  filter_upwards [hparent, P.ae_parent_meets_of_zero_body hzero n,
    P.unique_root n, P.tight_physical n, P.feasible.2.2.1 n]
    with v hv hroot hu ht hc a b hab ha hb
  obtain ⟨i, hi⟩ := hroot
  have hnotroot (k : Fin n) (hki : k ≠ i) : S.ρ (v k) ≠ r.val :=
    fun hk => hki (hu k i hk hi)
  have hai : a ≠ i := by
    intro he
    have hur : u.val = r.val := ha.symm.trans (he ▸ hi)
    exact hpair.1 (Subtype.ext hur.symm)
  have hbi : b ≠ i := fun he => hb (he ▸ hi)
  have hia := hv i a hai.symm
  have hsat : Y (v i) (v a) = 1 := hia.2.2.1 hi ha
  have hsa : S.rootChargeRow r (v a) = 1 := (hia.2.1 hi).symm.trans hsat
  have hbody (j k : Fin n) (hjk : j ≠ k) (hji : j ≠ i) (hki : k ≠ i) :
      Y (v j) (v k) ≤ 0 := (hv j k hjk).1 (hnotroot j hji) (hnotroot k hki)
  have htriangle (k : Fin n) (hki : k ≠ i) (hka : k ≠ a) :
      Y (v i) (v k) + Y (v a) (v k) ≤ 0 := by
    have htri := (hv a k hka.symm).2.2.2 (hnotroot a hai) (hnotroot k hki) (hc a k hka.symm)
    rw [hsa, ← (hv i k hki.symm).2.1 hi] at htri
    linarith
  have hsum : (∑ ij : PhysicalPrimal.PairIndex n, Y (v ij.val.1) (v ij.val.2)) = 2 := by
    change (∑ ij : PhysicalPrimal.PairIndex n, Y (v ij.val.1) (v ij.val.2)) / 2 = 1 at ht
    linarith
  have he := PhysicalPrimal.saturated_root_cancellation (fun j k => Y (v j) (v k))
    (fun j k => PhysicalRepresentative.charge_symm W m (v j) (v k)) i a hai.symm
    hsat hbody htriangle hsum b hbi hab.symm
  rw [(hv i b hbi.symm).2.1 hi] at he
  linarith
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ae_saturated_head_charge_cancel_of_zero_body
    (S : SelectedHighLowStructure W m) (r u : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpair : S.IsSaturatedAtomPair r u)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → S.ρ p.2 ≠ r.val →
      adjacencyKernel W p.1 p.2 = 1 →
      chargeKernel W p.1 p.2 + S.rootChargeRow r p.2 = 0 := by
  obtain ⟨P⟩ := S.exists_universal_physical_primal r hW hd hgap hN
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let E : Set (Ω × Ω) := {p | A p.1 p.2 = true}
  let good (p : Ω × Ω) : Prop := S.ρ p.1 = u.val → S.ρ p.2 ≠ r.val →
    Y p.1 p.2 + S.rootChargeRow r p.2 = 0
  have hgood : MeasurableSet {p | good p} := by
    have hsum := (PhysicalRepresentative.measurable_charge W m).add
      ((S.measurable_rootChargeRow r).comp measurable_snd)
    have heq := measurableSet_eq_fun hsum (measurable_const (a := (0 : ℝ)))
    have hm := ((S.hfibers u.val u.property).1.preimage measurable_fst).compl.union
      (((S.hfibers r.val r.property).1.preimage measurable_snd).union heq)
    convert hm using 1
    ext p
    simp only [good, Y, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
    tauto
  have hparents : ∀ n, ∀ᵐ v ∂P.laws n, ∀ a b, a ≠ b → good (v a, v b) :=
    P.ae_saturated_head_cancellation hW hd hgap hN hpair hzero
  have hae := PhysicalPrimal.ae_pair_of_all_parents P.laws
    (PhysicalPrimal.graphDemand μ E) P.feasible.2.2.2 good hgood hparents
  have hE : MeasurableSet E :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hraw := (ae_restrict_iff' hE).mp hae
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  filter_upwards [hraw, PhysicalRepresentative.charge_ae_eq W m hs,
    PhysicalRepresentative.adjacency_moment_ae_eq W m hs] with p hp hY hA hu hr hG
  have hpresent : A p.1 p.2 = true := by
    change adjacencyKernel W p.1 p.2 = (if A p.1 p.2 = true then 1 else 0) at hA
    rw [hG] at hA
    split_ifs at hA with h
    · exact h
    · norm_num at hA
  have he := hp hpresent hu hr
  change PhysicalRepresentative.charge W m p.1 p.2 + S.rootChargeRow r p.2 = 0 at he
  rwa [hY] at he
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SignedRootRepricing
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace Erdos1017.SignedRootRepricing
private theorem sum_off_diagonal {n : ℕ} (h : Fin n → ℝ) (i : Fin n) :
    (∑ j, if i = j then 0 else h j) = (∑ j, h j) - h i := by
  have heq : (∑ j, h j) = (∑ j, if i = j then h j else 0) +
      (∑ j, if i = j then 0 else h j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  simpa using (eq_sub_iff_add_eq.mpr (by simpa [add_comm] using heq.symm))
private theorem root_penalty_sum {n : ℕ} (h : Fin n → ℝ) (r : Fin n)
    (hr : h r = 0) :
    (∑ i, ∑ j, if i = j then 0 else
      (-h i - h j + (if i = r then 2 * h j else 0) +
        (if j = r then 2 * h i else 0))) / 2 =
      (3 - (n : ℝ)) * ∑ i, h i := by
  have hsplit (i j : Fin n) :
      (if i = j then 0 else
        (-h i - h j + (if i = r then 2 * h j else 0) +
          (if j = r then 2 * h i else 0))) =
      -(if j = i then 0 else h i) - (if i = j then 0 else h j) +
        (if i = r then 2 * h j else 0) + (if j = r then 2 * h i else 0) := by
    by_cases hij : i = j
    · subst j
      by_cases hir : i = r
      · subst i
        simp [hr]
      · simp [hir]
    · simp [hij, Ne.symm hij]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  have hc (i : Fin n) : (∑ j, if j = i then 0 else h i) = ((n : ℝ) - 1) * h i := by
    simpa [eq_comm, sub_mul] using sum_off_diagonal (fun _ => h i) i
  simp_rw [hc, sum_off_diagonal]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring_nf
  simp
  ring
def increment {Ω : Type*} (I N : Set Ω) (h : Ω → ℝ) (x y : Ω) : ℝ := by
  classical
  exact (if x ∈ I then h y else 0) + (if y ∈ I then h x else 0) -
    if x ∈ N ∧ y ∈ N then h x + h y else 0
def charge {Ω : Type*} (G : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (I N : Set Ω) (h : Ω → ℝ) (x y : Ω) : ℝ :=
  if G x y = true then Y x y + increment I N h x y else 0
theorem increment_symm {Ω : Type*} (I N : Set Ω) (h : Ω → ℝ) (x y : Ω) :
    increment I N h x y = increment I N h y x := by
  by_cases hx : x ∈ N <;> by_cases hy : y ∈ N <;>
    simp only [increment, hx, hy, and_self, false_and, and_false,
      ↓reduceIte] <;> ring
theorem charge_symm {Ω : Type*} (G : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hG : ∀ x y, G x y = G y x) (hY : ∀ x y, Y x y = Y y x)
    (I N : Set Ω) (h : Ω → ℝ) (x y : Ω) :
    charge G Y I N h x y = charge G Y I N h y x := by
  simp only [charge, hG x y, hY x y, increment_symm I N h x y]
theorem charge_zero_of_nonedge {Ω : Type*} (G : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (I N : Set Ω) (h : Ω → ℝ) {x y : Ω} (hxy : G x y = false) :
    charge G Y I N h x y = 0 := by
  simp [charge, hxy]
theorem norm_increment_le {Ω : Type*} (I N : Set Ω) (h : Ω → ℝ)
    (H : ℝ) (hH : 0 ≤ H) (hh : ∀ x, ‖h x‖ ≤ H) (x y : Ω) :
    ‖increment I N h x y‖ ≤ 4 * H := by
  classical
  have ha : ‖if x ∈ I then h y else 0‖ ≤ H := by split_ifs <;> simp_all
  have hb : ‖if y ∈ I then h x else 0‖ ≤ H := by split_ifs <;> simp_all
  have hc : ‖if x ∈ N ∧ y ∈ N then h x + h y else 0‖ ≤ 2 * H := by
    split_ifs
    · exact (norm_add_le _ _).trans (by linarith [hh x, hh y])
    · simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH)
  have hs := norm_sub_le ((if x ∈ I then h y else 0) + (if y ∈ I then h x else 0))
    (if x ∈ N ∧ y ∈ N then h x + h y else 0)
  have hab := norm_add_le (if x ∈ I then h y else 0) (if y ∈ I then h x else 0)
  change ‖_ - _‖ ≤ _
  linarith
theorem norm_charge_le {Ω : Type*} (G : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (I N : Set Ω) (h : Ω → ℝ) (B H : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hY : ∀ x y, ‖Y x y‖ ≤ B) (hh : ∀ x, ‖h x‖ ≤ H) (x y : Ω) :
    ‖charge G Y I N h x y‖ ≤ B + 4 * H := by
  unfold charge
  split_ifs
  · exact (norm_add_le _ _).trans (by linarith [hY x y, norm_increment_le I N h H hH hh x y])
  · simpa using (add_nonneg hB (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hH))
theorem tupleCharge_eq_of_root {Ω : Type*} {n : ℕ}
    (G : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I N : Set Ω) (h : Ω → ℝ)
    (v : Fin n → Ω) (hv : FiniteArity.TupleClique G v) (r : Fin n)
    (hI : ∀ i, v i ∈ I ↔ i = r) (hN : ∀ i, v i ∈ N ↔ i ≠ r)
    (hr : h (v r) = 0) :
    FiniteArity.tupleCharge (charge G Y I N h) v =
      FiniteArity.tupleCharge Y v + (3 - (n : ℝ)) * ∑ i, h (v i) := by
  have hp (i j : Fin n) :
      (if i = j then 0 else charge G Y I N h (v i) (v j)) =
      (if i = j then 0 else Y (v i) (v j)) +
      (if i = j then 0 else
        (-h (v i) - h (v j) + (if i = r then 2 * h (v j) else 0) +
          (if j = r then 2 * h (v i) else 0))) := by
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hij, charge,
        ite_eq_left (hv i j hij)]
      simp only [increment, hI, hN]
      by_cases hi : i = r
      · subst i
        have hj : j ≠ r := Ne.symm hij
        simp [hj, hr]
        ring
      · by_cases hj : j = r
        · subst j
          simp [hi, hr]
          ring
        · simp [hi, hj]
          ring
  unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
  simp_rw [hp, Finset.sum_add_distrib]
  rw [add_div, root_penalty_sum (fun i => h (v i)) r hr]
private theorem tupleCharge_mono {Ω : Type*} {n : ℕ} (Y Z : Ω → Ω → ℝ)
    (v : Fin n → Ω) (hYZ : ∀ i j, i ≠ j → Y (v i) (v j) ≤ Z (v i) (v j)) :
    FiniteArity.tupleCharge Y v ≤ FiniteArity.tupleCharge Z v := by
  unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · simp [hij]
  · simpa only [ite_eq_right hij] using hYZ i j hij
private theorem charge_le_one {Ω : Type*} (G : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hYsym : ∀ x y, Y x y = Y y x) (hY : ∀ x y, Y x y ≤ 1)
    (I N : Set Ω) (hdisjoint : Disjoint I N)
    (hrow : ∀ x ∈ I, ∀ y, G x y = true ↔ y ∈ N)
    (h : Ω → ℝ) (hpos : ∀ x, 0 ≤ h x)
    (hcap : ∀ x ∈ I, ∀ y ∈ N, Y x y + h y ≤ 1)
    {x y : Ω} (hxy : G x y = true) (hyx : G y x = true) :
    charge G Y I N h x y ≤ 1 := by
  classical
  rw [charge, ite_eq_left hxy]
  by_cases hx : x ∈ I
  · have hyN : y ∈ N := (hrow x hx y).mp hxy
    have hxN : x ∉ N := fun h => Set.disjoint_left.mp hdisjoint hx h
    have hyI : y ∉ I := fun h => Set.disjoint_left.mp hdisjoint h hyN
    simpa [increment, hx, hxN, hyI] using hcap x hx y hyN
  · by_cases hy : y ∈ I
    · have hxN : x ∈ N := (hrow y hy x).mp hyx
      have hyN : y ∉ N := fun h => Set.disjoint_left.mp hdisjoint hy h
      simpa [increment, hx, hy, hyN, hYsym x y] using hcap y hy x hxN
    · have hi : increment I N h x y ≤ 0 := by
        simp only [increment, hx, hy, ↓reduceIte, zero_add, zero_sub]
        split_ifs
        · linarith [hpos x, hpos y]
        · norm_num
      linarith [hY x y]
theorem tupleCharge_le_one {Ω : Type*} {n : ℕ}
    (G : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hYsym : ∀ x y, Y x y = Y y x) (hY : ∀ x y, Y x y ≤ 1)
    (I N : Set Ω) (hdisjoint : Disjoint I N)
    (hrow : ∀ x ∈ I, ∀ y, G x y = true ↔ y ∈ N)
    (h : Ω → ℝ) (hpos : ∀ x, 0 ≤ h x) (hzero : ∀ x ∉ N, h x = 0)
    (hcap : ∀ x ∈ I, ∀ y ∈ N, Y x y + h y ≤ 1)
    (v : Fin n → Ω) (hv : FiniteArity.TupleClique G v)
    (hold : FiniteArity.tupleCharge Y v ≤ 1) :
    FiniteArity.tupleCharge (charge G Y I N h) v ≤ 1 := by
  classical
  by_cases hn : n ≤ 1
  · rw [FiniteArity.tupleCharge_small hn]
    norm_num
  by_cases htwo : n = 2
  · subst n
    have hp := charge_le_one G Y hYsym hY I N hdisjoint hrow h hpos hcap
      (hv 0 1 (by decide)) (hv 1 0 (by decide))
    have hq := charge_le_one G Y hYsym hY I N hdisjoint hrow h hpos hcap
      (hv 1 0 (by decide)) (hv 0 1 (by decide))
    simp only [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
      Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_ne_zero, Fin.zero_ne_one, ↓reduceIte,
      Fin.sum_univ_zero, add_zero, zero_add]
    linarith
  have hthree : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  by_cases hroot : ∃ r, v r ∈ I
  · obtain ⟨r, hr⟩ := hroot
    have hNroot : v r ∉ N := fun h => Set.disjoint_left.mp hdisjoint hr h
    have hNi : ∀ i, v i ∈ N ↔ i ≠ r := by
      intro i
      constructor
      · intro hi hir
        subst i
        exact hNroot hi
      · intro hir
        exact (hrow (v r) hr (v i)).mp (hv r i hir.symm)
    have hIi : ∀ i, v i ∈ I ↔ i = r := by
      intro i
      constructor
      · intro hi
        by_contra hir
        exact Set.disjoint_left.mp hdisjoint hi ((hNi i).mpr hir)
      · rintro rfl
        exact hr
    rw [tupleCharge_eq_of_root G Y I N h v hv r hIi hNi (hzero _ hNroot)]
    have hs : 0 ≤ ∑ i, h (v i) := Finset.sum_nonneg (fun i _ => hpos (v i))
    have hc : (3 - (n : ℝ)) * ∑ i, h (v i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hs
    linarith
  · push Not at hroot
    apply (tupleCharge_mono (charge G Y I N h) Y v ?_).trans hold
    intro i j hij
    rw [charge, ite_eq_left (hv i j hij)]
    have hi : increment I N h (v i) (v j) ≤ 0 := by
      simp only [increment, hroot i, hroot j, ↓reduceIte, zero_add, zero_sub]
      split_ifs
      · linarith [hpos (v i), hpos (v j)]
      · norm_num
    linarith
theorem tupleCharge_le_one_of_pairwise {Ω : Type*} {n : ℕ}
    (G : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (I N : Set Ω) (hdisjoint : Disjoint I N)
    (h : Ω → ℝ) (hpos : ∀ x, 0 ≤ h x) (hzero : ∀ x ∉ N, h x = 0)
    (v : Fin n → Ω) (hv : FiniteArity.TupleClique G v)
    (hYsym : ∀ i j, i ≠ j → Y (v i) (v j) = Y (v j) (v i))
    (hY : ∀ i j, i ≠ j → Y (v i) (v j) ≤ 1)
    (hrow : ∀ i j, i ≠ j → v i ∈ I → v j ∈ N)
    (hcap : ∀ i j, i ≠ j → v i ∈ I → Y (v i) (v j) + h (v j) ≤ 1)
    (hold : FiniteArity.tupleCharge Y v ≤ 1) :
    FiniteArity.tupleCharge (charge G Y I N h) v ≤ 1 := by
  classical
  let A : Fin n → Fin n → Bool := fun i j => if i = j then false else G (v i) (v j)
  let Z : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else Y (v i) (v j)
  let R : Set (Fin n) := {i | v i ∈ I}
  let S : Set (Fin n) := {i | v i ∈ N}
  let g : Fin n → ℝ := fun i => h (v i)
  have hRS : Disjoint R S := Set.disjoint_left.mpr (fun i hi hN =>
    Set.disjoint_left.mp hdisjoint hi hN)
  have hZsym : ∀ i j, Z i j = Z j i := by
    intro i j
    by_cases hij : i = j
    · simp [Z, hij]
    · simp only [Z, hij, Ne.symm hij, ↓reduceIte]
      exact hYsym i j hij
  have hZ : ∀ i j, Z i j ≤ 1 := by
    intro i j
    by_cases hij : i = j
    · simp [Z, hij]
    · simpa [Z, hij] using hY i j hij
  have hArow : ∀ i ∈ R, ∀ j, A i j = true ↔ j ∈ S := by
    intro i hi j
    by_cases hij : i = j
    · have hj : j ∉ S := fun hj => Set.disjoint_left.mp hRS (hij ▸ hi) hj
      simp [A, hij, hj]
    · have hj : j ∈ S := hrow i j hij hi
      simp [A, hij, hv i j hij, hj]
  have hZcap : ∀ i ∈ R, ∀ j ∈ S, Z i j + g j ≤ 1 := by
    intro i hi j hj
    have hij : i ≠ j := by
      rintro rfl
      exact Set.disjoint_left.mp hRS hi hj
    simpa [Z, g, hij] using hcap i j hij hi
  have hAid : FiniteArity.TupleClique A id := by
    intro i j hij
    simp [A, hij, hv i j hij]
  have hZold : FiniteArity.tupleCharge Z id = FiniteArity.tupleCharge Y v := by
    unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j <;> simp [Z, hij]
  have hnew : FiniteArity.tupleCharge (charge A Z R S g) id =
      FiniteArity.tupleCharge (charge G Y I N h) v := by
    unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp [charge, A, Z, R, S, g, increment, hij, hv i j hij]
  rw [← hnew]
  exact tupleCharge_le_one A Z hZsym hZ R S hRS hArow g (fun i => hpos (v i))
    (fun i hi => hzero (v i) hi) hZcap id hAid (hZold ▸ hold)
section PhysicalTests
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem measurable_increment (I N : Set Ω) (hI : MeasurableSet I) (hN : MeasurableSet N)
    (h : Ω → ℝ) (hh : Measurable h) : Measurable (Function.uncurry (increment I N h)) :=
  ((Measurable.ite (hI.preimage measurable_fst) (hh.comp measurable_snd) measurable_const).add
    (Measurable.ite (hI.preimage measurable_snd) (hh.comp measurable_fst) measurable_const)).sub
    (Measurable.ite ((hN.preimage measurable_fst).inter (hN.preimage measurable_snd))
      ((hh.comp measurable_fst).add (hh.comp measurable_snd)) measurable_const)
omit [IsProbabilityMeasure μ] in
theorem measurable_charge (G : Ω → Ω → Bool) (hG : Measurable (Function.uncurry G))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (I N : Set Ω) (hI : MeasurableSet I) (hN : MeasurableSet N)
    (h : Ω → ℝ) (hh : Measurable h) :
    Measurable (Function.uncurry (charge G Y I N h)) :=
  Measurable.ite (hG (measurableSet_singleton true))
    (hY.add (measurable_increment I N hI hN h hh)) measurable_const
theorem integrable_charge (G : Ω → Ω → Bool) (hG : Measurable (Function.uncurry G))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (I N : Set Ω) (hI : MeasurableSet I) (hN : MeasurableSet N)
    (h : Ω → ℝ) (hh : Measurable h) (B H : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hYbound : ∀ x y, ‖Y x y‖ ≤ B) (hhbound : ∀ x, ‖h x‖ ≤ H) :
    Integrable (Function.uncurry (charge G Y I N h)) (μ.prod μ) :=
  Integrable.of_bound (measurable_charge G hG Y hY I N hI hN h hh).aestronglyMeasurable
    (B + 4 * H) (Eventually.of_forall (fun p => norm_charge_le G Y I N h B H hB hH
      hYbound hhbound p.1 p.2))
theorem feasibleOrder (G : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (I N : Set Ω) (hdisjoint : Disjoint I N)
    (h : Ω → ℝ) (hpos : ∀ x, 0 ≤ h x) (hzero : ∀ x ∉ N, h x = 0)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hY : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 ≤ 1)
    (hrow : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → G p.1 p.2 = true → p.2 ∈ N)
    (hcap : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ I → G p.1 p.2 = true → Y p.1 p.2 + h p.2 ≤ 1)
    (n : ℕ) (hold : FiniteArity.FeasibleOrder μ G Y n) :
    FiniteArity.FeasibleOrder μ G (charge G Y I N h) n := by
  have hpair : ∀ᵐ p ∂μ.prod μ,
      Y p.1 p.2 = Y p.2 p.1 ∧ Y p.1 p.2 ≤ 1 ∧
        (p.1 ∈ I → G p.1 p.2 = true → p.2 ∈ N) ∧
        (p.1 ∈ I → G p.1 p.2 = true → Y p.1 p.2 + h p.2 ≤ 1) := by
    filter_upwards [hYsym, hY, hrow, hcap] with p hs hy hr hc
    exact ⟨hs, hy, hr, hc⟩
  filter_upwards [hold, FiniteArity.ae_all_pairs μ n _ hpair] with v hv hp hc
  apply tupleCharge_le_one_of_pairwise G Y I N hdisjoint h hpos hzero v hc
    (fun i j hij => (hp i j hij).1)
    (fun i j hij => (hp i j hij).2.1)
    (fun i j hij hi => (hp i j hij).2.2.1 hi (hc i j hij))
    (fun i j hij hi => (hp i j hij).2.2.2 hi (hc i j hij))
  exact hv hc
end PhysicalTests
end Erdos1017.SignedRootRepricing
end
end
-- SignedRootRepricingIntegrals
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.SignedRootRepricing
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def edgeWeight (G : Ω → Ω → Bool) (x y : Ω) : ℝ :=
  if G x y = true then 1 else 0
private theorem measurable_edgeWeight (G : Ω → Ω → Bool)
    (hG : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (edgeWeight G)) := by
  exact Measurable.ite (hG (measurableSet_singleton true)) measurable_const measurable_const
private theorem integrable_h (h : Ω → ℝ) (hh : Measurable h) (H : ℝ)
    (hhbound : ∀ x, ‖h x‖ ≤ H) : Integrable h μ :=
  Integrable.of_bound hh.aestronglyMeasurable H (Eventually.of_forall hhbound)
private theorem integrable_root (G : Ω → Ω → Bool)
    (hG : Measurable (Function.uncurry G))
    (I : Set Ω) (hI : MeasurableSet I) (h : Ω → ℝ)
    (hh : Measurable h) (H : ℝ) (hH : 0 ≤ H)
    (hhbound : ∀ x, ‖h x‖ ≤ H) :
    Integrable (fun p : Ω × Ω =>
      edgeWeight G p.1 p.2 * (if p.1 ∈ I then h p.2 else 0)) (μ.prod μ) := by
  classical
  have hm : Measurable (fun p : Ω × Ω =>
      edgeWeight G p.1 p.2 * (if p.1 ∈ I then h p.2 else 0)) :=
    (measurable_edgeWeight G hG).mul
      (Measurable.ite (hI.preimage measurable_fst) (hh.comp measurable_snd) measurable_const)
  apply Integrable.of_bound hm.aestronglyMeasurable H
  refine Eventually.of_forall (fun p => ?_)
  by_cases hp : p.1 ∈ I <;> by_cases he : G p.1 p.2 = true
  · simpa [edgeWeight, hp, he] using hhbound p.2
  · simp [edgeWeight, hp, he, hH]
  · simp [hp, hH]
  · simp [hp, hH]
private theorem integral_root (G : Ω → Ω → Bool)
    (I N : Set Ω) (hI : MeasurableSet I) (h : Ω → ℝ)
    (hsupport : ∀ x ∉ N, h x = 0)
    (hrow : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → (G p.1 p.2 = true ↔ p.2 ∈ N)) :
    (∫ p : Ω × Ω, edgeWeight G p.1 p.2 *
      (if p.1 ∈ I then h p.2 else 0) ∂μ.prod μ) = μ.real I * ∫ x, h x ∂μ := by
  classical
  have heq : (fun p : Ω × Ω => edgeWeight G p.1 p.2 *
      (if p.1 ∈ I then h p.2 else 0)) =ᵐ[μ.prod μ]
      (fun p => (if p.1 ∈ I then (1 : ℝ) else 0) * h p.2) := by
    filter_upwards [hrow] with p hp
    by_cases hi : p.1 ∈ I
    · by_cases hn : p.2 ∈ N
      · simp [edgeWeight, hi, (hp hi).mpr hn]
      · simp [edgeWeight, hi, hsupport p.2 hn]
    · simp [hi]
  rw [integral_congr_ae heq]
  calc
    _ = (∫ x, if x ∈ I then (1 : ℝ) else 0 ∂μ) * ∫ x, h x ∂μ := by
      simpa using (integral_prod_mul (μ := μ) (ν := μ)
        (fun x : Ω => if x ∈ I then (1 : ℝ) else 0) h)
    _ = _ := by
      change (∫ x, I.indicator (fun _ => (1 : ℝ)) x ∂μ) * _ = _
      rw [integral_indicator hI, setIntegral_const]
      simp
private theorem integrable_penalty (G : Ω → Ω → Bool)
    (hG : Measurable (Function.uncurry G))
    (N : Set Ω) (hN : MeasurableSet N) (h : Ω → ℝ)
    (hh : Measurable h) (H : ℝ) (hH : 0 ≤ H)
    (hhbound : ∀ x, ‖h x‖ ≤ H) :
    Integrable (fun p : Ω × Ω => edgeWeight G p.1 p.2 *
      (if p.1 ∈ N ∧ p.2 ∈ N then h p.1 + h p.2 else 0)) (μ.prod μ) := by
  classical
  have hm : Measurable (fun p : Ω × Ω => edgeWeight G p.1 p.2 *
      (if p.1 ∈ N ∧ p.2 ∈ N then h p.1 + h p.2 else 0)) :=
    (measurable_edgeWeight G hG).mul
      (Measurable.ite ((hN.preimage measurable_fst).inter (hN.preimage measurable_snd))
        ((hh.comp measurable_fst).add (hh.comp measurable_snd)) measurable_const)
  apply Integrable.of_bound hm.aestronglyMeasurable (2 * H)
  refine Eventually.of_forall (fun p => ?_)
  by_cases hn : p.1 ∈ N ∧ p.2 ∈ N
  · by_cases he : G p.1 p.2 = true
    · simpa [edgeWeight, hn, he] using
        (norm_add_le (h p.1) (h p.2)).trans (by linarith [hhbound p.1, hhbound p.2])
    · simp [edgeWeight, hn, he, hH]
  · simp [hn, hH]
private theorem integrable_penalty_left (G : Ω → Ω → Bool)
    (hG : Measurable (Function.uncurry G))
    (N : Set Ω) (hN : MeasurableSet N) (h : Ω → ℝ)
    (hh : Measurable h) (H : ℝ) (hH : 0 ≤ H)
    (hhbound : ∀ x, ‖h x‖ ≤ H) :
    Integrable (fun p : Ω × Ω => edgeWeight G p.1 p.2 *
      (if p.1 ∈ N ∧ p.2 ∈ N then h p.1 else 0)) (μ.prod μ) := by
  classical
  have hm : Measurable (fun p : Ω × Ω => edgeWeight G p.1 p.2 *
      (if p.1 ∈ N ∧ p.2 ∈ N then h p.1 else 0)) :=
    (measurable_edgeWeight G hG).mul
      (Measurable.ite ((hN.preimage measurable_fst).inter (hN.preimage measurable_snd))
        (hh.comp measurable_fst) measurable_const)
  apply Integrable.of_bound hm.aestronglyMeasurable H
  refine Eventually.of_forall (fun p => ?_)
  by_cases hn : p.1 ∈ N ∧ p.2 ∈ N <;> by_cases he : G p.1 p.2 = true
  · simpa [edgeWeight, hn, he] using hhbound p.1
  · simp [edgeWeight, hn, he, hH]
  · simp [hn, hH]
  · simp [hn, hH]
private theorem integral_penalty_left (G : Ω → Ω → Bool)
    (hG : Measurable (Function.uncurry G))
    (N : Set Ω) (hN : MeasurableSet N) (h : Ω → ℝ)
    (hh : Measurable h) (H : ℝ) (hH : 0 ≤ H)
    (hhbound : ∀ x, ‖h x‖ ≤ H) (hsupport : ∀ x ∉ N, h x = 0) :
    (∫ p : Ω × Ω, edgeWeight G p.1 p.2 *
      (if p.1 ∈ N ∧ p.2 ∈ N then h p.1 else 0) ∂μ.prod μ) =
      ∫ x, h x * (∫ y in N, edgeWeight G x y ∂μ) ∂μ := by
  classical
  rw [integral_prod _ (integrable_penalty_left G hG N hN h hh H hH hhbound)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    change (∫ y, edgeWeight G x y *
      (if x ∈ N ∧ y ∈ N then h x else 0) ∂μ) =
      h x * (∫ y in N, edgeWeight G x y ∂μ)
    by_cases hx : x ∈ N
    · have heq : (fun y => edgeWeight G x y *
          (if x ∈ N ∧ y ∈ N then h x else 0)) =
          (fun y => h x * N.indicator (edgeWeight G x) y) := by
        funext y
        by_cases hy : y ∈ N <;> simp [hx, hy, Set.indicator, mul_comm]
      rw [heq, integral_const_mul, integral_indicator hN]
    · simp [hx, hsupport x hx])
private theorem integral_root_right (G : Ω → Ω → Bool)
    (hGsym : ∀ x y, G x y = G y x)
    (I N : Set Ω) (hI : MeasurableSet I) (h : Ω → ℝ)
    (hsupport : ∀ x ∉ N, h x = 0)
    (hrow : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → (G p.1 p.2 = true ↔ p.2 ∈ N)) :
    (∫ p : Ω × Ω, edgeWeight G p.1 p.2 *
      (if p.2 ∈ I then h p.1 else 0) ∂μ.prod μ) = μ.real I * ∫ x, h x ∂μ := by
  classical
  calc
    _ = ∫ p : Ω × Ω, (fun q : Ω × Ω => edgeWeight G q.1 q.2 *
        (if q.1 ∈ I then h q.2 else 0)) p.swap ∂μ.prod μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun p => by simp [edgeWeight, hGsym p.1 p.2])
    _ = ∫ p : Ω × Ω, edgeWeight G p.1 p.2 *
        (if p.1 ∈ I then h p.2 else 0) ∂μ.prod μ := by
      simpa using (integral_prod_swap (μ := μ) (ν := μ)
        (fun q : Ω × Ω => edgeWeight G q.1 q.2 *
          (if q.1 ∈ I then h q.2 else 0)))
    _ = _ := integral_root G I N hI h hsupport hrow
private theorem integral_penalty_right (G : Ω → Ω → Bool)
    (hGsym : ∀ x y, G x y = G y x)
    (hG : Measurable (Function.uncurry G))
    (N : Set Ω) (hN : MeasurableSet N) (h : Ω → ℝ)
    (hh : Measurable h) (H : ℝ) (hH : 0 ≤ H)
    (hhbound : ∀ x, ‖h x‖ ≤ H) (hsupport : ∀ x ∉ N, h x = 0) :
    (∫ p : Ω × Ω, edgeWeight G p.1 p.2 *
      (if p.1 ∈ N ∧ p.2 ∈ N then h p.2 else 0) ∂μ.prod μ) =
      ∫ x, h x * (∫ y in N, edgeWeight G x y ∂μ) ∂μ := by
  classical
  calc
    _ = ∫ p : Ω × Ω, (fun q : Ω × Ω => edgeWeight G q.1 q.2 *
        (if q.1 ∈ N ∧ q.2 ∈ N then h q.1 else 0)) p.swap ∂μ.prod μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun p => by simp [edgeWeight, hGsym p.1 p.2,
        and_comm])
    _ = ∫ p : Ω × Ω, edgeWeight G p.1 p.2 *
        (if p.1 ∈ N ∧ p.2 ∈ N then h p.1 else 0) ∂μ.prod μ := by
      simpa using (integral_prod_swap (μ := μ) (ν := μ)
        (fun q : Ω × Ω => edgeWeight G q.1 q.2 *
          (if q.1 ∈ N ∧ q.2 ∈ N then h q.1 else 0)))
    _ = _ := integral_penalty_left G hG N hN h hh H hH hhbound hsupport
private theorem integrable_penalty_right (G : Ω → Ω → Bool)
    (hGsym : ∀ x y, G x y = G y x)
    (hG : Measurable (Function.uncurry G))
    (N : Set Ω) (hN : MeasurableSet N) (h : Ω → ℝ)
    (hh : Measurable h) (H : ℝ) (hH : 0 ≤ H)
    (hhbound : ∀ x, ‖h x‖ ≤ H) :
    Integrable (fun p : Ω × Ω => edgeWeight G p.1 p.2 *
      (if p.1 ∈ N ∧ p.2 ∈ N then h p.2 else 0)) (μ.prod μ) := by
  classical
  have hs := (integrable_penalty_left (μ := μ) G hG N hN h hh H hH hhbound).swap
  convert hs using 1
  funext p
  simp [edgeWeight, hGsym p.1 p.2, and_comm]
private theorem integral_penalty (G : Ω → Ω → Bool)
    (hGsym : ∀ x y, G x y = G y x)
    (hG : Measurable (Function.uncurry G))
    (N : Set Ω) (hN : MeasurableSet N) (h : Ω → ℝ)
    (hh : Measurable h) (H : ℝ) (hH : 0 ≤ H)
    (hhbound : ∀ x, ‖h x‖ ≤ H) (hsupport : ∀ x ∉ N, h x = 0) :
    (∫ p : Ω × Ω, edgeWeight G p.1 p.2 *
      (if p.1 ∈ N ∧ p.2 ∈ N then h p.1 + h p.2 else 0) ∂μ.prod μ) =
      2 * ∫ x, h x * (∫ y in N, edgeWeight G x y ∂μ) ∂μ := by
  classical
  have heq : (fun p : Ω × Ω => edgeWeight G p.1 p.2 *
      (if p.1 ∈ N ∧ p.2 ∈ N then h p.1 + h p.2 else 0)) =
      (fun p => edgeWeight G p.1 p.2 *
        (if p.1 ∈ N ∧ p.2 ∈ N then h p.1 else 0) +
        edgeWeight G p.1 p.2 *
        (if p.1 ∈ N ∧ p.2 ∈ N then h p.2 else 0)) := by
    funext p
    by_cases hn : p.1 ∈ N ∧ p.2 ∈ N <;> simp [hn, mul_add]
  rw [heq, integral_add (integrable_penalty_left G hG N hN h hh H hH hhbound)
    (integrable_penalty_right G hGsym hG N hN h hh H hH hhbound),
    integral_penalty_left G hG N hN h hh H hH hhbound hsupport,
    integral_penalty_right G hGsym hG N hN h hh H hH hhbound hsupport]
  ring
theorem physicalObjective_charge_eq (G : Ω → Ω → Bool)
    (hGsym : ∀ x y, G x y = G y x)
    (hG : Measurable (Function.uncurry G))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (B : ℝ) (hYbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hYzero : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = false → Y p.1 p.2 = 0)
    (I N : Set Ω) (hI : MeasurableSet I) (hN : MeasurableSet N)
    (hrow : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → (G p.1 p.2 = true ↔ p.2 ∈ N))
    (h : Ω → ℝ) (hh : Measurable h) (H : ℝ) (hH : 0 ≤ H)
    (hhbound : ∀ x, ‖h x‖ ≤ H) (hsupport : ∀ x ∉ N, h x = 0) :
    FiniteCappedSamplingCost.physicalObjective μ (charge G Y I N h) =
      FiniteCappedSamplingCost.physicalObjective μ Y +
        ∫ x, h x * (μ.real I - ∫ z in N, edgeWeight G x z ∂μ) ∂μ := by
  classical
  have hYint : Integrable (Function.uncurry Y) (μ.prod μ) :=
    Integrable.of_bound hY.aestronglyMeasurable B
      (Eventually.of_forall (fun p => hYbound p.1 p.2))
  have hleft := integrable_root (μ := μ) G hG I hI h hh H hH hhbound
  have hright : Integrable (fun p : Ω × Ω => edgeWeight G p.1 p.2 *
      (if p.2 ∈ I then h p.1 else 0)) (μ.prod μ) := by
    have hs := hleft.swap
    convert hs using 1
    funext p
    simp [edgeWeight, hGsym p.1 p.2]
  have hpen := integrable_penalty (μ := μ) G hG N hN h hh H hH hhbound
  have hpenleft := integrable_penalty_left (μ := μ) G hG N hN h hh H hH hhbound
  have hdegree : Integrable (fun x => h x * (∫ z in N, edgeWeight G x z ∂μ)) μ := by
    apply hpenleft.integral_prod_left.congr
    exact Eventually.of_forall (fun x => by
      change (∫ z, edgeWeight G x z *
        (if x ∈ N ∧ z ∈ N then h x else 0) ∂μ) =
        h x * (∫ z in N, edgeWeight G x z ∂μ)
      by_cases hx : x ∈ N
      · have heq : (fun z => edgeWeight G x z *
            (if x ∈ N ∧ z ∈ N then h x else 0)) =
            (fun z => h x * N.indicator (edgeWeight G x) z) := by
          funext z
          by_cases hz : z ∈ N <;> simp [hx, hz, Set.indicator, mul_comm]
        rw [heq, integral_const_mul, integral_indicator hN]
      · simp [hx, hsupport x hx])
  have hconst : Integrable (fun x => h x * μ.real I) μ :=
    (integrable_h h hh H hhbound).mul_const _
  have hgain : (∫ x, h x * (μ.real I - ∫ z in N, edgeWeight G x z ∂μ) ∂μ) =
      μ.real I * (∫ x, h x ∂μ) -
        ∫ x, h x * (∫ z in N, edgeWeight G x z ∂μ) ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub hconst hdegree, integral_mul_const, mul_comm]
  have heq : (Function.uncurry (charge G Y I N h)) =ᵐ[μ.prod μ]
      (fun p : Ω × Ω => Y p.1 p.2 +
        (edgeWeight G p.1 p.2 * (if p.1 ∈ I then h p.2 else 0) +
          edgeWeight G p.1 p.2 * (if p.2 ∈ I then h p.1 else 0) -
          edgeWeight G p.1 p.2 *
            (if p.1 ∈ N ∧ p.2 ∈ N then h p.1 + h p.2 else 0))) := by
    filter_upwards [hYzero] with p hp
    change charge G Y I N h p.1 p.2 = _
    cases hv : G p.1 p.2 with
    | false => simp [charge, edgeWeight, hv, hp hv]
    | true => simp [charge, edgeWeight, increment, hv]
  unfold FiniteCappedSamplingCost.physicalObjective
  change (∫ p : Ω × Ω, (Function.uncurry (charge G Y I N h)) p ∂μ.prod μ) / 2 = _
  rw [integral_congr_ae heq]
  change (∫ p : Ω × Ω,
      ((Function.uncurry Y) +
        ((fun p : Ω × Ω => edgeWeight G p.1 p.2 *
            (if p.1 ∈ I then h p.2 else 0)) +
          (fun p : Ω × Ω => edgeWeight G p.1 p.2 *
            (if p.2 ∈ I then h p.1 else 0)) -
          (fun p : Ω × Ω => edgeWeight G p.1 p.2 *
            (if p.1 ∈ N ∧ p.2 ∈ N then h p.1 + h p.2 else 0)))) p ∂μ.prod μ) / 2 = _
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [integral_add, integral_sub, integral_add,
    integral_root G I N hI h hsupport hrow,
    integral_root_right G hGsym I N hI h hsupport hrow,
    integral_penalty G hGsym hG N hN h hh H hH hhbound hsupport,
    hgain]
  all_goals first
    | exact hYint
    | exact hleft
    | exact hright
    | exact hpen
    | exact hleft.add hright
    | exact (hleft.add hright).sub hpen
    | (simp only [Function.uncurry]; ring)
theorem integral_gain_le_zero_of_full_optimum (G : Ω → Ω → Bool)
    (hGsym : ∀ x y, G x y = G y x)
    (hG : Measurable (Function.uncurry G))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (B : ℝ) (hB : 0 ≤ B) (hYbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hYle : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 ≤ 1)
    (hYzero : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ G Y n)
    (hopt : FiniteCappedSamplingCost.physicalObjective μ Y =
      FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity μ G))
    (I N : Set Ω) (hI : MeasurableSet I) (hN : MeasurableSet N)
    (hdisjoint : Disjoint I N)
    (hrow : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → (G p.1 p.2 = true ↔ p.2 ∈ N))
    (h : Ω → ℝ) (hh : Measurable h) (hpos : ∀ x, 0 ≤ h x)
    (hcap : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ I → G p.1 p.2 = true → Y p.1 p.2 + h p.2 ≤ 1)
    (H : ℝ) (hH : 0 ≤ H) (hhbound : ∀ x, ‖h x‖ ≤ H)
    (hsupport : ∀ x ∉ N, h x = 0) :
    (∫ x, h x * (μ.real I - ∫ z in N, edgeWeight G x z ∂μ) ∂μ) ≤ 0 := by
  have hnewSym : ∀ᵐ p ∂μ.prod μ,
      charge G Y I N h p.1 p.2 = charge G Y I N h p.2 p.1 := by
    filter_upwards [hYsym] with p hp
    simp [charge, hGsym p.1 p.2, hp, increment_symm]
  have hnewZero : ∀ᵐ p ∂μ.prod μ,
      G p.1 p.2 = false → charge G Y I N h p.1 p.2 = 0 :=
    Eventually.of_forall (fun p hp => charge_zero_of_nonedge G Y I N h hp)
  have hrowOne : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ I → G p.1 p.2 = true → p.2 ∈ N := by
    filter_upwards [hrow] with p hp hi he
    exact (hp hi).mp he
  have hnewFull : ∀ n, FiniteArity.FeasibleOrder μ G (charge G Y I N h) n := by
    intro n
    exact feasibleOrder G Y I N hdisjoint h hpos hsupport hYsym hYle hrowOne hcap n
      (hfull n)
  have hbound := FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
    G hGsym hG (charge G Y I N h)
    (measurable_charge G hG Y hY I N hI hN h hh) (B + 4 * H)
    (fun p => norm_charge_le G Y I N h B H hB hH hYbound hhbound p.1 p.2)
    hnewSym hnewZero hnewFull
  rw [physicalObjective_charge_eq G hGsym hG Y hY B hYbound hYzero I N
    hI hN hrow h hh H hH hhbound hsupport, hopt] at hbound
  linarith
end Erdos1017.SignedRootRepricing
end
end
-- SelectedRootRepricing
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def rootInternalDegree (S : SelectedHighLowStructure W m) (r : S.I) (x : Ω) : ℝ :=
  ∫ z in S.rootNeighborhood r,
    SignedRootRepricing.edgeWeight (PhysicalRepresentative.adjacency W m) x z ∂μ
omit [IsProbabilityMeasure μ] in
private theorem measurable_rootEdgeWeight :
    Measurable (Function.uncurry
      (SignedRootRepricing.edgeWeight (PhysicalRepresentative.adjacency W m))) :=
  Measurable.ite ((PhysicalRepresentative.measurable_adjacency W m)
    (measurableSet_singleton true)) measurable_const measurable_const
theorem measurable_rootInternalDegree (S : SelectedHighLowStructure W m) (r : S.I) :
    Measurable (S.rootInternalDegree r) :=
  measurable_rootEdgeWeight.stronglyMeasurable.integral_prod_right'.measurable
set_option maxHeartbeats 480000 in
theorem rootInternalDegree_mem_Icc (S : SelectedHighLowStructure W m) (r : S.I) (x : Ω) :
    S.rootInternalDegree r x ∈ Icc (0 : ℝ) 1 := by
  let N := S.rootNeighborhood r
  let f := SignedRootRepricing.edgeWeight (PhysicalRepresentative.adjacency W m) x
  have aux (g : Ω → Ω → ℝ) (hg : Measurable (Function.uncurry g)) : Measurable (g x) :=
    hg.comp (show Measurable (fun y : Ω => (x, y)) from measurable_const.prodMk measurable_id)
  have hf : Measurable f :=
    aux (SignedRootRepricing.edgeWeight (PhysicalRepresentative.adjacency W m))
      (measurable_rootEdgeWeight (W := W) (m := m))
  have hb : ∀ y, f y ∈ Icc (0 : ℝ) 1 := by
    intro y
    unfold f SignedRootRepricing.edgeWeight
    split_ifs <;> constructor <;> norm_num
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hb y).1], (hb y).2⟩))
  have hNi := hi.indicator (S.measurableSet_rootNeighborhood r)
  change (∫ y in N, f y ∂μ) ∈ Icc (0 : ℝ) 1
  rw [← integral_indicator (S.measurableSet_rootNeighborhood r)]
  constructor
  · apply integral_nonneg
    intro y
    change 0 ≤ N.indicator f y
    by_cases hy : y ∈ N <;> simp [hy, (hb y).1]
  · have hp : ∀ᵐ y ∂μ, N.indicator f y ≤ 1 := Eventually.of_forall (fun y => by
      by_cases hy : y ∈ N <;> simp [hy, (hb y).2])
    simpa using integral_mono_ae hNi (integrable_const (1 : ℝ)) hp
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem root_gain_nonpos (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (E : Set Ω) (hE : MeasurableSet E) :
    (∫ x in E ∩ S.rootNeighborhood r, (1 - S.rootChargeRow r x) *
      (μ.real {z | S.ρ z = r.val} - S.rootInternalDegree r x) ∂μ) ≤ 0 := by
  let I := {x | S.ρ x = r.val}
  let N := S.rootNeighborhood r
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let h : Ω → ℝ := (E ∩ N).indicator (fun x => 1 - S.rootChargeRow r x)
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood r
  have hh : Measurable h := (measurable_const.sub (S.measurable_rootChargeRow r)).indicator
    (hE.inter hN)
  have hpos : ∀ x, 0 ≤ h x := by
    intro x
    by_cases hx : x ∈ E ∩ N
    · simp only [h, indicator_of_mem hx]
      linarith [(S.rootChargeRow_mem_Icc r x).2]
    · simp [h, hx]
  have hb : ∀ x, ‖h x‖ ≤ 4 := by
    intro x
    by_cases hx : x ∈ E ∩ N
    · simp only [h, indicator_of_mem hx, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(S.rootChargeRow_mem_Icc r x).2],
        by linarith [(S.rootChargeRow_mem_Icc r x).1]⟩
    · simp [h, hx]
  have hsupport : ∀ x ∉ N, h x = 0 := by
    intro x hx
    exact indicator_of_notMem (fun hi : x ∈ E ∩ N => hx hi.2) _
  have hcap : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → G p.1 p.2 = true →
      Y p.1 p.2 + h p.2 ≤ 1 := by
    filter_upwards [S.ae_root_charge r hW hd hgap] with p hp hi _
    change PhysicalRepresentative.charge W m p.1 p.2 + h p.2 ≤ 1
    by_cases hx : p.2 ∈ E ∩ N
    · rw [hp hi]
      simp [h, hx]
    · simpa [h, hx] using (PhysicalRepresentative.charge_mem_Icc W m p.1 p.2).2
  have hs := hW.strict_gap_structure hd hgap
  have hopt : FiniteCappedSamplingCost.physicalObjective μ Y =
      FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity μ G) := by
    rw [PhysicalRepresentative.objective_eq W m hs.strict_support,
      PhysicalRepresentative.density_eq W m hs.strict_support, hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hgain := SignedRootRepricing.integral_gain_le_zero_of_full_optimum G
    (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.measurable_adjacency W m)
    Y (PhysicalRepresentative.measurable_charge W m) 3 (by norm_num)
    (fun x y => by simpa only [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m x y)
    (Eventually.of_forall (fun p => PhysicalRepresentative.charge_symm W m p.1 p.2))
    (Eventually.of_forall (fun p => (PhysicalRepresentative.charge_mem_Icc W m p.1 p.2).2))
    (Eventually.of_forall (fun p hp => PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2 hp))
    (PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic) hopt
    I N (S.hfibers r.val r.property).1 hN (S.rootNeighborhood_disjoint r)
    (S.ae_root_adjacency r hW hd hgap) h hh hpos hcap 4 (by norm_num) hb hsupport
  have heq : (fun x => h x * (μ.real I - S.rootInternalDegree r x)) =
      (E ∩ N).indicator (fun x => (1 - S.rootChargeRow r x) *
        (μ.real I - S.rootInternalDegree r x)) := by
    funext x
    by_cases hx : x ∈ E ∩ N <;> simp [h, hx]
  change (∫ x, h x * (μ.real I - S.rootInternalDegree r x) ∂μ) ≤ 0 at hgain
  rw [heq, integral_indicator (hE.inter hN)] at hgain
  exact hgain
theorem ae_rootInternalDegree_ge_mass (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood r → S.rootChargeRow r x < 1 →
      μ.real {z | S.ρ z = r.val} ≤ S.rootInternalDegree r x := by
  let A := μ.real {z | S.ρ z = r.val}
  let N := S.rootNeighborhood r
  let f : Ω → ℝ := fun x => (1 - S.rootChargeRow r x) * (A - S.rootInternalDegree r x)
  let F := N.indicator f
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood r
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hA1 : A ≤ 1 := by
    simp [A]
  have hf : Measurable f := (measurable_const.sub (S.measurable_rootChargeRow r)).mul
    (measurable_const.sub (S.measurable_rootInternalDegree r))
  have hF : Measurable F := hf.indicator hN
  have hb : ∀ x, ‖F x‖ ≤ 4 := by
    intro x
    by_cases hx : x ∈ N
    · rw [show F x = f x from indicator_of_mem hx f]
      have hr := S.rootChargeRow_mem_Icc r x
      have hg := S.rootInternalDegree_mem_Icc r x
      have hfirst : ‖1 - S.rootChargeRow r x‖ ≤ 4 := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hsecond : ‖A - S.rootInternalDegree r x‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hg.2], by linarith [hg.1]⟩
      change ‖(1 - S.rootChargeRow r x) * (A - S.rootInternalDegree r x)‖ ≤ 4
      rw [norm_mul]
      nlinarith [norm_nonneg (1 - S.rootChargeRow r x),
        norm_nonneg (A - S.rootInternalDegree r x)]
    · simp [F, hx]
  have hi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable 4
    (Eventually.of_forall hb)
  have hnonpos : ∀ᵐ x ∂μ, F x ≤ 0 := by
    apply ae_le_of_forall_setIntegral_le hi (integrable_const (0 : ℝ))
    intro E hE _
    have hgain := S.root_gain_nonpos r hW hd hgap E hE
    change (∫ x in E, N.indicator f x ∂μ) ≤ ∫ _ in E, (0 : ℝ) ∂μ
    rw [integral_indicator hN, Measure.restrict_restrict hN]
    simpa only [integral_zero, Set.inter_comm] using hgain
  filter_upwards [hnonpos] with x hx hxN hy
  change N.indicator f x ≤ 0 at hx
  rw [indicator_of_mem hxN] at hx
  change (1 - S.rootChargeRow r x) * (A - S.rootInternalDegree r x) ≤ 0 at hx
  by_contra hbad
  have hgapDegree : 0 < A - S.rootInternalDegree r x := sub_pos.mpr (lt_of_not_ge hbad)
  exact (not_lt_of_ge hx) (mul_pos (sub_pos.mpr hy) hgapDegree)
theorem ae_rootInternalDegree_eq_original (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, S.rootInternalDegree r x =
      ∫ z in S.rootNeighborhood r, adjacencyKernel W x z ∂μ := by
  have hs := hW.strict_gap_structure hd hgap
  filter_upwards [Measure.ae_ae_of_ae_prod
    (PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support)] with x hx
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hx] with z hz
  exact hz.symm
theorem ae_original_root_degree_ge_mass (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood r → S.rootChargeRow r x < 1 →
      μ.real {z | S.ρ z = r.val} ≤
        ∫ z in S.rootNeighborhood r, adjacencyKernel W x z ∂μ := by
  filter_upwards [S.ae_rootInternalDegree_ge_mass r hW hd hgap,
    S.ae_rootInternalDegree_eq_original r hW hd hgap] with x hx heq hn hy
  rw [← heq]
  exact hx hn hy
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
