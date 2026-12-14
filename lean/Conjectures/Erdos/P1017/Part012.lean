import Conjectures.Erdos.P1017.Part011
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fintype

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- PhysicalSelectedTuples
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.PhysicalCellLift
variable {ι κ Ω : Type*} [Fintype ι]
  [MeasurableSpace κ] [MeasurableSpace Ω]
abbrev Selected (X : Multipartite.Selection ι) := {i : ι // X i = true}
def selectedTuple (e : ι → κ) (X : Multipartite.Selection ι) (x : ι → Ω) :
    Fin (Fintype.card (Selected X)) → κ × Ω := fun j =>
  let i := (Fintype.equivFin (Selected X)).symm j
  (e i.val, x i.val)
theorem selectedTuple_measurable (e : ι → κ) (X : Multipartite.Selection ι) :
    Measurable (selectedTuple (Ω := Ω) e X) := by
  apply Measurable.of_eval
  intro j
  exact measurable_const.prodMk (measurable_pi_apply _)
def selectedLaw (e : ι → κ) (X : Multipartite.Selection ι) (ρ : Measure (ι → Ω)) :
    Measure (Fin (Fintype.card (Selected X)) → κ × Ω) := ρ.map (selectedTuple e X)
theorem selectedLaw_mass (e : ι → κ) (X : Multipartite.Selection ι) (ρ : Measure (ι → Ω)) :
    (selectedLaw e X ρ).real Set.univ = ρ.real Set.univ := by
  simp [selectedLaw, measureReal_def, Measure.map_apply (selectedTuple_measurable e X)]
theorem selectedLaw_clique (e : ι → κ) (X : Multipartite.Selection ι) (ρ : Measure (ι → Ω))
    (A : κ × Ω → κ × Ω → Prop)
    (hA : MeasurableSet {z : (κ × Ω) × (κ × Ω) | A z.1 z.2})
    (hρ : ∀ᵐ x ∂ρ, ∀ i j, i ≠ j → X i = true → X j = true → A (e i, x i) (e j, x j)) :
    ∀ᵐ v ∂selectedLaw e X ρ, ∀ i j, i ≠ j → A (v i) (v j) := by
  apply (ae_map_iff (selectedTuple_measurable e X).aemeasurable ?_).mpr
  · filter_upwards [hρ] with x hx
    intro i j hij
    apply hx _ _ _ ((Fintype.equivFin (Selected X)).symm i).property
      ((Fintype.equivFin (Selected X)).symm j).property
    intro h
    exact hij ((Fintype.equivFin (Selected X)).symm.injective (Subtype.ext h))
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => hA.preimage
        (show Measurable (fun v : Fin (Fintype.card (Selected X)) → κ × Ω => (v i, v j)) from
          (measurable_pi_apply i).prodMk (measurable_pi_apply j))
theorem selectedLaw_occupation [DecidableEq ι] (e : ι → κ) (X : Multipartite.Selection ι)
    (ρ : Measure (ι → Ω)) :
    PhysicalPrimal.orderOccupation (Fintype.card (Selected X)) (selectedLaw e X ρ) =
      ∑ i : Selected X, ∑ j : Selected X, if i ≠ j then
        ρ.map (fun x => ((e i.val, x i.val), (e j.val, x j.val))) else 0 := by
  classical
  rw [PhysicalPrimal.orderOccupation_eq_sum]
  have hm (i j : Fin (Fintype.card (Selected X))) :
      (selectedLaw e X ρ).map (fun v => (v i, v j)) =
        ρ.map (fun x => (selectedTuple e X x i, selectedTuple e X x j)) := by
    exact Measure.map_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
      (selectedTuple_measurable e X)
  simp_rw [hm]
  rw [← (Fintype.equivFin (Selected X)).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (Fintype.equivFin (Selected X)).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  simp [selectedTuple]
theorem selectedLaw_small (e : ι → κ) (X : Multipartite.Selection ι)
    (ρ : Measure (ι → Ω)) (hρ : ¬Multipartite.Nontrivial X → ρ = 0)
    (hcard : Fintype.card (Selected X) ≤ 1) : selectedLaw e X ρ = 0 := by
  have htrivial : ¬Multipartite.Nontrivial X := by
    rintro ⟨i, j, hij, hi, hj⟩
    have h := Fintype.card_le_one_iff.mp hcard (⟨i, hi⟩ : Selected X) ⟨j, hj⟩
    exact hij (congrArg Subtype.val h)
  simp [selectedLaw, hρ htrivial]
theorem selectedLaw_occupation_full [DecidableEq ι] (e : ι → κ)
    (X : Multipartite.Selection ι) (ρ : Measure (ι → Ω)) :
    PhysicalPrimal.orderOccupation (Fintype.card (Selected X)) (selectedLaw e X ρ) =
      ∑ i, ∑ j, if i ≠ j ∧ X i = true ∧ X j = true then
        ρ.map (fun x => ((e i, x i), (e j, x j))) else 0 := by
  classical
  have hsum (f : ι → Measure ((κ × Ω) × (κ × Ω))) :
      (∑ i : Selected X, f i.val) = ∑ i, if X i = true then f i else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun i => X i = true)
      (Finset.univ.filter (fun i => X i = true)) (by simp) f).symm
  rw [selectedLaw_occupation]
  have hinner (i : Selected X) :
      (∑ j : Selected X, if i ≠ j then
        ρ.map (fun x => ((e i.val, x i.val), (e j.val, x j.val))) else 0) =
      ∑ j, if X j = true then if i.val ≠ j then
        ρ.map (fun x => ((e i.val, x i.val), (e j, x j))) else 0 else 0 := by
    convert hsum (fun j => if i.val ≠ j then
      ρ.map (fun x => ((e i.val, x i.val), (e j, x j))) else 0) using 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [ne_eq, Subtype.ext_iff]
  simp_rw [hinner]
  rw [hsum (fun i => ∑ j, if X j = true then if i ≠ j then
    ρ.map (fun x => ((e i, x i), (e j, x j))) else 0 else 0)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : X i = true
  · simp only [hi, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : X j = true <;> by_cases hij : i = j <;> simp [hj, hij]
  · simp [hi]
theorem selectedLaws_occupation [DecidableEq ι] (e : ι → κ) (μ : ι → Measure Ω)
    (w : Multipartite.Selection ι → ℝ) :
    (∑ X, PhysicalPrimal.orderOccupation (Fintype.card (Selected X))
      (selectedLaw e X (law μ w X))) =
      ∑ i, ∑ j, if i ≠ j then (pairLoad μ w i j).map (tagPair (e i) (e j)) else 0 := by
  classical
  simp_rw [selectedLaw_occupation_full]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp [hij]
  · simp only [ne_eq, hij, not_false_eq_true, true_and, ↓reduceIte]
    have hm : Measurable (tagPair (Ω := Ω) (e i) (e j)) :=
      (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
    rw [pairLoad, ← Measure.mapₗ_apply_of_measurable hm, map_sum]
    apply Finset.sum_congr rfl
    intro X _
    rw [Measure.mapₗ_apply_of_measurable hm]
    by_cases hX : X i = true ∧ X j = true
    · simp only [hX]
      have hcoord : Measurable (fun x : ι → Ω => (x i, x j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact (Measure.map_map hm hcoord).symm
    · simp [hX]
end Erdos1017.PhysicalCellLift
end
end
-- PhysicalTupleLift
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.PhysicalCellLift
variable {ι κ Ω : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSpace κ] [MeasurableSpace Ω]
theorem occupation_map_labels (e : ι → κ) (he : Measurable e)
    (μ : ι → Measure Ω) (a : ι → ℝ) (w : Multipartite.Selection ι → ℝ) (S : Finset ι) :
    (occupation μ a w S).map (Prod.map (collapse e) (collapse e)) =
      ∑ i, ∑ j, (completedPairLoad μ a w S i j).map (tagPair (e i) (e j)) := by
  have hm := (collapse_measurable (Ω := Ω) e he).prodMap (collapse_measurable (Ω := Ω) e he)
  unfold occupation
  rw [← Measure.mapₗ_apply_of_measurable hm, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.mapₗ_apply_of_measurable hm]
  have ht : Measurable (tagPair (Ω := Ω) i j) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  exact Measure.map_map hm ht
theorem occupation_split_labels (e : ι → κ) (he : Measurable e)
    (μ : ι → Measure Ω) (a : ι → ℝ) (w : Multipartite.Selection ι → ℝ) (S : Finset ι) :
    (occupation μ a w S).map (Prod.map (collapse e) (collapse e)) =
      (∑ i, ∑ j, if i ≠ j then (pairLoad μ w i j).map (tagPair (e i) (e j)) else 0) +
      ∑ i ∈ S, (repair μ a i + (repair μ a i).map Prod.swap).map (tagPair (e i) (e i)) := by
  classical
  rw [occupation_map_labels e he]
  have hterm (i j : ι) : (completedPairLoad μ a w S i j).map (tagPair (e i) (e j)) =
      (if i ≠ j then (pairLoad μ w i j).map (tagPair (e i) (e j)) else 0) +
      if i = j then if i ∈ S then
        (repair μ a i + (repair μ a i).map Prod.swap).map (tagPair (e i) (e i)) else 0 else 0 := by
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ S <;> simp [completedPairLoad, hi]
    · simp [completedPairLoad, hij]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp
omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] in
theorem repair_tuple_occupation (e : ι → κ) (μ : ι → Measure Ω)
    (a : ι → ℝ) (i : ι) :
    PhysicalPrimal.orderOccupation 2
      (PhysicalPrimal.edgeLaw ((repair μ a i).map (tagPair (e i) (e i)))) =
      (repair μ a i + (repair μ a i).map Prod.swap).map (tagPair (e i) (e i)) := by
  have ht : Measurable (tagPair (Ω := Ω) (e i) (e i)) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  rw [PhysicalPrimal.edgeLaw_occupation, Measure.map_add _ _ ht]
  congr 1
  rw [Measure.map_map measurable_swap ht, Measure.map_map ht measurable_swap]
  rfl
theorem tuple_occupation_eq (e : ι → κ) (he : Measurable e)
    (μ : ι → Measure Ω) (a : ι → ℝ) (w : Multipartite.Selection ι → ℝ) (S : Finset ι) :
    (∑ X, PhysicalPrimal.orderOccupation (Fintype.card (Selected X))
      (selectedLaw e X (law μ w X))) +
      (∑ i ∈ S, PhysicalPrimal.orderOccupation 2
        (PhysicalPrimal.edgeLaw ((repair μ a i).map (tagPair (e i) (e i))))) =
      (occupation μ a w S).map (Prod.map (collapse e) (collapse e)) := by
  rw [selectedLaws_occupation, occupation_split_labels e he]
  simp_rw [repair_tuple_occupation]
def tupleOrder (S : Finset ι) : Multipartite.Selection ι ⊕ {i // i ∈ S} → ℕ
  | .inl X => Fintype.card (Selected X)
  | .inr _ => 2
def tupleLaw (e : ι → κ) (μ : ι → Measure Ω) (a : ι → ℝ)
    (w : Multipartite.Selection ι → ℝ) (S : Finset ι) :
    ∀ q, Measure (Fin (tupleOrder S q) → κ × Ω)
  | .inl X => selectedLaw e X (law μ w X)
  | .inr i => PhysicalPrimal.edgeLaw ((repair μ a i.val).map (tagPair (e i.val) (e i.val)))
def tuplePartition (e : ι → κ) (μ : ι → Measure Ω) (a : ι → ℝ)
    (w : Multipartite.Selection ι → ℝ) (S : Finset ι) : PhysicalPrimal.Laws (κ × Ω) :=
  PhysicalPrimal.assemble (tupleOrder S) (tupleLaw e μ a w S)
omit [DecidableEq ι] [MeasurableSpace ι] in
theorem tupleLaw_finite (e : ι → κ) (μ : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] (a : ι → ℝ)
    (w : Multipartite.Selection ι → ℝ) (S : Finset ι) (q) :
    IsFiniteMeasure (tupleLaw e μ a w S q) := by
  cases q with
  | inl X =>
    have : IsFiniteMeasure (law μ w X) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    exact Measure.isFiniteMeasure_map _ _
  | inr i =>
    have : IsFiniteMeasure (repair μ a i.val) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    have : IsFiniteMeasure ((repair μ a i.val).map (tagPair (e i.val) (e i.val))) :=
      Measure.isFiniteMeasure_map _ _
    exact Measure.isFiniteMeasure_map _ _
omit [MeasurableSpace ι] in
theorem tuplePartition_finite (e : ι → κ) (μ : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] (a : ι → ℝ)
    (w : Multipartite.Selection ι → ℝ) (S : Finset ι) (n : ℕ) :
    IsFiniteMeasure (tuplePartition e μ a w S n) := by
  have (q : Multipartite.Selection ι ⊕ {i // i ∈ S}) : IsFiniteMeasure (tupleLaw e μ a w S q) := tupleLaw_finite e μ a w S q
  exact PhysicalPrimal.assemble_finite _ _ n
theorem tuplePartition_occupation (e : ι → κ) (he : Measurable e)
    (μ : ι → Measure Ω) (a : ι → ℝ) (w : Multipartite.Selection ι → ℝ) (S : Finset ι) :
    PhysicalPrimal.occupation (tuplePartition e μ a w S) =
      (occupation μ a w S).map (Prod.map (collapse e) (collapse e)) := by
  rw [tuplePartition, PhysicalPrimal.occupation_assemble, Fintype.sum_sum_type]
  simp only [tupleOrder, tupleLaw]
  rw [Finset.sum_coe_sort S (fun i => PhysicalPrimal.orderOccupation 2
    (PhysicalPrimal.edgeLaw ((repair μ a i).map (tagPair (e i) (e i)))))]
  exact tuple_occupation_eq e he μ a w S
omit [MeasurableSpace ι] in
theorem tuplePartition_cost (e : ι → κ) (μ : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] (a : ι → ℝ)
    (w : Multipartite.Selection ι → ℝ) (S : Finset ι) :
    PhysicalPrimal.cost (tuplePartition e μ a w S) = cost μ a w S := by
  have hf (q : Multipartite.Selection ι ⊕ {i // i ∈ S}) :
      IsFiniteMeasure (tupleLaw e μ a w S q) := tupleLaw_finite e μ a w S q
  have hl (X : Multipartite.Selection ι) : IsFiniteMeasure (law μ w X) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hr (i : ι) : IsFiniteMeasure (repair μ a i) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hm (i : ι) : Measurable (tagPair (Ω := Ω) (e i) (e i)) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  rw [tuplePartition, PhysicalPrimal.cost_assemble, Fintype.sum_sum_type]
  change (∑ X, (selectedLaw e X (law μ w X)).real Set.univ) +
    (∑ i : S, (PhysicalPrimal.edgeLaw ((repair μ a i.val).map
      (tagPair (e i.val) (e i.val)))).real Set.univ) = _
  simp_rw [selectedLaw_mass, PhysicalPrimal.edgeLaw_mass]
  simp only [measureReal_def, Measure.map_apply (hm _) MeasurableSet.univ, Set.preimage_univ]
  rw [Finset.sum_coe_sort S (fun i => (repair μ a i Set.univ).toReal)]
  unfold cost
  rw [ENNReal.toReal_sum (fun X _ => measure_ne_top _ _),
    ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
theorem tuplePartition_feasible [Fintype κ] [DecidableEq κ] [MeasurableEq κ] [MeasurableEq Ω]
    (e : ι → κ) (he : Measurable e) (ν : Measure Ω) (a : ι → ℝ)
    (w : Multipartite.Selection ι → ℝ) (S : Finset ι) (T : Finset κ)
    (h : TransportedFeasible ν a w S e T) :
    PhysicalPrimal.Feasible (Adj T) (demand (fun _ => ν) (groupedMass e a) T)
      (tuplePartition e (fun _ => ν) a w S) := by
  have hA : MeasurableSet {z : (κ × Ω) × (κ × Ω) | Adj T z.1 z.2} := edgeSet_measurable T
  have hsym (x y : κ × Ω) (hxy : Adj T x y) : Adj T y x := by
    refine ⟨Ne.symm hxy.1, ?_⟩
    rcases hxy.2 with hne | hin
    · exact Or.inl (Ne.symm hne)
    · by_cases heq : x.1 = y.1
      · exact Or.inr (heq ▸ hin)
      · exact Or.inl (Ne.symm heq)
  apply PhysicalPrimal.feasible_assemble
  · intro q hsmall
    cases q with
    | inl X => exact selectedLaw_small e X _ (h.1 X) hsmall
    | inr i => norm_num [tupleOrder] at hsmall
  · intro q
    cases q with
    | inl X => exact selectedLaw_clique e X _ (Adj T) hA (h.2.1 X)
    | inr i =>
      apply PhysicalPrimal.edgeLaw_clique _ (Adj T) hA hsym
      have ht : Measurable (tagPair (Ω := Ω) (e i.val) (e i.val)) :=
        (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
      apply (ae_map_iff ht.aemeasurable hA).mpr
      exact h.2.2.1 i.val i.property
  · rw [← PhysicalPrimal.occupation_assemble]
    change PhysicalPrimal.occupation (tuplePartition e (fun _ => ν) a w S) = _
    rw [tuplePartition_occupation e he]
    exact h.2.2.2
end Erdos1017.PhysicalCellLift
end
end
-- DustPhysicalValue
section
noncomputable section
open MeasureTheory
namespace Erdos1017.PhysicalPrimal
def infimum {V : Type*} [MeasurableSpace V] (A : V → V → Prop)
    (demand : Measure (V × V)) : ℝ :=
  sInf {c | ∃ μ : Laws V, (∀ n, IsFiniteMeasure (μ n)) ∧ Feasible A demand μ ∧ cost μ = c}
end Erdos1017.PhysicalPrimal
namespace Erdos1017.DustCommonRealization
open PhysicalCellLift
open scoped Erdos1017.DustCommonRealization
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq Ω] {m : ℕ}
private theorem assemble_for_demand {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [MeasurableSpace ι] [MeasurableSpace κ]
    [MeasurableEq κ] (e : ι → κ) (he : Measurable e)
    (ν : Measure Ω) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (a : ι → ℝ) (S : Finset ι) (T : Finset κ)
    (D : Measure ((κ × Ω) × (κ × Ω))) (b : ℝ)
    (h : ∃ w : Multipartite.Selection ι → ℝ,
      TransportedFeasible ν a w S e T ∧
      (occupation (fun _ : ι => ν) a w S).map
        (Prod.map (collapse e) (collapse e)) = D ∧
      cost (fun _ : ι => ν) a w S ≤ b) :
    ∃ μ : PhysicalPrimal.Laws (κ × Ω), (∀ k, IsFiniteMeasure (μ k)) ∧
      PhysicalPrimal.Feasible (Adj T) D μ ∧ PhysicalPrimal.cost μ ≤ b := by
  obtain ⟨w, hw, hD, hc⟩ := h
  have hf := tuplePartition_feasible e he ν a w S T hw
  refine ⟨tuplePartition e (fun _ => ν) a w S, tuplePartition_finite e _ a w S,
    ⟨hf.1,hf.2.1,hf.2.2.1,?_⟩, (tuplePartition_cost e _ a w S).trans_le hc⟩
  exact (tuplePartition_occupation e he _ a w S).trans hD
set_option maxHeartbeats 400000 in
theorem exists_unrestricted_partition (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hn : 0 < n) (hsn : s ≤ n) (ν : Measure Ω)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∃ μ : PhysicalPrimal.Laws (Label m × Ω), (∀ k, IsFiniteMeasure (μ k)) ∧
      PhysicalPrimal.Feasible (Adj ({.inr ()} : Finset (Label m)))
        (((vertexMeasure (fun _ => ν) (masses p s)).prod
          (vertexMeasure (fun _ => ν) (masses p s))).restrict
          (edgeSet ({.inr ()} : Finset (Label m)))) μ ∧
      PhysicalPrimal.cost μ ≤ MultipartiteDust.value p s + s ^ 2 / (n : ℝ) := by
  refine assemble_for_demand (merge m n) (measurable_of_countable _) ν
    (Multipartite.anchorMasses (DustPaddedCells.target p s n))
    ((DustPaddedCells.cells m n).image some) {.inr ()} _ _ ?_
  obtain ⟨w, hw, _, hcost⟩ := DustPaddedCells.exists_physical_lift p hp s hs n hn hsn
    (fun _ => ν)
  have ha : ∀ i, 0 ≤ Multipartite.anchorMasses (DustPaddedCells.target p s n) i := by
    intro i
    cases i with
    | none => norm_num [Multipartite.anchorMasses]
    | some i => exact (DustPaddedCells.target_cube p hp s hs n hn hsn i).1
  have hfeasible := transported_feasible ν _ ha w hw ((DustPaddedCells.cells m n).image some)
    (merge m n) (measurable_of_countable _) {.inr ()} (merge_blocks m n)
  refine ⟨w, hfeasible, ?_, hcost⟩
  have hbalance := hfeasible.2.2.2
  rw [grouped_masses p s n hn] at hbalance
  rw [hbalance, demand_eq_restrict_product]
  intro i
  rcases i with h | u
  · cases h with
    | none => norm_num [masses, Multipartite.anchorMasses]
    | some i => exact (hp i).1
  · exact hs
theorem exists_unrestricted_near_value (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) (ν : Measure Ω)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (ε : ℝ) (hε : 0 < ε) :
    ∃ μ : PhysicalPrimal.Laws (Label m × Ω), (∀ k, IsFiniteMeasure (μ k)) ∧
      PhysicalPrimal.Feasible (Adj ({.inr ()} : Finset (Label m)))
        (((vertexMeasure (fun _ => ν) (masses p s)).prod
          (vertexMeasure (fun _ => ν) (masses p s))).restrict
          (edgeSet ({.inr ()} : Finset (Label m)))) μ ∧
      PhysicalPrimal.cost μ < MultipartiteDust.value p s + ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max s (max 0 (s ^ 2 / ε)))
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt ((le_max_left 0 _).trans (le_max_right s _)) hn
  have hsn : s ≤ n := (le_max_left s _).trans hn.le
  have hnε : s ^ 2 / ε < n := lt_of_le_of_lt ((le_max_right 0 _).trans (le_max_right s _)) hn
  have herr : s ^ 2 / (n : ℝ) < ε := by
    apply (div_lt_iff₀ hn₀).mpr
    have h := (div_lt_iff₀ hε).mp hnε
    simpa [mul_comm] using h
  obtain ⟨μ, hf, hμ, hc⟩ := exists_unrestricted_partition p hp s hs n
    (by exact_mod_cast hn₀) hsn ν
  exact ⟨μ, hf, hμ, lt_of_le_of_lt hc (add_lt_add_right herr _)⟩
theorem physical_infimum_eq_value (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) (ν : Measure Ω)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    PhysicalPrimal.infimum (Adj ({.inr ()} : Finset (Label m)))
      (((vertexMeasure (fun _ => ν) (masses p s)).prod
        (vertexMeasure (fun _ => ν) (masses p s))).restrict
        (edgeSet ({.inr ()} : Finset (Label m)))) = MultipartiteDust.value p s := by
  let A := Adj ({.inr ()} : Finset (Label m)) (Ω := Ω)
  let demand := ((vertexMeasure (fun _ => ν) (masses p s)).prod
    (vertexMeasure (fun _ => ν) (masses p s))).restrict (edgeSet ({.inr ()} : Finset (Label m)))
  let costs : Set ℝ := {c | ∃ μ : PhysicalPrimal.Laws (Label m × Ω),
    (∀ n, IsFiniteMeasure (μ n)) ∧ PhysicalPrimal.Feasible A demand μ ∧ PhysicalPrimal.cost μ = c}
  have hlower : ∀ c ∈ costs, MultipartiteDust.value p s ≤ c := by
    rintro c ⟨μ, hf, hμ, rfl⟩
    have : ∀ n, IsFiniteMeasure (μ n) := hf
    exact value_le_restricted_physical_cost ν p (fun i => (hp i).1) s hs μ hμ
  have hbounded : BddBelow costs := ⟨MultipartiteDust.value p s, hlower⟩
  have hnonempty : costs.Nonempty := by
    obtain ⟨μ, hf, hμ, hc⟩ := exists_unrestricted_near_value p hp s hs ν 1 (by norm_num)
    exact ⟨PhysicalPrimal.cost μ, μ, hf, hμ, rfl⟩
  change sInf costs = MultipartiteDust.value p s
  apply le_antisymm
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨μ, hf, hμ, hc⟩ := exists_unrestricted_near_value p hp s hs ν ε hε
    exact lt_of_le_of_lt (csInf_le hbounded ⟨μ, hf, hμ, rfl⟩) hc
  · exact le_csInf hnonempty hlower
end Erdos1017.DustCommonRealization
end
end
-- MultipartitePrefixEmbedding
section
noncomputable section
namespace Erdos1017.MultipartiteCountableMeasure
open MeasureTheory
open scoped BigOperators
local instance : MeasurableSpace Label := ⊤
open scoped Erdos1017.DustCommonRealization
variable {Ω : Type*} [MeasurableSpace Ω]
def embedLabel (n : ℕ) : DustCommonRealization.Label n → Label :=
  Sum.map (Option.map Fin.val) id
def embedVertex (n : ℕ) : DustCommonRealization.Label n × Ω → Label × Ω :=
  Prod.map (embedLabel n) id
theorem embedVertex_measurable (n : ℕ) : Measurable (embedVertex (Ω := Ω) n) :=
  (measurable_of_countable (embedLabel n)).prodMap measurable_id
theorem embedLabel_injective (n : ℕ) : Function.Injective (embedLabel n) :=
  Sum.map_injective.mpr ⟨Option.map_injective Fin.val_injective, Function.injective_id⟩
omit [MeasurableSpace Ω] in
theorem embedVertex_injective (n : ℕ) : Function.Injective (embedVertex (Ω := Ω) n) :=
  fun _ _ h => Prod.ext ((embedLabel_injective n) (congrArg Prod.fst h))
    (by simpa only [embedVertex, Prod.map_snd, id_eq] using congrArg Prod.snd h)
omit [MeasurableSpace Ω] in
theorem embedVertex_adj (n : ℕ) (x y : DustCommonRealization.Label n × Ω) :
    PhysicalCellLift.Adj ({.inr ()} : Finset Label) (embedVertex n x) (embedVertex n y) ↔
      PhysicalCellLift.Adj ({.inr ()} : Finset (DustCommonRealization.Label n)) x y := by
  simp only [PhysicalCellLift.Adj, ne_eq, (embedVertex_injective n).eq_iff,
    Finset.mem_singleton]
  have hlabel : (embedVertex n x).1 = (embedVertex n y).1 ↔ x.1 = y.1 :=
    (embedLabel_injective n).eq_iff
  have hdust : (embedVertex n x).1 = .inr () ↔ x.1 = .inr () := by
    rcases x with ⟨i, z⟩
    rcases i with i | u <;> simp [embedVertex, embedLabel]
  rw [hlabel, hdust]
theorem map_finite_vertexMeasure (ν : Measure Ω) (p : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    (PhysicalCellLift.vertexMeasure (fun _ : DustCommonRealization.Label n => ν)
      (DustCommonRealization.masses (fun i : Fin n => p i.val) s)).map (embedVertex n) =
      prefixMeasure ν p s n := by
  unfold PhysicalCellLift.vertexMeasure
  rw [Measure.map_sum (embedVertex_measurable n).aemeasurable]
  have hterm (i : DustCommonRealization.Label n) :
      (ENNReal.ofReal (DustCommonRealization.masses (fun i : Fin n => p i.val) s i) •
        ν.map (fun x => (i, x))).map (embedVertex n) =
      ENNReal.ofReal (DustCommonRealization.masses (fun i : Fin n => p i.val) s i) •
        component ν (embedLabel n i) := by
    have hm : Measurable (fun x : Ω => (i, x)) := measurable_const.prodMk measurable_id
    rw [Measure.map_smul _ (embedVertex_measurable n).aemeasurable,
      Measure.map_map (embedVertex_measurable n) hm]
    rfl
  simp_rw [hterm]
  rw [Measure.sum_fintype]
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_unique,
    DustCommonRealization.masses, Multipartite.anchorMasses, Sum.elim_inl, Sum.elim_inr,
    embedLabel, Sum.map_inl, Sum.map_inr, Option.map_none, Option.map_some,
    Option.elim', ENNReal.ofReal_one, one_smul, id_eq]
  unfold prefixMeasure headMeasure
  rw [← Fin.sum_univ_eq_sum_range]
  ac_rfl
theorem finite_vertexMeasure_finite (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    IsFiniteMeasure (PhysicalCellLift.vertexMeasure
      (fun _ : DustCommonRealization.Label n => ν)
      (DustCommonRealization.masses (fun i : Fin n => p i.val) s)) := by
  have hmap (i : DustCommonRealization.Label n) :
      IsFiniteMeasure (ν.map (fun x => (i, x))) := Measure.isFiniteMeasure_map _ _
  have hterm (i : DustCommonRealization.Label n) :
      IsFiniteMeasure (ENNReal.ofReal
        (DustCommonRealization.masses (fun i : Fin n => p i.val) s i) •
          ν.map (fun x => (i, x))) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold PhysicalCellLift.vertexMeasure
  rw [Measure.sum_fintype]
  infer_instance
theorem map_finite_graphDemand [MeasurableEq Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    (PhysicalPrimal.graphDemand
      (PhysicalCellLift.vertexMeasure (fun _ : DustCommonRealization.Label n => ν)
        (DustCommonRealization.masses (fun i : Fin n => p i.val) s))
      (PhysicalCellLift.edgeSet ({.inr ()} : Finset (DustCommonRealization.Label n)))).map
        (Prod.map (embedVertex n) (embedVertex n)) =
      PhysicalPrimal.graphDemand (prefixMeasure ν p s n)
        (PhysicalCellLift.edgeSet ({.inr ()} : Finset Label)) := by
  have := finite_vertexMeasure_finite ν p s n
  have hpre : Prod.map (embedVertex (Ω := Ω) n) (embedVertex n) ⁻¹'
      PhysicalCellLift.edgeSet ({.inr ()} : Finset Label) =
      PhysicalCellLift.edgeSet ({.inr ()} : Finset (DustCommonRealization.Label n)) := by
    ext z
    exact embedVertex_adj n z.1 z.2
  rw [PhysicalPrimal.graphDemand, PhysicalPrimal.graphDemand, ← map_finite_vertexMeasure ν p s n,
    Measure.map_prod_map _ _ (embedVertex_measurable n) (embedVertex_measurable n),
    Measure.restrict_map ((embedVertex_measurable n).prodMap (embedVertex_measurable n))
      (PhysicalCellLift.edgeSet_measurable _), hpre]
end Erdos1017.MultipartiteCountableMeasure
end
end
-- MultipartiteCountableDual
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
open Set
abbrev Coordinate := ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ ⊕ Bool))
abbrev Coefficients := Coordinate → ℝ
def head (D : Coefficients) (i : ℕ) : ℝ := D (.inl i)
def pair (D : Coefficients) (i j : ℕ) : ℝ := D (.inr (.inl (i, j)))
def incident (D : Coefficients) (i : ℕ) : ℝ := D (.inr (.inr (.inl i)))
def linear (D : Coefficients) : ℝ := D (.inr (.inr (.inr false)))
def penalty (D : Coefficients) : ℝ := D (.inr (.inr (.inr true)))
def restrict (n : ℕ) (D : Coefficients) : MultipartiteDust.Coefficients n
  | .inl i => head D i
  | .inr (.inl (i, j)) => pair D i j
  | .inr (.inr (.inl i)) => incident D i
  | .inr (.inr (.inr b)) => D (.inr (.inr (.inr b)))
theorem restrict_continuous (n : ℕ) : Continuous (restrict n) := by
  apply continuous_pi
  intro c
  rcases c with i | (⟨i, j⟩ | (i | b)) <;>
    exact continuous_apply _
def feasible : Set Coefficients :=
  Icc 0 1 ∩ {D | ∀ n X k, MultipartiteDust.charge (restrict n D) X k ≤ 1}
theorem feasible_isCompact : IsCompact feasible := by
  apply isCompact_Icc.inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun X => isClosed_iInter fun k =>
    isClosed_le ((MultipartiteDust.charge_continuous X k).comp (restrict_continuous n))
      continuous_const
theorem zero_mem_feasible : (0 : Coefficients) ∈ feasible := by
  constructor
  · exact ⟨le_rfl, fun _ => zero_le_one⟩
  · intro n X k
    have heq : restrict n 0 = 0 := by
      funext c
      rcases c with i | (⟨i, j⟩ | (i | b)) <;> rfl
    rw [heq]
    exact (MultipartiteDust.zero_mem_feasible n).2 X k
theorem restrict_mem_feasible {D : Coefficients} (hD : D ∈ feasible) (n : ℕ) :
    restrict n D ∈ MultipartiteDust.feasible n := by
  refine ⟨⟨?_, ?_⟩, hD.2 n⟩
  · intro c
    rcases c with i | (⟨i, j⟩ | (i | b)) <;> exact hD.1.1 _
  · intro c
    rcases c with i | (⟨i, j⟩ | (i | b)) <;> exact hD.1.2 _
def objective (p : ℕ → ℝ) (s : ℝ) (D : Coefficients) : ℝ :=
  (∑' i, head D i * p i) + linear D * s -
    (∑' z : ℕ × ℕ, if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0) -
    (∑' i, incident D i * p i * s) - penalty D * s ^ 2 / 2
theorem objective_continuousOn (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : Summable p) (s : ℝ) : ContinuousOn (objective p s) (Icc 0 1) := by
  have hhead : ContinuousOn (fun D : Coefficients => ∑' i, head D i * p i) (Icc 0 1) := by
    apply continuousOn_tsum (fun i => (by unfold head; fun_prop)) hsum
    intro i D hD
    rw [Real.norm_eq_abs]
    change |D _ * p i| ≤ p i
    rw [abs_of_nonneg (mul_nonneg (hD.1 _) (hp i))]
    exact mul_le_of_le_one_left (hp i) (hD.2 _)
  have hpair : ContinuousOn (fun D : Coefficients =>
      ∑' z : ℕ × ℕ, if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0)
      (Icc 0 1) := by
    refine continuousOn_tsum (fun z => ?_) (hsum.mul_of_nonneg hsum hp hp) ?_
    · by_cases hz : z.1 < z.2
      · simp only [hz, ↓reduceIte, pair]
        fun_prop
      · simp only [hz, ↓reduceIte]
        exact continuousOn_const
    · intro z D hD
      split_ifs
      · rw [Real.norm_eq_abs]
        unfold pair
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hD.1 _) (hp _)) (hp _))]
        calc
          pair D z.1 z.2 * p z.1 * p z.2 ≤ 1 * p z.1 * p z.2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hD.2 _) (hp _)) (hp _)
          _ = p z.1 * p z.2 := by ring
      · simp only [norm_zero]
        exact mul_nonneg (hp _) (hp _)
  have hincident : ContinuousOn (fun D : Coefficients => ∑' i, incident D i * p i)
      (Icc 0 1) := by
    apply continuousOn_tsum (fun i => (by unfold incident; fun_prop)) hsum
    intro i D hD
    rw [Real.norm_eq_abs]
    change |D _ * p i| ≤ p i
    rw [abs_of_nonneg (mul_nonneg (hD.1 _) (hp i))]
    exact mul_le_of_le_one_left (hp i) (hD.2 _)
  have heq : objective p s = fun D => (∑' i, head D i * p i) + linear D * s -
      (∑' z : ℕ × ℕ, if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0) -
      (∑' i, incident D i * p i) * s - penalty D * s ^ 2 / 2 := by
    funext D
    simp only [objective, tsum_mul_right]
  rw [heq]
  exact ((hhead.add (by unfold linear; fun_prop)).sub hpair).sub
    (hincident.mul continuousOn_const) |>.sub (by unfold penalty; fun_prop)
theorem exists_optimal (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (s : ℝ) :
    ∃ D ∈ feasible, ∀ E ∈ feasible, objective p s E ≤ objective p s D := by
  exact feasible_isCompact.exists_isMaxOn ⟨0, zero_mem_feasible⟩
    ((objective_continuousOn p hp hsum s).mono Set.inter_subset_left)
def value (p : ℕ → ℝ) (s : ℝ) : ℝ := sSup (objective p s '' feasible)
theorem exists_value_eq (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (s : ℝ) :
    ∃ D ∈ feasible, value p s = objective p s D := by
  obtain ⟨D, hD, heq, _⟩ := feasible_isCompact.exists_sSup_image_eq_and_ge
    ⟨0, zero_mem_feasible⟩ ((objective_continuousOn p hp hsum s).mono Set.inter_subset_left)
  exact ⟨D, hD, heq⟩
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteCountableRestriction
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
open Filter
theorem head_summable (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p)
    {D : Coefficients} (hD : D ∈ Set.Icc 0 1) : Summable (fun i => head D i * p i) := by
  apply hsum.of_norm_bounded
  intro i
  unfold head
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hD.1 _) (hp i))]
  exact mul_le_of_le_one_left (hp i) (hD.2 _)
theorem incident_summable (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p)
    {D : Coefficients} (hD : D ∈ Set.Icc 0 1) : Summable (fun i => incident D i * p i) := by
  apply hsum.of_norm_bounded
  intro i
  unfold incident
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hD.1 _) (hp i))]
  exact mul_le_of_le_one_left (hp i) (hD.2 _)
theorem pair_summable (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p)
    {D : Coefficients} (hD : D ∈ Set.Icc 0 1) :
    Summable (fun z : ℕ × ℕ => if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0) := by
  apply (hsum.mul_of_nonneg hsum hp hp).of_norm_bounded
  intro z
  split_ifs
  · unfold pair
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hD.1 _) (hp _)) (hp _))]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hD.2 _) (hp _)) (hp _)).trans_eq (by simp)
  · simpa only [norm_zero] using mul_nonneg (hp z.1) (hp z.2)
theorem objective_restrict_tendsto (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : Summable p) (s : ℝ) {D : Coefficients} (hD : D ∈ Set.Icc 0 1) :
    Tendsto (fun n => MultipartiteDust.objective (fun i : Fin n => p i.val) s (restrict n D))
      atTop (nhds (objective p s D)) := by
  have hh := (head_summable p hp hsum hD).hasSum.tendsto_sum_nat
  have hi := ((incident_summable p hp hsum hD).mul_right s).hasSum.tendsto_sum_nat
  have hrect : Tendsto (fun n : ℕ => (Finset.range n) ×ˢ (Finset.range n)) atTop atTop :=
    tendsto_finsetProd_atTop.comp (tendsto_atTop_diagonal.comp tendsto_finset_range)
  have hpairs := (pair_summable p hp hsum hD).hasSum.comp hrect
  have h := (((hh.add_const (linear D * s)).sub hpairs).sub hi).sub_const (penalty D * s ^ 2 / 2)
  convert h using 1
  · funext n
    simp only [MultipartiteDust.objective, MultipartiteDust.head, MultipartiteDust.linear,
      MultipartiteDust.pair, MultipartiteDust.incident, MultipartiteDust.penalty, restrict,
      head, pair, incident, linear, penalty, Function.comp_def, Finset.sum_product,
      ← Fin.sum_univ_eq_sum_range]
    congr 3
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Fin.lt_def]
    split_ifs <;> simp
  · rfl
theorem objective_le_profile_limit {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) {D : Coefficients} (hD : D ∈ feasible) :
    objective x.2 (MultipartiteProfiles.dust x) D ≤ MultipartiteProfiles.limitValue x := by
  apply le_of_tendsto_of_tendsto
    (objective_restrict_tendsto x.2 (fun i => hx.1.1.2 i)
      (MultipartiteProfiles.atoms_summable hx) (MultipartiteProfiles.dust x) hD.1)
    (MultipartiteProfiles.actualDustValue_tendsto hx)
  exact Filter.Eventually.of_forall fun n => MultipartiteDust.objective_le_value
    (fun i : Fin n => x.2 i.val) (MultipartiteProfiles.dust x) (restrict n D)
      (restrict_mem_feasible hD n)
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteCountableExtension
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
def extendZero {m : ℕ} (D : MultipartiteDust.Coefficients m) : Coefficients
  | .inl i => if hi : i < m then MultipartiteDust.head D ⟨i, hi⟩ else 0
  | .inr (.inl (i, j)) => if hi : i < m then
      if hj : j < m then MultipartiteDust.pair D ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  | .inr (.inr (.inl i)) => if hi : i < m then MultipartiteDust.incident D ⟨i, hi⟩ else 0
  | .inr (.inr (.inr b)) => D (.inr (.inr (.inr b)))
theorem restrict_extendZero {m : ℕ} (D : MultipartiteDust.Coefficients m) :
    restrict m (extendZero D) = D := by
  funext c
  rcases c with i | (⟨i, j⟩ | (i | b)) <;>
    simp [restrict, extendZero, head, pair, incident, MultipartiteDust.head,
      MultipartiteDust.pair, MultipartiteDust.incident]
theorem removeLast_restrict (D : Coefficients) (n : ℕ) :
    MultipartiteDust.removeHead (Fin.last n) (restrict (n + 1) D) = restrict n D := by
  funext c
  rcases c with i | (⟨i, j⟩ | (i | b))
  all_goals simp [MultipartiteDust.removeHead, MultipartiteDust.head, MultipartiteDust.pair,
    MultipartiteDust.incident, MultipartiteDust.linear, MultipartiteDust.penalty,
    restrict, head, pair, incident]
  cases b <;> rfl
theorem restrict_feasible_of_le (D : Coefficients) {n : ℕ}
    (hn : restrict n D ∈ MultipartiteDust.feasible n) {k : ℕ} (hkn : k ≤ n) :
    restrict k D ∈ MultipartiteDust.feasible k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst k
    exact hn
  | succ n ih =>
    by_cases hk : k = n + 1
    · subst k
      exact hn
    · apply ih _ (by omega)
      rw [← removeLast_restrict D n]
      exact MultipartiteDust.removeHead_feasible (Fin.last n) _ hn
theorem restrict_extendZero_succ {m : ℕ} (D : MultipartiteDust.Coefficients m)
    (n : ℕ) (hmn : m ≤ n) :
    restrict (n + 1) (extendZero D) =
      MultipartiteDust.insertHead (Fin.last n) (restrict n (extendZero D)) := by
  funext c
  rcases c with i | (⟨i, j⟩ | (i | b))
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [restrict, head, extendZero, MultipartiteDust.insertHead, Nat.not_lt.mpr hmn]
    · simp [restrict, head, extendZero, MultipartiteDust.insertHead, MultipartiteDust.head]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [restrict, pair, extendZero, MultipartiteDust.insertHead, Nat.not_lt.mpr hmn]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [restrict, pair, extendZero, MultipartiteDust.insertHead, Nat.not_lt.mpr hmn]
      · simp [restrict, pair, extendZero, MultipartiteDust.insertHead, MultipartiteDust.pair]
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [restrict, incident, extendZero, MultipartiteDust.insertHead, Nat.not_lt.mpr hmn]
    · simp [restrict, incident, extendZero, MultipartiteDust.insertHead, MultipartiteDust.incident]
  · cases b <;> rfl
theorem extendZero_feasible {m : ℕ} {D : MultipartiteDust.Coefficients m}
    (hD : D ∈ MultipartiteDust.feasible m) : extendZero D ∈ feasible := by
  have hprefix (n : ℕ) : restrict n (extendZero D) ∈ MultipartiteDust.feasible n := by
    by_cases hmn : m ≤ n
    · induction n, hmn using Nat.le_induction with
      | base => simpa only [restrict_extendZero] using hD
      | @succ n hmn ih =>
        rw [restrict_extendZero_succ D n hmn]
        exact MultipartiteDust.insertHead_feasible (Fin.last n) _ ih
    · exact restrict_feasible_of_le _ (by simpa only [restrict_extendZero] using hD)
        (Nat.le_of_lt (Nat.lt_of_not_ge hmn))
  refine ⟨⟨?_, ?_⟩, fun n => (hprefix n).2⟩
  · intro c
    rcases c with i | (⟨i, j⟩ | (i | b)) <;> simp only [extendZero]
    all_goals (try split_ifs) <;> first | exact hD.1.1 _ | exact le_rfl
  · intro c
    rcases c with i | (⟨i, j⟩ | (i | b)) <;> simp only [extendZero]
    all_goals (try split_ifs) <;> first | exact hD.1.2 _ | exact zero_le_one
theorem objective_extendZero {m : ℕ} (D : MultipartiteDust.Coefficients m)
    (p : ℕ → ℝ) (s : ℝ) :
    objective p s (extendZero D) = MultipartiteDust.objective (fun i : Fin m => p i.val) s D := by
  have hh : (∑' i, head (extendZero D) i * p i) =
      ∑ i ∈ Finset.range m, head (extendZero D) i * p i := by
    apply tsum_eq_sum
    intro i hi
    simp only [Finset.mem_range] at hi
    simp [head, extendZero, hi]
  have hi : (∑' i, incident (extendZero D) i * p i * s) =
      ∑ i ∈ Finset.range m, incident (extendZero D) i * p i * s := by
    apply tsum_eq_sum
    intro i hi
    simp only [Finset.mem_range] at hi
    simp [incident, extendZero, hi]
  have hp : (∑' z : ℕ × ℕ, if z.1 < z.2 then pair (extendZero D) z.1 z.2 * p z.1 * p z.2 else 0) =
      ∑ z ∈ (Finset.range m) ×ˢ (Finset.range m),
        if z.1 < z.2 then pair (extendZero D) z.1 z.2 * p z.1 * p z.2 else 0 := by
    apply tsum_eq_sum
    intro z hz
    simp only [Finset.mem_product, Finset.mem_range, not_and] at hz
    unfold pair extendZero
    split_ifs <;> simp_all
  unfold objective MultipartiteDust.objective
  rw [hh, hi, hp]
  simp only [Finset.sum_product, ← Fin.sum_univ_eq_sum_range, head, incident, pair,
    linear, penalty, extendZero, Fin.is_lt, ↓reduceDIte]
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Fin.lt_def]
  split_ifs <;> simp
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteMomentSelection
section
noncomputable section
namespace Erdos1017.MultipartiteProfiles
def momentFiber (L T Q : ℝ) : Set Profile :=
  space L ∩ {x | x.1 = T ∧ (∑' i, (x.2 i) ^ 2) = Q}
theorem momentFiber_isCompact (L T Q : ℝ) : IsCompact (momentFiber L T Q) := by
  have hmoment : ContinuousOn (fun x : Profile => (x.1, ∑' i, (x.2 i) ^ 2)) (space L) :=
    continuous_fst.continuousOn.prodMk (squareMoment_continuousOn L)
  have hclosed := hmoment.preimage_isClosed_of_isClosed
    (space_isCompact L).isClosed (isClosed_singleton (x := (T, Q)))
  apply (space_isCompact L).of_isClosed_subset
  · simpa only [momentFiber, Set.preimage, Set.mem_singleton_iff, Prod.mk.injEq] using hclosed
  · exact Set.inter_subset_left
theorem exists_moment_maximum (L T Q : ℝ) (hne : (momentFiber L T Q).Nonempty) :
    ∃ x ∈ momentFiber L T Q, ∀ y ∈ momentFiber L T Q, limitValue y ≤ limitValue x := by
  exact (momentFiber_isCompact L T Q).exists_isMaxOn hne
    ((limitValue_continuousOn L).mono Set.inter_subset_left)
theorem exists_greatest_dust_moment_maximum (L T Q : ℝ)
    (hne : (momentFiber L T Q).Nonempty) :
    ∃ x ∈ momentFiber L T Q,
      (∀ y ∈ momentFiber L T Q, limitValue y ≤ limitValue x) ∧
      ∀ y ∈ momentFiber L T Q, limitValue y = limitValue x → dust y ≤ dust x := by
  obtain ⟨z, hz, hmax⟩ := exists_moment_maximum L T Q hne
  let K := momentFiber L T Q ∩ {x | limitValue x = limitValue z}
  have hK : IsCompact K := by
    apply (momentFiber_isCompact L T Q).of_isClosed_subset
    · have hc : ContinuousOn limitValue (momentFiber L T Q) :=
        (limitValue_continuousOn L).mono Set.inter_subset_left
      exact hc.preimage_isClosed_of_isClosed (momentFiber_isCompact L T Q).isClosed
        (isClosed_singleton (x := limitValue z))
    · exact Set.inter_subset_left
  have hsub : K ⊆ space L := fun _ hx => hx.1.1
  obtain ⟨x, hx, hdust⟩ := exists_greatest_dust hK ⟨z, hz, rfl⟩ hsub
  refine ⟨x, hx.1, ?_, ?_⟩
  · intro y hy
    rw [hx.2]
    exact hmax y hy
  · intro y hy heq
    exact hdust y ⟨hy, heq.trans hx.2⟩
end Erdos1017.MultipartiteProfiles
end
end
-- MultipartiteCountableValue
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
theorem value_eq_profile_limit {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) :
    value x.2 (MultipartiteProfiles.dust x) = MultipartiteProfiles.limitValue x := by
  obtain ⟨D, hD, hval⟩ := exists_value_eq x.2 (fun i => hx.1.1.2 i)
    (MultipartiteProfiles.atoms_summable hx) (MultipartiteProfiles.dust x)
  apply le_antisymm
  · rw [hval]
    exact objective_le_profile_limit hx hD
  · apply le_of_tendsto (MultipartiteProfiles.actualDustValue_tendsto hx)
    apply Filter.Eventually.of_forall
    intro n
    obtain ⟨E, hE, hEn⟩ := MultipartiteDust.exists_value_eq
      (fun i : Fin n => x.2 i.val) (MultipartiteProfiles.dust x)
    have hbound : objective x.2 (MultipartiteProfiles.dust x) (extendZero E) ≤
        value x.2 (MultipartiteProfiles.dust x) := by
      apply le_csSup
      · exact (feasible_isCompact.image_of_continuousOn
          ((objective_continuousOn x.2 (fun i => hx.1.1.2 i)
            (MultipartiteProfiles.atoms_summable hx) (MultipartiteProfiles.dust x)).mono
              Set.inter_subset_left)).bddAbove
      · exact ⟨extendZero E, extendZero_feasible hE, rfl⟩
    rw [objective_extendZero, ← hEn] at hbound
    exact hbound
theorem exists_profile_optimal {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) :
    ∃ D ∈ feasible,
      MultipartiteProfiles.limitValue x = objective x.2 (MultipartiteProfiles.dust x) D := by
  rw [← value_eq_profile_limit hx]
  exact exists_value_eq x.2 (fun i => hx.1.1.2 i)
    (MultipartiteProfiles.atoms_summable hx) (MultipartiteProfiles.dust x)
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartitePhysicalUpper
section
noncomputable section
namespace Erdos1017.MultipartiteCountableMeasure
open MeasureTheory
open scoped BigOperators
local instance : MeasurableSpace Label := ⊤
open scoped Erdos1017.DustCommonRealization
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq Ω]
def edgeSet : Set ((Label × Ω) × (Label × Ω)) :=
  PhysicalCellLift.edgeSet ({.inr ()} : Finset Label)
theorem edgeSet_measurable : MeasurableSet (edgeSet (Ω := Ω)) :=
  PhysicalCellLift.edgeSet_measurable _
omit [MeasurableSpace Ω] [MeasurableEq Ω] in
theorem edgeSet_swap : Prod.swap ⁻¹' edgeSet (Ω := Ω) = edgeSet := by
  ext z
  simp only [edgeSet, PhysicalCellLift.edgeSet, PhysicalCellLift.Adj,
    Set.mem_preimage, Set.mem_ofPred_eq, Prod.swap, Finset.mem_singleton]
  constructor <;> rintro ⟨hneq, hlabels | hdust⟩
  · exact ⟨Ne.symm hneq, Or.inl (Ne.symm hlabels)⟩
  · refine ⟨Ne.symm hneq, ?_⟩
    by_cases h : z.1.1 = z.2.1
    · exact Or.inr (h.trans hdust)
    · exact Or.inl h
  · exact ⟨Ne.symm hneq, Or.inl (Ne.symm hlabels)⟩
  · refine ⟨Ne.symm hneq, ?_⟩
    by_cases h : z.2.1 = z.1.1
    · exact Or.inr (h.trans hdust)
    · exact Or.inl h
theorem exists_prefix_partition (ν : Measure Ω) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {L : ℝ} {x : MultipartiteProfiles.Profile} (hx : x ∈ MultipartiteProfiles.space L)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ μ : PhysicalPrimal.Laws (Label × Ω), (∀ k, IsFiniteMeasure (μ k)) ∧
      PhysicalPrimal.Feasible (fun a b => (a, b) ∈ edgeSet)
        (PhysicalPrimal.graphDemand (prefixMeasure ν x.2 (MultipartiteProfiles.dust x) n) edgeSet) μ ∧
      PhysicalPrimal.cost μ < MultipartiteProfiles.actualDustValue n x + ε := by
  obtain ⟨μ, hf, hμ, hc⟩ := DustCommonRealization.exists_unrestricted_near_value
    (fun i : Fin n => x.2 i.val) (fun i => ⟨hx.1.1.2 i.val, hx.1.2.2 i.val⟩)
    (MultipartiteProfiles.dust x) (MultipartiteProfiles.dust_nonneg hx) ν ε hε
  let (k : ℕ) : IsFiniteMeasure (μ k) := hf k
  refine ⟨PhysicalPrimal.mapLaws (embedVertex n) μ, fun k => PhysicalPrimal.mapLaws_finite _ _ k,
    ?_, ?_⟩
  · have h := PhysicalPrimal.mapLaws_feasible (embedVertex_measurable n) μ _
      (fun a b => (a, b) ∈ edgeSet) _ hμ edgeSet_measurable
      (fun a b hab => (embedVertex_adj n a b).mpr hab)
    have hmap := map_finite_graphDemand ν x.2 (MultipartiteProfiles.dust x) n
    dsimp only [PhysicalPrimal.graphDemand] at hmap
    rw [hmap] at h
    exact h
  · rw [PhysicalPrimal.cost_mapLaws (embedVertex_measurable n)]
    exact hc
theorem exists_partition_near_limit (ν : Measure Ω) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) (ε : ℝ) (hε : 0 < ε) :
    ∃ μ : PhysicalPrimal.Laws (Label × Ω), (∀ k, IsFiniteMeasure (μ k)) ∧
      PhysicalPrimal.Feasible (fun a b => (a, b) ∈ edgeSet)
        (PhysicalPrimal.graphDemand (vertexMeasure ν x.2 (MultipartiteProfiles.dust x))
          edgeSet) μ ∧
      PhysicalPrimal.cost μ < MultipartiteProfiles.limitValue x + ε := by
  have hp : ∀ i, 0 ≤ x.2 i := fun i => hx.1.1.2 i
  have hsum := MultipartiteProfiles.atoms_summable hx
  have hs := MultipartiteProfiles.dust_nonneg hx
  let η := vertexMeasure ν x.2 (MultipartiteProfiles.dust x)
  have hmass (n : ℕ) :
      (prefixMeasure ν x.2 (MultipartiteProfiles.dust x) n).real Set.univ +
        (tailMeasure ν x.2 n).real Set.univ = η.real Set.univ := by
    rw [prefixMeasure_mass ν x.2 hp _ hs, tailMeasure_mass ν x.2 hp hsum,
      vertexMeasure_mass ν x.2 hp hsum _ hs]
    ring
  have hlimit : Filter.Tendsto (fun n => MultipartiteProfiles.actualDustValue n x +
      η.real Set.univ * (tailMeasure ν x.2 n).real Set.univ)
      Filter.atTop (nhds (MultipartiteProfiles.limitValue x)) := by
    simpa using (MultipartiteProfiles.actualDustValue_tendsto hx).add
      ((tailMeasure_mass_tendsto_zero ν x.2 hp hsum).const_mul (η.real Set.univ))
  obtain ⟨n, hn⟩ := (hlimit.eventually_lt_const
    (show MultipartiteProfiles.limitValue x < MultipartiteProfiles.limitValue x + ε / 2 by
      linarith)).exists
  obtain ⟨μ, hf, hμ, hc⟩ := exists_prefix_partition ν hx n (ε / 2) (by linarith)
  let (k : ℕ) : IsFiniteMeasure (μ k) := hf k
  have := prefixMeasure_finite ν x.2 hsum (MultipartiteProfiles.dust x) n
  have := tailMeasure_finite ν x.2 hsum n
  have : IsFiniteMeasure (PhysicalPrimal.tailDemand
      (prefixMeasure ν x.2 (MultipartiteProfiles.dust x) n) (tailMeasure ν x.2 n) edgeSet) := by
    unfold PhysicalPrimal.tailDemand
    infer_instance
  have hrepair := PhysicalPrimal.pairRepair_graph
    (prefixMeasure ν x.2 (MultipartiteProfiles.dust x) n) (tailMeasure ν x.2 n)
    edgeSet edgeSet_measurable edgeSet_swap μ hμ
  refine ⟨PhysicalPrimal.pairRepair μ (PhysicalPrimal.tailDemand
    (prefixMeasure ν x.2 (MultipartiteProfiles.dust x) n) (tailMeasure ν x.2 n) edgeSet),
    fun k => PhysicalPrimal.pairRepair_finite μ _ k, ?_, ?_⟩
  · rw [vertexMeasure_eq_prefix_add_tail ν x.2 (MultipartiteProfiles.dust x) n]
    exact hrepair.1
  · rw [hmass] at hrepair
    linarith [hrepair.2]
end Erdos1017.MultipartiteCountableMeasure
end
end
-- MultipartiteCountableKernel
section
noncomputable section
namespace Erdos1017.MultipartiteCountableMeasure
open MeasureTheory
open scoped BigOperators
local instance : MeasurableSpace Label := ⊤
def kernel (D : MultipartiteCountableDual.Coefficients) : Label → Label → ℝ
  | .inl none, .inl none => 0
  | .inl none, .inl (some j) => MultipartiteCountableDual.head D j
  | .inl (some i), .inl none => MultipartiteCountableDual.head D i
  | .inl (some i), .inl (some j) => -(if i < j then MultipartiteCountableDual.pair D i j
      else if j < i then MultipartiteCountableDual.pair D j i else 0)
  | .inl none, .inr _ => MultipartiteCountableDual.linear D
  | .inr _, .inl none => MultipartiteCountableDual.linear D
  | .inl (some i), .inr _ => -MultipartiteCountableDual.incident D i
  | .inr _, .inl (some i) => -MultipartiteCountableDual.incident D i
  | .inr _, .inr _ => -MultipartiteCountableDual.penalty D
theorem kernel_embed (D : MultipartiteCountableDual.Coefficients) (n : ℕ)
    (a b : DustCommonRealization.Label n) :
    kernel D (embedLabel n a) (embedLabel n b) =
      DustCommonRealization.kernel (MultipartiteCountableDual.restrict n D) a b := by
  rcases a with a | a <;> rcases b with b | b
  · cases a <;> cases b <;> rfl
  · cases a <;> rfl
  · cases b <;> rfl
  · rfl
theorem norm_kernel_le_one {D : MultipartiteCountableDual.Coefficients}
    (hD : D ∈ MultipartiteCountableDual.feasible) (a b : Label) : ‖kernel D a b‖ ≤ 1 := by
  have hc (c : MultipartiteCountableDual.Coordinate) : ‖D c‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hD.1.1 c)]
    exact hD.1.2 c
  rcases a with a | a <;> rcases b with b | b
  · cases a <;> cases b
    · simp [kernel]
    · exact hc _
    · exact hc _
    · simp only [kernel, norm_neg]
      split_ifs <;> first | exact hc _ | norm_num
  · cases a
    · exact hc _
    · simpa only [kernel, norm_neg, MultipartiteCountableDual.incident] using
        hc (.inr (.inr (.inl _)))
  · cases b
    · exact hc _
    · simpa only [kernel, norm_neg, MultipartiteCountableDual.incident] using
        hc (.inr (.inr (.inl _)))
  · simpa only [kernel, norm_neg, MultipartiteCountableDual.penalty] using
      hc (.inr (.inr (.inr true)))
theorem exists_prefix_labels {k : ℕ} (v : Fin k → Label) :
    ∃ (n : ℕ) (w : Fin k → DustCommonRealization.Label n), ∀ i, embedLabel n (w i) = v i := by
  classical
  let rank : Label → ℕ
    | .inl (some i) => i + 1
    | _ => 0
  let n := Finset.univ.sup (fun i => rank (v i))
  have hbound (i : Fin k) : rank (v i) ≤ n :=
    Finset.le_sup (f := fun i => rank (v i)) (Finset.mem_univ i)
  have hex (i : Fin k) : ∃ a : DustCommonRealization.Label n, embedLabel n a = v i := by
    have hi := hbound i
    cases hvi : v i with
    | inl a =>
      cases a with
      | none => exact ⟨.inl none, rfl⟩
      | some j =>
        rw [hvi] at hi
        exact ⟨.inl (some ⟨j, by change j + 1 ≤ n at hi; omega⟩), rfl⟩
    | inr u => exact ⟨.inr u, rfl⟩
  choose w hw using hex
  exact ⟨n, w, hw⟩
theorem physical_clique_test {Ω : Type*} {k : ℕ}
    {D : MultipartiteCountableDual.Coefficients} (hD : D ∈ MultipartiteCountableDual.feasible)
    (v : Fin k → Label × Ω)
    (hv : ∀ i j, i ≠ j → PhysicalCellLift.Adj ({.inr ()} : Finset Label) (v i) (v j)) :
    PhysicalPrimal.charge (fun z => kernel D z.1.1 z.2.1) v ≤ 1 := by
  obtain ⟨n, w, hw⟩ := exists_prefix_labels (fun i => (v i).1)
  have hi (a : Option (Fin n)) (i j : Fin k) (hia : w i = .inl a)
      (hja : w j = .inl a) : i = j := by
    by_contra hij
    have h := (hv i j hij).2
    rw [← hw i, ← hw j, hia, hja] at h
    simp [embedLabel] at h
  have hc := DustCommonRealization.kernel_charge_le_one
    (MultipartiteCountableDual.restrict n D)
    (MultipartiteCountableDual.restrict_mem_feasible hD n) w hi
  convert hc using 1
  unfold PhysicalPrimal.charge
  congr 1
  apply Finset.sum_congr rfl
  intro ij _
  dsimp only
  rw [← hw ij.val.1, ← hw ij.val.2, kernel_embed]
variable {Ω : Type*} [MeasurableSpace Ω]
def physicalKernel (D : MultipartiteCountableDual.Coefficients)
    (z : (Label × Ω) × (Label × Ω)) : ℝ := kernel D z.1.1 z.2.1
theorem physicalKernel_measurable (D : MultipartiteCountableDual.Coefficients) :
    Measurable (physicalKernel (Ω := Ω) D) :=
  (measurable_of_countable (fun z : Label × Label => kernel D z.1 z.2)).comp
    (measurable_fst.fst.prodMk measurable_snd.fst)
theorem physicalKernel_integrable {D : MultipartiteCountableDual.Coefficients}
    (hD : D ∈ MultipartiteCountableDual.feasible)
    (ρ : Measure ((Label × Ω) × (Label × Ω))) [IsFiniteMeasure ρ] :
    Integrable (physicalKernel D) ρ := by
  apply (integrable_const (1 : ℝ)).mono' (physicalKernel_measurable D).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z => norm_kernel_le_one hD z.1.1 z.2.1)
end Erdos1017.MultipartiteCountableMeasure
end
end
-- CountableRepeatTests
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
structure RepeatContext (i : ℕ) where
  size : ℕ
  head_lt : i < size
  selection : Selector.Selection size
  head_absent : selection ⟨i, head_lt⟩ = false
  dustCount : ℕ
def RepeatContext.row {i : ℕ} (S : RepeatContext i) (D : Coefficients) : ℝ :=
  MultipartiteDust.head (restrict S.size D) ⟨i, S.head_lt⟩ +
    ∑ j, (DustCellRestriction.headDual (restrict S.size D)).beta ⟨i, S.head_lt⟩ j *
      Selector.bit (S.selection j) -
    (S.dustCount : ℝ) * MultipartiteDust.incident (restrict S.size D) ⟨i, S.head_lt⟩
def RepeatContext.charge {i : ℕ} (S : RepeatContext i) (D : Coefficients) : ℝ :=
  MultipartiteDust.charge (restrict S.size D) S.selection S.dustCount
theorem RepeatContext.default_test {i : ℕ} (S : RepeatContext i)
    {D : Coefficients} (hD : D ∈ feasible) (r : ℕ) :
    (r : ℝ) * S.row D + S.charge D - head D i * r * ((r : ℝ) - 1) / 2 ≤ 1 := by
  have h := MultipartiteDust.single_head_count_test (restrict S.size D)
    (restrict_mem_feasible hD S.size) S.selection ⟨i, S.head_lt⟩ S.head_absent r S.dustCount
  convert h using 1
  unfold RepeatContext.row RepeatContext.charge MultipartiteDust.charge MultipartiteDust.objective
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    zero_div, sub_zero, MultipartiteDust.head, restrict]
  ring
theorem RepeatContext.zero_test {i : ℕ} (S : RepeatContext i)
    {D : Coefficients} (hD : D ∈ feasible) : S.charge D ≤ 1 := by
  simpa using S.default_test hD 0
theorem RepeatContext.one_test {i : ℕ} (S : RepeatContext i)
    {D : Coefficients} (hD : D ∈ feasible) : S.row D + S.charge D ≤ 1 := by
  simpa using S.default_test hD 1
theorem RepeatContext.row_le_head {i : ℕ} (S : RepeatContext i)
    {D : Coefficients} (hD : D ∈ feasible) : S.row D ≤ head D i := by
  have hC := restrict_mem_feasible hD S.size
  have hsum : (∑ j, (DustCellRestriction.headDual (restrict S.size D)).beta
      ⟨i, S.head_lt⟩ j * Selector.bit (S.selection j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    apply mul_nonpos_of_nonpos_of_nonneg (MultipartiteDust.head_pair_nonpos _ hC _ _)
    cases S.selection j <;> norm_num [Selector.bit]
  have hdust : 0 ≤ (S.dustCount : ℝ) * MultipartiteDust.incident
      (restrict S.size D) ⟨i, S.head_lt⟩ :=
    mul_nonneg (Nat.cast_nonneg _) (hC.1.1 (.inr (.inr (.inl ⟨i, S.head_lt⟩))))
  change head D i + _ - _ ≤ head D i
  linarith
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableRepeatPenalty
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
def repeatThreshold {i : ℕ} (D : Coefficients) (S : RepeatContext i) (r : ℕ) : ℝ :=
  ((r : ℝ) * S.row D + S.charge D - 1) / ((r : ℝ) * ((r : ℝ) - 1) / 2)
def repeatValues (D : Coefficients) (i : ℕ) : Set ℝ :=
  insert 0 {a | ∃ (S : RepeatContext i) (r : ℕ), 2 ≤ r ∧ a = repeatThreshold D S r}
def repeatPenalty (D : Coefficients) (i : ℕ) : ℝ := sSup (repeatValues D i)
def twoRepeatValues (D : Coefficients) (i : ℕ) : Set ℝ :=
  insert 0 (Set.range (fun S : RepeatContext i => 2 * S.row D + S.charge D - 1))
def twoRepeatPenalty (D : Coefficients) (i : ℕ) : ℝ := sSup (twoRepeatValues D i)
theorem repeat_denominator_pos {r : ℕ} (hr : 2 ≤ r) :
    0 < (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
theorem repeatThreshold_le_iff {i : ℕ} (D : Coefficients) (S : RepeatContext i)
    {r : ℕ} (hr : 2 ≤ r) (P : ℝ) :
    repeatThreshold D S r ≤ P ↔
      (r : ℝ) * S.row D + S.charge D - P * r * ((r : ℝ) - 1) / 2 ≤ 1 := by
  rw [repeatThreshold, div_le_iff₀ (repeat_denominator_pos hr)]
  constructor <;> intro h <;> nlinarith
theorem repeatValues_bddAbove {D : Coefficients} (hD : D ∈ feasible) (i : ℕ) :
    BddAbove (repeatValues D i) := by
  refine ⟨head D i, ?_⟩
  intro a ha
  rcases ha with rfl | ⟨S, r, hr, rfl⟩
  · exact hD.1.1 _
  · exact (repeatThreshold_le_iff D S hr _).mpr (S.default_test hD r)
theorem repeatPenalty_nonneg {D : Coefficients} (hD : D ∈ feasible) (i : ℕ) :
    0 ≤ repeatPenalty D i :=
  le_csSup (repeatValues_bddAbove hD i) (Set.mem_insert 0 _)
theorem repeatPenalty_le_head {D : Coefficients} (hD : D ∈ feasible) (i : ℕ) :
    repeatPenalty D i ≤ head D i := by
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro a ha
  rcases ha with rfl | ⟨S, r, hr, rfl⟩
  · exact hD.1.1 _
  · exact (repeatThreshold_le_iff D S hr _).mpr (S.default_test hD r)
theorem repeatPenalty_test {D : Coefficients} (hD : D ∈ feasible) {i : ℕ}
    (S : RepeatContext i) (r : ℕ) :
    (r : ℝ) * S.row D + S.charge D - repeatPenalty D i * r * ((r : ℝ) - 1) / 2 ≤ 1 := by
  by_cases hr : 2 ≤ r
  · apply (repeatThreshold_le_iff D S hr _).mp
    exact le_csSup (repeatValues_bddAbove hD i) (Or.inr ⟨S, r, hr, rfl⟩)
  · have hsmall : r = 0 ∨ r = 1 := by omega
    rcases hsmall with rfl | rfl
    · simpa using S.zero_test hD
    · simpa using S.one_test hD
theorem repeatPenalty_le_of_tests (D : Coefficients) (i : ℕ) (P : ℝ) (hP : 0 ≤ P)
    (htest : ∀ (S : RepeatContext i) (r : ℕ),
      (r : ℝ) * S.row D + S.charge D - P * r * ((r : ℝ) - 1) / 2 ≤ 1) :
    repeatPenalty D i ≤ P := by
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro a ha
  rcases ha with rfl | ⟨S, r, hr, rfl⟩
  · exact hP
  · exact (repeatThreshold_le_iff D S hr P).mpr (htest S r)
theorem twoRepeatValues_bddAbove {D : Coefficients} (hD : D ∈ feasible) (i : ℕ) :
    BddAbove (twoRepeatValues D i) := by
  refine ⟨head D i, ?_⟩
  intro a ha
  rcases ha with rfl | ⟨S, rfl⟩
  · exact hD.1.1 _
  · linarith [S.one_test hD, S.row_le_head hD]
theorem twoRepeatPenalty_nonneg {D : Coefficients} (hD : D ∈ feasible) (i : ℕ) :
    0 ≤ twoRepeatPenalty D i :=
  le_csSup (twoRepeatValues_bddAbove hD i) (Set.mem_insert 0 _)
theorem twoRepeatPenalty_le_head {D : Coefficients} (hD : D ∈ feasible) (i : ℕ) :
    twoRepeatPenalty D i ≤ head D i := by
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro a ha
  rcases ha with rfl | ⟨S, rfl⟩
  · exact hD.1.1 _
  · linarith [S.one_test hD, S.row_le_head hD]
theorem twoRepeatPenalty_test {D : Coefficients} (hD : D ∈ feasible) {i : ℕ}
    (S : RepeatContext i) :
    2 * S.row D + S.charge D - twoRepeatPenalty D i ≤ 1 := by
  have h : 2 * S.row D + S.charge D - 1 ≤ twoRepeatPenalty D i :=
    le_csSup (twoRepeatValues_bddAbove hD i) (Or.inr ⟨S, rfl⟩)
  linarith
theorem twoRepeatPenalty_le_repeatPenalty {D : Coefficients} (hD : D ∈ feasible) (i : ℕ) :
    twoRepeatPenalty D i ≤ repeatPenalty D i := by
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro a ha
  rcases ha with rfl | ⟨S, rfl⟩
  · exact repeatPenalty_nonneg hD i
  · have h := repeatPenalty_test hD S 2
    norm_num at h
    linarith
theorem twoRepeatPenalty_all_tests {D : Coefficients} (hD : D ∈ feasible) {i : ℕ}
    (hi : head D i < 1) (hhalf : 1 / 2 < twoRepeatPenalty D i)
    (S : RepeatContext i) (r : ℕ) :
    (r : ℝ) * S.row D + S.charge D - twoRepeatPenalty D i * r * ((r : ℝ) - 1) / 2 ≤ 1 := by
  by_cases hr : r ≤ 2
  · have hsmall : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hsmall with rfl | rfl | rfl
    · simpa using S.zero_test hD
    · simpa using S.one_test hD
    · have htwo := twoRepeatPenalty_test hD S
      norm_num at ⊢
      nlinarith
  · have hr' : (3 : ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
    have hrow : S.row D < 1 := (S.row_le_head hD).trans_lt hi
    have hK : 0 ≤ twoRepeatPenalty D i := twoRepeatPenalty_nonneg hD i
    have hprod := mul_nonneg hK (show 0 ≤ (r : ℝ) - 3 by linarith)
    have hnegative : S.row D - twoRepeatPenalty D i * ((r : ℝ) + 1) / 2 ≤ 0 := by
      nlinarith
    have hinc := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (r : ℝ) - 2 by linarith) hnegative
    have htwo := twoRepeatPenalty_test hD S
    nlinarith
theorem repeatPenalty_eq_twoRepeatPenalty {D : Coefficients} (hD : D ∈ feasible) {i : ℕ}
    (hi : head D i < 1) (hhalf : 1 / 2 < twoRepeatPenalty D i) :
    repeatPenalty D i = twoRepeatPenalty D i := by
  apply le_antisymm
  · exact repeatPenalty_le_of_tests D i _ (twoRepeatPenalty_nonneg hD i)
      (twoRepeatPenalty_all_tests hD hi hhalf)
  · exact twoRepeatPenalty_le_repeatPenalty hD i
end Erdos1017.MultipartiteCountableDual
end
end
-- DustTypeCompletion
section
noncomputable section
namespace Erdos1017.MultipartiteDust
open scoped BigOperators
theorem charge_erase_head {m : ℕ} (C : Coefficients m) (i : Fin m)
    (X : Selector.Selection m) (k : ℕ) :
    charge C X k = charge C (eraseSelection X i) k + Selector.bit (X i) *
      (head C i + ∑ j, (DustCellRestriction.headDual C).beta i j * Selector.bit (X j) -
        (k : ℝ) * incident C i) := by
  let p : Fin m → ℝ := fun j => Selector.bit (eraseSelection X i j)
  have hpi : p i = 0 := by simp [p, eraseSelection, Selector.bit]
  have hback : Function.update p i (Selector.bit (X i)) = fun j => Selector.bit (X j) := by
    funext j
    by_cases hj : j = i <;> simp [p, eraseSelection, hj, Function.update_of_ne]
  have hrow : (∑ j, (DustCellRestriction.headDual C).beta i j * p j) =
      ∑ j, (DustCellRestriction.headDual C).beta i j * Selector.bit (X j) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp only [(DustCellRestriction.headDual C).beta_diag, zero_mul]
    · simp [p, eraseSelection, hj]
  have hobj : objective (Function.update p i (Selector.bit (X i))) (k : ℝ) C =
      objective p (k : ℝ) C + Selector.bit (X i) *
        (head C i + ∑ j, (DustCellRestriction.headDual C).beta i j * p j -
          (k : ℝ) * incident C i) := by
    rw [objective_add_head C i p hpi]
    conv_rhs => rw [objective_dust_split C p, DustCellRestriction.headDual_objective]
    ring
  rw [hback, hrow] at hobj
  rw [DustCellBridge.charge_eq_objective, DustCellBridge.charge_eq_objective, hobj]
  dsimp only [p]
  ring
def completeType {m : ℕ} (C : Coefficients m) (i : Fin m) (P : ℝ)
    (q : Fin 2 → ℝ) : Coefficients m
  | .inl j => head C j
  | .inr (.inl (j, k)) => pair C j k
  | .inr (.inr (.inl j)) =>
      (if j = i then P else -(DustCellRestriction.headDual C).beta i j) * q 0 + incident C j * q 1
  | .inr (.inr (.inr false)) => head C i * q 0 + linear C * q 1
  | .inr (.inr (.inr true)) =>
      P * q 0 ^ 2 + 2 * incident C i * q 0 * q 1 + penalty C * q 1 ^ 2
theorem completeType_charge {m : ℕ} (C : Coefficients m) (i : Fin m) (P : ℝ)
    (q : Fin 2 → ℝ) (X : Selector.Selection m) (k : ℕ) :
    charge (completeType C i P q) X k = charge C X 0 +
      (k : ℝ) * ((head C i + ∑ j, (DustCellRestriction.headDual C).beta i j *
          Selector.bit (X j) - P * Selector.bit (X i)) * q 0 +
        (linear C - ∑ j, incident C j * Selector.bit (X j)) * q 1) -
      (k : ℝ) * ((k : ℝ) - 1) *
        (P * q 0 ^ 2 + 2 * incident C i * q 0 * q 1 + penalty C * q 1 ^ 2) / 2 := by
  have hinc : (∑ j, incident (completeType C i P q) j * Selector.bit (X j)) =
      (P * Selector.bit (X i) -
        ∑ j, (DustCellRestriction.headDual C).beta i j * Selector.bit (X j)) * q 0 +
        (∑ j, incident C j * Selector.bit (X j)) * q 1 := by
    have ht (j : Fin m) : incident (completeType C i P q) j * Selector.bit (X j) =
        (if j = i then P * Selector.bit (X i) else 0) * q 0 -
          (DustCellRestriction.headDual C).beta i j * Selector.bit (X j) * q 0 +
          incident C j * Selector.bit (X j) * q 1 := by
      by_cases hj : j = i
      · subst j
        simp only [incident, completeType, ↓reduceIte,
          (DustCellRestriction.headDual C).beta_diag, zero_mul]
        ring
      · simp only [incident, completeType, hj, ↓reduceIte, zero_mul, zero_sub]
        ring
    simp_rw [ht]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  unfold charge
  rw [hinc]
  simp only [head, pair, linear, penalty, completeType, Nat.cast_zero, zero_mul,
    mul_zero, add_zero]
  ring
theorem retained_type_count_test {m : ℕ} (C : Coefficients m) (i : Fin m) (P : ℝ)
    (htest : ∀ X : Selector.Selection m, X i = false → ∀ r d : ℕ,
      (r : ℝ) * (head C i + ∑ j, (DustCellRestriction.headDual C).beta i j *
          Selector.bit (X j) - (d : ℝ) * incident C i) + charge C X d -
        P * r * ((r : ℝ) - 1) / 2 ≤ 1)
    (X : Selector.Selection m) (n d : ℕ) :
    charge C X 0 + (n : ℝ) *
      (head C i + ∑ j, (DustCellRestriction.headDual C).beta i j * Selector.bit (X j) -
        P * Selector.bit (X i)) +
      (d : ℝ) * (linear C - ∑ j, incident C j * Selector.bit (X j)) -
      incident C i * n * d - P * n * ((n : ℝ) - 1) / 2 -
      penalty C * d * ((d : ℝ) - 1) / 2 ≤ 1 := by
  have hrow : (∑ j, (DustCellRestriction.headDual C).beta i j *
      Selector.bit (eraseSelection X i j)) =
      ∑ j, (DustCellRestriction.headDual C).beta i j * Selector.bit (X j) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp only [(DustCellRestriction.headDual C).beta_diag, zero_mul]
    · simp [eraseSelection, hj]
  have hdel := charge_erase_head C i X d
  have hdust : charge C X d = charge C X 0 +
      (d : ℝ) * (linear C - ∑ j, incident C j * Selector.bit (X j)) -
      penalty C * d * ((d : ℝ) - 1) / 2 := by
    unfold charge
    norm_num
  cases hXi : X i
  · have h := htest (eraseSelection X i) (by simp [eraseSelection]) n d
    rw [hrow] at h
    have hb : Selector.bit (X i) = 0 := by simp [hXi, Selector.bit]
    simp only [hb, zero_mul, add_zero] at hdel
    simp only [show Selector.bit false = 0 from rfl, mul_zero, sub_zero]
    nlinarith [h]
  · have h := htest (eraseSelection X i) (by simp [eraseSelection]) (n + 1) d
    rw [hrow] at h
    have hb : Selector.bit (X i) = 1 := by simp [hXi, Selector.bit]
    simp only [hb, one_mul] at hdel
    simp only [show Selector.bit true = 1 from rfl, mul_one]
    push_cast at h
    nlinarith [h]
theorem completeType_tests {m : ℕ} (C : Coefficients m) (i : Fin m) (P : ℝ)
    (htest : ∀ X : Selector.Selection m, X i = false → ∀ r d : ℕ,
      (r : ℝ) * (head C i + ∑ j, (DustCellRestriction.headDual C).beta i j *
          Selector.bit (X j) - (d : ℝ) * incident C i) + charge C X d -
        P * r * ((r : ℝ) - 1) / 2 ≤ 1)
    (q : Fin 2 → ℝ) (hq₀ : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1) :
    ∀ X k, charge (completeType C i P q) X k ≤ 1 := by
  intro X k
  rw [completeType_charge]
  apply two_type_average_le_one q hq₀ hq
  exact retained_type_count_test C i P htest X
theorem completeType_box {m : ℕ} (C : Coefficients m) (hC : C ∈ feasible m)
    (i : Fin m) (P : ℝ) (hP : 0 ≤ P ∧ P ≤ 1)
    (q : Fin 2 → ℝ) (hq₀ : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1) :
    completeType C i P q ∈ Set.Icc 0 1 := by
  have hqsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq
  have hcoef (c : Coordinate m) : 0 ≤ C c ∧ C c ≤ 1 := ⟨hC.1.1 c, hC.1.2 c⟩
  have hmix (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
      0 ≤ a * q 0 + b * q 1 ∧ a * q 0 + b * q 1 ≤ 1 := by
    constructor
    · exact add_nonneg (mul_nonneg ha.1 (hq₀ 0)) (mul_nonneg hb.1 (hq₀ 1))
    · nlinarith [mul_le_mul_of_nonneg_right ha.2 (hq₀ 0),
        mul_le_mul_of_nonneg_right hb.2 (hq₀ 1)]
  have hcross (j : Fin m) : 0 ≤ (if j = i then P else
      -(DustCellRestriction.headDual C).beta i j) ∧
      (if j = i then P else -(DustCellRestriction.headDual C).beta i j) ≤ 1 := by
    split_ifs
    · exact hP
    · dsimp only [DustCellRestriction.headDual]
      rw [neg_neg]
      split_ifs <;> first | exact hcoef _ | exact ⟨le_rfl, zero_le_one⟩
  have hc : 0 ≤ incident C i ∧ incident C i ≤ 1 := hcoef (.inr (.inr (.inl i)))
  have hp : 0 ≤ penalty C ∧ penalty C ≤ 1 := hcoef (.inr (.inr (.inr true)))
  have hpen : 0 ≤ P * q 0 ^ 2 + 2 * incident C i * q 0 * q 1 + penalty C * q 1 ^ 2 ∧
      P * q 0 ^ 2 + 2 * incident C i * q 0 * q 1 + penalty C * q 1 ^ 2 ≤ 1 := by
    constructor
    · exact add_nonneg (add_nonneg (mul_nonneg hP.1 (sq_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.1) (hq₀ 0)) (hq₀ 1)))
        (mul_nonneg hp.1 (sq_nonneg _))
    · have hprod := mul_le_mul_of_nonneg_right hc.2 (mul_nonneg (hq₀ 0) (hq₀ 1))
      have hsquare : q 0 ^ 2 + 2 * q 0 * q 1 + q 1 ^ 2 = 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hP.2 (sq_nonneg (q 0)),
        mul_le_mul_of_nonneg_right hp.2 (sq_nonneg (q 1))]
  have hb (c : Coordinate m) : 0 ≤ completeType C i P q c ∧ completeType C i P q c ≤ 1 := by
    rcases c with j | (⟨j, l⟩ | (j | b))
    · exact hcoef (.inl j)
    · exact hcoef (.inr (.inl (j, l)))
    · exact hmix _ _ (hcross j) (hcoef (.inr (.inr (.inl j))))
    · cases b
      · exact hmix _ _ (hcoef (.inl i)) (hcoef (.inr (.inr (.inr false))))
      · exact hpen
  exact ⟨fun c => (hb c).1, fun c => (hb c).2⟩
theorem completeType_objective {m : ℕ} (C : Coefficients m) (i : Fin m) (P : ℝ)
    (q : Fin 2 → ℝ) (p : Fin m → ℝ) (s : ℝ) :
    objective p s (completeType C i P q) = objective p 0 C +
      s * ((head C i + ∑ j, (DustCellRestriction.headDual C).beta i j * p j -
          P * p i) * q 0 + (linear C - ∑ j, incident C j * p j) * q 1) -
      (P * q 0 ^ 2 + 2 * incident C i * q 0 * q 1 + penalty C * q 1 ^ 2) * s ^ 2 / 2 := by
  have hinc : (∑ j, incident (completeType C i P q) j * p j) =
      (P * p i - ∑ j, (DustCellRestriction.headDual C).beta i j * p j) * q 0 +
        (∑ j, incident C j * p j) * q 1 := by
    have ht (j : Fin m) : incident (completeType C i P q) j * p j =
        (if j = i then P * p i else 0) * q 0 -
          (DustCellRestriction.headDual C).beta i j * p j * q 0 +
          incident C j * p j * q 1 := by
      by_cases hj : j = i
      · subst j
        simp only [incident, completeType, ↓reduceIte,
          (DustCellRestriction.headDual C).beta_diag, zero_mul]
        ring
      · simp only [incident, completeType, hj, ↓reduceIte, zero_mul, zero_sub]
        ring
    simp_rw [ht]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  unfold objective
  rw [← Finset.sum_mul, hinc]
  simp only [head, pair, linear, penalty, completeType, mul_zero, add_zero,
    zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_div, sub_zero]
  ring
theorem completeType_loss {m : ℕ} (C : Coefficients m) (i : Fin m) (P : ℝ)
    (q : Fin 2 → ℝ) (p : Fin m → ℝ) (hpi : p i = 0) (x s : ℝ) :
    objective (Function.update p i (x + s * q 0)) (s * q 1) C -
      objective (Function.update p i x) s (completeType C i P q) =
        P * (x * (s * q 0) + (s * q 0) ^ 2 / 2) := by
  have hrow : (∑ j, (DustCellRestriction.headDual C).beta i j *
      Function.update p i x j) = ∑ j, (DustCellRestriction.headDual C).beta i j * p j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp only [(DustCellRestriction.headDual C).beta_diag, zero_mul]
    · simp [Function.update_of_ne, hj]
  have hinc : (∑ j, incident C j * Function.update p i x j) =
      (∑ j, incident C j * p j) + incident C i * x := by
    have ht (j : Fin m) : incident C j * Function.update p i x j =
        incident C j * p j + if j = i then incident C i * x else 0 := by
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne, hpi]
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp
  rw [completeType_objective, objective_add_head C i p hpi,
    objective_add_head C i p hpi, hrow, hinc]
  simp only [Function.update_self, mul_zero, sub_zero]
  ring
end Erdos1017.MultipartiteDust
end
end
-- CountableTypeCompletion
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
def completeType (D : Coefficients) (i : ℕ) (P : ℝ) (q : Fin 2 → ℝ) : Coefficients
  | .inl j => head D j
  | .inr (.inl (j, k)) => pair D j k
  | .inr (.inr (.inl j)) =>
      (if j = i then P else -MultipartiteCountableMeasure.kernel D
        (.inl (some i)) (.inl (some j))) * q 0 + incident D j * q 1
  | .inr (.inr (.inr false)) => head D i * q 0 + linear D * q 1
  | .inr (.inr (.inr true)) =>
      P * q 0 ^ 2 + 2 * incident D i * q 0 * q 1 + penalty D * q 1 ^ 2
theorem restrict_completeType (D : Coefficients) (i : ℕ) (P : ℝ) (q : Fin 2 → ℝ)
    (n : ℕ) (hi : i < n) :
    restrict n (completeType D i P q) = MultipartiteDust.completeType
      (restrict n D) ⟨i, hi⟩ P q := by
  funext c
  rcases c with j | (⟨j, k⟩ | (j | b))
  · rfl
  · rfl
  · have hk : (DustCellRestriction.headDual (restrict n D)).beta ⟨i, hi⟩ j =
        MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j.val)) := by
      exact (MultipartiteCountableMeasure.kernel_embed D n
        (.inl (some ⟨i, hi⟩)) (.inl (some j))).symm
    simp only [restrict, incident, completeType, MultipartiteDust.completeType, hk,
      Fin.ext_iff, MultipartiteDust.incident]
  · cases b <;> rfl
theorem feasible_of_all_restrict (D : Coefficients)
    (hD : ∀ n, restrict n D ∈ MultipartiteDust.feasible n) : D ∈ feasible := by
  have hb (c : Coordinate) : 0 ≤ D c ∧ D c ≤ 1 := by
    rcases c with i | (⟨i, j⟩ | (i | b))
    · exact ⟨(hD (i + 1)).1.1 (.inl ⟨i, by omega⟩),
        (hD (i + 1)).1.2 (.inl ⟨i, by omega⟩)⟩
    · let n := max i j + 1
      have hi : i < n := by dsimp [n]; omega
      have hj : j < n := by dsimp [n]; omega
      exact ⟨(hD n).1.1 (.inr (.inl (⟨i, hi⟩, ⟨j, hj⟩))),
        (hD n).1.2 (.inr (.inl (⟨i, hi⟩, ⟨j, hj⟩)))⟩
    · exact ⟨(hD (i + 1)).1.1 (.inr (.inr (.inl ⟨i, by omega⟩))),
        (hD (i + 1)).1.2 (.inr (.inr (.inl ⟨i, by omega⟩)))⟩
    · exact ⟨(hD 0).1.1 (.inr (.inr (.inr b))), (hD 0).1.2 (.inr (.inr (.inr b)))⟩
  exact ⟨⟨fun c => (hb c).1, fun c => (hb c).2⟩, fun n => (hD n).2⟩
theorem completeType_feasible {D : Coefficients} (hD : D ∈ feasible) (i : ℕ)
    (q : Fin 2 → ℝ) (hq₀ : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1) :
    completeType D i (repeatPenalty D i) q ∈ feasible := by
  have hP : 0 ≤ repeatPenalty D i ∧ repeatPenalty D i ≤ 1 :=
    ⟨repeatPenalty_nonneg hD i, (repeatPenalty_le_head hD i).trans (hD.1.2 _)⟩
  apply feasible_of_all_restrict
  intro n
  let N := max n (i + 1)
  have hi : i < N := by dsimp [N]; omega
  have hN : restrict N (completeType D i (repeatPenalty D i) q) ∈
      MultipartiteDust.feasible N := by
    rw [restrict_completeType D i _ q N hi]
    refine ⟨MultipartiteDust.completeType_box (restrict N D) (restrict_mem_feasible hD N)
      ⟨i, hi⟩ _ hP q hq₀ hq, ?_⟩
    apply MultipartiteDust.completeType_tests _ _ _ _ q hq₀ hq
    intro X hX r d
    exact repeatPenalty_test hD ⟨N, hi, X, hX, d⟩ r
  exact restrict_feasible_of_le _ hN (Nat.le_max_left _ _)
theorem completeType_loss {D : Coefficients} (hD : D ∈ feasible) (i : ℕ)
    (q : Fin 2 → ℝ) (hq₀ : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p) (hpi : p i = 0)
    (x s : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    objective (Function.update p i (x + s * q 0)) (s * q 1) D -
      objective (Function.update p i x) s (completeType D i (repeatPenalty D i) q) =
        repeatPenalty D i * (x * (s * q 0) + (s * q 0) ^ 2 / 2) := by
  have hnonneg (y : ℝ) (hy : 0 ≤ y) : ∀ j, 0 ≤ Function.update p i y j := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hy
    · simpa [Function.update_of_ne, hj] using hp j
  have hold := objective_restrict_tendsto (Function.update p i (x + s * q 0))
    (hnonneg _ (add_nonneg hx (mul_nonneg hs (hq₀ 0))))
    (hsum.update i _) (s * q 1) hD.1
  have hnew := objective_restrict_tendsto (Function.update p i x) (hnonneg _ hx)
    (hsum.update i _) s (completeType_feasible hD i q hq₀ hq).1
  apply tendsto_nhds_unique (hold.sub hnew)
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_gt_atTop i] with n hn
  have hup (y : ℝ) : (fun j : Fin n => Function.update p i y j.val) =
      Function.update (fun j : Fin n => p j.val) ⟨i, hn⟩ y := by
    funext j
    by_cases hj : j.val = i
    · have hji : j = ⟨i, hn⟩ := Fin.ext hj
      subst j
      simp
    · have hji : j ≠ ⟨i, hn⟩ := fun h => hj (congrArg Fin.val h)
      simp [Function.update_of_ne, hj, hji]
  rw [hup, hup, restrict_completeType D i _ q n hn]
  exact (MultipartiteDust.completeType_loss (restrict n D) ⟨i, hn⟩ _ q
    (fun j : Fin n => p j.val) hpi x s).symm
end Erdos1017.MultipartiteCountableDual
end
end
-- DustTwoHeadChord
section
noncomputable section
namespace Erdos1017.MultipartiteDust
open scoped BigOperators
theorem objective_two_heads {m : ℕ} (C : Coefficients m) (i j : Fin m) (hij : i ≠ j)
    (p : Fin m → ℝ) (hpi : p i = 0) (hpj : p j = 0) (u v s : ℝ) :
    objective (Function.update (Function.update p i u) j v) s C = objective p s C +
      u * (head C i + ∑ k, (DustCellRestriction.headDual C).beta i k * p k - s * incident C i) +
      v * (head C j + ∑ k, (DustCellRestriction.headDual C).beta j k * p k - s * incident C j) +
      (DustCellRestriction.headDual C).beta i j * u * v := by
  have hpj' : Function.update p i u j = 0 := by simp [Ne.symm hij, hpj]
  have hrow : (∑ k, (DustCellRestriction.headDual C).beta j k * Function.update p i u k) =
      (∑ k, (DustCellRestriction.headDual C).beta j k * p k) +
        (DustCellRestriction.headDual C).beta j i * u := by
    have ht (k : Fin m) : (DustCellRestriction.headDual C).beta j k * Function.update p i u k =
        (DustCellRestriction.headDual C).beta j k * p k +
          if k = i then (DustCellRestriction.headDual C).beta j i * u else 0 := by
      by_cases hk : k = i <;> simp [hk, Function.update_of_ne, hpi]
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp
  have hinc : (∑ k, incident C k * Function.update p i u k) =
      (∑ k, incident C k * p k) + incident C i * u := by
    have ht (k : Fin m) : incident C k * Function.update p i u k =
        incident C k * p k + if k = i then incident C i * u else 0 := by
      by_cases hk : k = i <;> simp [hk, Function.update_of_ne, hpi]
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp
  rw [objective_add_head C j _ hpj', objective_add_head C i p hpi,
    hrow, hinc,
    objective_dust_split C p s, objective_dust_split C p 0,
    (DustCellRestriction.headDual C).beta_symm j i]
  ring
theorem two_head_chord {m : ℕ} (C : Coefficients m) (i j : Fin m) (hij : i ≠ j)
    (p : Fin m → ℝ) (hpi : p i = 0) (hpj : p j = 0) (x r s : ℝ) :
    (x - r) * objective (Function.update (Function.update p i x) j 0) s C +
      r * objective (Function.update (Function.update p i 0) j x) s C -
      x * objective (Function.update (Function.update p i (x - r)) j r) s C =
        -(DustCellRestriction.headDual C).beta i j * x * r * (x - r) := by
  rw [objective_two_heads C i j hij p hpi hpj,
    objective_two_heads C i j hij p hpi hpj,
    objective_two_heads C i j hij p hpi hpj]
  ring
end Erdos1017.MultipartiteDust
end
end
-- CountableTwoHeadChord
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
def replaceTwo (p : ℕ → ℝ) (i j : ℕ) (u v : ℝ) : ℕ → ℝ :=
  Function.update (Function.update p i u) j v
theorem replaceTwo_replaceTwo (p : ℕ → ℝ) (i j : ℕ) (a b u v : ℝ) :
    replaceTwo (replaceTwo p i j a b) i j u v = replaceTwo p i j u v := by
  funext k
  by_cases hkj : k = j
  · subst k
    simp [replaceTwo]
  · by_cases hki : k = i
    · subst k
      simp [replaceTwo, hkj]
    · simp [replaceTwo, Function.update_of_ne, hkj, hki]
theorem replaceTwo_self (p : ℕ → ℝ) (i j : ℕ) :
    replaceTwo p i j (p i) (p j) = p := by
  funext k
  by_cases hkj : k = j
  · subst k
    simp [replaceTwo]
  · by_cases hki : k = i
    · subst k
      simp [replaceTwo, hkj]
    · simp [replaceTwo, Function.update_of_ne, hkj]
theorem replaceTwo_nonneg (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (i j : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ k, 0 ≤ replaceTwo p i j u v k := by
  intro k
  by_cases hkj : k = j
  · subst k
    simpa [replaceTwo] using hv
  · by_cases hki : k = i
    · subst k
      simpa [replaceTwo, Function.update_of_ne, hkj] using hu
    · simpa [replaceTwo, Function.update_of_ne, hkj, hki] using hp k
theorem replaceTwo_tsum (p : ℕ → ℝ) (hsum : Summable p) (i j : ℕ) (hij : i ≠ j)
    (u v : ℝ) :
    (∑' k, replaceTwo p i j u v k) = (∑' k, p k) - p i - p j + u + v := by
  have h := ((hsum.hasSum.update i u).update j v).tsum_eq
  simp only [Function.update_of_ne (Ne.symm hij)] at h
  change (∑' k, replaceTwo p i j u v k) = _ at h
  rw [h]
  ring
theorem replaceTwo_square_tsum (p : ℕ → ℝ) (hsum : Summable (fun k => (p k) ^ 2))
    (i j : ℕ) (hij : i ≠ j) (u v : ℝ) :
    (∑' k, (replaceTwo p i j u v k) ^ 2) =
      (∑' k, (p k) ^ 2) - (p i) ^ 2 - (p j) ^ 2 + u ^ 2 + v ^ 2 := by
  have heq : (fun k => (replaceTwo p i j u v k) ^ 2) =
      replaceTwo (fun k => (p k) ^ 2) i j (u ^ 2) (v ^ 2) := by
    funext k
    by_cases hkj : k = j
    · subst k
      simp [replaceTwo]
    · by_cases hki : k = i
      · subst k
        simp [replaceTwo, hij]
      · simp [replaceTwo, Function.update_of_ne, hkj, hki]
  rw [heq, replaceTwo_tsum _ hsum i j hij]
theorem two_head_chord {D : Coefficients} (hD : D ∈ feasible)
    (i j : ℕ) (hij : i ≠ j) (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hsum : Summable p) (hpi : p i = 0) (hpj : p j = 0)
    (x r s : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) (hrx : r ≤ x) :
    (x - r) * objective (replaceTwo p i j x 0) s D +
      r * objective (replaceTwo p i j 0 x) s D -
      x * objective (replaceTwo p i j (x - r) r) s D =
        -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) *
          x * r * (x - r) := by
  have ht (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :=
    objective_restrict_tendsto (replaceTwo p i j u v)
      (replaceTwo_nonneg p hp i j u v hu hv) ((hsum.update i u).update j v) s hD.1
  have hlim := (((ht x 0 hx le_rfl).const_mul (x - r)).add
    ((ht 0 x le_rfl hx).const_mul r)).sub
      ((ht (x - r) r (sub_nonneg.mpr hrx) hr).const_mul x)
  apply tendsto_nhds_unique hlim
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_gt_atTop (max i j)] with n hn
  have hi : i < n := lt_of_le_of_lt (Nat.le_max_left _ _) hn
  have hj : j < n := lt_of_le_of_lt (Nat.le_max_right _ _) hn
  have hij' : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
  have hup (u v : ℝ) : (fun k : Fin n => replaceTwo p i j u v k.val) =
      Function.update (Function.update (fun k : Fin n => p k.val) ⟨i, hi⟩ u) ⟨j, hj⟩ v := by
    funext k
    by_cases hkj : k.val = j
    · have hkj' : k = ⟨j, hj⟩ := Fin.ext hkj
      subst k
      simp [replaceTwo]
    · have hkj' : k ≠ ⟨j, hj⟩ := fun h => hkj (congrArg Fin.val h)
      by_cases hki : k.val = i
      · have hki' : k = ⟨i, hi⟩ := Fin.ext hki
        subst k
        simp [replaceTwo, hij, hij']
      · have hki' : k ≠ ⟨i, hi⟩ := fun h => hki (congrArg Fin.val h)
        simp [replaceTwo, Function.update_of_ne, hkj, hki, hkj', hki']
  simp only [hup]
  have hk : (DustCellRestriction.headDual (restrict n D)).beta ⟨i, hi⟩ ⟨j, hj⟩ =
      MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) :=
    (MultipartiteCountableMeasure.kernel_embed D n
      (.inl (some ⟨i, hi⟩)) (.inl (some ⟨j, hj⟩))).symm
  rw [← hk]
  exact (MultipartiteDust.two_head_chord (restrict n D) ⟨i, hi⟩ ⟨j, hj⟩ hij'
    (fun k : Fin n => p k.val) hpi hpj x r s).symm
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableHeadEndpoints
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem exists_head_endpoint {D : Coefficients} (hD : D ∈ feasible)
    (i j : ℕ) (hij : i ≠ j) (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hsum : Summable p) (hpi : p i = 0) (hpj : p j = 0)
    (u v x s : ℝ) (hu : 0 < u) (hv : 0 < v) (hx : 0 ≤ x)
    (hx2 : x ^ 2 = u ^ 2 + v ^ 2) (hs : 0 ≤ s)
    (hpair : repeatPenalty D i ≤
      -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j))) :
    ∃ E ∈ feasible,
      objective (replaceTwo p i j u v) s D ≤
        objective (replaceTwo p i j x 0) (s + u + v - x) E ∨
      objective (replaceTwo p i j u v) s D ≤
        objective (replaceTwo p i j 0 x) (s + u + v - x) E := by
  have hvx : v < x := by nlinarith [sq_pos_of_pos hu]
  have hδ : 0 < u + v - x := by nlinarith [mul_pos hu hv]
  let S := s + u + v - x
  have hS : 0 < S := by dsimp [S]; linarith
  let q : Fin 2 → ℝ := fun k => if k = 0 then (u + v - x) / S else s / S
  have hq₀ (k : Fin 2) : 0 ≤ q k := by
    dsimp only [q]
    split_ifs <;> positivity
  have hq : ∑ k, q k = 1 := by
    rw [Fin.sum_univ_two]
    change (u + v - x) / S + s / S = 1
    rw [← add_div, show (u + v - x) + s = S by dsimp [S]; ring, div_self hS.ne']
  have hq0 : S * q 0 = u + v - x := by
    simp only [q, ↓reduceIte]
    field_simp
  have hq1 : S * q 1 = s := by
    norm_num [q]
    field_simp
  let E := completeType D i (repeatPenalty D i) q
  have hE : E ∈ feasible := completeType_feasible hD i q hq₀ hq
  have hloss := completeType_loss hD i q hq₀ hq
    (Function.update p j v) (fun k => by
      by_cases hk : k = j
      · subst k; simpa using hv.le
      · simpa [Function.update_of_ne, hk] using hp k)
    (hsum.update j v) (by simp [hij, hpi]) (x - v) S (by linarith) hS.le
  rw [hq0, hq1] at hloss
  have hold : Function.update (Function.update p j v) i (x - v + (u + v - x)) =
      replaceTwo p i j u v := by
    rw [show x - v + (u + v - x) = u by ring, Function.update_comm (Ne.symm hij)]
    rfl
  have hvirtual : Function.update (Function.update p j v) i (x - v) =
      replaceTwo p i j (x - v) v := Function.update_comm (Ne.symm hij) _ _ _
  rw [hold, hvirtual] at hloss
  have hchord := two_head_chord hE i j hij p hp hsum hpi hpj x v S hx hv.le hvx.le
  have hkernel : MultipartiteCountableMeasure.kernel E (.inl (some i)) (.inl (some j)) =
      MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) := by
    simp only [MultipartiteCountableMeasure.kernel, pair, E, completeType]
  rw [hkernel] at hchord
  have hgeom : (x - v) * (u + v - x) + (u + v - x) ^ 2 / 2 = v * (x - v) := by
    nlinarith
  rw [hgeom] at hloss
  have hgap : 0 ≤ (-MultipartiteCountableMeasure.kernel D
      (.inl (some i)) (.inl (some j)) - repeatPenalty D i) * x * v * (x - v) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hpair) hx) hv.le) (by linarith)
  refine ⟨E, hE, ?_⟩
  by_contra h
  push Not at h
  have h₀ := mul_lt_mul_of_pos_left h.1 (show 0 < x - v by linarith)
  have h₁ := mul_lt_mul_of_pos_left h.2 hv
  have hsumlt := add_lt_add h₀ h₁
  have heq : (x - v) * objective (replaceTwo p i j x 0) S E +
      v * objective (replaceTwo p i j 0 x) S E -
      x * objective (replaceTwo p i j u v) s D =
        (-MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) -
          repeatPenalty D i) * x * v * (x - v) := by
    nlinarith [hloss]
  nlinarith [heq]
end Erdos1017.MultipartiteCountableDual
end
end
-- DustReindex
section
noncomputable section
namespace Erdos1017.MultipartiteDust
open scoped BigOperators
def reindexDual {m n : ℕ} (e : Fin m ≃ Fin n) (D : Selector.Dual n) : Selector.Dual m where
  alpha i := D.alpha (e i)
  beta i j := D.beta (e i) (e j)
  beta_symm i j := D.beta_symm (e i) (e j)
  beta_diag i := D.beta_diag (e i)
theorem reindexDual_objective {m n : ℕ} (e : Fin m ≃ Fin n) (D : Selector.Dual n)
    (p : Fin m → ℝ) :
    Selector.objective p (reindexDual e D) = Selector.objective (fun j => p (e.symm j)) D := by
  have hfirst : (∑ i, D.alpha (e i) * p i) = ∑ j, D.alpha j * p (e.symm j) := by
    simpa using e.sum_comp (fun j => D.alpha j * p (e.symm j))
  have hpair : (∑ i, ∑ j, D.beta (e i) (e j) * (p i * p j)) =
      ∑ i, ∑ j, D.beta i j * (p (e.symm i) * p (e.symm j)) := by
    have hrow (i : Fin m) : (∑ j, D.beta (e i) (e j) * (p i * p j)) =
        ∑ j, D.beta (e i) j * (p i * p (e.symm j)) := by
      simpa using e.sum_comp (fun j => D.beta (e i) j * (p i * p (e.symm j)))
    simp_rw [hrow]
    simpa using e.sum_comp (fun i => ∑ j, D.beta i j * (p (e.symm i) * p (e.symm j)))
  simp only [Selector.objective, reindexDual, hfirst, hpair]
def reindexHead {m n : ℕ} (e : Fin m ≃ Fin n) (C : Coefficients n) : Coefficients m
  | .inl i => head C (e i)
  | .inr (.inl (i, j)) => -(DustCellRestriction.headDual C).beta (e i) (e j)
  | .inr (.inr (.inl i)) => incident C (e i)
  | .inr (.inr (.inr false)) => linear C
  | .inr (.inr (.inr true)) => penalty C
theorem headDual_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (C : Coefficients n) :
    DustCellRestriction.headDual (reindexHead e C) = reindexDual e (DustCellRestriction.headDual C) := by
  have ha : (DustCellRestriction.headDual (reindexHead e C)).alpha =
      (reindexDual e (DustCellRestriction.headDual C)).alpha := rfl
  have hb : (DustCellRestriction.headDual (reindexHead e C)).beta =
      (reindexDual e (DustCellRestriction.headDual C)).beta := by
    funext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [DustCellRestriction.headDual, reindexHead, reindexDual, pair, h]
    · simp [DustCellRestriction.headDual, reindexHead, reindexDual, pair]
    · change -(if i < j then -(DustCellRestriction.headDual C).beta (e i) (e j) else
        if j < i then -(DustCellRestriction.headDual C).beta (e j) (e i) else 0) =
        (DustCellRestriction.headDual C).beta (e i) (e j)
      simp [h, not_lt_of_gt h, Selector.Dual.beta_symm]
  cases hD : DustCellRestriction.headDual (reindexHead e C)
  cases hE : reindexDual e (DustCellRestriction.headDual C)
  simp only [hD, hE] at ha hb
  simp_all
theorem objective_headDual {m : ℕ} (C : Coefficients m) (p : Fin m → ℝ) (s : ℝ) :
    objective p s C = Selector.objective p (DustCellRestriction.headDual C) + linear C * s -
      (∑ i, incident C i * p i * s) - penalty C * s ^ 2 / 2 := by
  rw [DustCellRestriction.headDual_objective]
  simp only [objective, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
    Finset.sum_const_zero, add_zero]
  ring
theorem reindexHead_objective {m n : ℕ} (e : Fin m ≃ Fin n) (C : Coefficients n)
    (p : Fin m → ℝ) (s : ℝ) :
    objective p s (reindexHead e C) = objective (fun j => p (e.symm j)) s C := by
  rw [objective_headDual, objective_headDual, headDual_reindex, reindexDual_objective]
  have hsum : (∑ i, incident C (e i) * p i * s) = ∑ j, incident C j * p (e.symm j) * s := by
    simpa using e.sum_comp (fun j => incident C j * p (e.symm j) * s)
  simpa only [incident, linear, penalty, reindexHead] using
    congrArg (fun z => Selector.objective (fun j => p (e.symm j)) (DustCellRestriction.headDual C) +
      linear C * s - z - penalty C * s ^ 2 / 2) hsum
theorem reindexHead_feasible {m n : ℕ} (e : Fin m ≃ Fin n) (C : Coefficients n)
    (hC : C ∈ feasible n) : reindexHead e C ∈ feasible m := by
  have hb (c : Coordinate n) : 0 ≤ C c ∧ C c ≤ 1 := ⟨hC.1.1 c, hC.1.2 c⟩
  have hbox (c : Coordinate m) : 0 ≤ reindexHead e C c ∧ reindexHead e C c ≤ 1 := by
    rcases c with i | (⟨i, j⟩ | (i | b))
    · exact hb _
    · simp only [reindexHead, DustCellRestriction.headDual, neg_neg]
      split_ifs <;> simp [pair, hb]
    · exact hb _
    · cases b <;> exact hb _
  refine ⟨⟨fun c => (hbox c).1, fun c => (hbox c).2⟩, ?_⟩
  intro X k
  rw [DustCellBridge.charge_eq_objective, reindexHead_objective]
  have h := hC.2 (fun j => X (e.symm j)) k
  rw [DustCellBridge.charge_eq_objective] at h
  exact h
theorem value_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (p : Fin m → ℝ) (s : ℝ) :
    value p s = value (fun j => p (e.symm j)) s := by
  obtain ⟨C, hC, heq⟩ := exists_value_eq p s
  obtain ⟨D, hD, heq'⟩ := exists_value_eq (fun j => p (e.symm j)) s
  apply le_antisymm
  · have h := le_csSup ((feasible_isCompact n).image
        (objective_continuous (fun j => p (e.symm j)) s)).bddAbove
      ⟨reindexHead e.symm C, reindexHead_feasible e.symm C hC, rfl⟩
    change objective (fun j => p (e.symm j)) s (reindexHead e.symm C) ≤
      value (fun j => p (e.symm j)) s at h
    simpa only [reindexHead_objective, Equiv.symm_symm, Equiv.symm_apply_apply, ← heq] using h
  · have h := le_csSup ((feasible_isCompact m).image (objective_continuous p s)).bddAbove
      ⟨reindexHead e D, reindexHead_feasible e D hD, rfl⟩
    change objective p s (reindexHead e D) ≤ value p s at h
    simpa only [reindexHead_objective, ← heq'] using h
end Erdos1017.MultipartiteDust
end
end
-- MultipartiteSorting
section
noncomputable section
namespace Erdos1017.MultipartiteProfiles
open scoped BigOperators
def headBefore (p : ℕ → ℝ) (i j : ℕ) : Prop :=
  p j < p i ∨ p i = p j ∧ i < j
theorem headBefore_irrefl (p : ℕ → ℝ) (i : ℕ) : ¬ headBefore p i i := by
  simp [headBefore]
theorem headBefore_trans (p : ℕ → ℝ) {i j k : ℕ}
    (hij : headBefore p i j) (hjk : headBefore p j k) : headBefore p i k := by
  rcases hij with hij | ⟨hij, hij'⟩ <;> rcases hjk with hjk | ⟨hjk, hjk'⟩
  · exact Or.inl (hjk.trans hij)
  · exact Or.inl (hjk ▸ hij)
  · exact Or.inl (hij ▸ hjk)
  · exact Or.inr ⟨hij.trans hjk, hij'.trans hjk'⟩
theorem headBefore_total (p : ℕ → ℝ) {i j : ℕ} (hij : i ≠ j) :
    headBefore p i j ∨ headBefore p j i := by
  rcases lt_trichotomy (p i) (p j) with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases lt_or_gt_of_ne hij with hij | hij
    · exact Or.inl (Or.inr ⟨h, hij⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hij⟩)
  · exact Or.inl (Or.inl h)
theorem headBefore_mass (p : ℕ → ℝ) {i j : ℕ} (hij : headBefore p i j) :
    p j ≤ p i := by
  rcases hij with hij | ⟨hij, _⟩
  · exact hij.le
  · exact hij.ge
theorem finite_headBefore {p : ℕ → ℝ} (hsum : Summable p) {i : ℕ} (hi : 0 < p i) :
    {j | headBefore p j i}.Finite := by
  have hfinite : {j | p i ≤ p j}.Finite := by
    simpa only [not_lt] using
      Filter.eventually_cofinite.mp (hsum.tendsto_cofinite_zero.eventually_lt_const hi)
  exact hfinite.subset (fun j hj => headBefore_mass p hj)
def headRank (p : ℕ → ℝ) (i : ℕ) : ℕ := {j | headBefore p j i}.ncard
theorem headRank_lt {p : ℕ → ℝ} (hsum : Summable p) {i j : ℕ}
    (hj : 0 < p j) (hij : headBefore p i j) : headRank p i < headRank p j := by
  apply Set.ncard_lt_ncard (ht := finite_headBefore hsum hj)
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro k hk
    exact headBefore_trans p hk hij
  · intro heq
    have : i ∈ {k | headBefore p k i} := heq ▸ hij
    exact headBefore_irrefl p i this
theorem headRank_injective {p : ℕ → ℝ} (hsum : Summable p)
    {i j : ℕ} (hi : 0 < p i) (hj : 0 < p j) (hij : headRank p i = headRank p j) : i = j := by
  by_contra hne
  rcases headBefore_total p hne with h | h
  · exact (ne_of_lt (headRank_lt hsum hj h)) hij
  · exact (ne_of_gt (headRank_lt hsum hi h)) hij
theorem exists_headRank {p : ℕ → ℝ} (hsum : Summable p) {i n : ℕ}
    (hi : 0 < p i) (hn : n < headRank p i) :
    ∃ j, 0 < p j ∧ headRank p j = n := by
  classical
  let S := (finite_headBefore hsum hi).toFinset
  have hS (j : ℕ) : j ∈ S ↔ headBefore p j i := by simp [S]
  have hpos (j : ℕ) (hj : j ∈ S) : 0 < p j := hi.trans_le (headBefore_mass p ((hS j).mp hj))
  have hsub : S.image (headRank p) ⊆ Finset.range (headRank p i) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (headRank_lt hsum hi ((hS j).mp hj))
  have hcard : (S.image (headRank p)).card = headRank p i := by
    rw [Finset.card_image_iff.mpr]
    · exact (Set.ncard_eq_toFinset_card _ (finite_headBefore hsum hi)).symm
    · intro j hj k hk heq
      exact headRank_injective hsum (hpos j hj) (hpos k hk) heq
  have heq : S.image (headRank p) = Finset.range (headRank p i) :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  have hnS : n ∈ S.image (headRank p) := heq.symm ▸ Finset.mem_range.mpr hn
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hnS
  exact ⟨j, hpos j hj, heq⟩
def sortedHeads (p : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ i, 0 < p i ∧ headRank p i = n then p (Classical.choose h) else 0
theorem sortedHeads_headRank {p : ℕ → ℝ} (hsum : Summable p) {i : ℕ} (hi : 0 < p i) :
    sortedHeads p (headRank p i) = p i := by
  have hex : ∃ j, 0 < p j ∧ headRank p j = headRank p i := ⟨i, hi, rfl⟩
  rw [sortedHeads, dite_eq_left hex]
  have heq := headRank_injective hsum (Classical.choose_spec hex).1 hi
    (Classical.choose_spec hex).2
  rw [heq]
theorem sortedHeads_nonneg (p : ℕ → ℝ) (n : ℕ) : 0 ≤ sortedHeads p n := by
  unfold sortedHeads
  split_ifs with h
  · exact (Classical.choose_spec h).1.le
  · exact le_rfl
theorem sortedHeads_pos_iff {p : ℕ → ℝ} (hsum : Summable p) (n : ℕ) :
    0 < sortedHeads p n ↔ ∃ i, 0 < p i ∧ headRank p i = n := by
  constructor
  · intro hn
    by_contra h
    simp [sortedHeads, h] at hn
  · rintro ⟨i, hi, rfl⟩
    simpa [sortedHeads_headRank hsum hi] using hi
theorem sortedHeads_antitone {p : ℕ → ℝ} (hsum : Summable p) : Antitone (sortedHeads p) := by
  intro m n hmn
  by_cases hn : 0 < sortedHeads p n
  · obtain ⟨j, hj, hjn⟩ := (sortedHeads_pos_iff hsum n).mp hn
    by_cases hmn' : m = n
    · simp [hmn']
    obtain ⟨i, hi, him⟩ := exists_headRank hsum (n := m) hj (by omega)
    rw [← him, ← hjn, sortedHeads_headRank hsum hi, sortedHeads_headRank hsum hj]
    by_cases hij : i = j
    · simp [hij]
    rcases headBefore_total p hij with h | h
    · exact headBefore_mass p h
    · have hlt := headRank_lt hsum hi h
      omega
  · have hz : sortedHeads p n = 0 := le_antisymm (le_of_not_gt hn) (sortedHeads_nonneg p n)
    rw [hz]
    exact sortedHeads_nonneg p m
def positiveHeadEquiv {p : ℕ → ℝ} (hsum : Summable p) :
    {i // 0 < p i} ≃ {n // 0 < sortedHeads p n} := by
  let f : {i // 0 < p i} → {n // 0 < sortedHeads p n} := fun i =>
    ⟨headRank p i, by simpa only [sortedHeads_headRank hsum i.2] using i.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    apply Subtype.ext
    exact headRank_injective hsum i.2 j.2 (congrArg Subtype.val hij)
  · intro n
    obtain ⟨i, hi, hin⟩ := (sortedHeads_pos_iff hsum n).mp n.2
    exact ⟨⟨i, hi⟩, Subtype.ext hin⟩
theorem positiveHeadEquiv_mass {p : ℕ → ℝ} (hsum : Summable p) (i : {i // 0 < p i}) :
    sortedHeads p (positiveHeadEquiv hsum i) = p i :=
  sortedHeads_headRank hsum i.2
theorem eq_zero_of_not_pos {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) {i : ℕ}
    (hi : ¬ 0 < p i) : p i = 0 := le_antisymm (le_of_not_gt hi) (hp i)
theorem summable_sortedHeads_comp {p : ℕ → ℝ}
    (hsum : Summable p) (f : ℝ → ℝ) (hf : f 0 = 0)
    (hfsum : Summable (fun i => f (p i))) : Summable (fun n => f (sortedHeads p n)) := by
  have hsub : Summable (fun i : {i // 0 < p i} => f (p i)) := hfsum.subtype _
  have heq : (fun i : {i // 0 < p i} => f (p i)) =
      (fun i : {i // 0 < p i} => f (sortedHeads p (positiveHeadEquiv hsum i))) := by
    funext i
    rw [positiveHeadEquiv_mass]
  rw [heq] at hsub
  have hsorted : Summable (fun i : {n // 0 < sortedHeads p n} => f (sortedHeads p i)) :=
    (positiveHeadEquiv hsum).summable_iff.mp hsub
  apply (Function.Injective.summable_iff
    (g := (Subtype.val : {n // 0 < sortedHeads p n} → ℕ))
    (f := fun n => f (sortedHeads p n)) Subtype.val_injective ?_).mp hsorted
  intro n hn
  have hnot : ¬ 0 < sortedHeads p n := by simpa using hn
  rw [eq_zero_of_not_pos (sortedHeads_nonneg p) hnot, hf]
theorem tsum_sortedHeads_comp {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : Summable p) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑' n, f (sortedHeads p n)) = ∑' i, f (p i) := by
  have hpzero : Function.support (fun i => f (p i)) ⊆ {i | 0 < p i} := by
    intro i hi
    by_contra hn
    exact hi (by change f (p i) = 0; rw [eq_zero_of_not_pos hp hn, hf])
  have hqzero : Function.support (fun n => f (sortedHeads p n)) ⊆
      {n | 0 < sortedHeads p n} := by
    intro n hn
    by_contra hnot
    exact hn (by change f (sortedHeads p n) = 0
                 rw [eq_zero_of_not_pos (sortedHeads_nonneg p) hnot, hf])
  rw [← tsum_subtype_eq_of_support_subset hqzero, ← tsum_subtype_eq_of_support_subset hpzero]
  change (∑' n : {n // 0 < sortedHeads p n}, f (sortedHeads p n)) =
    ∑' i : {i // 0 < p i}, f (p i)
  calc
    (∑' n : {n // 0 < sortedHeads p n}, f (sortedHeads p n)) =
        ∑' i : {i // 0 < p i}, f (sortedHeads p (positiveHeadEquiv hsum i)) :=
      ((positiveHeadEquiv hsum).tsum_eq (fun n => f (sortedHeads p n))).symm
    _ = ∑' i : {i // 0 < p i}, f (p i) := by
      apply tsum_congr
      intro i
      rw [positiveHeadEquiv_mass]
theorem sortedHeads_summable {p : ℕ → ℝ} (hsum : Summable p) :
    Summable (sortedHeads p) :=
  summable_sortedHeads_comp hsum id rfl hsum
theorem tsum_sortedHeads {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) :
    (∑' n, sortedHeads p n) = ∑' i, p i :=
  tsum_sortedHeads_comp hp hsum id rfl
theorem tsum_sortedHeads_sq {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) :
    (∑' n, (sortedHeads p n) ^ 2) = ∑' i, (p i) ^ 2 :=
  tsum_sortedHeads_comp hp hsum (fun x => x ^ 2) (by norm_num)
def sortedProfile (p : ℕ → ℝ) (s : ℝ) : Profile :=
  (s + ∑' i, p i, sortedHeads p)
theorem sortedHeads_le_one {p : ℕ → ℝ} (hsum : Summable p)
    (hp : ∀ i, p i ≤ 1) (n : ℕ) : sortedHeads p n ≤ 1 := by
  by_cases hn : 0 < sortedHeads p n
  · obtain ⟨i, hi, hin⟩ := (sortedHeads_pos_iff hsum n).mp hn
    rw [← hin, sortedHeads_headRank hsum hi]
    exact hp i
  · exact (le_of_not_gt hn).trans zero_le_one
theorem sortedProfile_mem_space {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (hsum : Summable p) {s L : ℝ} (hs : 0 ≤ s)
    (hL : s + (∑' i, p i) ≤ L) (hQ : (∑' i, (p i) ^ 2) ≤ 1) :
    sortedProfile p s ∈ space L := by
  have hsq : Summable (fun i => (p i) ^ 2) := by
    apply hsum.of_nonneg_of_le (fun i => sq_nonneg _)
    intro i
    nlinarith [hp i, hp1 i]
  have hsorted := sortedHeads_summable hsum
  have hsortedSq := summable_sortedHeads_comp hsum (fun x => x ^ 2) (by norm_num) hsq
  refine ⟨⟨⟨add_nonneg hs (tsum_nonneg hp), sortedHeads_nonneg p⟩,
    ⟨hL, sortedHeads_le_one hsum hp1⟩⟩, sortedHeads_antitone hsum, ?_, ?_⟩
  · intro n
    change (∑ i ∈ Finset.range n, sortedHeads p i) ≤ s + ∑' i, p i
    have h := hsorted.sum_le_tsum (Finset.range n) (fun i _ => sortedHeads_nonneg p i)
    rw [tsum_sortedHeads hp hsum] at h
    linarith
  · intro n
    change (∑ i ∈ Finset.range n, (sortedHeads p i) ^ 2) ≤ 1
    have h := hsortedSq.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg _)
    rw [tsum_sortedHeads_sq hp hsum] at h
    exact h.trans hQ
theorem sortedProfile_dust_and_square {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (hsum : Summable p) {s L : ℝ} (hs : 0 ≤ s)
    (hL : s + (∑' i, p i) ≤ L) (hQ : (∑' i, (p i) ^ 2) ≤ 1) :
    dust (sortedProfile p s) = s ∧
      (∑' i, ((sortedProfile p s).2 i) ^ 2) = ∑' i, (p i) ^ 2 := by
  constructor
  · rw [dust_eq_sub_tsum (sortedProfile_mem_space hp hp1 hsum hs hL hQ)]
    change s + (∑' i, p i) - (∑' i, sortedHeads p i) = s
    rw [tsum_sortedHeads hp hsum]
    ring
  · exact tsum_sortedHeads_sq hp hsum
end Erdos1017.MultipartiteProfiles
end
end
-- MultipartiteRelabeling
section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos1017.MultipartiteDust
def maskHeadSet {m : ℕ} (S : Finset (Fin m)) (C : Coefficients m) : Coefficients m
  | .inl i => if i ∈ S then head C i else 0
  | .inr (.inl (i, j)) => if i ∈ S ∧ j ∈ S then pair C i j else 0
  | .inr (.inr (.inl i)) => if i ∈ S then incident C i else 0
  | .inr (.inr (.inr false)) => linear C
  | .inr (.inr (.inr true)) => penalty C
theorem maskHeadSet_objective {m : ℕ} (S : Finset (Fin m)) (C : Coefficients m)
    (p : Fin m → ℝ) (s : ℝ) :
    objective p s (maskHeadSet S C) = objective (fun i => if i ∈ S then p i else 0) s C := by
  have hh : (∑ i, head (maskHeadSet S C) i * p i) =
      ∑ i, head C i * (if i ∈ S then p i else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [head, maskHeadSet, hi]
  have hpair : (∑ i, ∑ j, pair (maskHeadSet S C) i j * (if i < j then 1 else 0) * p i * p j) =
      ∑ i, ∑ j, pair C i j * (if i < j then 1 else 0) *
        (if i ∈ S then p i else 0) * (if j ∈ S then p j else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [pair, maskHeadSet, hi, hj]
  have hi : (∑ i, incident (maskHeadSet S C) i * p i * s) =
      ∑ i, incident C i * (if i ∈ S then p i else 0) * s := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [incident, maskHeadSet, hi]
  simp only [objective, hh, hpair, hi, linear, penalty, maskHeadSet]
theorem maskHeadSet_feasible {m : ℕ} (S : Finset (Fin m)) {C : Coefficients m}
    (hC : C ∈ feasible m) : maskHeadSet S C ∈ feasible m := by
  have hbox (c : Coordinate m) : 0 ≤ maskHeadSet S C c ∧ maskHeadSet S C c ≤ 1 := by
    rcases c with i | (⟨i, j⟩ | (i | b))
    all_goals simp only [maskHeadSet]
    all_goals (try split_ifs) <;> first
      | exact ⟨hC.1.1 _, hC.1.2 _⟩
      | exact ⟨le_rfl, zero_le_one⟩
      | cases b <;> exact ⟨hC.1.1 _, hC.1.2 _⟩
  refine ⟨⟨fun c => (hbox c).1, fun c => (hbox c).2⟩, ?_⟩
  intro X k
  have h := hC.2 (fun i => if i ∈ S then X i else false) k
  rw [DustCellBridge.charge_eq_objective, maskHeadSet_objective]
  rw [DustCellBridge.charge_eq_objective] at h
  have hb : (fun i => if i ∈ S then Selector.bit (X i) else 0) =
      fun i => Selector.bit (if i ∈ S then X i else false) := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi, Selector.bit]
  simpa only [hb, penalty, maskHeadSet] using h
end Erdos1017.MultipartiteDust
namespace Erdos1017.MultipartiteCountableDual
theorem objective_restrict_extendZero_of_le {m : ℕ} (C : MultipartiteDust.Coefficients m)
    (p : ℕ → ℝ) (s : ℝ) (N : ℕ) (hmN : m ≤ N) :
    MultipartiteDust.objective (fun i : Fin N => p i.val) s (restrict N (extendZero C)) =
      MultipartiteDust.objective (fun i : Fin m => p i.val) s C := by
  induction N, hmN using Nat.le_induction with
  | base => rw [restrict_extendZero]
  | @succ N hmN ih =>
    rw [restrict_extendZero_succ C N hmN, MultipartiteDust.insertHead_objective]
    convert ih using 1
    congr 1
    funext i
    simp [Fin.removeNth]
theorem finite_value_le_value (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : Summable p) (s : ℝ) (n : ℕ) :
    MultipartiteDust.value (fun i : Fin n => p i.val) s ≤ value p s := by
  obtain ⟨C, hC, heq⟩ := MultipartiteDust.exists_value_eq (fun i : Fin n => p i.val) s
  have h := le_csSup
    ((feasible_isCompact.image_of_continuousOn
      ((objective_continuousOn p hp hsum s).mono Set.inter_subset_left)).bddAbove)
    (show objective p s (extendZero C) ∈ objective p s '' feasible from
      ⟨extendZero C, extendZero_feasible hC, rfl⟩)
  rw [objective_extendZero, ← heq] at h
  exact h
theorem finite_objective_le_value_of_positive_embedding
    (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hqsum : Summable q) (s : ℝ)
    (f : {i // 0 < p i} → ℕ) (hf : Function.Injective f)
    (hmass : ∀ i, q (f i) = p i)
    (m : ℕ) {C : MultipartiteDust.Coefficients m} (hC : C ∈ MultipartiteDust.feasible m) :
    MultipartiteDust.objective (fun i : Fin m => p i.val) s C ≤ value q s := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun i => 0 < p i.val)
  let g : S → ℕ := fun i => f ⟨i.val.val, (Finset.mem_filter.mp i.2).2⟩
  let N := m + Finset.univ.sup g + 1
  have hmN : m ≤ N := by dsimp [N]; omega
  have hgN (i : S) : g i < N := by
    have h := Finset.le_sup (f := g) (Finset.mem_univ i)
    change g i < m + Finset.univ.sup g + 1
    omega
  let a : S → Fin N := fun i => i.val.castLE hmN
  let b : S → Fin N := fun i => ⟨g i, hgN i⟩
  have ha : Function.Injective a := by
    intro i j hij
    apply Subtype.ext
    apply Fin.ext
    change i.val.castLE hmN = j.val.castLE hmN at hij
    exact congrArg (fun k : Fin N => k.val) hij
  have hb : Function.Injective b := by
    intro i j hij
    have heq := hf (congrArg Fin.val hij)
    apply Subtype.ext
    exact Fin.ext (congrArg Subtype.val heq)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  let w : ℕ → ℝ := fun i => if hi : i < N then q (σ ⟨i, hi⟩).val else 0
  let E := MultipartiteDust.maskHeadSet S C
  let F := restrict N (extendZero E)
  have hE : E ∈ MultipartiteDust.feasible m := MultipartiteDust.maskHeadSet_feasible S hC
  have hF : F ∈ MultipartiteDust.feasible N :=
    restrict_mem_feasible (extendZero_feasible hE) N
  have hmask : (fun i : Fin m => if i ∈ S then w i.val else 0) =
      fun i : Fin m => p i.val := by
    funext i
    by_cases hi : i ∈ S
    · have hiN : i.val < N := i.isLt.trans_le hmN
      simp only [hi, ↓reduceIte, w, hiN, ↓reduceDIte]
      have heq := hσ ⟨i, hi⟩
      change σ ⟨i.val, hiN⟩ = b ⟨i, hi⟩ at heq
      rw [heq]
      exact hmass ⟨i.val, (Finset.mem_filter.mp hi).2⟩
    · have hi' : ¬ 0 < p i.val := by simpa [S] using hi
      simp only [hi, ↓reduceIte]
      exact (le_antisymm (le_of_not_gt hi') (hp i.val)).symm
  have hobj : MultipartiteDust.objective (fun i : Fin N => q i.val) s
      (MultipartiteDust.reindexHead σ.symm F) =
        MultipartiteDust.objective (fun i : Fin m => p i.val) s C := by
    rw [MultipartiteDust.reindexHead_objective]
    have hw : (fun i : Fin N => q (σ.symm.symm i).val) = fun i : Fin N => w i.val := by
      funext i
      simp [w, i.isLt]
    rw [hw]
    change MultipartiteDust.objective (fun i : Fin N => w i.val) s
      (restrict N (extendZero E)) = _
    rw [objective_restrict_extendZero_of_le E w s N hmN]
    rw [MultipartiteDust.maskHeadSet_objective, hmask]
  rw [← hobj]
  exact (MultipartiteDust.objective_le_value _ _ _
    (MultipartiteDust.reindexHead_feasible σ.symm F hF)).trans
      (finite_value_le_value q hq hqsum s N)
theorem value_le_of_positive_embedding
    (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p)
    (hq : ∀ i, 0 ≤ q i) (hqsum : Summable q) (s : ℝ)
    (f : {i // 0 < p i} → ℕ) (hf : Function.Injective f)
    (hmass : ∀ i, q (f i) = p i) : value p s ≤ value q s := by
  obtain ⟨D, hD, hval⟩ := exists_value_eq p hp hsum s
  rw [hval]
  apply le_of_tendsto (objective_restrict_tendsto p hp hsum s hD.1)
  exact Eventually.of_forall (fun m =>
    finite_objective_le_value_of_positive_embedding p q hp hq hqsum s f hf hmass m
      (restrict_mem_feasible hD m))
theorem value_eq_of_positive_equiv
    (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p)
    (hq : ∀ i, 0 ≤ q i) (hqsum : Summable q) (s : ℝ)
    (e : {i // 0 < p i} ≃ {i // 0 < q i})
    (hmass : ∀ i, q (e i) = p i) : value p s = value q s := by
  apply le_antisymm
  · exact value_le_of_positive_embedding p q hp hsum hq hqsum s
      (fun i => (e i).val) (Subtype.val_injective.comp e.injective) hmass
  · apply value_le_of_positive_embedding q p hq hqsum hp hsum s
      (fun i => (e.symm i).val) (Subtype.val_injective.comp e.symm.injective)
    intro i
    simpa using (hmass (e.symm i)).symm
theorem value_sortedHeads (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : Summable p) (s : ℝ) :
    value p s = value (MultipartiteProfiles.sortedHeads p) s := by
  exact value_eq_of_positive_equiv p (MultipartiteProfiles.sortedHeads p) hp hsum
    (MultipartiteProfiles.sortedHeads_nonneg p) (MultipartiteProfiles.sortedHeads_summable hsum)
    s (MultipartiteProfiles.positiveHeadEquiv hsum)
    (MultipartiteProfiles.positiveHeadEquiv_mass hsum)
theorem value_eq_sortedProfile_limit {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (hsum : Summable p) {s L : ℝ} (hs : 0 ≤ s)
    (hL : s + (∑' i, p i) ≤ L) (hQ : (∑' i, (p i) ^ 2) ≤ 1) :
    value p s = MultipartiteProfiles.limitValue (MultipartiteProfiles.sortedProfile p s) := by
  have hx := MultipartiteProfiles.sortedProfile_mem_space hp hp1 hsum hs hL hQ
  have hdust := (MultipartiteProfiles.sortedProfile_dust_and_square hp hp1 hsum hs hL hQ).1
  calc
    value p s = value (MultipartiteProfiles.sortedHeads p) s := value_sortedHeads p hp hsum s
    _ = value (MultipartiteProfiles.sortedProfile p s).2
        (MultipartiteProfiles.dust (MultipartiteProfiles.sortedProfile p s)) :=
      congrArg (fun r => value (MultipartiteProfiles.sortedHeads p) r) hdust.symm
    _ = MultipartiteProfiles.limitValue (MultipartiteProfiles.sortedProfile p s) :=
      value_eq_profile_limit hx
end Erdos1017.MultipartiteCountableDual
namespace Erdos1017.MultipartiteProfiles
theorem exists_sorted_representative
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hsum : Summable p)
    (s : ℝ) (hs : 0 ≤ s) (L : ℝ) (hL : s + (∑' i, p i) ≤ L)
    (hQ : (∑' i, (p i) ^ 2) ≤ 1) :
    ∃ x ∈ space L, x.1 = s + (∑' i, p i) ∧ dust x = s ∧
      (∑' i, (x.2 i) ^ 2) = (∑' i, (p i) ^ 2) ∧
      MultipartiteCountableDual.value p s = limitValue x := by
  obtain ⟨hdust, hsquare⟩ := sortedProfile_dust_and_square hp hp1 hsum hs hL hQ
  exact ⟨sortedProfile p s, sortedProfile_mem_space hp hp1 hsum hs hL hQ, rfl,
    hdust, hsquare, MultipartiteCountableDual.value_eq_sortedProfile_limit hp hp1 hsum hs hL hQ⟩
end Erdos1017.MultipartiteProfiles
end
end
-- MultipartiteStrictPairs
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem objective_le_value (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (s : ℝ) {D : Coefficients} (hD : D ∈ feasible) : objective p s D ≤ value p s := by
  obtain ⟨E, hE, hmax⟩ := exists_optimal p hp hsum s
  have hb : BddAbove (objective p s '' feasible) := by
    refine ⟨objective p s E, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    exact hmax F hF
  exact le_csSup hb ⟨D, hD, rfl⟩
theorem exists_sorted_head_endpoint {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j)
    (hpair : repeatPenalty D i ≤
      -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j))) :
    ∃ y ∈ MultipartiteProfiles.momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.dust x < MultipartiteProfiles.dust y ∧
      MultipartiteProfiles.limitValue x ≤ MultipartiteProfiles.limitValue y := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.2
  have hsum := MultipartiteProfiles.atoms_summable hx
  have hsqsum := MultipartiteProfiles.squares_summable hx
  have hQ : (∑' k, (x.2 k) ^ 2) ≤ 1 := by
    exact le_of_tendsto hsqsum.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall hx.2.2.2)
  let r := Real.sqrt ((x.2 i) ^ 2 + (x.2 j) ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (x.2 i) ^ 2 + (x.2 j) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hrQ : r ^ 2 ≤ ∑' k, (x.2 k) ^ 2 := by
    rw [hr2]
    simpa only [Finset.sum_pair hij] using
      hsqsum.sum_le_tsum {i, j} (fun _ _ => sq_nonneg _)
  have hr1 : r ≤ 1 := by nlinarith [hrQ.trans hQ]
  have hδ : 0 < x.2 i + x.2 j - r := by nlinarith [mul_pos hi hj]
  have hs := MultipartiteProfiles.dust_nonneg hx
  let s := MultipartiteProfiles.dust x + x.2 i + x.2 j - r
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  let p := replaceTwo x.2 i j 0 0
  have hp0 : ∀ k, 0 ≤ p k := replaceTwo_nonneg x.2 hp i j 0 0 le_rfl le_rfl
  have hpSum : Summable p := (hsum.update i 0).update j 0
  have hpi : p i = 0 := by simp [p, replaceTwo, hij]
  have hpj : p j = 0 := by simp [p, replaceTwo]
  have hold : replaceTwo p i j (x.2 i) (x.2 j) = x.2 := by
    rw [show p = replaceTwo x.2 i j 0 0 from rfl, replaceTwo_replaceTwo, replaceTwo_self]
  obtain ⟨E, hE, hendpoint⟩ := exists_head_endpoint hD i j hij p hp0 hpSum hpi hpj
    (x.2 i) (x.2 j) r (MultipartiteProfiles.dust x) hi hj hr hr2 hs hpair
  rw [hold, hopt] at hendpoint
  have hsort (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1)
      (huv : u + v = r) (huv2 : u ^ 2 + v ^ 2 = r ^ 2) :
      ∃ y ∈ MultipartiteProfiles.momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
        MultipartiteProfiles.dust y = s ∧
        value (replaceTwo p i j u v) s = MultipartiteProfiles.limitValue y := by
    let z := replaceTwo x.2 i j u v
    have hz : ∀ k, 0 ≤ z k := replaceTwo_nonneg x.2 hp i j u v hu hv
    have hz1 (k : ℕ) : z k ≤ 1 := by
      by_cases hkj : k = j
      · subst k
        simpa [z, replaceTwo] using hv1
      · by_cases hki : k = i
        · subst k
          simpa [z, replaceTwo, hij] using hu1
        · simpa [z, replaceTwo, Function.update_of_ne, hkj, hki] using hx.1.2.2 k
    have hzsum : Summable z := (hsum.update i u).update j v
    have hT : s + (∑' k, z k) = x.1 := by
      rw [show z = replaceTwo x.2 i j u v from rfl, replaceTwo_tsum _ hsum i j hij]
      dsimp [s]
      rw [MultipartiteProfiles.dust_eq_sub_tsum hx]
      linarith
    have hsq : (∑' k, (z k) ^ 2) = ∑' k, (x.2 k) ^ 2 := by
      rw [show z = replaceTwo x.2 i j u v from rfl,
        replaceTwo_square_tsum _ hsqsum i j hij]
      nlinarith
    obtain ⟨y, hy, hyT, hyd, hyQ, hyvalue⟩ := MultipartiteProfiles.exists_sorted_representative
      z hz hz1 hzsum s hs0 L (hT.le.trans hx.1.2.1) (hsq.le.trans hQ)
    refine ⟨y, ⟨hy, hyT.trans hT, hyQ.trans hsq⟩, hyd, ?_⟩
    simpa only [p, replaceTwo_replaceTwo] using hyvalue
  rcases hendpoint with he | he
  · obtain ⟨y, hy, hyd, hyvalue⟩ := hsort r 0 hr le_rfl hr1 zero_le_one (by ring) (by ring)
    refine ⟨y, hy, ?_, ?_⟩
    · rw [hyd]
      dsimp [s]
      linarith
    · exact he.trans ((objective_le_value _ (replaceTwo_nonneg p hp0 i j r 0 hr le_rfl)
        ((hpSum.update i r).update j 0) s hE).trans_eq hyvalue)
  · obtain ⟨y, hy, hyd, hyvalue⟩ := hsort 0 r le_rfl hr zero_le_one hr1 (by ring) (by ring)
    refine ⟨y, hy, ?_, ?_⟩
    · rw [hyd]
      dsimp [s]
      linarith
    · exact he.trans ((objective_le_value _ (replaceTwo_nonneg p hp0 i j 0 r le_rfl hr)
        ((hpSum.update i 0).update j r) s hE).trans_eq hyvalue)
theorem anchored_head_pair_test {D : Coefficients} (hD : D ∈ feasible)
    (i j : ℕ) (hij : i ≠ j) :
    head D i + head D j +
      MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) ≤ 1 := by
  let n := max i j + 1
  have hi : i < n := by dsimp [n]; omega
  have hj : j < n := by dsimp [n]; omega
  let X : Selector.Selection n := fun k => decide (k = ⟨j, hj⟩)
  have habsent : X ⟨i, hi⟩ = false := by simp [X, Fin.ext_iff, hij]
  let S : RepeatContext i := ⟨n, hi, X, habsent, 0⟩
  have hrow : S.row D = head D i +
      MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) := by
    have hk : (DustCellRestriction.headDual (restrict n D)).beta ⟨i, hi⟩ ⟨j, hj⟩ =
        MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) :=
      (MultipartiteCountableMeasure.kernel_embed D n
        (.inl (some ⟨i, hi⟩)) (.inl (some ⟨j, hj⟩))).symm
    simp [RepeatContext.row, S, X, Selector.bit, hk, MultipartiteDust.head, restrict]
  have hcharge : S.charge D = head D j := by
    simp [RepeatContext.charge, S, X, MultipartiteDust.charge, Selector.bit,
      MultipartiteDust.head, restrict]
  have h := S.one_test hD
  rw [hrow, hcharge] at h
  linarith
theorem pair_lt_repeatPenalty_at_greatest_dust {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L)
    (hmax : ∀ y ∈ MultipartiteProfiles.momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y ≤ MultipartiteProfiles.limitValue x)
    (hdust : ∀ y ∈ MultipartiteProfiles.momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y = MultipartiteProfiles.limitValue x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j) :
    -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) < repeatPenalty D i := by
  by_contra h
  obtain ⟨y, hy, hyd, hyv⟩ := exists_sorted_head_endpoint hx hD hopt i j hij hi hj (le_of_not_gt h)
  exact (not_lt_of_ge (hdust y hy (le_antisymm (hmax y hy) hyv))) hyd
theorem pair_lt_min_repeatPenalty_at_greatest_dust {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L)
    (hmax : ∀ y ∈ MultipartiteProfiles.momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y ≤ MultipartiteProfiles.limitValue x)
    (hdust : ∀ y ∈ MultipartiteProfiles.momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y = MultipartiteProfiles.limitValue x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j) :
    -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) <
      min (repeatPenalty D i) (repeatPenalty D j) := by
  have hs : MultipartiteCountableMeasure.kernel D (.inl (some j)) (.inl (some i)) =
      MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) := by
    rcases lt_or_gt_of_ne hij with h | h <;>
      simp [MultipartiteCountableMeasure.kernel, h, not_lt_of_gt h]
  apply lt_min (pair_lt_repeatPenalty_at_greatest_dust hx hmax hdust hD hopt i j hij hi hj)
  rw [← hs]
  exact pair_lt_repeatPenalty_at_greatest_dust hx hmax hdust hD hopt j i (Ne.symm hij) hj hi
theorem head_lt_one_at_greatest_dust {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L)
    (hmax : ∀ y ∈ MultipartiteProfiles.momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y ≤ MultipartiteProfiles.limitValue x)
    (hdust : ∀ y ∈ MultipartiteProfiles.momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y = MultipartiteProfiles.limitValue x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j) : head D i < 1 := by
  have hstrict := pair_lt_min_repeatPenalty_at_greatest_dust hx hmax hdust hD hopt i j hij hi hj
  have htriangle := anchored_head_pair_test hD i j hij
  have hK := repeatPenalty_le_head hD j
  have hbox : head D i ≤ 1 := hD.1.2 _
  have hother := hstrict.trans_le (min_le_right _ _)
  linarith
theorem exists_greatest_dust_strict_optimum (L T Q : ℝ)
    (hne : (MultipartiteProfiles.momentFiber L T Q).Nonempty) :
    ∃ x ∈ MultipartiteProfiles.momentFiber L T Q,
      (∀ y ∈ MultipartiteProfiles.momentFiber L T Q,
        MultipartiteProfiles.limitValue y ≤ MultipartiteProfiles.limitValue x) ∧
      (∀ y ∈ MultipartiteProfiles.momentFiber L T Q,
        MultipartiteProfiles.limitValue y = MultipartiteProfiles.limitValue x →
          MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x) ∧
      ∃ D ∈ feasible,
        objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x ∧
        ∀ i j, i ≠ j → 0 < x.2 i → 0 < x.2 j →
          -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) <
            min (repeatPenalty D i) (repeatPenalty D j) ∧ head D i < 1 := by
  obtain ⟨x, hx, hmax, hdust⟩ :=
    MultipartiteProfiles.exists_greatest_dust_moment_maximum L T Q hne
  obtain ⟨D, hD, hopt⟩ := exists_profile_optimal hx.1
  refine ⟨x, hx, hmax, hdust, D, hD, hopt.symm, ?_⟩
  intro i j hij hi hj
  have hmax' : ∀ y ∈ MultipartiteProfiles.momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y ≤ MultipartiteProfiles.limitValue x := by
    simpa only [hx.2.1, hx.2.2] using hmax
  have hdust' : ∀ y ∈ MultipartiteProfiles.momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y = MultipartiteProfiles.limitValue x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x := by
    simpa only [hx.2.1, hx.2.2] using hdust
  exact ⟨pair_lt_min_repeatPenalty_at_greatest_dust hx.1 hmax' hdust' hD hopt.symm i j hij hi hj,
    head_lt_one_at_greatest_dust hx.1 hmax' hdust' hD hopt.symm i j hij hi hj⟩
end Erdos1017.MultipartiteCountableDual
end
end
