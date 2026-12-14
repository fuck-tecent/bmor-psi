import Conjectures.Erdos.P1017.Part032

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- FullStrictGapPhysicalPrimal
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [StandardBorelSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.exists_physical_primal_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hdhalf : d < 1 / 2) (hgap : benchmark d < c) :
    ∃ N : ℕ, 2 ≤ N ∧ capValue Ω μ N d = FractionalGraph.densityLimit d ∧
      ∃ η : PhysicalPrimal.Laws Ω, (∀ n, IsFiniteMeasure (η n)) ∧
        (∀ n, n < 2 ∨ N < n → η n = 0) ∧
        (∀ n (σ : Equiv.Perm (Fin n)), (η n).map (fun v => v ∘ σ) = η n) ∧
        PhysicalPrimal.Feasible (fun x y => W.moment CappedColor.adjacency (x, y) = 1)
          ((μ.prod μ).withDensity (fun p => ENNReal.ofReal (W.moment CappedColor.adjacency p))) η ∧
        PhysicalPrimal.cost η = c ∧
        (∀ n, ∀ᵐ v ∂η n, Function.Injective v) ∧
        ∀ n, ∀ᵐ v ∂η n, PhysicalPrimal.charge (Function.uncurry (chargeKernel W)) v = 1 := by
  have hstructure := hW.strict_gap_structure_of_density_lt_half hdhalf hgap
  have hd0 : 0 ≤ d := hW.density_eq ▸ (density_mem W).1
  obtain ⟨N, hN, heq⟩ := exists_finite_order_equality_of_strict_gap (μ := μ) d hd0 hdhalf
    (hgap.trans_eq hW.optimal)
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have heqW : capValue Ω μ N (density W) = FractionalGraph.densityLimit (density W) := by
    simpa only [hW.density_eq] using heq
  obtain ⟨η, hfinite, hcap, hperm, hfeasible, hcost, hinjective, htight⟩ :=
    exists_original_physical_primal_of_finite_order_equality W hW.full hopt m
      hstructure.strict_support hW.deterministic N hN heqW
  exact ⟨N, hN, heq, η, hfinite, hcap, hperm, hfeasible,
    hcost.trans hW.objective_eq, hinjective, htight⟩
theorem exists_selected_full_positive_global_excess_with_physical_primal
    (hfailure : ∃ d ∈ Icc (0 : ℝ) (1 / 2), benchmark d < FractionalGraph.densityLimit d) :
    ∃ (d : ℝ) (W : Model Ω μ) (m : ℝ) (N : ℕ) (η : PhysicalPrimal.Laws Ω),
      d ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      FullStationaryClass d (FractionalGraph.densityLimit d) W m ∧
      0 < objective W - benchmark (density W) ∧
      (∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
        FullFeasible V → objective V - benchmark (density V) ≤
          objective W - benchmark (density W)) ∧
      (∀ (V : Model Ω μ) (n : ℝ),
        FullStationaryClass d (FractionalGraph.densityLimit d) V n → m ≤ n) ∧
      (∀ V : Model Ω μ, FullStationaryClass d (FractionalGraph.densityLimit d) V m →
        stationaryEnergy V m ≤ stationaryEnergy W m) ∧
      2 ≤ N ∧ capValue Ω μ N d = FractionalGraph.densityLimit d ∧
      (∀ n, IsFiniteMeasure (η n)) ∧
      (∀ n, n < 2 ∨ N < n → η n = 0) ∧
      (∀ n (σ : Equiv.Perm (Fin n)), (η n).map (fun v => v ∘ σ) = η n) ∧
      PhysicalPrimal.Feasible (fun x y => W.moment CappedColor.adjacency (x, y) = 1)
        ((μ.prod μ).withDensity (fun p => ENNReal.ofReal (W.moment CappedColor.adjacency p))) η ∧
      PhysicalPrimal.cost η = FractionalGraph.densityLimit d ∧
      (∀ n, ∀ᵐ v ∂η n, Function.Injective v) ∧
      ∀ n, ∀ᵐ v ∂η n, PhysicalPrimal.charge (Function.uncurry (chargeKernel W)) v = 1 := by
  obtain ⟨d, W, m, hd, hW, hpositive, hglobal, hmin, henergy⟩ :=
    exists_selected_full_positive_global_excess (Ω := Ω) (μ := μ) hfailure
  have hgap : benchmark d < FractionalGraph.densityLimit d := by
    have h := hpositive
    rw [hW.objective_eq, hW.density_eq] at h
    linarith
  obtain ⟨N, hN, heq, η, hfinite, hcap, hperm, hfeasible, hcost, hinjective, htight⟩ :=
    hW.exists_physical_primal_of_strict_gap hd.2 hgap
  exact ⟨d, W, m, N, η, hd, hW, hpositive, hglobal, hmin, henergy, hN, heq,
    hfinite, hcap, hperm, hfeasible, hcost, hinjective, htight⟩
end Erdos1017.CappedModel
end
end
-- PhysicalRootReplacementOccupation
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalRootReplacement
open PhysicalPrimal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem rootLaw_prod_rootLeaves (η : Laws Ω) (E : Set (Ω × Ω))
    (hE : MeasurableSet E) (hbalance : occupation η = graphDemand μ E)
    (I N : Set Ω) (hI : MeasurableSet I) (hI0 : μ I ≠ 0)
    (hrow : ∀ᵐ p ∂(μ.restrict I).prod μ, p ∈ E ↔ p.2 ∈ N) :
    (rootLaw μ I hI0 : Measure Ω).prod (rootLeaves η I) =
      (occupation η).restrict (I ×ˢ univ) := by
  rw [rootLeaves_graphDemand_homogeneous η μ E hE hbalance I N hI hrow]
  have hprod : (rootLaw μ I hI0 : Measure Ω).prod (μ I • μ.restrict N) =
      (μ.restrict I).prod (μ.restrict N) := by
    change (((μ I)⁻¹) • μ.restrict I).prod (μ I • μ.restrict N) = _
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ENNReal.inv_mul_cancel hI0 (measure_ne_top μ I), one_smul]
  rw [hprod, hbalance, graphDemand,
    Measure.restrict_restrict (hI.prod MeasurableSet.univ), Set.inter_comm,
    ← Measure.restrict_restrict hE]
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hsets : E =ᵐ[(μ.restrict I).prod μ] (univ ×ˢ N) := by
    filter_upwards [hrow] with p hp
    simpa using hp
  rw [Measure.restrict_congr_set hsets, ← Measure.prod_restrict, Measure.restrict_univ]
theorem replacedLaw_pair_away {n : ℕ} (I : Set Ω) (hI0 : μ I ≠ 0)
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (i a b : Fin n)
    (ha : a ≠ i) (hb : b ≠ i) :
    (replacedLaw μ I hI0 ρ i).map (fun v => (v a, v b)) =
      (rootedLaw ρ I i).map (fun v => (v a, v b)) := by
  rw [replacedLaw, Measure.map_map
    ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) (measurable_replaceTuple i)]
  have heq : (fun v : Fin n → Ω => (v a, v b)) ∘ replaceTuple i =
      (fun v : Fin n → Ω => (v a, v b)) ∘ Prod.snd := by
    funext p
    simp [replaceTuple, Function.update_of_ne ha, Function.update_of_ne hb]
  rw [heq, ← Measure.map_map
    ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) measurable_snd]
  congr 1
  exact (measurePreserving_snd (μ := (rootLaw μ I hI0 : Measure Ω))
    (ν := rootedLaw ρ I i)).map_eq
theorem replacedLaw_pair_outgoing {n : ℕ} (I : Set Ω) (hI0 : μ I ≠ 0)
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (i j : Fin n) (hij : i ≠ j) :
    (replacedLaw μ I hI0 ρ i).map (fun v => (v i, v j)) =
      (rootLaw μ I hI0 : Measure Ω).prod ((rootedLaw ρ I i).map (fun v => v j)) := by
  rw [replacedLaw, Measure.map_map
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (measurable_replaceTuple i)]
  have heq : (fun v : Fin n → Ω => (v i, v j)) ∘ replaceTuple i =
      Prod.map (id : Ω → Ω) (fun v : Fin n → Ω => v j) := by
    funext p
    change (replaceTuple i p i, replaceTuple i p j) = (p.1, p.2 j)
    simp [replaceTuple, Function.update_of_ne (Ne.symm hij)]
  rw [heq, coupling, ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply j),
    Measure.map_id]
theorem replacedLaw_pair_incoming {n : ℕ} (I : Set Ω) (hI0 : μ I ≠ 0)
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (i j : Fin n) (hij : i ≠ j) :
    (replacedLaw μ I hI0 ρ i).map (fun v => (v j, v i)) =
      ((rootLaw μ I hI0 : Measure Ω).prod
        ((rootedLaw ρ I i).map (fun v => v j))).map Prod.swap := by
  rw [← replacedLaw_pair_outgoing I hI0 ρ i j hij]
  exact (Measure.map_map measurable_swap
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).symm
private abbrev pairLaw {n : ℕ} (ρ : Measure (Fin n → Ω)) (ij : PairIndex n) :
    Measure (Ω × Ω) := ρ.map (fun v => (v ij.val.1, v ij.val.2))
private abbrev freshPair {n : ℕ} (I : Set Ω) (hI0 : μ I ≠ 0)
    (ρ : Measure (Fin n → Ω)) (ij : PairIndex n) : Measure (Ω × Ω) :=
  (rootLaw μ I hI0 : Measure Ω).prod
    ((rootedLaw ρ I ij.val.1).map (fun v => v ij.val.2))
private def reversePair (n : ℕ) : PairIndex n ≃ PairIndex n where
  toFun ij := ⟨(ij.val.2, ij.val.1), Ne.symm ij.property⟩
  invFun ij := ⟨(ij.val.2, ij.val.1), Ne.symm ij.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
private theorem pairLaw_reverse {n : ℕ} (ρ : Measure (Fin n → Ω)) (ij : PairIndex n) :
    pairLaw ρ (reversePair n ij) = (pairLaw ρ ij).map Prod.swap := by
  exact (Measure.map_map measurable_swap
    ((measurable_pi_apply ij.val.1).prodMk (measurable_pi_apply ij.val.2))).symm
private theorem marked_pair_identity {n : ℕ} (I : Set Ω) (hI0 : μ I ≠ 0)
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (i : Fin n) (ij : PairIndex n) :
    pairLaw (replacedLaw μ I hI0 ρ i) ij +
        (if ij.val.1 = i then pairLaw (rootedLaw ρ I i) ij else 0) +
        (if ij.val.2 = i then pairLaw (rootedLaw ρ I i) ij else 0) =
      pairLaw (rootedLaw ρ I i) ij +
        (if ij.val.1 = i then freshPair I hI0 ρ ij else 0) +
        (if ij.val.2 = i then (freshPair I hI0 ρ (reversePair n ij)).map Prod.swap else 0) := by
  classical
  by_cases ha : ij.val.1 = i
  · have hb : ij.val.2 ≠ i := fun hb => ij.property (ha.trans hb.symm)
    simp only [ha, hb, ite_true, ite_false, add_zero]
    rw [pairLaw, ha, replacedLaw_pair_outgoing I hI0 ρ i ij.val.2 (ha ▸ ij.property)]
    have heq : freshPair I hI0 ρ ij =
        (rootLaw μ I hI0 : Measure Ω).prod
          ((rootedLaw ρ I i).map (fun v => v ij.val.2)) := by simp only [freshPair, ha]
    rw [heq, add_comm]
  · by_cases hb : ij.val.2 = i
    · simp only [ha, hb, ite_true, ite_false, add_zero]
      rw [pairLaw, hb, replacedLaw_pair_incoming I hI0 ρ i ij.val.1
        (Ne.symm (hb ▸ ij.property))]
      have heq : freshPair I hI0 ρ (reversePair n ij) =
          (rootLaw μ I hI0 : Measure Ω).prod
            ((rootedLaw ρ I i).map (fun v => v ij.val.1)) := by
        simp only [freshPair, reversePair, Equiv.coe_fn_mk, hb]
      rw [heq, add_comm]
    · simp only [ha, hb, ite_false, add_zero]
      exact replacedLaw_pair_away I hI0 ρ i _ _ ha hb
private theorem outgoingOld_eq_restrict {n : ℕ} (I : Set Ω) (hI : MeasurableSet I)
    (ρ : Measure (Fin n → Ω)) :
    (∑ ij : PairIndex n, pairLaw (rootedLaw ρ I ij.val.1) ij) =
      (orderOccupation n ρ).restrict (I ×ˢ univ) := by
  classical
  ext B hB
  rw [Measure.finsetSum_apply, Measure.restrict_apply hB, orderOccupation,
    Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Measure.map_apply ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) hB,
    rootedLaw, Measure.restrict_apply
      (((measurable_pi_apply _).prodMk (measurable_pi_apply _)) hB),
    Measure.map_apply ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
      (hB.inter (hI.prod MeasurableSet.univ))]
  congr 1
  ext v
  simp
private theorem freshPair_sum {n : ℕ} (I : Set Ω) (hI0 : μ I ≠ 0)
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] :
    (∑ ij : PairIndex n, freshPair I hI0 ρ ij) =
      (rootLaw μ I hI0 : Measure Ω).prod (orderRootLeaves n ρ I) := by
  classical
  conv_rhs => rw [orderRootLeaves, ← Measure.sum_fintype]
  rw [Measure.prod_sum_right, Measure.sum_fintype]
  rfl
private theorem incomingOld_eq_swap {n : ℕ} (I : Set Ω)
    (ρ : Measure (Fin n → Ω)) :
    (∑ ij : PairIndex n, pairLaw (rootedLaw ρ I ij.val.2) ij) =
      (∑ ij : PairIndex n, pairLaw (rootedLaw ρ I ij.val.1) ij).map Prod.swap := by
  classical
  rw [Measure.map_finset_sum measurable_swap.aemeasurable]
  have h := (reversePair n).sum_comp
    (fun ij : PairIndex n => pairLaw (rootedLaw ρ I ij.val.1) ij)
  have hm := congrArg (fun ν : Measure (Ω × Ω) => ν.map Prod.swap) h
  simp only [Measure.map_finset_sum measurable_swap.aemeasurable] at hm
  rw [← hm]
  apply Finset.sum_congr rfl
  intro ij _
  rw [← pairLaw_reverse]
  rfl
theorem replacedAllLaw_occupation_identity {n : ℕ} (I : Set Ω) (hI : MeasurableSet I)
    (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hunique : ∀ᵐ v ∂ρ, ∀ i j, v i ∈ I → v j ∈ I → i = j) :
    orderOccupation n (replacedAllLaw μ I hI0 ρ) +
        (orderOccupation n ρ).restrict (I ×ˢ univ) +
        ((orderOccupation n ρ).restrict (I ×ˢ univ)).map Prod.swap =
      orderOccupation n ρ +
        (rootLaw μ I hI0 : Measure Ω).prod (orderRootLeaves n ρ I) +
        ((rootLaw μ I hI0 : Measure Ω).prod (orderRootLeaves n ρ I)).map Prod.swap := by
  classical
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun i _ => Finset.sum_congr (s₁ := (Finset.univ : Finset (PairIndex n))) rfl
      (fun ij _ => marked_pair_identity I hI0 ρ i ij))
  simp only [Finset.sum_add_distrib] at hsum
  have ho : (∑ i : Fin n, ∑ ij : PairIndex n,
      if ij.val.1 = i then pairLaw (rootedLaw ρ I i) ij else 0) =
      (orderOccupation n ρ).restrict (I ×ˢ univ) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact outgoingOld_eq_restrict I hI ρ
  have hi : (∑ i : Fin n, ∑ ij : PairIndex n,
      if ij.val.2 = i then pairLaw (rootedLaw ρ I i) ij else 0) =
      ((orderOccupation n ρ).restrict (I ×ˢ univ)).map Prod.swap := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [incomingOld_eq_swap, outgoingOld_eq_restrict I hI ρ]
  have hfo : (∑ i : Fin n, ∑ ij : PairIndex n,
      if ij.val.1 = i then freshPair I hI0 ρ ij else 0) =
      (rootLaw μ I hI0 : Measure Ω).prod (orderRootLeaves n ρ I) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact freshPair_sum I hI0 ρ
  have hfi : (∑ i : Fin n, ∑ ij : PairIndex n,
      if ij.val.2 = i then (freshPair I hI0 ρ (reversePair n ij)).map Prod.swap else 0) =
      ((rootLaw μ I hI0 : Measure Ω).prod (orderRootLeaves n ρ I)).map Prod.swap := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Measure.map_finset_sum measurable_swap.aemeasurable,
      (reversePair n).sum_comp, freshPair_sum I hI0 ρ]
  rw [ho, hi, hfo, hfi] at hsum
  have hdecomp := congrArg (orderOccupation n) (rootedLaw_decomposition I hI ρ hunique)
  rw [orderOccupation_add, orderOccupation_finsetSum] at hdecomp
  rw [replacedAllLaw, orderOccupation_add, orderOccupation_finsetSum]
  change (∑ i, orderOccupation n (replacedLaw μ I hI0 ρ i)) + _ + _ =
    (∑ i, orderOccupation n (rootedLaw ρ I i)) + _ + _ at hsum
  have h := congrArg (fun ν : Measure (Ω × Ω) => orderOccupation n (noRootLaw ρ I) + ν) hsum
  simp only [← add_assoc] at h
  rw [hdecomp] at h
  exact h
theorem replacedLaws_occupation_identity (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (I : Set Ω) (hI : MeasurableSet I) (hI0 : μ I ≠ 0)
    (hunique : ∀ n, ∀ᵐ v ∂η n, ∀ i j, v i ∈ I → v j ∈ I → i = j) :
    occupation (replacedLaws μ I hI0 η) + (occupation η).restrict (I ×ˢ univ) +
        ((occupation η).restrict (I ×ˢ univ)).map Prod.swap =
      occupation η + (rootLaw μ I hI0 : Measure Ω).prod (rootLeaves η I) +
        ((rootLaw μ I hI0 : Measure Ω).prod (rootLeaves η I)).map Prod.swap := by
  let : ∀ n, IsFiniteMeasure (orderRootLeaves n (η n) I) := fun n => by
    unfold orderRootLeaves
    infer_instance
  have h := congrArg Measure.sum (funext (fun n =>
    replacedAllLaw_occupation_identity I hI hI0 (η n) (hunique n)))
  simp only [← Measure.sum_add_sum] at h
  simp only [occupation, replacedLaws, rootLeaves,
    Measure.restrict_sum _ (hI.prod MeasurableSet.univ),
    Measure.map_sum measurable_swap.aemeasurable, Measure.prod_sum_right]
  exact h
theorem occupation_replacedLaws (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (E : Set (Ω × Ω)) (hE : MeasurableSet E)
    (hbalance : occupation η = graphDemand μ E)
    (I N : Set Ω) (hI : MeasurableSet I) (hI0 : μ I ≠ 0)
    (hindependent : (μ.prod μ) (E ∩ (I ×ˢ I)) = 0)
    (hrow : ∀ᵐ p ∂(μ.restrict I).prod μ, p ∈ E ↔ p.2 ∈ N) :
    occupation (replacedLaws μ I hI0 η) = graphDemand μ E := by
  have hunique := ae_at_most_one_root_graphDemand η μ E hbalance I hI hindependent
  have h := replacedLaws_occupation_identity η I hI hI0 hunique
  rw [rootLaw_prod_rootLeaves η E hE hbalance I N hI hI0 hrow] at h
  have : IsFiniteMeasure ((occupation η).restrict (I ×ˢ univ)) := by
    rw [hbalance]
    unfold graphDemand
    infer_instance
  have heq : occupation (replacedLaws μ I hI0 η) = occupation η := by
    apply (Measure.add_left_inj
      (((occupation η).restrict (I ×ˢ univ)).map Prod.swap) _ _).mp at h
    exact (Measure.add_left_inj ((occupation η).restrict (I ×ˢ univ)) _ _).mp h
  exact heq.trans hbalance
end Erdos1017.PhysicalRootReplacement
end
end
-- SelectedUniversalPrimal
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
structure UniversalPhysicalPrimal (S : SelectedHighLowStructure W m) (r : S.I) (c : ℝ) where
  orderCap : ℕ
  orderCap_ge_two : 2 ≤ orderCap
  laws : PhysicalPrimal.Laws Ω
  finite : ∀ n, IsFiniteMeasure (laws n)
  capped : ∀ n, n < 2 ∨ orderCap < n → laws n = 0
  feasible : PhysicalPrimal.Feasible
    (fun x y => PhysicalRepresentative.adjacency W m x y = true)
    (PhysicalPrimal.graphDemand μ {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true}) laws
  cost : PhysicalPrimal.cost laws = c
  distinct : ∀ n, ∀ᵐ v ∂laws n, Function.Injective v
  tight_original : ∀ n, ∀ᵐ v ∂laws n,
    PhysicalPrimal.charge (Function.uncurry (chargeKernel W)) v = 1
  tight_physical : ∀ n, ∀ᵐ v ∂laws n,
    PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m)) v = 1
  leaves : PhysicalPrimal.rootLeaves laws {x | S.ρ x = r.val} =
    μ {x | S.ρ x = r.val} • μ.restrict {x | S.ρ x ≠ r.val}
  unique_root : ∀ n, ∀ᵐ v ∂laws n, ∀ i j,
    S.ρ (v i) = r.val → S.ρ (v j) = r.val → i = j
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem neutral_atom_physical_adjacency (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔ S.ρ p.2 ≠ r.val) := by
  filter_upwards [S.neutral_atom_adjacency r hW hd hgap hN,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support] with p hp he hx
  have h := he.symm.trans (hp hx)
  change (if PhysicalRepresentative.adjacency W m p.1 p.2 = true then (1 : ℝ) else 0) =
    (if S.ρ p.2 = r.val then 0 else 1) at h
  cases hA : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
    by_cases hr : S.ρ p.2 = r.val <;> simp_all
theorem neutral_atom_physical_blocks (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    (∀ᵐ p ∂(μ.restrict {x | S.ρ x = r.val}).prod μ,
      PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔ S.ρ p.2 ≠ r.val) ∧
    (μ.prod μ) ({p | PhysicalRepresentative.adjacency W m p.1 p.2 = true} ∩
      ({x | S.ρ x = r.val} ×ˢ {x | S.ρ x = r.val})) = 0 := by
  have hp := S.neutral_atom_physical_adjacency r hW hd hgap hN
  constructor
  · filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) hp,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (S.hfibers r.val r.property).1)] with p hp hx
    exact hp hx
  · apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hp] with p hp hmem
    exact (hp hmem.2.1).mp hmem.1 hmem.2.2
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_universal_physical_primal (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    Nonempty (S.UniversalPhysicalPrimal r c) := by
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  obtain ⟨N, hN2, heq, _, _⟩ := hW.exists_physical_primal_of_strict_gap hd.2 hgap
  have hvalue : capValue Ω μ N (density W) = FractionalGraph.densityLimit (density W) := by
    simpa only [hW.density_eq] using heq
  obtain ⟨η, hfinite, hcap, _, hfeasible, hcost, hdistinct, htight⟩ :=
    exists_physical_primal_of_finite_order_equality W hW.full
      (by rw [hW.objective_eq, hW.density_eq]; exact hW.optimal) m hs hW.deterministic N hN2 hvalue
  have hE : MeasurableSet {p : Ω × Ω |
      PhysicalRepresentative.adjacency W m p.1 p.2 = true} :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hb := S.neutral_atom_physical_blocks r hW hd hgap hN
  refine ⟨⟨N, hN2, η, hfinite, hcap, hfeasible, hcost.trans hW.objective_eq,
    hdistinct, htight, ?_, ?_, ?_⟩⟩
  · intro n
    filter_upwards [htight n,
      ae_physical_charge_eq_original W m hs η hfeasible.2.2.2 n] with v hv he
    exact he.trans hv
  · exact PhysicalPrimal.rootLeaves_graphDemand_homogeneous η μ _ hE hfeasible.2.2.2
      {x | S.ρ x = r.val} {x | S.ρ x ≠ r.val} (S.hfibers r.val r.property).1 hb.1
  · exact PhysicalPrimal.ae_at_most_one_root_graphDemand η μ _ hfeasible.2.2.2
      {x | S.ρ x = r.val} (S.hfibers r.val r.property).1 hb.2
namespace ReverseRecovery
variable {S : SelectedHighLowStructure W m} (R : S.ReverseRecovery)
theorem common_peak_head_physical_primal (r : S.I) (hr : r ∈ R.plateau) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c r) :
    Nonempty (S.UniversalPhysicalPrimal r c) :=
  S.exists_universal_physical_primal r hW hd hgap (R.common_peak_head_neutral r hr hpeak)
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- UniversalCopyInequality
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def missingSection (A : Ω → Ω → Bool) (x : Ω) : Set Ω := {z | A x z = false}
theorem measurableSet_missingSection (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (x : Ω) : MeasurableSet (missingSection A x) :=
  measurableSet_eq_fun (hA.comp (measurable_const.prodMk measurable_id)) measurable_const
omit [MeasurableSpace Ω] in
theorem row_inventory (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (I : Set Ω) (m : ℝ) (x y z : Ω)
    (hzero : ∀ v w, A v w = false → Y v w = 0)
    (hI : z ∈ I → A x z = true ∧ A y z = true) :
    rowCharge A Y I x y z - m * rowAdjacency A x y z =
      (Y x z - m * (if A x z = true then 1 else 0)) +
        (Y y z - m * (if A y z = true then 1 else 0)) + m -
        m * (missingSection A x ∩ missingSection A y).indicator (fun _ => 1) z +
        Y x y * I.indicator (fun _ => 1) z -
        (missingSection A x).indicator (Y y) z -
        (missingSection A y).indicator (Y x) z := by
  by_cases hi : z ∈ I
  · obtain ⟨hx, hy⟩ := hI hi
    simp [rowCharge, rowAdjacency, missingSection, hx, hy, hi]
    ring
  · cases hx : A x z <;> cases hy : A y z <;>
      simp [rowCharge, rowAdjacency, missingSection, hx, hy, hi, hzero]
    all_goals ring
theorem integrated_row_inventory (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (I : Set Ω) (hI : MeasurableSet I)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ v w, ‖Y v w‖ ≤ B)
    (hzero : ∀ v w, A v w = false → Y v w = 0)
    (m : ℝ) (x y : Ω)
    (hcommon : ∀ᵐ z ∂μ, z ∈ I → A x z = true ∧ A y z = true) :
    (∫ z, rowCharge A Y I x y z ∂μ) - m * (∫ z, rowAdjacency A x y z ∂μ) =
      (∫ z, Y x z - m * (if A x z = true then 1 else 0) ∂μ) +
        (∫ z, Y y z - m * (if A y z = true then 1 else 0) ∂μ) + m -
        m * μ.real (missingSection A x ∩ missingSection A y) + μ.real I * Y x y -
        (∫ z in missingSection A x, Y y z ∂μ) -
        (∫ z in missingSection A y, Y x z ∂μ) := by
  have hmX := measurableSet_missingSection A hA x
  have hmY := measurableSet_missingSection A hA y
  have hmJ := hmX.inter hmY
  have hYi (v : Ω) : Integrable (Y v) μ := Integrable.of_bound
    ((hY.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) B
    (Eventually.of_forall (hbound v))
  have hAi (v : Ω) : Integrable (fun z => if A v z = true then (1 : ℝ) else 0) μ :=
    Integrable.of_bound (Measurable.ite (measurableSet_eq_fun
      (hA.comp (measurable_const.prodMk measurable_id)) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall (fun z => by split_ifs <;> norm_num))
  have hX : Integrable (fun z => Y x z - m * (if A x z = true then 1 else 0)) μ :=
    (hYi x).sub ((hAi x).const_mul m)
  have hY' : Integrable (fun z => Y y z - m * (if A y z = true then 1 else 0)) μ :=
    (hYi y).sub ((hAi y).const_mul m)
  have hJ : Integrable ((missingSection A x ∩ missingSection A y).indicator
      (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hmJ
  have hI' : Integrable (I.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hI
  have hCX : Integrable ((missingSection A x).indicator (Y y)) μ := (hYi y).indicator hmX
  have hCY : Integrable ((missingSection A y).indicator (Y x)) μ := (hYi x).indicator hmY
  have hcopyY : Integrable (rowCharge A Y I x y) μ := Integrable.of_bound
    (measurable_rowCharge A hA Y hY I hI x y).aestronglyMeasurable (3 * B)
    (Eventually.of_forall (rowCharge_bound A Y I B hB hbound x y))
  have hcopyA : Integrable (rowAdjacency A x y) μ := Integrable.of_bound
    (measurable_rowAdjacency A hA x y).aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by unfold rowAdjacency; split_ifs <;> norm_num))
  let f₁ := fun z => (Y x z - m * (if A x z = true then 1 else 0)) +
    (Y y z - m * (if A y z = true then 1 else 0))
  let f₂ := fun z => f₁ z + m
  let f₃ := fun z => f₂ z - m * (missingSection A x ∩ missingSection A y).indicator (fun _ => 1) z
  let f₄ := fun z => f₃ z + Y x y * I.indicator (fun _ => 1) z
  let f₅ := fun z => f₄ z - (missingSection A x).indicator (Y y) z
  have h₁ : Integrable f₁ μ := hX.add hY'
  have h₂ : Integrable f₂ μ := h₁.add (integrable_const m)
  have h₃ : Integrable f₃ μ := h₂.sub (hJ.const_mul m)
  have h₄ : Integrable f₄ μ := h₃.add (hI'.const_mul (Y x y))
  have h₅ : Integrable f₅ μ := h₄.sub hCX
  have he := integral_congr_ae (hcommon.mono (fun z hz => row_inventory A Y I m x y z hzero hz))
  change (∫ z, rowCharge A Y I x y z - m * rowAdjacency A x y z ∂μ) =
    ∫ z, f₅ z - (missingSection A y).indicator (Y x) z ∂μ at he
  rw [integral_sub hcopyY (hcopyA.const_mul m), integral_const_mul,
    integral_sub h₅ hCY, integral_sub h₄ hCX, integral_add h₃ (hI'.const_mul (Y x y)),
    integral_sub h₂ (hJ.const_mul m), integral_add h₁ (integrable_const m), integral_add hX hY',
    integral_const, integral_const_mul, integral_const_mul,
    integral_indicator hmJ, integral_indicator hI,
    integral_indicator hmX, integral_indicator hmY] at he
  simp only [probReal_univ, setIntegral_const, smul_eq_mul, mul_one] at he
  linarith only [he]
end Erdos1017.IndependentAtomCopy
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_physical_shifted_stationary (_S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, (∫ z, PhysicalRepresentative.charge W m x z -
      m * (if PhysicalRepresentative.adjacency W m x z = true then 1 else 0) ∂μ) =
      2 * (c - m * d) := by
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  have he : ∀ᵐ p ∂μ.prod μ,
      PhysicalRepresentative.charge W m p.1 p.2 -
        m * (if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else 0) =
      shiftedKernel W m p.1 p.2 := by
    filter_upwards [PhysicalRepresentative.charge_ae_eq W m hs,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs] with p hy ha
    rw [hy, ← ha]
    exact (shiftedMoment_eq W m p).symm
  filter_upwards [Measure.ae_ae_of_ae_prod he, hW.stationary] with x hx hs
  exact (integral_congr_ae hx).trans hs
theorem ae_physical_shifted_column_stationary (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, (∫ z, PhysicalRepresentative.charge W m z x -
      m * (if PhysicalRepresentative.adjacency W m z x = true then 1 else 0) ∂μ) =
      2 * (c - m * d) := by
  filter_upwards [S.ae_physical_shifted_stationary hW hd hgap] with x hx
  calc
    _ = ∫ z, PhysicalRepresentative.charge W m x z -
        m * (if PhysicalRepresentative.adjacency W m x z = true then 1 else 0) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by
        dsimp only
        rw [PhysicalRepresentative.charge_symm W m z x,
          PhysicalRepresentative.adjacency_symm W m z x])
    _ = _ := hx
theorem ae_universal_copy_inequality (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      0 < PhysicalRepresentative.charge W m p.1 p.2 →
      μ.real {x | S.ρ x = r.val} * PhysicalRepresentative.charge W m p.1 p.2 +
        (2 * (c - m * d) + m) - m * μ.real
          (IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.1 ∩
            IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.2) ≤
        (∫ z in IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.1,
          PhysicalRepresentative.charge W m p.2 z ∂μ) +
        (∫ z in IndependentAtomCopy.missingSection (PhysicalRepresentative.adjacency W m) p.2,
          PhysicalRepresentative.charge W m p.1 z ∂μ) := by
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
  filter_upwards [S.ae_atom_copy_shifted_row_le_stationary r hW hd hgap,
    Measure.quasiMeasurePreserving_fst.ae hrow, Measure.quasiMeasurePreserving_snd.ae hrow,
    Measure.quasiMeasurePreserving_fst.ae hflat, Measure.quasiMeasurePreserving_snd.ae hflat]
    with p hp hx hy hfx hfy hpx hpy hq
  have hA : A p.1 p.2 = true := by
    by_contra hn
    have hz := PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2
      (Bool.eq_false_iff.mpr hn)
    linarith
  have hcommon : ∀ᵐ z ∂μ, z ∈ I → A p.1 z = true ∧ A p.2 z = true := by
    filter_upwards [hx hpx, hy hpy] with z hx hy hi
    exact ⟨hx hi, hy hi⟩
  have he := IndependentAtomCopy.integrated_row_inventory A
    (PhysicalRepresentative.measurable_adjacency W m) Y
    (PhysicalRepresentative.measurable_charge W m) I (S.hfibers r.val r.property).1
    3 (by norm_num) (PhysicalRepresentative.charge_bound W m)
    (PhysicalRepresentative.charge_zero_of_nonedge W m) m p.1 p.2 hcommon
  have hb := hp hA hq.le
  change (∫ z, IndependentAtomCopy.rowCharge A Y I p.1 p.2 z ∂μ) -
    m * (∫ z, IndependentAtomCopy.rowAdjacency A p.1 p.2 z ∂μ) ≤ _ at hb
  rw [hfx, hfy] at he
  dsimp only [I, A, Y] at he hb
  linarith only [he, hb]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SpectralSquareVariance
section
noncomputable section
open scoped BigOperators Classical
namespace Erdos1017.SpectralSquareVariance
theorem exists_upper_extreme {ι : Type*} (t : ι → ℝ) (hsq : Summable (fun i => (t i) ^ 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ i, t i ≤ M) ∧ (M = 0 ∨ ∃ i, t i = M) := by
  by_cases hp : ∃ i, 0 < t i
  · have hs : Summable (fun i => (max (t i) 0) ^ 2) :=
      hsq.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
        by_cases hi : 0 ≤ t i
        · rw [max_eq_left hi]
        · rw [max_eq_right (le_of_not_ge hi)]
          simpa only [zero_pow (by norm_num : 2 ≠ 0)] using sq_nonneg (t i))
    have hpositive : ∃ i, 0 < (max (t i) 0) ^ 2 := by
      obtain ⟨i, hi⟩ := hp
      exact ⟨i, by rw [max_eq_left hi.le]; exact sq_pos_of_pos hi⟩
    obtain ⟨j, hj, hmax⟩ := ForwardPeak.exists_positive_max_of_summable _ hs hpositive
    have hjpos : 0 < t j := by
      by_contra hn
      rw [max_eq_right (le_of_not_gt hn)] at hj
      norm_num at hj
    refine ⟨t j, hjpos.le, ?_, Or.inr ⟨j, rfl⟩⟩
    intro i
    by_cases hi : 0 ≤ t i
    · have hb := hmax i
      rw [max_eq_left hi, max_eq_left hjpos.le] at hb
      nlinarith
    · exact (le_of_not_ge hi).trans hjpos.le
  · refine ⟨0, le_rfl, ?_, Or.inl rfl⟩
    intro i
    exact le_of_not_gt (fun hi => hp ⟨i, hi⟩)
theorem exists_range_square_bound {ι : Type*} (t : ι → ℝ)
    (hsq : Summable (fun i => (t i) ^ 2)) :
    ∃ a b : ℝ, a ≤ 0 ∧ 0 ≤ b ∧ (∀ i, t i ∈ Set.Icc a b) ∧
      a ^ 2 + b ^ 2 ≤ ∑' i, (t i) ^ 2 := by
  obtain ⟨b, hb, hupper, hbvalue⟩ := exists_upper_extreme t hsq
  have hneg : Summable (fun i => (-t i) ^ 2) := by simpa only [neg_sq] using hsq
  obtain ⟨c, hc, hlower, hcvalue⟩ := exists_upper_extreme (fun i => -t i) hneg
  refine ⟨-c, b, by linarith, hb, fun i => ⟨by linarith [hlower i], hupper i⟩, ?_⟩
  have hsum0 : 0 ≤ ∑' i, (t i) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  rcases hbvalue with hbzero | ⟨i, hi⟩ <;> rcases hcvalue with hczero | ⟨j, hj⟩
  · simp only [hbzero, hczero, neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
    exact hsum0
  · have hsingle := hsq.le_tsum j (fun _ _ => sq_nonneg _)
    rw [hbzero]
    nlinarith
  · have hsingle := hsq.le_tsum i (fun _ _ => sq_nonneg _)
    rw [hczero]
    nlinarith
  · by_cases hij : i = j
    · subst j
      nlinarith
    · have hpair := hsq.sum_le_tsum {i, j} (fun _ _ => sq_nonneg _)
      rw [Finset.sum_pair hij] at hpair
      nlinarith
theorem summable_cube_fourth {ι : Type*} (t : ι → ℝ)
    (hsq : Summable (fun i => (t i) ^ 2)) (C : ℝ)
    (hbound : ∀ i, |t i| ≤ C) :
    Summable (fun i => (t i) ^ 3) ∧ Summable (fun i => (t i) ^ 4) := by
  constructor
  · apply (hsq.mul_left C).of_norm_bounded
    intro i
    rw [Real.norm_eq_abs, abs_pow]
    calc
      |t i| ^ 3 = (t i) ^ 2 * |t i| := by rw [← sq_abs]; ring
      _ ≤ (t i) ^ 2 * C := mul_le_mul_of_nonneg_left (hbound i) (sq_nonneg _)
      _ = C * (t i) ^ 2 := mul_comm _ _
  · apply (hsq.mul_left (C ^ 2)).of_norm_bounded
    intro i
    have hs : (t i) ^ 2 ≤ C ^ 2 := by nlinarith [abs_le.mp (hbound i)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (t i) ^ 4)]
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (t i))]
theorem weighted_variance_le_half_square {ι : Type*} (t : ι → ℝ)
    (hsq : Summable (fun i => (t i) ^ 2)) (hZ : 0 < ∑' i, (t i) ^ 2) :
    (∑' i, (t i) ^ 4) - (∑' i, (t i) ^ 3) ^ 2 / (∑' i, (t i) ^ 2) ≤
      (∑' i, (t i) ^ 2) ^ 2 / 2 := by
  obtain ⟨a, b, ha, hb, hrange, hsqrange⟩ := exists_range_square_bound t hsq
  let C := max |a| |b|
  have hbound : ∀ i, |t i| ≤ C := fun i => abs_le_max_abs_abs (hrange i).1 (hrange i).2
  obtain ⟨h₃, h₄⟩ := summable_cube_fourth t hsq C hbound
  have hpoint (i : ι) : (t i) ^ 4 - (a + b) * (t i) ^ 3 + a * b * (t i) ^ 2 ≤ 0 := by
    have hprod := mul_nonneg (sub_nonneg.mpr (hrange i).1) (sub_nonneg.mpr (hrange i).2)
    nlinarith [mul_nonneg (sq_nonneg (t i)) hprod]
  have hs := Summable.tsum_le_tsum hpoint
    ((h₄.sub (h₃.mul_left (a + b))).add (hsq.mul_left (a * b))) summable_zero
  rw [tsum_zero, (h₄.sub (h₃.mul_left (a + b))).tsum_add (hsq.mul_left (a * b)),
    h₄.tsum_sub (h₃.mul_left (a + b)), tsum_mul_left, tsum_mul_left] at hs
  have hspread : (b - a) ^ 2 ≤ 2 * (∑' i, (t i) ^ 2) := by nlinarith [sq_nonneg (a + b)]
  apply (mul_le_mul_iff_left₀ hZ).mp
  have hweighted := mul_nonneg (sub_nonneg.mpr hspread) (sq_nonneg (∑' i, (t i) ^ 2))
  have hpop := sq_nonneg (2 * (∑' i, (t i) ^ 3) - (a + b) * (∑' i, (t i) ^ 2))
  have hsum := mul_nonpos_of_nonpos_of_nonneg hs hZ.le
  have hdiv := div_mul_cancel₀ ((∑' i, (t i) ^ 3) ^ 2) hZ.ne'
  nlinarith only [hweighted, hpop, hsum, hdiv]
end Erdos1017.SpectralSquareVariance
end
end
-- KernelHilbertSchmidtSpectrum
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace BigOperators Classical
namespace Erdos1017.KernelOperator
universe u v
variable {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem integral_L2_sq (f : Lp ℝ 2 μ) : (∫ x, (f x) ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by simp only [RCLike.inner_apply, conj_trivial, pow_two])
theorem ae_hasSum_operator_row_energy [Countable ι]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    ∀ᵐ x ∂μ, HasSum (fun i => (operator K hB0 hK hB (b i) x) ^ 2)
      (∫ y, (K x y) ^ 2 ∂μ) := by
  have hcoeff : ∀ᵐ x ∂μ, ∀ i,
      operator K hB0 hK hB (b i) x = applyKernel (μ := μ) K (b i) x := by
    rw [ae_all_iff]
    intro i
    exact onL2_coe K hK hB (b i)
  filter_upwards [ae_memLp_row hK hB, hcoeff] with x hx hc
  let R := hx.toLp (K x)
  have hn : ‖R‖ ^ 2 = ∫ y, (K x y) ^ 2 ∂μ := by
    rw [← integral_L2_sq]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp] with y hy
    rw [hy]
  have hs : HasSum (fun i => ⟪b i, R⟫ ^ 2) (‖R‖ ^ 2) := by
    convert b.hasSum_inner_mul_inner R R using 1
    · funext i
      rw [real_inner_comm R (b i)]
      ring
    · exact (real_inner_self_eq_norm_sq R).symm
  convert hs using 1
  · funext i
    rw [hc i, applyKernel_eq_inner hx]
  · exact hn.symm
theorem hasSum_operator_basis_energy [Countable ι]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    HasSum (fun i => ‖operator K hB0 hK hB (b i)‖ ^ 2)
      (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) := by
  let T := operator K hB0 hK hB
  have hrow := ae_hasSum_operator_row_energy K hB0 hK hB b
  have hi (i : ι) : Integrable (fun x => (T (b i) x) ^ 2) μ :=
    (Lp.memLp (T (b i))).integrable_sq
  have hK₂ : Integrable (fun p : Ω × Ω => (K p.1 p.2) ^ 2) (μ.prod μ) :=
    Integrable.of_bound (hK.pow 2) (B ^ 2) (hB.mono (fun p hp => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hp 2))
  have hs : Summable (fun i => ‖T (b i)‖ ^ 2) := by
    apply summable_of_sum_le (fun _ => sq_nonneg _) (c := ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)
    intro s
    have hfinite : Integrable (fun x => ∑ i ∈ s, (T (b i) x) ^ 2) μ :=
      integrable_finsetSum _ (fun i _ => hi i)
    have hpoint : ∀ᵐ x ∂μ, (∑ i ∈ s, (T (b i) x) ^ 2) ≤ ∫ y, (K x y) ^ 2 ∂μ := by
      filter_upwards [hrow] with x hx
      exact (hx.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hx.tsum_eq
    have hbessel := integral_mono_ae hfinite hK₂.integral_prod_left hpoint
    rw [← integral_prod _ hK₂, integral_finsetSum _ (fun i _ => hi i)] at hbessel
    simpa only [integral_L2_sq] using hbessel
  have hsumNorm : Summable (fun i => ∫ x, ‖(T (b i) x) ^ 2‖ ∂μ) := by
    simpa only [Real.norm_eq_abs, abs_sq, integral_L2_sq] using hs
  have htsum := integral_tsum_of_summable_integral_norm hi hsumNorm
  have hroweq : (fun x => ∑' i, (T (b i) x) ^ 2) =ᵐ[μ]
      fun x => ∫ y, (K x y) ^ 2 ∂μ := hrow.mono (fun _ hx => hx.tsum_eq)
  have he : (∑' i, ‖T (b i)‖ ^ 2) = ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ := by
    rw [integral_prod _ hK₂, ← integral_congr_ae hroweq]
    simpa only [integral_L2_sq] using htsum
  rw [← he]
  exact hs.hasSum
theorem hasSum_eigenvalues_sq [Countable ι]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK hB (b i) = t i • b i) :
    HasSum (fun i => (t i) ^ 2) (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) := by
  convert hasSum_operator_basis_energy K hB0 hK hB b using 1
  funext i
  rw [heigen i, norm_smul, b.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
theorem exists_countable_square_spectrum [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1) :
    ∃ (κ : Type u) (_ : Countable κ) (b : HilbertBasis κ ℝ (Lp ℝ 2 μ)) (t : κ → ℝ),
      (∀ i, operator K hB0 hK hB (b i) = t i • b i) ∧
      HasSum (fun i => (t i) ^ 2) (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) ∧
      Summable (fun i => (t i) ^ 3) ∧ Summable (fun i => (t i) ^ 4) ∧
      (0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ →
        (∑' i, (t i) ^ 4) - (∑' i, (t i) ^ 3) ^ 2 /
            (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) ≤
          (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) ^ 2 / 2) := by
  let T := operator K hB0 hK hB
  obtain ⟨κ, hcount, b, t, heigen⟩ := exists_countable_eigen_hilbertBasis T
    (operator_isCompact K hB0 hK hB) (operator_symmetric K hB0 hK hB hsym)
  let : Countable κ := hcount
  have hs := hasSum_eigenvalues_sq K hB0 hK hB b t heigen
  have hbound (i : κ) : |t i| ≤ ‖T‖ := by
    have hi := T.le_opNorm (b i)
    rw [heigen i, norm_smul, b.orthonormal.norm_eq_one, mul_one, mul_one,
      Real.norm_eq_abs] at hi
    exact hi
  obtain ⟨h₃, h₄⟩ := SpectralSquareVariance.summable_cube_fourth t hs.summable ‖T‖ hbound
  refine ⟨κ, hcount, b, t, heigen, hs, h₃, h₄, ?_⟩
  intro hpositive
  have hZ : 0 < ∑' i, (t i) ^ 2 := by rwa [hs.tsum_eq]
  simpa only [hs.tsum_eq] using SpectralSquareVariance.weighted_variance_le_half_square t
    hs.summable hZ
end Erdos1017.KernelOperator
end
end
-- KernelCompositionMoments
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace BigOperators Classical
namespace Erdos1017.KernelOperator
universe u v
variable {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def composedKernel (K L : Ω → Ω → ℝ) (x y : Ω) : ℝ := ∫ z, K x z * L z y ∂μ
theorem measurable_composedKernel (K L : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L)) :
    Measurable (Function.uncurry (composedKernel (μ := μ) K L)) := by
  have hm : Measurable (fun p : (Ω × Ω) × Ω => K p.1.1 p.2 * L p.2 p.1.2) :=
    (hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hL.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
theorem composedKernel_bound (K L : Ω → Ω → ℝ) (B C : ℝ) (hB0 : 0 ≤ B)
    (hK : ∀ x y, ‖K x y‖ ≤ B) (hL : ∀ x y, ‖L x y‖ ≤ C) (x y : Ω) :
    ‖composedKernel (μ := μ) K L x y‖ ≤ B * C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := B * C)
    (f := fun z => K x z * L z y)
    (Eventually.of_forall (fun z => by
    rw [norm_mul]
    exact mul_le_mul (hK x z) (hL z y) (norm_nonneg _) hB0))
  simpa only [composedKernel, probReal_univ, mul_one] using h
theorem apply_composedKernel (K L : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (B C : ℝ) (hB0 : 0 ≤ B)
    (hKB : ∀ x y, ‖K x y‖ ≤ B) (hLC : ∀ x y, ‖L x y‖ ≤ C)
    (f : Lp ℝ 2 μ) (x : Ω) :
    applyKernel (μ := μ) (composedKernel (μ := μ) K L) f x =
      applyKernel (μ := μ) K (applyKernel (μ := μ) L f) x := by
  have hf : Integrable (fun y => f y) μ := (Lp.memLp f).integrable (by norm_num)
  have hi : Integrable (fun p : Ω × Ω => K x p.1 * L p.1 p.2 * f p.2) (μ.prod μ) := by
    apply ((hf.norm.comp_snd μ).const_mul (B * C)).mono'
      (((hK.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable.mul
        hL.aestronglyMeasurable).mul hf.aestronglyMeasurable.comp_snd)
    exact Eventually.of_forall (fun p => by
      change ‖K x p.1 * L p.1 p.2 * f p.2‖ ≤ B * C * ‖f p.2‖
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hKB x p.1) (hLC p.1 p.2) (norm_nonneg _) hB0) (norm_nonneg _))
  change (∫ y, (∫ z, K x z * L z y ∂μ) * f y ∂μ) = _
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hi]
  change (∫ z, ∫ y, K x z * L z y * f y ∂μ ∂μ) =
    ∫ z, K x z * (∫ y, L z y * f y ∂μ) ∂μ
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by
    simp_rw [mul_assoc]
    rw [integral_const_mul])
theorem operator_composedKernel (K L : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (B C : ℝ) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hKB : ∀ x y, ‖K x y‖ ≤ B) (hLC : ∀ x y, ‖L x y‖ ≤ C) :
    operator (composedKernel (μ := μ) K L) (mul_nonneg hB0 hC0)
        (measurable_composedKernel (μ := μ) K L hK hL).aestronglyMeasurable
        (Eventually.of_forall (fun p =>
          composedKernel_bound (μ := μ) K L B C hB0 hKB hLC p.1 p.2)) =
      (operator (μ := μ) K hB0 hK.aestronglyMeasurable
        (Eventually.of_forall (fun p => hKB p.1 p.2))).comp
        (operator (μ := μ) L hC0 hL.aestronglyMeasurable
          (Eventually.of_forall (fun p => hLC p.1 p.2))) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  let T := operator (μ := μ) L hC0 hL.aestronglyMeasurable
    (Eventually.of_forall (fun p => hLC p.1 p.2))
  have he : applyKernel (μ := μ) K (T f) = applyKernel (μ := μ) K (applyKernel (μ := μ) L f) :=
    applyKernel_congr (onL2_coe L hL.aestronglyMeasurable
      (Eventually.of_forall (fun p => hLC p.1 p.2)) f)
  filter_upwards [onL2_coe (composedKernel (μ := μ) K L)
    (measurable_composedKernel (μ := μ) K L hK hL).aestronglyMeasurable
    (Eventually.of_forall (fun p =>
          composedKernel_bound (μ := μ) K L B C hB0 hKB hLC p.1 p.2)) f,
    onL2_coe K hK.aestronglyMeasurable (Eventually.of_forall (fun p => hKB p.1 p.2))
      (T f)] with x hx hy
  change onL2 (composedKernel (μ := μ) K L)
    (measurable_composedKernel (μ := μ) K L hK hL).aestronglyMeasurable
    (Eventually.of_forall (fun p =>
          composedKernel_bound (μ := μ) K L B C hB0 hKB hLC p.1 p.2)) f x =
    onL2 K hK.aestronglyMeasurable (Eventually.of_forall (fun p => hKB p.1 p.2)) (T f) x
  rw [hx, hy, he]
  exact apply_composedKernel K L hK hL B C hB0 hKB hLC f x
omit [IsProbabilityMeasure μ] in
theorem composedKernel_self_symm (K : Ω → Ω → ℝ)
    (hsym : ∀ x y, K x y = K y x) (x y : Ω) :
    composedKernel (μ := μ) K K x y = composedKernel (μ := μ) K K y x := by
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by
    dsimp only
    rw [hsym x z, hsym z y]
    ring)
theorem hasSum_eigenvalues_fourth_composed [Countable ι]
    (K : Ω → Ω → ℝ) (hK : Measurable (Function.uncurry K))
    (B : ℝ) (hB0 : 0 ≤ B) (hKB : ∀ x y, ‖K x y‖ ≤ B)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK.aestronglyMeasurable
      (Eventually.of_forall (fun p => hKB p.1 p.2)) (b i) = t i • b i) :
    HasSum (fun i => (t i) ^ 4)
      (∫ p : Ω × Ω, (composedKernel (μ := μ) K K p.1 p.2) ^ 2 ∂μ.prod μ) := by
  let L := composedKernel (μ := μ) K K
  have hL := measurable_composedKernel (μ := μ) K K hK hK
  have hLB : ∀ᵐ p ∂μ.prod μ, ‖L p.1 p.2‖ ≤ B * B :=
    Eventually.of_forall (fun p => composedKernel_bound K K B B hB0 hKB hKB p.1 p.2)
  have hcomp := operator_composedKernel (μ := μ) K K hK hK B B hB0 hB0 hKB hKB
  have heigenL (i : ι) : operator L (mul_nonneg hB0 hB0) hL.aestronglyMeasurable hLB (b i) =
      (t i) ^ 2 • b i := by
    rw [hcomp, ContinuousLinearMap.comp_apply, heigen i, map_smul, heigen i, smul_smul]
    congr 1
    ring
  convert hasSum_eigenvalues_sq L (mul_nonneg hB0 hB0) hL.aestronglyMeasurable hLB b
    (fun i => (t i) ^ 2) heigenL using 1
  funext i
  ring
theorem operator_add_pointwise (K L : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (B C : ℝ) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hKB : ∀ x y, ‖K x y‖ ≤ B) (hLC : ∀ x y, ‖L x y‖ ≤ C) :
    operator (μ := μ) (fun x y => K x y + L x y) (add_nonneg hB0 hC0)
        (hK.add hL).aestronglyMeasurable
        (Eventually.of_forall (fun p => (norm_add_le _ _).trans
          (add_le_add (hKB p.1 p.2) (hLC p.1 p.2)))) =
      operator (μ := μ) K hB0 hK.aestronglyMeasurable
        (Eventually.of_forall (fun p => hKB p.1 p.2)) +
      operator (μ := μ) L hC0 hL.aestronglyMeasurable
        (Eventually.of_forall (fun p => hLC p.1 p.2)) := by
  simpa only [one_mul, norm_one, mul_one, one_smul] using
    operator_add_smul_kernel (μ := μ) L K hC0 hB0 hL.aestronglyMeasurable hK.aestronglyMeasurable
      (Eventually.of_forall (fun p => hLC p.1 p.2))
      (Eventually.of_forall (fun p => hKB p.1 p.2)) 1
theorem hasSum_eigenvalues_cube_composed [Countable ι]
    (K : Ω → Ω → ℝ) (hK : Measurable (Function.uncurry K))
    (B : ℝ) (hB0 : 0 ≤ B) (hKB : ∀ x y, ‖K x y‖ ≤ B)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK.aestronglyMeasurable
      (Eventually.of_forall (fun p => hKB p.1 p.2)) (b i) = t i • b i) :
    HasSum (fun i => (t i) ^ 3)
      (∫ p : Ω × Ω, K p.1 p.2 * composedKernel (μ := μ) K K p.1 p.2 ∂μ.prod μ) := by
  let L := composedKernel (μ := μ) K K
  have hL := measurable_composedKernel (μ := μ) K K hK hK
  have hLB : ∀ x y, ‖L x y‖ ≤ B * B :=
    composedKernel_bound (μ := μ) K K B B hB0 hKB hKB
  have hcomp := operator_composedKernel (μ := μ) K K hK hK B B hB0 hB0 hKB hKB
  have heigenL (i : ι) : operator L (mul_nonneg hB0 hB0) hL.aestronglyMeasurable
      (Eventually.of_forall (fun p => hLB p.1 p.2)) (b i) = (t i) ^ 2 • b i := by
    rw [hcomp, ContinuousLinearMap.comp_apply, heigen i, map_smul, heigen i, smul_smul]
    congr 1
    ring
  have h₂ := hasSum_eigenvalues_sq K hB0 hK.aestronglyMeasurable
    (Eventually.of_forall (fun p => hKB p.1 p.2)) b t heigen
  have h₄ := hasSum_eigenvalues_fourth_composed K hK B hB0 hKB b t heigen
  let T := operator (μ := μ) K hB0 hK.aestronglyMeasurable
    (Eventually.of_forall (fun p => hKB p.1 p.2))
  have ht (i : ι) : |t i| ≤ ‖T‖ := by
    have hi := T.le_opNorm (b i)
    rw [heigen i, norm_smul, b.orthonormal.norm_eq_one, mul_one, mul_one,
      Real.norm_eq_abs] at hi
    exact hi
  have h₃ := (SpectralSquareVariance.summable_cube_fourth t h₂.summable ‖T‖ ht).1
  have hadd := operator_add_pointwise (μ := μ) K L hK hL B (B * B) hB0
    (mul_nonneg hB0 hB0) hKB hLB
  have heigenAdd (i : ι) : operator (fun x y => K x y + L x y)
      (add_nonneg hB0 (mul_nonneg hB0 hB0)) (hK.add hL).aestronglyMeasurable
      (Eventually.of_forall (fun p => (norm_add_le _ _).trans
        (add_le_add (hKB p.1 p.2) (hLB p.1 p.2)))) (b i) =
        (t i + (t i) ^ 2) • b i := by
    rw [hadd, add_apply, heigen i, heigenL i, add_smul]
  have hplus := hasSum_eigenvalues_sq (fun x y => K x y + L x y)
    (add_nonneg hB0 (mul_nonneg hB0 hB0)) (hK.add hL).aestronglyMeasurable
    (Eventually.of_forall (fun p => (norm_add_le _ _).trans
      (add_le_add (hKB p.1 p.2) (hLB p.1 p.2)))) b
    (fun i => t i + (t i) ^ 2) heigenAdd
  have hpoly : HasSum (fun i => (t i + (t i) ^ 2) ^ 2)
      ((∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) + 2 * (∑' i, (t i) ^ 3) +
        ∫ p : Ω × Ω, (L p.1 p.2) ^ 2 ∂μ.prod μ) := by
    convert (h₂.add (h₃.hasSum.mul_left 2)).add h₄ using 1
    funext i
    ring
  have hKlp : MemLp (fun p : Ω × Ω => K p.1 p.2) 2 (μ.prod μ) :=
    MemLp.of_bound hK.aestronglyMeasurable B
      (Eventually.of_forall (fun p => hKB p.1 p.2))
  have hLlp : MemLp (fun p : Ω × Ω => L p.1 p.2) 2 (μ.prod μ) :=
    MemLp.of_bound hL.aestronglyMeasurable (B * B)
      (Eventually.of_forall (fun p => hLB p.1 p.2))
  have hiKL : Integrable (fun p : Ω × Ω => K p.1 p.2 * L p.1 p.2) (μ.prod μ) :=
    hKlp.integrable_mul hLlp
  have hi12 : Integrable (fun p : Ω × Ω => (K p.1 p.2) ^ 2 +
      2 * (K p.1 p.2 * L p.1 p.2)) (μ.prod μ) :=
    hKlp.integrable_sq.add (hiKL.const_mul 2)
  have hexpand : (∫ p : Ω × Ω, (K p.1 p.2 + L p.1 p.2) ^ 2 ∂μ.prod μ) =
      (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
        2 * (∫ p : Ω × Ω, K p.1 p.2 * L p.1 p.2 ∂μ.prod μ) +
        ∫ p : Ω × Ω, (L p.1 p.2) ^ 2 ∂μ.prod μ := by
    calc
      _ = ∫ p : Ω × Ω, ((K p.1 p.2) ^ 2 + 2 * (K p.1 p.2 * L p.1 p.2)) +
          (L p.1 p.2) ^ 2 ∂μ.prod μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => by ring)
      _ = _ := by
        rw [integral_add hi12 hLlp.integrable_sq,
          integral_add hKlp.integrable_sq (hiKL.const_mul 2), integral_const_mul]
  have heq := hpoly.unique hplus
  have hcross : (∑' i, (t i) ^ 3) =
      ∫ p : Ω × Ω, K p.1 p.2 * L p.1 p.2 ∂μ.prod μ := by
    linarith
  rw [← hcross]
  exact h₃.hasSum
theorem composed_moment_variance_le_half_square
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ) (hK : Measurable (Function.uncurry K))
    (B : ℝ) (hB0 : 0 ≤ B) (hKB : ∀ x y, ‖K x y‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (hpositive : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) :
    (∫ p : Ω × Ω, (composedKernel (μ := μ) K K p.1 p.2) ^ 2 ∂μ.prod μ) -
        (∫ p : Ω × Ω, K p.1 p.2 * composedKernel (μ := μ) K K p.1 p.2 ∂μ.prod μ) ^ 2 /
          (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) ≤
      (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) ^ 2 / 2 := by
  obtain ⟨κ, hc, b, t, heigen, _, _, _, hvariance⟩ := exists_countable_square_spectrum K
    hB0 hK.aestronglyMeasurable (Eventually.of_forall (fun p => hKB p.1 p.2)) hsym
  let : Countable κ := hc
  have h₃ := hasSum_eigenvalues_cube_composed K hK B hB0 hKB b t heigen
  have h₄ := hasSum_eigenvalues_fourth_composed K hK B hB0 hKB b t heigen
  simpa only [h₃.tsum_eq, h₄.tsum_eq] using hvariance hpositive
end Erdos1017.KernelOperator
end
end
-- KernelOrthogonalCubic
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem integral_mul_sq_le (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  let F := hf.toLp f
  let G := hg.toLp g
  have hinner : ⟪F, G⟫ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change G x * F x = f x * g x
    change hg.toLp g x * hf.toLp f x = f x * g x
    rw [hx, hy, mul_comm]
  have hF : ‖F‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
    rw [← integral_L2_sq]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have hG : ‖G‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
    rw [← integral_L2_sq]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  have h := real_inner_mul_inner_self_le F G
  rw [hinner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hF, hG] at h
  simpa only [pow_two] using h
theorem orthogonal_composed_pairing_sq_le
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K J : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (B C : ℝ) (hB0 : 0 ≤ B)
    (hKB : ∀ x y, ‖K x y‖ ≤ B) (hJC : ∀ x y, ‖J x y‖ ≤ C)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (hpositive : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)
    (horthogonal : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0) :
    (2 * (∫ p : Ω × Ω, J p.1 p.2 * composedKernel (μ := μ) K K p.1 p.2 ∂μ.prod μ)) ^ 2 ≤
      2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) ^ 2 := by
  let L := composedKernel (μ := μ) K K
  let Z := ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ
  let a := (∫ p : Ω × Ω, K p.1 p.2 * L p.1 p.2 ∂μ.prod μ) / Z
  have hL := measurable_composedKernel (μ := μ) K K hK hK
  have hLB : ∀ x y, ‖L x y‖ ≤ B * B :=
    composedKernel_bound (μ := μ) K K B B hB0 hKB hKB
  have hKlp : MemLp (fun p : Ω × Ω => K p.1 p.2) 2 (μ.prod μ) :=
    MemLp.of_bound hK.aestronglyMeasurable B
      (Eventually.of_forall (fun p => hKB p.1 p.2))
  have hJlp : MemLp (fun p : Ω × Ω => J p.1 p.2) 2 (μ.prod μ) :=
    MemLp.of_bound hJ.aestronglyMeasurable C
      (Eventually.of_forall (fun p => hJC p.1 p.2))
  have hLlp : MemLp (fun p : Ω × Ω => L p.1 p.2) 2 (μ.prod μ) :=
    MemLp.of_bound hL.aestronglyMeasurable (B * B)
      (Eventually.of_forall (fun p => hLB p.1 p.2))
  have hRlp : MemLp (fun p : Ω × Ω => L p.1 p.2 - a * K p.1 p.2) 2 (μ.prod μ) :=
    hLlp.sub (hKlp.const_mul a)
  have hpair : (∫ p : Ω × Ω, J p.1 p.2 * (L p.1 p.2 - a * K p.1 p.2) ∂μ.prod μ) =
      ∫ p : Ω × Ω, J p.1 p.2 * L p.1 p.2 ∂μ.prod μ := by
    simp_rw [mul_sub, mul_left_comm (J _ _) a]
    have hiJL : Integrable (fun p : Ω × Ω => J p.1 p.2 * L p.1 p.2) (μ.prod μ) :=
      hJlp.integrable_mul hLlp
    have hiJK : Integrable (fun p : Ω × Ω => a * (J p.1 p.2 * K p.1 p.2))
        (μ.prod μ) := (hJlp.integrable_mul hKlp).const_mul a
    rw [integral_sub hiJL hiJK,
      integral_const_mul, horthogonal, mul_zero, sub_zero]
  have hcross : Integrable (fun p : Ω × Ω => K p.1 p.2 * L p.1 p.2) (μ.prod μ) :=
    hKlp.integrable_mul hLlp
  have hi12 : Integrable (fun p : Ω × Ω => (L p.1 p.2) ^ 2 -
      2 * a * (K p.1 p.2 * L p.1 p.2)) (μ.prod μ) :=
    hLlp.integrable_sq.sub (hcross.const_mul (2 * a))
  have hnorm : (∫ p : Ω × Ω, (L p.1 p.2 - a * K p.1 p.2) ^ 2 ∂μ.prod μ) =
      (∫ p : Ω × Ω, (L p.1 p.2) ^ 2 ∂μ.prod μ) -
        (∫ p : Ω × Ω, K p.1 p.2 * L p.1 p.2 ∂μ.prod μ) ^ 2 / Z := by
    calc
      _ = ∫ p : Ω × Ω, ((L p.1 p.2) ^ 2 - 2 * a * (K p.1 p.2 * L p.1 p.2)) +
          a ^ 2 * (K p.1 p.2) ^ 2 ∂μ.prod μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => by ring)
      _ = _ := by
        rw [integral_add hi12 (hKlp.integrable_sq.const_mul (a ^ 2)),
          integral_sub hLlp.integrable_sq (hcross.const_mul (2 * a)),
          integral_const_mul, integral_const_mul]
        dsimp only [a]
        have hZ : Z ≠ 0 := ne_of_gt hpositive
        field_simp
        ring
  have hcauchy := integral_mul_sq_le (fun p : Ω × Ω => J p.1 p.2)
    (fun p => L p.1 p.2 - a * K p.1 p.2) hJlp hRlp
  rw [hpair, hnorm] at hcauchy
  have hvariance := composed_moment_variance_le_half_square K hK B hB0 hKB hsym hpositive
  have hJ0 : 0 ≤ ∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hbound := hcauchy.trans (mul_le_mul_of_nonneg_left hvariance hJ0)
  dsimp only [L, Z] at hbound
  nlinarith
end Erdos1017.KernelOperator
end
end
-- KernelCubicIntegration
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem integral_mul_composed_swap (K J : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (hKB : ∀ x y, ‖K x y‖ ≤ 1) (hJB : ∀ x y, ‖J x y‖ ≤ 1)
    (hsym : ∀ x y, K x y = K y x) :
    (∫ p : Ω × Ω, K p.1 p.2 * composedKernel (μ := μ) J K p.1 p.2 ∂μ.prod μ) =
      ∫ p : Ω × Ω, J p.1 p.2 * composedKernel (μ := μ) K K p.1 p.2 ∂μ.prod μ := by
  have hJK := measurable_composedKernel (μ := μ) J K hJ hK
  have hKK := measurable_composedKernel (μ := μ) K K hK hK
  have hi₁ : Integrable (fun p : Ω × Ω =>
      K p.1 p.2 * composedKernel (μ := μ) J K p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (hK.mul hJK).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => by
        rw [norm_mul]
        simpa only [mul_one] using mul_le_mul (hKB p.1 p.2)
          (composedKernel_bound (μ := μ) J K 1 1 (by norm_num) hJB hKB p.1 p.2)
          (norm_nonneg _) zero_le_one))
  have hi₂ : Integrable (fun p : Ω × Ω =>
      J p.1 p.2 * composedKernel (μ := μ) K K p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (hJ.mul hKK).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => by
        rw [norm_mul]
        simpa only [mul_one] using mul_le_mul (hJB p.1 p.2)
          (composedKernel_bound (μ := μ) K K 1 1 (by norm_num) hKB hKB p.1 p.2)
          (norm_nonneg _) zero_le_one))
  rw [integral_prod _ hi₁, integral_prod _ hi₂]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    have hi : Integrable (fun p : Ω × Ω => K x p.1 * J x p.2 * K p.2 p.1) (μ.prod μ) :=
      Integrable.of_bound
        (((hK.comp (measurable_const.prodMk measurable_fst)).mul
          (hJ.comp (measurable_const.prodMk measurable_snd))).mul
          (hK.comp measurable_swap)).aestronglyMeasurable 1
        (Eventually.of_forall (fun p => by
          rw [norm_mul, norm_mul]
          calc
            _ ≤ (1 : ℝ) * 1 * 1 := mul_le_mul
              (mul_le_mul (hKB x p.1) (hJB x p.2) (norm_nonneg _) zero_le_one)
              (hKB p.2 p.1) (norm_nonneg _) (by norm_num)
            _ = 1 := by norm_num))
    change (∫ y, K x y * (∫ z, J x z * K z y ∂μ) ∂μ) =
      ∫ z, J x z * (∫ y, K x y * K y z ∂μ) ∂μ
    simp_rw [← integral_const_mul]
    have he : (∫ y, ∫ z, K x y * (J x z * K z y) ∂μ ∂μ) =
        ∫ z, ∫ y, K x y * J x z * K z y ∂μ ∂μ := by
      have he := integral_integral_swap (f := fun y z => K x y * J x z * K z y) hi
      simpa only [mul_assoc] using he
    rw [he]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by
        dsimp only
        rw [hsym z y]
        ring)))
theorem integrated_copy_row_bound (K J : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (hK01 : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1)
    (hJB : ∀ x y, ‖J x y‖ ≤ 1) (hsym : ∀ x y, K x y = K y x)
    (a g : ℝ) (hg : 0 ≤ g)
    (hrow : ∀ᵐ p ∂μ.prod μ, a * (K p.1 p.2) ^ 2 + g * K p.1 p.2 ≤
      K p.1 p.2 * (composedKernel (μ := μ) J K p.1 p.2 +
        composedKernel (μ := μ) J K p.2 p.1)) :
    (a + g) * (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) ≤
      2 * (∫ p : Ω × Ω, J p.1 p.2 * composedKernel (μ := μ) K K p.1 p.2 ∂μ.prod μ) := by
  have hKB : ∀ x y, ‖K x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hK01 x y).1]
    exact (hK01 x y).2
  have hKl : MemLp (fun p : Ω × Ω => K p.1 p.2) 2 (μ.prod μ) :=
    MemLp.of_bound hK.aestronglyMeasurable 1 (Eventually.of_forall (fun p => hKB p.1 p.2))
  have hJK := measurable_composedKernel (μ := μ) J K hJ hK
  have hpair : Integrable (fun p : Ω × Ω =>
      K p.1 p.2 * composedKernel (μ := μ) J K p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (hK.mul hJK).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => by
        rw [norm_mul]
        simpa only [mul_one] using mul_le_mul (hKB p.1 p.2)
          (composedKernel_bound (μ := μ) J K 1 1 (by norm_num) hJB hKB p.1 p.2)
          (norm_nonneg _) zero_le_one))
  have hpairSwap : Integrable (fun p : Ω × Ω =>
      K p.1 p.2 * composedKernel (μ := μ) J K p.2 p.1) (μ.prod μ) := by
    have hi := MeasurePreserving.integrable_comp_of_integrable
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)) hpair
    convert hi using 1
    funext p
    change K p.1 p.2 * composedKernel (μ := μ) J K p.2 p.1 =
      K p.2 p.1 * composedKernel (μ := μ) J K p.2 p.1
    rw [hsym p.2 p.1]
  have hiL : Integrable (fun p : Ω × Ω => a * (K p.1 p.2) ^ 2 + g * K p.1 p.2)
      (μ.prod μ) := (hKl.integrable_sq.const_mul a).add
        ((hKl.integrable (by norm_num)).const_mul g)
  have hiR : Integrable (fun p : Ω × Ω => K p.1 p.2 *
      (composedKernel (μ := μ) J K p.1 p.2 + composedKernel (μ := μ) J K p.2 p.1))
      (μ.prod μ) := by
    have hi : Integrable (fun p : Ω × Ω =>
        K p.1 p.2 * composedKernel (μ := μ) J K p.1 p.2 +
        K p.1 p.2 * composedKernel (μ := μ) J K p.2 p.1) (μ.prod μ) :=
      hpair.add hpairSwap
    simpa only [mul_add] using hi
  have hbound := integral_mono_ae hiL hiR hrow
  have hswap : (∫ p : Ω × Ω, K p.1 p.2 * composedKernel (μ := μ) J K p.2 p.1 ∂μ.prod μ) =
      ∫ p : Ω × Ω, K p.1 p.2 * composedKernel (μ := μ) J K p.1 p.2 ∂μ.prod μ := by
    calc
      _ = ∫ p : Ω × Ω, K p.2 p.1 * composedKernel (μ := μ) J K p.2 p.1 ∂μ.prod μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => by dsimp only; rw [hsym p.1 p.2])
      _ = _ := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
        (MeasurableEquiv.prodComm (α := Ω) (β := Ω)).measurableEmbedding
        (fun p : Ω × Ω => K p.1 p.2 * composedKernel (μ := μ) J K p.1 p.2)
  rw [integral_add (hKl.integrable_sq.const_mul a)
    ((hKl.integrable (by norm_num)).const_mul g), integral_const_mul, integral_const_mul] at hbound
  simp_rw [mul_add] at hbound
  rw [integral_add hpair hpairSwap, hswap,
    integral_mul_composed_swap K J hK hJ hKB hJB hsym] at hbound
  have hsq : (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) ≤
      ∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ :=
    integral_mono_ae hKl.integrable_sq (hKl.integrable (by norm_num))
      (Eventually.of_forall (fun p => by nlinarith [(hK01 p.1 p.2).1, (hK01 p.1 p.2).2]))
  nlinarith [mul_le_mul_of_nonneg_left hsq hg]
theorem copy_row_trace_bound [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K J : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (hK01 : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1)
    (hJB : ∀ x y, ‖J x y‖ ≤ 1) (hsym : ∀ x y, K x y = K y x)
    (a g : ℝ) (hg : 0 ≤ g) (hag : 0 ≤ a + g)
    (hpositive : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)
    (horthogonal : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0)
    (hrow : ∀ᵐ p ∂μ.prod μ, a * (K p.1 p.2) ^ 2 + g * K p.1 p.2 ≤
      K p.1 p.2 * (composedKernel (μ := μ) J K p.1 p.2 +
        composedKernel (μ := μ) J K p.2 p.1)) :
    (a + g) ^ 2 ≤ 2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ) := by
  have hKB : ∀ x y, ‖K x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hK01 x y).1]
    exact (hK01 x y).2
  have hcopy := integrated_copy_row_bound K J hK hJ hK01 hJB hsym a g hg hrow
  have hsharp := orthogonal_composed_pairing_sq_le K J hK hJ 1 1 zero_le_one hKB hJB
    (Eventually.of_forall (fun p => hsym p.1 p.2)) hpositive horthogonal
  have hleft : 0 ≤ (a + g) * (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) :=
    mul_nonneg hag hpositive.le
  have hsquare := (sq_le_sq₀ hleft (hleft.trans hcopy)).mpr hcopy
  by_contra h
  have hdiff := mul_pos (sub_pos.mpr (lt_of_not_ge h)) (sq_pos_of_pos hpositive)
  nlinarith
end Erdos1017.KernelOperator
end
end
-- UniversalCopyBody
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def positiveBody (Y : Ω → Ω → ℝ) (I : Set Ω) (x y : Ω) : ℝ :=
  if x ∉ I ∧ y ∉ I then max (Y x y) 0 else 0
def missingBody (A : Ω → Ω → Bool) (I : Set Ω) (x y : Ω) : ℝ :=
  if x ∉ I ∧ y ∉ I ∧ A x y = false then 1 else 0
theorem measurable_positiveBody (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (I : Set Ω) (hI : MeasurableSet I) :
    Measurable (Function.uncurry (positiveBody Y I)) :=
  Measurable.ite ((hI.compl.preimage measurable_fst).inter
    (hI.compl.preimage measurable_snd)) (hY.max measurable_const) measurable_const
theorem measurable_missingBody (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (I : Set Ω) (hI : MeasurableSet I) :
    Measurable (Function.uncurry (missingBody A I)) :=
  Measurable.ite ((hI.compl.preimage measurable_fst).inter
    ((hI.compl.preimage measurable_snd).inter (hA (measurableSet_singleton false))))
    measurable_const measurable_const
omit [MeasurableSpace Ω] in
theorem positiveBody_mem (Y : Ω → Ω → ℝ) (I : Set Ω)
    (hY : ∀ x y, Y x y ≤ 1) (x y : Ω) : positiveBody Y I x y ∈ Icc (0 : ℝ) 1 := by
  unfold positiveBody
  split_ifs
  · exact ⟨le_max_right _ _, max_le (hY x y) zero_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩
omit [MeasurableSpace Ω] in
theorem positiveBody_symm (Y : Ω → Ω → ℝ) (I : Set Ω)
    (hsym : ∀ x y, Y x y = Y y x) (x y : Ω) :
    positiveBody Y I x y = positiveBody Y I y x := by
  simp only [positiveBody, hsym x y, and_comm]
omit [MeasurableSpace Ω] in
theorem missingBody_mem (A : Ω → Ω → Bool) (I : Set Ω) (x y : Ω) :
    missingBody A I x y ∈ Icc (0 : ℝ) 1 := by
  unfold missingBody
  split_ifs <;> constructor <;> norm_num
omit [MeasurableSpace Ω] in
theorem missingBody_positiveBody_mul (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I : Set Ω)
    (hzero : ∀ x y, A x y = false → Y x y = 0) (x y : Ω) :
    missingBody A I x y * positiveBody Y I x y = 0 := by
  by_cases h : x ∉ I ∧ y ∉ I ∧ A x y = false
  · simp [missingBody, positiveBody, h.1, h.2.1, h.2.2, hzero x y h.2.2]
  · simp [missingBody, h]
theorem missing_integral_le_body_composed (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (I : Set Ω) (hI : MeasurableSet I)
    (hYB : ∀ x y, ‖Y x y‖ ≤ 3) (hY1 : ∀ x y, Y x y ≤ 1)
    (hsym : ∀ x y, Y x y = Y y x) (x y : Ω) (hx : x ∉ I) (hy : y ∉ I)
    (huniversal : ∀ᵐ z ∂μ, z ∈ I → A x z = true) :
    (∫ z in missingSection A x, Y y z ∂μ) ≤
      KernelOperator.composedKernel (μ := μ) (missingBody A I) (positiveBody Y I) x y := by
  have hms := measurableSet_missingSection A hA x
  have hiY : Integrable (Y y) μ := Integrable.of_bound
    (hY.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 3
    (Eventually.of_forall (hYB y))
  have hiP : Integrable (fun z => missingBody A I x z * positiveBody Y I z y) μ :=
    Integrable.of_bound
      (((measurable_missingBody A hA I hI).comp
        (measurable_const.prodMk measurable_id)).mul
        ((measurable_positiveBody Y hY I hI).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
      (Eventually.of_forall (fun z => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (missingBody_mem A I x z).1,
          abs_of_nonneg (positiveBody_mem Y I hY1 z y).1]
        exact (mul_le_mul (missingBody_mem A I x z).2 (positiveBody_mem Y I hY1 z y).2
          (positiveBody_mem Y I hY1 z y).1 zero_le_one).trans_eq (mul_one 1)))
  rw [← integral_indicator hms]
  apply integral_mono_ae (hiY.indicator hms) hiP
  filter_upwards [huniversal] with z hz
  by_cases ha : A x z = false
  · have hzI : z ∉ I := fun hi => by simpa [ha] using hz hi
    simp [missingSection, missingBody, positiveBody, hx, hzI, hy, ha, hsym z y]
  · simp [missingSection, missingBody, ha]
theorem missingBody_square_integral (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (I : Set Ω) (hI : MeasurableSet I)
    (huniversal : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → (A p.1 p.2 = true ↔ p.2 ∉ I))
    (hsym : ∀ x y, A x y = A y x) :
    (∫ p : Ω × Ω, (missingBody A I p.1 p.2) ^ 2 ∂μ.prod μ) =
      1 - (∫ p : Ω × Ω, (if A p.1 p.2 = true then (1 : ℝ) else 0) ∂μ.prod μ) -
        (μ.real I) ^ 2 := by
  have hrev := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    huniversal
  have he : ∀ᵐ p ∂μ.prod μ, (missingBody A I p.1 p.2) ^ 2 =
      1 - (if A p.1 p.2 = true then (1 : ℝ) else 0) -
        I.indicator (fun _ => (1 : ℝ)) p.1 * I.indicator (fun _ => (1 : ℝ)) p.2 := by
    filter_upwards [huniversal, hrev] with p hp hr
    change (p.2 ∈ I → (A p.2 p.1 = true ↔ p.1 ∉ I)) at hr
    rw [← hsym p.1 p.2] at hr
    by_cases hx : p.1 ∈ I <;> by_cases hy : p.2 ∈ I <;>
      cases ha : A p.1 p.2 <;> simp_all [missingBody]
  have hiA : Integrable (fun p : Ω × Ω => if A p.1 p.2 = true then (1 : ℝ) else 0)
      (μ.prod μ) := Integrable.of_bound
    (Measurable.ite (hA (measurableSet_singleton true)) measurable_const
      measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall (fun p => by split_ifs <;> norm_num))
  have hiI : Integrable (I.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hI
  have hiII : Integrable (fun p : Ω × Ω => I.indicator (fun _ => (1 : ℝ)) p.1 *
      I.indicator (fun _ => (1 : ℝ)) p.2) (μ.prod μ) := hiI.mul_prod hiI
  have hi1 : Integrable (fun p : Ω × Ω => 1 -
      (if A p.1 p.2 = true then (1 : ℝ) else 0)) (μ.prod μ) :=
    (integrable_const 1).sub hiA
  rw [integral_congr_ae he, integral_sub hi1 hiII,
    integral_sub (integrable_const 1) hiA, integral_const, probReal_univ, smul_eq_mul,
    mul_one, integral_prod_mul, integral_indicator hI, setIntegral_const]
  simp only [smul_eq_mul, mul_one, pow_two]
end Erdos1017.IndependentAtomCopy
end
end
-- SelectedBodyEnergy
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem bodyPositiveEnergy_nonnegative (W : Model Ω μ) (I : Set Ω) :
    0 ≤ PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W)) I :=
  integral_nonneg (fun p => sq_nonneg (max (chargeKernel W p.1 p.2) 0))
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.bodyPositiveEnergy_eq_physicalBody
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (I : Set Ω) (hI : MeasurableSet I) :
    PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W)) I =
      ∫ p : Ω × Ω,
        (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m) I p.1 p.2) ^ 2
          ∂μ.prod μ := by
  have hcharge := PhysicalRepresentative.charge_ae_eq W m
    (hW.strict_gap_structure hd hgap).strict_support
  rw [PhysicalPrimal.bodyPositiveEnergy, ← integral_indicator (hI.compl.prod hI.compl)]
  apply integral_congr_ae
  filter_upwards [hcharge] with p hp
  by_cases h : p.1 ∉ I ∧ p.2 ∉ I
  · simp [IndependentAtomCopy.positiveBody, Function.uncurry, h, hp]
  · simp [IndependentAtomCopy.positiveBody, h]
end Erdos1017.CappedModel
end
end
-- SourceRestrictedReverseFlow
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
omit [MeasurableSpace Ω] in
def sourceSlice (T : Set Ω) (q : Ω × Ω → ℝ) (p : Ω × Ω) : ℝ :=
  if p.2 ∈ T then q p else 0
omit [IsFiniteMeasure μ] in
theorem integrable_sourceSlice {q : Ω × Ω → ℝ} (hq : Integrable q (μ.prod μ))
    {T : Set Ω} (hT : MeasurableSet T) : Integrable (sourceSlice T q) (μ.prod μ) :=
  hq.indicator (hT.preimage measurable_snd)
omit [MeasurableSpace Ω] in
theorem sourceSlice_ne_zero {q : Ω × Ω → ℝ} {T : Set Ω} {p : Ω × Ω}
    (hp : sourceSlice T q p ≠ 0) : q p ≠ 0 ∧ p.2 ∈ T := by
  by_cases h : p.2 ∈ T
  · exact ⟨by simpa only [sourceSlice, ite_eq_left h] using hp, h⟩
  · simp only [sourceSlice, ite_eq_right h, ne_eq, not_true_eq_false] at hp
omit [IsFiniteMeasure μ] in
theorem nonnegative_sourceSlice {q : Ω × Ω → ℝ} (hq : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (T : Set Ω) : ∀ᵐ p ∂μ.prod μ, 0 ≤ sourceSlice T q p := by
  filter_upwards [hq] with p hp
  by_cases h : p.2 ∈ T
  · simpa only [sourceSlice, ite_eq_left h] using hp
  · simp only [sourceSlice, ite_eq_right h, le_refl]
omit [IsFiniteMeasure μ] in
theorem supply_sourceSlice (T : Set Ω) (q : Ω × Ω → ℝ) :
    supply μ (sourceSlice T q) = T.indicator (supply μ q) := by
  funext y
  by_cases h : y ∈ T
  · simp only [supply, sourceSlice, ite_eq_left h, indicator_of_mem h]
  · simp only [supply, sourceSlice, ite_eq_right h, indicator_of_notMem h, integral_zero]
theorem integral_sourceSlice {q : Ω × Ω → ℝ} (hq : Integrable q (μ.prod μ))
    {T : Set Ω} (hT : MeasurableSet T) :
    (∫ p, sourceSlice T q p ∂μ.prod μ) = ∫ x in T, supply μ q x ∂μ := by
  rw [← (integral_marginals (integrable_sourceSlice hq hT)).2,
    supply_sourceSlice, integral_indicator hT]
omit [MeasurableSpace Ω] in
theorem sourceSlice_add_compl (T : Set Ω) (q : Ω × Ω → ℝ) :
    sourceSlice T q + sourceSlice Tᶜ q = q := by
  funext p
  by_cases h : p.2 ∈ T <;> simp [sourceSlice, h]
theorem receipt_sourceSlice_add_compl {q : Ω × Ω → ℝ}
    (hq : Integrable q (μ.prod μ)) {T : Set Ω} (hT : MeasurableSet T) :
    receipt μ q =ᵐ[μ] receipt μ (sourceSlice T q) + receipt μ (sourceSlice Tᶜ q) := by
  filter_upwards [(integrable_sourceSlice hq hT).prod_right_ae,
    (integrable_sourceSlice hq hT.compl).prod_right_ae] with x hx hy
  conv_lhs => rw [← sourceSlice_add_compl T q]
  exact integral_add hx hy
theorem direction_sourceSlice_add_compl {q : Ω × Ω → ℝ}
    (hq : Integrable q (μ.prod μ)) {T : Set Ω} (hT : MeasurableSet T) :
    direction μ q =ᵐ[μ] direction μ (sourceSlice T q) + direction μ (sourceSlice Tᶜ q) := by
  have h := direction_add (integrable_sourceSlice hq hT) (integrable_sourceSlice hq hT.compl)
  rwa [sourceSlice_add_compl] at h
theorem direction_eq_zero_of_ae_zero {q : Ω × Ω → ℝ} (hq : q =ᵐ[μ.prod μ] 0) :
    direction μ q =ᵐ[μ] 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod hq,
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hq)]
    with x hx hy
  change ∀ᵐ y ∂μ, q (y, x) = 0 at hy
  change (∫ y, q (x, y) ∂μ) - (∫ y, q (y, x) ∂μ) = 0
  rw [integral_eq_zero_of_ae hx, integral_eq_zero_of_ae hy, sub_self]
end Erdos1017.MissingFlow
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullReverseFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem sourceSlice_supply (hq : S.IsFullReverseFlow q) {T : Set Ω}
    (hTH : T ⊆ S.H) :
    MissingFlow.supply μ (MissingFlow.sourceSlice T q) =ᵐ[μ] T.indicator (fun _ => 1) := by
  rw [MissingFlow.supply_sourceSlice]
  filter_upwards [hq.supply] with x hx
  by_cases h : x ∈ T
  · rw [indicator_of_mem h, hx, indicator_of_mem (hTH h), indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h]
theorem sourceSlice_supply_le_one (hq : S.IsFullReverseFlow q) {T : Set Ω}
    (hTH : T ⊆ S.H) :
    ∀ᵐ x ∂μ, MissingFlow.supply μ (MissingFlow.sourceSlice T q) x ≤ 1 := by
  filter_upwards [hq.sourceSlice_supply hTH] with x hx
  rw [hx]
  by_cases h : x ∈ T
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; exact zero_le_one
theorem sourceSlice_integral (hq : S.IsFullReverseFlow q) {T : Set Ω}
    (hT : MeasurableSet T) (hTH : T ⊆ S.H) :
    (∫ p, MissingFlow.sourceSlice T q p ∂μ.prod μ) = μ.real T := by
  rw [← (MissingFlow.integral_marginals (MissingFlow.integrable_sourceSlice hq.integrable hT)).2,
    integral_congr_ae (hq.sourceSlice_supply hTH), integral_indicator hT,
    setIntegral_const, smul_eq_mul, mul_one]
theorem sourceSlice_compl_supply (hq : S.IsFullReverseFlow q) (T : Set Ω) :
    MissingFlow.supply μ (MissingFlow.sourceSlice Tᶜ q) =ᵐ[μ]
      (S.H \ T).indicator (fun _ => 1) := by
  rw [MissingFlow.supply_sourceSlice]
  filter_upwards [hq.supply] with x hx
  by_cases hT : x ∈ T <;> by_cases hH : x ∈ S.H <;> simp [hx, hT, hH]
theorem sourceSlice_compl_integral (hq : S.IsFullReverseFlow q) {T : Set Ω}
    (hT : MeasurableSet T) :
    (∫ p, MissingFlow.sourceSlice Tᶜ q p ∂μ.prod μ) = μ.real (S.H \ T) := by
  rw [← (MissingFlow.integral_marginals
    (MissingFlow.integrable_sourceSlice hq.integrable hT.compl)).2,
    integral_congr_ae (hq.sourceSlice_compl_supply T),
    integral_indicator (S.hpartition.1.diff hT), setIntegral_const, smul_eq_mul, mul_one]
theorem sourceSlice_support (hq : S.IsFullReverseFlow q) (T : Set Ω) :
    ∀ᵐ p ∂μ.prod μ, MissingFlow.sourceSlice T q p ≠ 0 →
      p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.L ∧ p.2 ∈ S.H ∩ T := by
  filter_upwards [hq.support] with p hp hne
  obtain ⟨hne, hT⟩ := MissingFlow.sourceSlice_ne_zero hne
  obtain ⟨hZ, hL, hH⟩ := hp hne
  exact ⟨hZ, hL, hH, hT⟩
theorem sourceSlice_oriented_support (hq : S.IsFullReverseFlow q) (T : Set Ω) :
    ∀ᵐ p ∂μ.prod μ, MissingFlow.sourceSlice T q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
  filter_upwards [hq.oriented_support] with p hp hne
  exact hp (MissingFlow.sourceSlice_ne_zero hne).1
theorem sourceSlice_receipt_zero_off_low (hq : S.IsFullReverseFlow q) (T : Set Ω) :
    ∀ᵐ x ∂μ, x ∉ S.L → MissingFlow.receipt μ (MissingFlow.sourceSlice T q) x = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod (hq.sourceSlice_support T)] with x hx hnot
  apply integral_eq_zero_of_ae
  filter_upwards [hx] with y hy
  by_contra hne
  exact hnot (hy hne).2.1
theorem sourceSlice_endpoint_removes_source (hq : S.IsFullReverseFlow q) {T : Set Ω}
    (hTH : T ⊆ S.H) :
    ∀ᵐ x ∂μ, x ∈ T → 1 + MissingFlow.direction μ (MissingFlow.sourceSlice T q) x = 0 := by
  filter_upwards [hq.sourceSlice_supply hTH, hq.sourceSlice_receipt_zero_off_low T]
    with x hs hr hx
  have hxL : x ∉ S.L := fun h => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 (hTH hx) h
  change 1 + (MissingFlow.receipt μ (MissingFlow.sourceSlice T q) x -
    MissingFlow.supply μ (MissingFlow.sourceSlice T q) x) = 0
  rw [hr hxL, hs, indicator_of_mem hx]
  ring
def sourceSliceEndpoint (hq : S.IsFullReverseFlow q) {T : Set Ω}
    (hT : MeasurableSet T) (hTH : T ⊆ S.H) :
    Model Ω (missingFlowEndpointLaw μ (MissingFlow.sourceSlice T q)) :=
  missingFlowEndpoint W _ (MissingFlow.integrable_sourceSlice hq.integrable hT)
    (MissingFlow.nonnegative_sourceSlice hq.nonnegative T) (hq.sourceSlice_supply_le_one hTH)
theorem sourceSliceEndpoint_probability (hq : S.IsFullReverseFlow q) {T : Set Ω}
    (hT : MeasurableSet T) (hTH : T ⊆ S.H) :
    IsProbabilityMeasure (missingFlowEndpointLaw μ (MissingFlow.sourceSlice T q)) :=
  missingFlowEndpoint_probability _ (MissingFlow.integrable_sourceSlice hq.integrable hT)
    (MissingFlow.nonnegative_sourceSlice hq.nonnegative T) (hq.sourceSlice_supply_le_one hTH)
theorem sourceSliceEndpoint_fullFeasible (hq : S.IsFullReverseFlow q) {T : Set Ω}
    (hT : MeasurableSet T) (hTH : T ⊆ S.H) (hW : FullFeasible W) :
    FullFeasible (hq.sourceSliceEndpoint hT hTH) :=
  fullFeasible_missingFlowEndpoint W hW _ (MissingFlow.integrable_sourceSlice hq.integrable hT)
    (MissingFlow.nonnegative_sourceSlice hq.nonnegative T) (hq.sourceSlice_supply_le_one hTH)
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullReverseFlow
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.reverse_missing_flow_pairing_nonnegative
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q r : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ)) (hr : Integrable r (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hr0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ r p)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2)
    (hrs : ∀ᵐ p ∂μ.prod μ, r p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2) :
    0 ≤ KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ q) (MissingFlow.direction μ r) := by
  have reverse (f : Ω × Ω → ℝ)
      (hf : ∀ᵐ p ∂μ.prod μ, f p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
          adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2) :
      ∀ᵐ p ∂μ.prod μ, MissingFlow.swapDensity f p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
        0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
          adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf,
      shiftedMoment_symm W m] with p hp hs hne
    have h := hp hne
    exact ⟨hs.symm.trans h.1, sub_pos.mpr h.2⟩
  have h := hW.missing_flow_pairing_nonnegative hd hgap
    (MissingFlow.swapDensity q) (MissingFlow.swapDensity r)
    (MissingFlow.integrable_swapDensity hq) (MissingFlow.integrable_swapDensity hr)
    (MissingFlow.nonnegative_swapDensity hq0) (MissingFlow.nonnegative_swapDensity hr0)
    (reverse q hqs) (reverse r hrs)
  have heq : KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ (MissingFlow.swapDensity q))
      (MissingFlow.direction μ (MissingFlow.swapDensity r)) =
      KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ q) (MissingFlow.direction μ r) := by
    rw [MissingFlow.direction_swapDensity, MissingFlow.direction_swapDensity]
    apply integral_congr_ae
    exact Eventually.of_forall (fun _ => by dsimp only; ring)
  rwa [heq] at h
namespace SelectedHighLowStructure.IsFullReverseFlow
variable {d c m : ℝ} {W : Model Ω μ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem sourceSliceEndpoint_density_le (hq : S.IsFullReverseFlow q)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) {T : Set Ω} (hT : MeasurableSet T) (hTH : T ⊆ S.H) :
    density (hq.sourceSliceEndpoint hT hTH) ≤ d := by
  have hi := MissingFlow.integrable_sourceSlice hq.integrable hT
  have hn := MissingFlow.nonnegative_sourceSlice hq.nonnegative T
  by_cases hpos : 0 < ∫ p, MissingFlow.sourceSlice T q p ∂μ.prod μ
  · exact hW.reverse_missing_flow_endpoint_density_le hd hgap _ hi hn hpos
      (hq.sourceSlice_supply_le_one hTH) (hq.sourceSlice_oriented_support T)
  · have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
      (le_antisymm (le_of_not_gt hpos) (integral_nonneg_of_ae hn))
    have hv := MissingFlow.direction_eq_zero_of_ae_zero hz
    have hlin : (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x *
        MissingFlow.direction μ (MissingFlow.sourceSlice T q) x ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hv] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    have henergy : KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W)
        (MissingFlow.direction μ (MissingFlow.sourceSlice T q)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv] with p hp
      change adjacencyKernel W p.1 p.2 * MissingFlow.direction μ (MissingFlow.sourceSlice T q) p.2 *
        MissingFlow.direction μ (MissingFlow.sourceSlice T q) p.1 = 0
      rw [hp, Pi.zero_apply, mul_zero]
    change density (integrableTilt W _ (MissingFlow.integrable_direction hi)
      (MissingFlow.integral_direction hi) (MissingFlow.direction_ge_neg_one hn
        (hq.sourceSlice_supply_le_one hTH)) 1 ⟨by norm_num, le_rfl⟩) ≤ d
    have heq := density_integrableTilt W (MissingFlow.direction μ (MissingFlow.sourceSlice T q))
      (MissingFlow.integrable_direction hi) (MissingFlow.integral_direction hi)
      (MissingFlow.direction_ge_neg_one hn (hq.sourceSlice_supply_le_one hTH)) 1 ⟨by norm_num, le_rfl⟩
    rw [heq, hW.density_eq, hlin, henergy]
    simp only [mul_zero, add_zero, zero_div, le_refl]
theorem sourceSlice_energy_nonnegative (hq : S.IsFullReverseFlow q)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) {T : Set Ω} (hT : MeasurableSet T) :
    0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ (MissingFlow.sourceSlice T q)) :=
  hW.reverse_missing_flow_energy_nonnegative hd hgap _
    (MissingFlow.integrable_sourceSlice hq.integrable hT)
    (MissingFlow.nonnegative_sourceSlice hq.nonnegative T) (hq.sourceSlice_oriented_support T)
theorem sourceSlice_pairing_nonnegative (hq : S.IsFullReverseFlow q)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) {T : Set Ω} (hT : MeasurableSet T) :
    0 ≤ KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ (MissingFlow.sourceSlice T q))
      (MissingFlow.direction μ (MissingFlow.sourceSlice Tᶜ q)) :=
  hW.reverse_missing_flow_pairing_nonnegative hd hgap _ _
    (MissingFlow.integrable_sourceSlice hq.integrable hT)
    (MissingFlow.integrable_sourceSlice hq.integrable hT.compl)
    (MissingFlow.nonnegative_sourceSlice hq.nonnegative T)
    (MissingFlow.nonnegative_sourceSlice hq.nonnegative Tᶜ)
    (hq.sourceSlice_oriented_support T) (hq.sourceSlice_oriented_support Tᶜ)
theorem sourceSlice_energy_add_le (hq : S.IsFullReverseFlow q)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) {T : Set Ω} (hT : MeasurableSet T) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice T q)) +
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice Tᶜ q)) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) := by
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hexpand := KernelOperator.kernelEnergy_sub_mul (shiftedKernel W m)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hsym
    (MissingFlow.direction μ (MissingFlow.sourceSlice T q))
    (MissingFlow.direction μ (MissingFlow.sourceSlice Tᶜ q))
    (MissingFlow.integrable_direction (MissingFlow.integrable_sourceSlice hq.integrable hT))
    (MissingFlow.integrable_direction (MissingFlow.integrable_sourceSlice hq.integrable hT.compl)) (-1)
  have heq : KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) =
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (fun x => MissingFlow.direction μ (MissingFlow.sourceSlice T q) x -
          -1 * MissingFlow.direction μ (MissingFlow.sourceSlice Tᶜ q) x) := by
    apply integral_congr_ae
    have ha := MissingFlow.direction_sourceSlice_add_compl hq.integrable hT
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
      Measure.quasiMeasurePreserving_snd.ae ha] with p hp hr
    dsimp only [Pi.add_apply] at hp hr
    rw [hp, hr]
    ring
  rw [heq, hexpand]
  have hcross := hq.sourceSlice_pairing_nonnegative hW hd hgap hT
  nlinarith
end SelectedHighLowStructure.IsFullReverseFlow
end Erdos1017.CappedModel
end
end
-- OneCenterSourceCredit
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.MissingFlow.OneCenter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def sourceDensity (μ : Measure Ω) (I C : Set Ω) (p : Ω × Ω) : ℝ :=
  AtomicAssignment.recipientDensity μ I p.1 * C.indicator (fun _ => 1) p.2
def sourceDirection (μ : Measure Ω) (I C : Set Ω) (x : Ω) : ℝ :=
  μ.real C * AtomicAssignment.recipientDensity μ I x - C.indicator (fun _ => 1) x
theorem integrable_recipientDensity {I : Set Ω} (hI : MeasurableSet I) :
    Integrable (AtomicAssignment.recipientDensity μ I) μ :=
  (integrable_const _).indicator hI
omit [IsProbabilityMeasure μ] in
theorem integral_recipientDensity {I : Set Ω} (hI : MeasurableSet I) (hIpos : 0 < μ.real I) :
    (∫ x, AtomicAssignment.recipientDensity μ I x ∂μ) = 1 := by
  rw [AtomicAssignment.recipientDensity, integral_indicator hI, setIntegral_const]
  exact mul_inv_cancel₀ hIpos.ne'
theorem integrable_sourceDensity {I C : Set Ω} (hI : MeasurableSet I) (hC : MeasurableSet C) :
    Integrable (sourceDensity μ I C) (μ.prod μ) :=
  (integrable_recipientDensity hI).mul_prod ((integrable_const (1 : ℝ)).indicator hC)
omit [IsProbabilityMeasure μ] in
theorem direction_sourceDensity {I C : Set Ω} (hI : MeasurableSet I)
    (hIpos : 0 < μ.real I) (hC : MeasurableSet C) :
    direction μ (sourceDensity μ I C) = sourceDirection μ I C := by
  funext x
  change (∫ y, AtomicAssignment.recipientDensity μ I x * C.indicator (fun _ => 1) y ∂μ) -
    (∫ y, AtomicAssignment.recipientDensity μ I y * C.indicator (fun _ => 1) x ∂μ) = _
  rw [integral_const_mul, integral_mul_const, integral_recipientDensity hI hIpos,
    integral_indicator hC, setIntegral_const]
  change _ = μ.real C * AtomicAssignment.recipientDensity μ I x - C.indicator (fun _ => 1) x
  simp only [smul_eq_mul, mul_one, one_mul]
  ring
theorem integrable_sourceDirection {I C : Set Ω} (hI : MeasurableSet I) (hC : MeasurableSet C) :
    Integrable (sourceDirection μ I C) μ :=
  ((integrable_recipientDensity hI).const_mul _).sub ((integrable_const (1 : ℝ)).indicator hC)
theorem pairing_eq_const_of_supported (K : Ω → Ω → ℝ) (f g : Ω → ℝ)
    (A B : Set Ω) (k : ℝ)
    (hf : ∀ᵐ x ∂μ, x ∉ A → f x = 0) (hg : ∀ᵐ x ∂μ, x ∉ B → g x = 0)
    (hblock : ∀ᵐ p ∂μ.prod μ, p.1 ∈ B → p.2 ∈ A → K p.1 p.2 = k) :
    KernelOperator.kernelPairing (μ := μ) K f g = k * (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have heq : (fun p : Ω × Ω => K p.1 p.2 * f p.2 * g p.1) =ᵐ[μ.prod μ]
      fun p => k * (g p.1 * f p.2) := by
    filter_upwards [hblock, Measure.quasiMeasurePreserving_snd.ae hf,
      Measure.quasiMeasurePreserving_fst.ae hg] with p hp hf hg
    by_cases ha : p.2 ∈ A
    · by_cases hb : p.1 ∈ B
      · rw [hp hb ha]; ring
      · rw [hg hb]; ring
    · rw [hf ha]; ring
  rw [KernelOperator.kernelPairing, integral_congr_ae heq, integral_const_mul, integral_prod_mul]
  ring
omit [IsProbabilityMeasure μ] in
theorem energy_indicator (K : Ω → Ω → ℝ) {C : Set Ω} (hC : MeasurableSet C) :
    KernelOperator.kernelEnergy (μ := μ) K (C.indicator (fun _ => 1)) =
      ∫ p in C ×ˢ C, K p.1 p.2 ∂μ.prod μ := by
  have heq : (fun p : Ω × Ω => K p.1 p.2 * C.indicator (fun _ => 1) p.2 *
      C.indicator (fun _ => 1) p.1) = (C ×ˢ C).indicator (fun p => K p.1 p.2) := by
    funext p
    by_cases hx : p.1 ∈ C <;> by_cases hy : p.2 ∈ C <;> simp [hx, hy]
  rw [KernelOperator.kernelEnergy, heq, integral_indicator (hC.prod hC)]
theorem energy_sourceDirection (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    {I C : Set Ω} (hI : MeasurableSet I) (hC : MeasurableSet C)
    (hII : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → K p.1 p.2 = 0)
    (hIC : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ C → K p.1 p.2 = 0) :
    KernelOperator.kernelEnergy (μ := μ) K (sourceDirection μ I C) =
      ∫ p in C ×ˢ C, K p.1 p.2 ∂μ.prod μ := by
  have hs : ∀ᵐ x ∂μ, x ∉ I → AtomicAssignment.recipientDensity μ I x = 0 :=
    Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)
  have hc : ∀ᵐ x ∂μ, x ∉ C → C.indicator (fun _ => (1 : ℝ)) x = 0 :=
    Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)
  have hzero := pairing_eq_const_of_supported K
    (AtomicAssignment.recipientDensity μ I) (AtomicAssignment.recipientDensity μ I) I I 0 hs hs hII
  have hcross := pairing_eq_const_of_supported K (C.indicator (fun _ => (1 : ℝ)))
    (AtomicAssignment.recipientDensity μ I) C I 0 hc hs hIC
  have hexpand := KernelOperator.kernelEnergy_sub_mul K hK hB hsym
    (C.indicator (fun _ => (1 : ℝ))) (AtomicAssignment.recipientDensity μ I)
    ((integrable_const (1 : ℝ)).indicator hC) (integrable_recipientDensity hI) (μ.real C)
  have heq : KernelOperator.kernelEnergy (μ := μ) K (sourceDirection μ I C) =
      KernelOperator.kernelEnergy (μ := μ) K
        (fun x => C.indicator (fun _ => 1) x - μ.real C * AtomicAssignment.recipientDensity μ I x) := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun _ => by dsimp only [sourceDirection]; ring)
  change KernelOperator.kernelEnergy (μ := μ) K (AtomicAssignment.recipientDensity μ I) = _ at hzero
  rw [heq, hexpand, hzero, hcross, energy_indicator K hC]
  ring
structure RetainedSourceGeometry (G : Ω → Ω → ℝ) (I C O : Set Ω) (w : Ω → ℝ) : Prop where
  measurable_I : MeasurableSet I
  measurable_C : MeasurableSet C
  measurable_O : MeasurableSet O
  positive_I : 0 < μ.real I
  disjoint_IC : Disjoint I C
  disjoint_IO : Disjoint I O
  disjoint_CO : Disjoint C O
  integrable_weight : Integrable w μ
  weight_I : ∀ᵐ x ∂μ, x ∈ I → w x = 1
  weight_C : ∀ᵐ x ∂μ, x ∈ C → w x = 1
  weight_off : ∀ᵐ x ∂μ, x ∉ I ∪ C ∪ O → w x = 0
  zero_II : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → G p.1 p.2 = 0
  zero_IC : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ C → G p.1 p.2 = 0
  joined_IO : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ O → G p.1 p.2 = 1
  joined_CO : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ O → G p.1 p.2 = 1
omit [IsProbabilityMeasure μ] in
theorem RetainedSourceGeometry.weight_decomposition {G : Ω → Ω → ℝ}
    {I C O : Set Ω} {w : Ω → ℝ} (h : RetainedSourceGeometry (μ := μ) G I C O w) :
    w =ᵐ[μ] fun x => I.indicator (fun _ => 1) x + C.indicator (fun _ => 1) x + O.indicator w x := by
  filter_upwards [h.weight_I, h.weight_C, h.weight_off] with x hi hc ho
  by_cases hxI : x ∈ I
  · have hxC : x ∉ C := fun hc => disjoint_left.mp h.disjoint_IC hxI hc
    have hxO : x ∉ O := fun ho => disjoint_left.mp h.disjoint_IO hxI ho
    simp only [indicator_of_mem hxI, indicator_of_notMem hxC, indicator_of_notMem hxO, add_zero, hi hxI]
  · by_cases hxC : x ∈ C
    · have hxO : x ∉ O := fun ho => disjoint_left.mp h.disjoint_CO hxC ho
      simp only [indicator_of_notMem hxI, indicator_of_mem hxC, indicator_of_notMem hxO,
        zero_add, add_zero, hc hxC]
    · by_cases hxO : x ∈ O
      · simp only [indicator_of_notMem hxI, indicator_of_notMem hxC, indicator_of_mem hxO,
          zero_add]
      · simp only [indicator_of_notMem hxI, indicator_of_notMem hxC, indicator_of_notMem hxO,
          zero_add, ho (by simpa only [mem_union, not_or] using ⟨⟨hxI, hxC⟩, hxO⟩)]
private theorem pairing_add_left (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B) (f g u : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hu : Integrable u μ) :
    KernelOperator.kernelPairing (μ := μ) K (fun x => f x + g x) u =
      KernelOperator.kernelPairing (μ := μ) K f u + KernelOperator.kernelPairing (μ := μ) K g u := by
  have heq : (fun p : Ω × Ω => K p.1 p.2 * (f p.2 + g p.2) * u p.1) =
      (fun p => K p.1 p.2 * f p.2 * u p.1 + K p.1 p.2 * g p.2 * u p.1) := by
    funext p; ring
  rw [KernelOperator.kernelPairing, heq,
    integral_add (KernelOperator.integrable_kernel_bilinear hK hB hf hu)
      (KernelOperator.integrable_kernel_bilinear hK hB hg hu)]
  rfl
private theorem pairing_sub_right (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B) (f g u : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hu : Integrable u μ) (a : ℝ) :
    KernelOperator.kernelPairing (μ := μ) K f (fun x => a * g x - u x) =
      a * KernelOperator.kernelPairing (μ := μ) K f g - KernelOperator.kernelPairing (μ := μ) K f u := by
  have heq : (fun p : Ω × Ω => K p.1 p.2 * f p.2 * (a * g p.1 - u p.1)) =
      (fun p => a * (K p.1 p.2 * f p.2 * g p.1) - K p.1 p.2 * f p.2 * u p.1) := by
    funext p; ring
  rw [KernelOperator.kernelPairing, heq,
    integral_sub ((KernelOperator.integrable_kernel_bilinear hK hB hf hg).const_mul a)
      (KernelOperator.integrable_kernel_bilinear hK hB hf hu), integral_const_mul]
  rfl
theorem RetainedSourceGeometry.pairing_sourceDirection {G : Ω → Ω → ℝ} {B : ℝ}
    {I C O : Set Ω} {w : Ω → ℝ} (h : RetainedSourceGeometry (μ := μ) G I C O w)
    (hG : AEStronglyMeasurable (fun p : Ω × Ω => G p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖G p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = G p.2 p.1) :
    KernelOperator.kernelPairing (μ := μ) G w (sourceDirection μ I C) =
      -(∫ p in C ×ˢ C, G p.1 p.2 ∂μ.prod μ) := by
  let i : Ω → ℝ := I.indicator (fun _ => 1)
  let c : Ω → ℝ := C.indicator (fun _ => 1)
  let o : Ω → ℝ := O.indicator w
  let r := AtomicAssignment.recipientDensity μ I
  have hi : Integrable i μ := (integrable_const (1 : ℝ)).indicator h.measurable_I
  have hc : Integrable c μ := (integrable_const (1 : ℝ)).indicator h.measurable_C
  have ho : Integrable o μ := h.integrable_weight.indicator h.measurable_O
  have hr : Integrable r μ := integrable_recipientDensity h.measurable_I
  have si : ∀ᵐ x ∂μ, x ∉ I → i x = 0 := Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)
  have sc : ∀ᵐ x ∂μ, x ∉ C → c x = 0 := Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)
  have so : ∀ᵐ x ∂μ, x ∉ O → o x = 0 := Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)
  have sr : ∀ᵐ x ∂μ, x ∉ I → r x = 0 := Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)
  have hCI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ I → G p.1 p.2 = 0 := by
    filter_upwards [hsym, Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.zero_IC]
      with p hs hz hx hy
    exact hs.trans (hz hy hx)
  have hir := pairing_eq_const_of_supported G i r I I 0 si sr h.zero_II
  have hcr := pairing_eq_const_of_supported G c r C I 0 sc sr h.zero_IC
  have hor := pairing_eq_const_of_supported G o r O I 1 so sr h.joined_IO
  have hic := pairing_eq_const_of_supported G i c I C 0 si sc hCI
  have hoc := pairing_eq_const_of_supported G o c O C 1 so sc h.joined_CO
  have decomp (f : Ω → ℝ) (hf : Integrable f μ) :
      KernelOperator.kernelPairing (μ := μ) G w f =
        KernelOperator.kernelPairing (μ := μ) G i f +
        KernelOperator.kernelPairing (μ := μ) G c f + KernelOperator.kernelPairing (μ := μ) G o f := by
    have heq : KernelOperator.kernelPairing (μ := μ) G w f =
        KernelOperator.kernelPairing (μ := μ) G (fun x => i x + c x + o x) f := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae h.weight_decomposition] with p hp
      rw [hp]
    rw [heq, pairing_add_left G hG hB (fun x => i x + c x) o f (hi.add hc) ho hf,
      pairing_add_left G hG hB i c f hi hc hf]
  change KernelOperator.kernelPairing (μ := μ) G w (fun x => μ.real C * r x - c x) = _
  rw [pairing_sub_right G hG hB w r c h.integrable_weight hr hc,
    decomp r hr, decomp c hc, hir, hcr, hor, hic, hoc]
  have hrint : (∫ x, r x ∂μ) = 1 := integral_recipientDensity h.measurable_I h.positive_I
  have hcint : (∫ x, c x ∂μ) = μ.real C := by
    rw [show c = C.indicator (fun _ => 1) from rfl, integral_indicator h.measurable_C,
      setIntegral_const, smul_eq_mul, mul_one]
  change μ.real C * _ - _ = _
  rw [hrint, hcint]
  have hcc := energy_indicator (μ := μ) G h.measurable_C
  change KernelOperator.kernelPairing (μ := μ) G c c = _ at hcc
  rw [hcc]
  ring
theorem RetainedSourceGeometry.energy_add_sourceDirection {G : Ω → Ω → ℝ} {B : ℝ}
    {I C O : Set Ω} {w : Ω → ℝ} (h : RetainedSourceGeometry (μ := μ) G I C O w)
    (hG : AEStronglyMeasurable (fun p : Ω × Ω => G p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖G p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = G p.2 p.1) :
    KernelOperator.kernelEnergy (μ := μ) G (fun x => w x + sourceDirection μ I C x) =
      KernelOperator.kernelEnergy (μ := μ) G w - ∫ p in C ×ˢ C, G p.1 p.2 ∂μ.prod μ := by
  have hx := KernelOperator.kernelEnergy_sub_mul G hG hB hsym w (sourceDirection μ I C)
    h.integrable_weight (integrable_sourceDirection h.measurable_I h.measurable_C) (-1)
  have he := energy_sourceDirection G hG hB hsym h.measurable_I h.measurable_C h.zero_II h.zero_IC
  have hp := h.pairing_sourceDirection hG hB hsym
  simp only [neg_mul, one_mul, sub_neg_eq_add, neg_sq, one_pow, he, hp] at hx
  linarith
theorem direction_congr {q r : Ω × Ω → ℝ} (h : q =ᵐ[μ.prod μ] r) :
    direction μ q =ᵐ[μ] direction μ r := by
  filter_upwards [Measure.ae_ae_of_ae_prod h,
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)]
    with x hx hy
  change ∀ᵐ y ∂μ, q (y, x) = r (y, x) at hy
  change (∫ y, q (x, y) ∂μ) - (∫ y, q (y, x) ∂μ) = _
  rw [integral_congr_ae hx, integral_congr_ae hy]
  rfl
theorem direction_sourceSlice {q : Ω × Ω → ℝ} {I C : Set Ω}
    (hI : MeasurableSet I) (hIpos : 0 < μ.real I) (hC : MeasurableSet C)
    (hfactor : sourceSlice C q =ᵐ[μ.prod μ] sourceDensity μ I C) :
    direction μ (sourceSlice C q) =ᵐ[μ] sourceDirection μ I C := by
  have h := direction_congr hfactor
  rwa [direction_sourceDensity hI hIpos hC] at h
theorem energy_sourceSlice (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    {q : Ω × Ω → ℝ} {I C : Set Ω} (hI : MeasurableSet I) (hIpos : 0 < μ.real I)
    (hC : MeasurableSet C) (hfactor : sourceSlice C q =ᵐ[μ.prod μ] sourceDensity μ I C)
    (hII : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → K p.1 p.2 = 0)
    (hIC : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ C → K p.1 p.2 = 0) :
    KernelOperator.kernelEnergy (μ := μ) K (direction μ (sourceSlice C q)) =
      ∫ p in C ×ˢ C, K p.1 p.2 ∂μ.prod μ := by
  rw [← energy_sourceDirection K hK hB hsym hI hC hII hIC]
  apply integral_congr_ae
  have hd := direction_sourceSlice hI hIpos hC hfactor
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd,
    Measure.quasiMeasurePreserving_snd.ae hd] with p hx hy
  rw [hx, hy]
end Erdos1017.MissingFlow.OneCenter
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem missingFlowEndpoint_density_eq_energy (W : Model Ω μ) (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1) :
    density (missingFlowEndpoint W q hq hq0 hsupply) =
      KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W)
        (integrableTiltWeight (MissingFlow.direction μ q) 1) / 2 :=
  density_integrableReweight W _
    (integrableTiltWeight_integrable _ (MissingFlow.integrable_direction hq) 1)
    (integrableTiltWeight_nonnegative _ (MissingFlow.direction_ge_neg_one hq0 hsupply)
      1 ⟨by norm_num, le_rfl⟩)
    (integrableTiltWeight_integral _ (MissingFlow.integrable_direction hq)
      (MissingFlow.integral_direction hq) 1)
theorem missingFlowEndpoint_density_congr (W : Model Ω μ) {q r : Ω × Ω → ℝ}
    (hq : Integrable q (μ.prod μ)) (hr : Integrable r (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hr0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ r p)
    (hqs : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1)
    (hrs : ∀ᵐ x ∂μ, MissingFlow.supply μ r x ≤ 1)
    (hqr : MissingFlow.direction μ q =ᵐ[μ] MissingFlow.direction μ r) :
    density (missingFlowEndpoint W q hq hq0 hqs) = density (missingFlowEndpoint W r hr hr0 hrs) := by
  rw [missingFlowEndpoint_density_eq_energy, missingFlowEndpoint_density_eq_energy]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hqr,
    Measure.quasiMeasurePreserving_snd.ae hqr] with p hx hy
  change adjacencyKernel W p.1 p.2 * (1 + 1 * MissingFlow.direction μ q p.2) *
    (1 + 1 * MissingFlow.direction μ q p.1) = _
  rw [hx, hy]
  rfl
namespace SelectedHighLowStructure.IsFullReverseFlow
variable {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem sourceSlice_compl_eq_high_diff (hq : S.IsFullReverseFlow q) (C : Set Ω) :
    MissingFlow.sourceSlice Cᶜ q =ᵐ[μ.prod μ] MissingFlow.sourceSlice (S.H \ C) q := by
  filter_upwards [hq.support] with p hp
  by_cases hz : q p = 0
  · simp [MissingFlow.sourceSlice, hz]
  · have hH := (hp hz).2.2
    simp [MissingFlow.sourceSlice, hH]
theorem retained_supply_le_one (hq : S.IsFullReverseFlow q) (C : Set Ω) :
    ∀ᵐ x ∂μ, MissingFlow.supply μ (MissingFlow.sourceSlice Cᶜ q) x ≤ 1 := by
  filter_upwards [hq.sourceSlice_compl_supply C] with x hx
  rw [hx]
  by_cases h : x ∈ S.H \ C
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; exact zero_le_one
def retainedEndpoint (hq : S.IsFullReverseFlow q) {C : Set Ω} (hC : MeasurableSet C) :
    Model Ω (missingFlowEndpointLaw μ (MissingFlow.sourceSlice Cᶜ q)) :=
  missingFlowEndpoint W _ (MissingFlow.integrable_sourceSlice hq.integrable hC.compl)
    (MissingFlow.nonnegative_sourceSlice hq.nonnegative Cᶜ) (hq.retained_supply_le_one C)
theorem retainedEndpoint_probability (hq : S.IsFullReverseFlow q) {C : Set Ω}
    (hC : MeasurableSet C) : IsProbabilityMeasure (missingFlowEndpointLaw μ (MissingFlow.sourceSlice Cᶜ q)) :=
  missingFlowEndpoint_probability _ (MissingFlow.integrable_sourceSlice hq.integrable hC.compl)
    (MissingFlow.nonnegative_sourceSlice hq.nonnegative Cᶜ) (hq.retained_supply_le_one C)
theorem retainedEndpoint_fullFeasible (hq : S.IsFullReverseFlow q) {C : Set Ω}
    (hC : MeasurableSet C) (hW : FullFeasible W) : FullFeasible (hq.retainedEndpoint hC) :=
  fullFeasible_missingFlowEndpoint W hW _ (MissingFlow.integrable_sourceSlice hq.integrable hC.compl)
    (MissingFlow.nonnegative_sourceSlice hq.nonnegative Cᶜ) (hq.retained_supply_le_one C)
theorem endpoint_density_eq_retained_sub (hq : S.IsFullReverseFlow q)
    {I C O : Set Ω}
    (hgeom : MissingFlow.OneCenter.RetainedSourceGeometry (μ := μ) (adjacencyKernel W) I C O
      (integrableTiltWeight (MissingFlow.direction μ (MissingFlow.sourceSlice Cᶜ q)) 1))
    (hfactor : MissingFlow.sourceSlice C q =ᵐ[μ.prod μ] MissingFlow.OneCenter.sourceDensity μ I C) :
    density hq.endpoint = density (hq.retainedEndpoint hgeom.measurable_C) -
      (∫ p in C ×ˢ C, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 := by
  have hsource := MissingFlow.OneCenter.direction_sourceSlice hgeom.measurable_I hgeom.positive_I
    hgeom.measurable_C hfactor
  have hd : integrableTiltWeight (MissingFlow.direction μ q) 1 =ᵐ[μ]
      fun x => integrableTiltWeight (MissingFlow.direction μ (MissingFlow.sourceSlice Cᶜ q)) 1 x +
        MissingFlow.OneCenter.sourceDirection μ I C x := by
    filter_upwards [MissingFlow.direction_sourceSlice_add_compl hq.integrable hgeom.measurable_C,
      hsource] with x hx hs
    change 1 + 1 * MissingFlow.direction μ q x = _
    rw [hx]
    dsimp only [Pi.add_apply]
    rw [hs]
    dsimp only [integrableTiltWeight]
    ring
  have heq : KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W)
      (integrableTiltWeight (MissingFlow.direction μ q) 1) =
      KernelOperator.kernelEnergy (μ := μ) (adjacencyKernel W)
        (fun x => integrableTiltWeight (MissingFlow.direction μ (MissingFlow.sourceSlice Cᶜ q)) 1 x +
          MissingFlow.OneCenter.sourceDirection μ I C x) := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd,
      Measure.quasiMeasurePreserving_snd.ae hd] with p hx hy
    rw [hx, hy]
  have he := hgeom.energy_add_sourceDirection (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (adjacencyKernel_symm W)
  change density (missingFlowEndpoint W q hq.integrable hq.nonnegative hq.supply_le_one) = _
  rw [missingFlowEndpoint_density_eq_energy]
  change _ = density (missingFlowEndpoint W _ _ _ _) - _
  rw [missingFlowEndpoint_density_eq_energy, heq, he]
  ring
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem retainedEndpoint_density_le (hq : S.IsFullReverseFlow q) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) {C : Set Ω} (hC : MeasurableSet C) :
    density (hq.retainedEndpoint hC) ≤ d := by
  have hT : MeasurableSet (S.H \ C) := S.hpartition.1.diff hC
  have hTH : S.H \ C ⊆ S.H := sdiff_subset
  have hdir := MissingFlow.OneCenter.direction_congr (hq.sourceSlice_compl_eq_high_diff C)
  have hden := missingFlowEndpoint_density_congr W
    (MissingFlow.integrable_sourceSlice hq.integrable hC.compl)
    (MissingFlow.integrable_sourceSlice hq.integrable hT)
    (MissingFlow.nonnegative_sourceSlice hq.nonnegative Cᶜ)
    (MissingFlow.nonnegative_sourceSlice hq.nonnegative (S.H \ C))
    (hq.retained_supply_le_one C) (hq.sourceSlice_supply_le_one hTH) hdir
  exact hden.trans_le (hq.sourceSliceEndpoint_density_le hW hd hgap hT hTH)
theorem one_center_source_credit (hq : S.IsFullReverseFlow q) {d c t : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hcap : ∀ r : S.I, S.reverseClassMass q r ≤ t)
    {I C O : Set Ω}
    (hgeom : MissingFlow.OneCenter.RetainedSourceGeometry (μ := μ) (adjacencyKernel W) I C O
      (integrableTiltWeight (MissingFlow.direction μ (MissingFlow.sourceSlice Cᶜ q)) 1))
    (hfactor : MissingFlow.sourceSlice C q =ᵐ[μ.prod μ] MissingFlow.OneCenter.sourceDensity μ I C) :
    c + (-m) * ((∫ p in C ×ˢ C, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2) +
        (KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
          (MissingFlow.direction μ (MissingFlow.sourceSlice Cᶜ q)) +
            ∫ p in C ×ˢ C, shiftedKernel W m p.1 p.2 ∂μ.prod μ) / 2 ≤ t ^ 2 := by
  have hII : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → shiftedKernel W m p.1 p.2 = 0 := by
    filter_upwards [hW.complementary, hgeom.zero_II] with p hc hz hx hy
    change (1 - adjacencyKernel W p.1 p.2) * shiftedKernel W m p.1 p.2 = 0 at hc
    simpa only [hz hx hy, sub_zero, one_mul] using hc
  have hIC : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ C → shiftedKernel W m p.1 p.2 = 0 := by
    filter_upwards [hW.complementary, hgeom.zero_IC] with p hc hz hx hy
    change (1 - adjacencyKernel W p.1 p.2) * shiftedKernel W m p.1 p.2 = 0 at hc
    simpa only [hz hx hy, sub_zero, one_mul] using hc
  have hcredit := (hq.endpoint_credit hW hd hgap t hcap).2.2.1
  have henergy := hq.sourceSlice_energy_add_le hW hd hgap hgeom.measurable_C
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 :=
    (shiftedMoment_symm W m).mono (fun _ hx => hx.symm)
  have hsource := MissingFlow.OneCenter.energy_sourceSlice (shiftedKernel W m)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hsym
    hgeom.measurable_I hgeom.positive_I hgeom.measurable_C hfactor hII hIC
  rw [hsource] at henergy
  have hden := hq.endpoint_density_eq_retained_sub hgeom hfactor
  have hpartial := hq.retainedEndpoint_density_le hW hd hgap hgeom.measurable_C
  have hm : 0 ≤ -m := (neg_pos.mpr (hW.strict_gap_structure hd hgap).multiplier_neg).le
  have hcost := mul_nonneg hm (sub_nonneg.mpr hpartial)
  nlinarith
end SelectedHighLowStructure.IsFullReverseFlow
end Erdos1017.CappedModel
end
end
-- CompletedAtomicRelationColumns
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.MissingFlow.CompletedAtomicRelation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {H : Set Ω} {Z : Set (Ω × Ω)} {I : ℕ → Set Ω}
  {q : ℕ → Lp ℝ 2 (μ.restrict H)}
theorem setIntegral_column_on_atom (hH : MeasurableSet H)
    (hI : ∀ i, MeasurableSet (I i))
    (hq : ReverseAssignment.Feasible (NormalizedAtomicFractions.allowed μ Z I)
      (NormalizedAtomicFractions.remainderSectionMass μ Z I) q)
    (hdisjoint : Pairwise (fun j k => Disjoint (I j) (I k))) (i : ℕ) :
    (fun x => ∫ y in I i, density μ H Z I q (y, x) ∂μ) =ᵐ[μ]
      H.indicator (fun x => q i x) := by
  have hrow (x y : Ω) (hy : y ∈ I i) :
      density μ H Z I q (y, x) =
        (μ.real (I i))⁻¹ * RestrictedAtomicAssignment.liftFraction H q i x := by
    have hterm (j : ℕ) (hji : j ≠ i) :
        AtomicAssignment.recipientDensity μ (I j) y *
          RestrictedAtomicAssignment.liftFraction H q j x = 0 := by
      have hyj : y ∉ I j := fun hyj => Set.disjoint_left.mp (hdisjoint hji) hyj hy
      simp only [AtomicAssignment.recipientDensity, indicator_of_notMem hyj, zero_mul]
    have hd : (y, x) ∉ diffuseRelation Z I :=
      fun hp => hp.2.1 (mem_iUnion.mpr ⟨i, hy⟩)
    change (∑' j, AtomicAssignment.recipientDensity μ (I j) y *
      RestrictedAtomicAssignment.liftFraction H q j x) +
        normalizedDensity μ (diffuseRelation Z I) (y, x) = _
    rw [normalizedDensity_eq_zero_of_notMem _ _ hd, add_zero, tsum_eq_single i hterm]
    simp only [AtomicAssignment.recipientDensity, indicator_of_mem hy]
  have hcolumn (x : Ω) :
      (∫ y in I i, density μ H Z I q (y, x) ∂μ) =
        μ.real (I i) * ((μ.real (I i))⁻¹ *
          RestrictedAtomicAssignment.liftFraction H q i x) := by
    rw [setIntegral_congr_fun (hI i) (hrow x), setIntegral_const, smul_eq_mul]
  by_cases hi : μ (I i) = 0
  · have hzero : (q i : Ω → ℝ) =ᵐ[μ.restrict H] 0 := by
      filter_upwards [hq.support i] with x hx
      apply hx
      have hle : NormalizedAtomicFractions.atomSectionMass μ Z I i x ≤ μ.real (I i) :=
        measureReal_mono inter_subset_left
      have hm : μ.real (I i) = 0 := by simp only [measureReal_def, hi, ENNReal.toReal_zero]
      exact not_lt_of_ge (hm ▸ hle)
    have hlift := indicator_ae_eq_zero_of_restrict_ae_eq_zero hH hzero
    filter_upwards [hlift] with x hx
    rw [hcolumn]
    simp only [measureReal_def, hi, ENNReal.toReal_zero, zero_mul, hx, Pi.zero_apply]
  · have hm : μ.real (I i) ≠ 0 :=
      ne_of_gt (ENNReal.toReal_pos hi (measure_ne_top μ (I i)))
    exact Eventually.of_forall (fun x => by
      change (∫ y in I i, density μ H Z I q (y, x) ∂μ) =
        H.indicator (fun x => q i x) x
      rw [hcolumn, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
      rfl)
theorem setIntegral_column_on_finset (hZ : MeasurableSet Z) (hH : MeasurableSet H)
    (hI : ∀ i, MeasurableSet (I i))
    (hq : ReverseAssignment.Feasible (NormalizedAtomicFractions.allowed μ Z I)
      (NormalizedAtomicFractions.remainderSectionMass μ Z I) q)
    (hdisjoint : Pairwise (fun j k => Disjoint (I j) (I k))) (P : Finset ℕ) :
    (fun x => ∫ y in ⋃ i ∈ P, I i, density μ H Z I q (y, x) ∂μ) =ᵐ[μ]
      H.indicator (fun x => ∑ i ∈ P, q i x) := by
  have hcolumns : ∀ᵐ x ∂μ, ∀ i,
      (∫ y in I i, density μ H Z I q (y, x) ∂μ) =
        H.indicator (fun x => q i x) x :=
    ae_all_iff.mpr (setIntegral_column_on_atom hH hI hq hdisjoint)
  filter_upwards [hcolumns, (integrable_nonnegative hZ hH hI hq).1.prod_left_ae]
    with x hx hcolumn
  rw [integral_biUnion_finset P (fun i _ => hI i)
    (fun i _ j _ hij => hdisjoint hij) (fun _ _ => hcolumn.integrableOn)]
  simp_rw [hx]
  by_cases hxH : x ∈ H
  · simp only [indicator_of_mem hxH]
  · simp only [indicator_of_notMem hxH, Finset.sum_const_zero]
end Erdos1017.MissingFlow.CompletedAtomicRelation
end
end
