import Conjectures.Erdos.P1017.Part071

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedUpperE2Exclusion
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c q : ℝ}
theorem no_upperE2_contact (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) :=
    ⟨by linarith only [hq.1], by linarith only [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, _, _⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hslope : (2 / 3 : ℝ) ≤ -m := by
    rw [hm, neg_neg, LowerE2Scalar.multiplier]
    rw [le_div_iff₀ (by linarith only [hq.1] : 0 < 2 + q)]
    linarith only [hq.2]
  obtain ⟨R⟩ := S.exists_reverseRecovery hW hd hgap
  have hcard := R.card_le_two_of_neg_multiplier_ge_two_thirds hW hd hgap hslope
  have hpositive := Finset.card_pos.mpr R.plateau_nonempty
  by_cases hone : R.plateau.card = 1
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hone
    by_cases hnull : μ (S.reverseCompulsorySource R.plateau) = 0
    · exact R.no_e2_one_center_empty_source r hr hW ⟨hq'.1, hq.2⟩ hdq hvalue
        hderiv hgap hglobal hnull
    · exact R.no_upper_e2_one_center_positive_source hW hq hdq hvalue hderiv hgap
        hglobal hone (pos_iff_ne_zero.mpr hnull)
  · exact R.no_e2_two_center hW ⟨by linarith only [hq.1], hq.2⟩ hdq hvalue hderiv
      hgap hglobal (by omega)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- MarkedMissingEdit
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.MarkedMissingEdit
variable {Ω : Type*}
def active (J : Set Ω) (x : Ω × Bool) : Prop := x.1 ∈ J ∧ x.2 = true
def removed (J : Set Ω) (x y : Ω × Bool) : Prop :=
  x.1 ∈ J ∧ y.1 ∈ J ∧ (x.2 = true ∨ y.2 = true)
def filled (J N : Set Ω) (x y : Ω × Bool) : Prop :=
  (active J x ∧ y.1 ∈ N) ∨ (active J y ∧ x.1 ∈ N)
def adjacency (A : Ω → Ω → Bool) (J N : Set Ω) (x y : Ω × Bool) : Bool :=
  if removed J x y then false else if filled J N x y then true else A x.1 y.1
def charge (Y : Ω → Ω → ℝ) (J : Set Ω) (x y : Ω × Bool) : ℝ :=
  if removed J x y then 0 else Y x.1 y.1
theorem removed_symm (J : Set Ω) (x y : Ω × Bool) : removed J x y ↔ removed J y x := by
  simp only [removed]
  tauto
theorem filled_symm (J N : Set Ω) (x y : Ω × Bool) : filled J N x y ↔ filled J N y x := by
  exact or_comm
theorem adjacency_symm (A : Ω → Ω → Bool) (J N : Set Ω)
    (hA : ∀ x y, A x y = A y x) (x y : Ω × Bool) :
    adjacency A J N x y = adjacency A J N y x := by
  simp only [adjacency, removed_symm J x y, filled_symm J N x y, hA x.1 y.1]
theorem charge_symm (Y : Ω → Ω → ℝ) (J : Set Ω)
    (hY : ∀ x y, Y x y = Y y x) (x y : Ω × Bool) :
    charge Y J x y = charge Y J y x := by
  simp only [charge, removed_symm J x y, hY x.1 y.1]
theorem charge_bound (Y : Ω → Ω → ℝ) (J : Set Ω) (B : ℝ)
    (hB : 0 ≤ B) (hY : ∀ x y, ‖Y x y‖ ≤ B) (x y : Ω × Bool) : ‖charge Y J x y‖ ≤ B := by
  unfold charge
  split_ifs <;> first | simpa using hB | exact hY _ _
theorem charge_zero_of_nonedge (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hzero : ∀ x y, A x y = false → Y x y = 0) (x y : Ω × Bool)
    (h : adjacency A J N x y = false) : charge Y J x y = 0 := by
  unfold adjacency at h
  unfold charge
  split_ifs at h ⊢ <;> first | rfl | contradiction | exact hzero _ _ h
private theorem pairCharge_le_filter {α : Type*} [Fintype α] [DecidableEq α]
    (Y : α → α → ℝ) (P : α → Prop) [DecidablePred P]
    (hdrop : ∀ i j, ¬(P i ∧ P j) → Y i j ≤ 0) :
    FiniteArity.pairCharge Finset.univ Y ≤ FiniteArity.pairCharge (Finset.univ.filter P) Y := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  unfold FiniteArity.crossSum
  calc
    _ ≤ ∑ i, ∑ j, if P i ∧ P j then Y i j else 0 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : P i ∧ P j
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        exact hdrop i j h
    _ = _ := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P i <;> simp [hi]
theorem tuple_test {n : ℕ} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hdis : Disjoint J N) (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (v : Fin n → Ω × Bool)
    (hmiss : ∀ i j, i ≠ j → (v i).1 ∈ J → (v j).1 ∉ J ∪ N → A (v i).1 (v j).1 = false)
    (hbody : ∀ i j, i ≠ j → (v i).1 ∈ N → (v j).1 ∈ N → Y (v i).1 (v j).1 ≤ 0)
    (hzero : ∀ i j, i ≠ j → A (v i).1 (v j).1 = false → Y (v i).1 (v j).1 = 0)
    (hfull : ∀ k, k ≤ n → ∀ e : Fin k ↪ Fin n,
      FiniteArity.TupleClique A (fun i => (v (e i)).1) →
        FiniteArity.tupleCharge Y (fun i => (v (e i)).1) ≤ 1)
    (hv : FiniteArity.TupleClique (adjacency A J N) v) :
    FiniteArity.tupleCharge (charge Y J) v ≤ 1 := by
  have hsep {x : Ω} (hx : x ∈ J) : x ∉ N := fun hn => disjoint_left.mp hdis hx hn
  by_cases hex : ∃ r, active J (v r)
  · obtain ⟨r, hr⟩ := hex
    have hother {i : Fin n} (hir : i ≠ r) : (v i).1 ∈ N := by
      have hc := hv r i hir.symm
      by_cases hiJ : (v i).1 ∈ J
      · have hrem : removed J (v r) (v i) := ⟨hr.1, hiJ, Or.inl hr.2⟩
        simp only [adjacency, hrem, ite_true, Bool.false_eq_true] at hc
      · by_contra hiN
        have hrem : ¬removed J (v r) (v i) := fun h => hiJ h.2.1
        have hfill : ¬filled J N (v r) (v i) := fun h => h.elim
          (fun h => hiN h.2) (fun h => hsep hr.1 h.2)
        have hzero := hmiss r i hir.symm hr.1 (by simpa only [mem_union, not_or] using ⟨hiJ, hiN⟩)
        simp only [adjacency, hrem, hfill, ite_false, hzero, Bool.false_eq_true] at hc
    have hcharge : FiniteArity.tupleCharge (charge Y J) v =
        FiniteArity.tupleCharge Y (fun i => (v i).1) := by
      unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · simp [hij]
      · have hrem : ¬removed J (v i) (v j) := by
          intro h
          have hc := hv i j hij
          simp only [adjacency, h, ite_true, Bool.false_eq_true] at hc
        simp only [hij, ite_false, charge, hrem]
    rw [hcharge]
    let P : Fin n → Prop := fun i => i = r ∨ A (v r).1 (v i).1 = true
    let T := Finset.univ.filter P
    let e := (T.orderEmbOfFin rfl).toEmbedding
    have he (i : Fin T.card) : P (e i) := (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl i)).2
    have hold : FiniteArity.TupleClique A (fun i => (v (e i)).1) := by
      intro i j hij
      change A (v (e i)).1 (v (e j)).1 = true
      have heij : e i ≠ e j := fun h => hij (e.injective h)
      by_cases hi : e i = r
      · rw [hi]
        exact (he j).resolve_left (fun h => heij (hi.trans h.symm))
      · by_cases hj : e j = r
        · rw [hj, hAsym]
          exact (he i).resolve_left hi
        · have hNi := hother hi
          have hNj := hother hj
          have hnJi : (v (e i)).1 ∉ J := disjoint_right.mp hdis hNi
          have hnJj : (v (e j)).1 ∉ J := disjoint_right.mp hdis hNj
          simpa only [adjacency, removed, filled, active, hnJi, hnJj, false_and,
            and_false, false_or, or_false, ite_false] using hv (e i) (e j) heij
    have ht := hfull T.card (by simpa using Finset.card_le_univ T) e hold
    rw [FiniteArity.tupleCharge_subtuple Y (fun i => (v i).1) e,
      Finset.map_orderEmbOfFin_univ T rfl] at ht
    change FiniteArity.pairCharge Finset.univ
      (fun i j => if i = j then 0 else Y (v i).1 (v j).1) ≤ 1
    refine (pairCharge_le_filter _ P ?_).trans ht
    have hrow {i : Fin n} (hi : ¬P i) (j : Fin n) :
        (if i = j then 0 else Y (v i).1 (v j).1) ≤ 0 := by
      by_cases hij : i = j
      · simp [hij]
      · rw [ite_eq_right hij]
        have hir : i ≠ r := fun he => hi (Or.inl he)
        by_cases hjr : j = r
        · subst j
          have hz : A (v r).1 (v i).1 = false := Bool.eq_false_iff.mpr (fun h => hi (Or.inr h))
          rw [hYsym, hzero r i hir.symm hz]
        · exact hbody i j hij (hother hir) (hother hjr)
    intro i j hij
    by_cases hi : P i
    · have hj : ¬P j := fun hj => hij ⟨hi, hj⟩
      have h := hrow hj i
      simpa only [eq_comm, hYsym] using h
    · exact hrow hi j
  · have hactive (i : Fin n) : ¬active J (v i) := fun h => hex ⟨i, h⟩
    have hrem (i j : Fin n) : ¬removed J (v i) (v j) := by
      rintro ⟨hi, hj, hm | hm⟩
      · exact hactive i ⟨hi, hm⟩
      · exact hactive j ⟨hj, hm⟩
    have hfill (i j : Fin n) : ¬filled J N (v i) (v j) := fun h => h.elim
      (fun h => hactive i h.1) (fun h => hactive j h.1)
    have hold : FiniteArity.TupleClique A (fun i => (v i).1) := by
      intro i j hij
      simpa only [adjacency, hrem i j, hfill i j, ite_false] using hv i j hij
    have ht := hfull n le_rfl (Function.Embedding.refl _) hold
    change FiniteArity.tupleCharge Y (fun i => (v i).1) ≤ 1 at ht
    simpa only [FiniteArity.tupleCharge, charge, hrem, ite_false] using ht
variable [MeasurableSpace Ω]
private theorem measurableSet_removed (J : Set Ω) (hJ : MeasurableSet J) :
    MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | removed J p.1 p.2} := by
  have hJ1 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.1.1 ∈ J} :=
    hJ.preimage (measurable_fst.comp measurable_fst)
  have hJ2 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.2.1 ∈ J} :=
    hJ.preimage (measurable_fst.comp measurable_snd)
  have hb1 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.1.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const
  have hb2 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.2.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  exact hJ1.inter (hJ2.inter (hb1.union hb2))
private theorem measurableSet_filled (J N : Set Ω) (hJ : MeasurableSet J) (hN : MeasurableSet N) :
    MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | filled J N p.1 p.2} := by
  have hJ1 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.1.1 ∈ J} :=
    hJ.preimage (measurable_fst.comp measurable_fst)
  have hJ2 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.2.1 ∈ J} :=
    hJ.preimage (measurable_fst.comp measurable_snd)
  have hN1 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.1.1 ∈ N} :=
    hN.preimage (measurable_fst.comp measurable_fst)
  have hN2 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.2.1 ∈ N} :=
    hN.preimage (measurable_fst.comp measurable_snd)
  have hb1 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.1.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const
  have hb2 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.2.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  exact ((hJ1.inter hb1).inter hN2).union ((hJ2.inter hb2).inter hN1)
theorem measurable_adjacency (A : Ω → Ω → Bool) (J N : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hJ : MeasurableSet J) (hN : MeasurableSet N) :
    Measurable (Function.uncurry (adjacency A J N)) := by
  exact measurable_const.ite (measurableSet_removed J hJ)
    (measurable_const.ite (measurableSet_filled J N hJ hN)
      (hA.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))))
theorem measurable_charge (Y : Ω → Ω → ℝ) (J : Set Ω)
    (hY : Measurable (Function.uncurry Y)) (hJ : MeasurableSet J) :
    Measurable (Function.uncurry (charge Y J)) := by
  exact measurable_const.ite (measurableSet_removed J hJ)
    (hY.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem feasibleOrder_ac (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hdis : Disjoint J N) (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (hmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ J → p.2 ∉ J ∪ N → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∈ N → p.2 ∈ N → Y p.1 p.2 ≤ 0)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hac : ν ≪ μ) (alpha : unitInterval) (n : ℕ) :
    FiniteArity.FeasibleOrder (CappedModel.universalMeasure ν alpha)
      (adjacency A J N) (charge Y J) n := by
  have hfull' (k : ℕ) : FiniteArity.FeasibleOrder ν A Y k :=
    (DecoratedKernel.pi_absolutelyContinuous hac k).ae_le (hfull k)
  have hpairs := FiniteArity.ae_all_pairs ν n _
    ((hac.prod hac).ae_le (hmiss.and (hbody.and hzero)))
  have hsub := FiniteArity.ae_all_subtuples ν n n
    (fun _ v => FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1) (fun k _ => hfull' k)
  have hmp := measurePreserving_pi (fun _ : Fin n => CappedModel.universalMeasure ν alpha)
    (fun _ => ν) (fun _ => CappedModel.universal_fst_measurePreserving (μ := ν) alpha)
  filter_upwards [hmp.quasiMeasurePreserving.ae hpairs,
    hmp.quasiMeasurePreserving.ae hsub] with v hp hs hv
  apply tuple_test A Y J N hdis hAsym hYsym v
    (fun i j hij => (hp i j hij).1)
    (fun i j hij => (hp i j hij).2.1)
    (fun i j hij => (hp i j hij).2.2) _ hv
  intro k hk e
  exact hs k hk e
theorem objective_le_densityLimit_ac
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hY : Measurable (Function.uncurry Y))
    (hJ : MeasurableSet J) (hN : MeasurableSet N)
    (hdis : Disjoint J N) (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hzero : ∀ x y, A x y = false → Y x y = 0)
    (hmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ J → p.2 ∉ J ∪ N → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∈ N → p.2 ∈ N → Y p.1 p.2 ≤ 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hac : ν ≪ μ) (alpha : unitInterval) :
    FiniteCappedSamplingCost.physicalObjective (CappedModel.universalMeasure ν alpha) (charge Y J) ≤
      FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity
        (CappedModel.universalMeasure ν alpha) (adjacency A J N)) := by
  exact FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
    _ (adjacency_symm A J N hAsym) (measurable_adjacency A J N hA hJ hN)
    _ (measurable_charge Y J hY hJ) B (fun p => charge_bound Y J B hB hbound p.1 p.2)
    (Eventually.of_forall (fun p => charge_symm Y J hYsym p.1 p.2))
    (Eventually.of_forall (fun p => charge_zero_of_nonedge A Y J N hzero p.1 p.2))
    (fun n => feasibleOrder_ac A Y J N hdis hAsym hYsym hmiss hbody
      (Eventually.of_forall (fun p => hzero p.1 p.2)) hfull ν hac alpha n)
end Erdos1017.MarkedMissingEdit
end
end
-- DominantAtomMarkedEdit
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.DominantAtomMarkedEdit
variable {Ω : Type*}
def exterior (I P : Set Ω) : Set Ω := (I ∪ P)ᶜ
def filled (P U : Set Ω) (x y : Ω × Bool) : Prop :=
  (MarkedMissingEdit.active U x ∧ y.1 ∈ P) ∨
    (MarkedMissingEdit.active U y ∧ x.1 ∈ P)
def clipped (I P U : Set Ω) (x y : Ω × Bool) : Prop :=
  (MarkedMissingEdit.active U x ∧ y.1 ∈ exterior I P) ∨
    (MarkedMissingEdit.active U y ∧ x.1 ∈ exterior I P)
def adjacency (A : Ω → Ω → Bool) (P U : Set Ω) (x y : Ω × Bool) : Bool :=
  if filled P U x y then true else A x.1 y.1
def charge (Y : Ω → Ω → ℝ) (I P U : Set Ω) (x y : Ω × Bool) : ℝ :=
  if filled P U x y then 0 else if clipped I P U x y then min (Y x.1 y.1) 0 else Y x.1 y.1
theorem filled_symm (P U : Set Ω) (x y : Ω × Bool) : filled P U x y ↔ filled P U y x := or_comm
theorem clipped_symm (I P U : Set Ω) (x y : Ω × Bool) :
    clipped I P U x y ↔ clipped I P U y x := or_comm
theorem adjacency_symm (A : Ω → Ω → Bool) (P U : Set Ω)
    (hA : ∀ x y, A x y = A y x) (x y : Ω × Bool) :
    adjacency A P U x y = adjacency A P U y x := by
  simp only [adjacency, filled_symm P U x y, hA x.1 y.1]
theorem charge_symm (Y : Ω → Ω → ℝ) (I P U : Set Ω)
    (hY : ∀ x y, Y x y = Y y x) (x y : Ω × Bool) :
    charge Y I P U x y = charge Y I P U y x := by
  simp only [charge, filled_symm P U x y, clipped_symm I P U x y, hY x.1 y.1]
theorem charge_le_old (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I P U : Set Ω)
    (hmiss : ∀ x y, x ∈ U → y ∈ P → A x y = false)
    (hAsym : ∀ x y, A x y = A y x)
    (hzero : ∀ x y, A x y = false → Y x y = 0) (x y : Ω × Bool) :
    charge Y I P U x y ≤ Y x.1 y.1 := by
  unfold charge
  split_ifs with hfill hclip
  · rcases hfill with h | h
    · rw [hzero _ _ (hmiss _ _ h.1.1 h.2)]
    · rw [hzero _ _ ((hAsym _ _).trans (hmiss _ _ h.1.1 h.2))]
  · exact min_le_left _ _
  · exact le_rfl
theorem charge_zero_of_nonedge (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I P U : Set Ω)
    (hzero : ∀ x y, A x y = false → Y x y = 0) (x y : Ω × Bool)
    (h : adjacency A P U x y = false) : charge Y I P U x y = 0 := by
  have hfill : ¬filled P U x y := by
    intro hf
    simp [adjacency, hf] at h
  have hold : A x.1 y.1 = false := by simpa [adjacency, hfill] using h
  simp [charge, hfill, hzero _ _ hold]
theorem charge_bound (Y : Ω → Ω → ℝ) (I P U : Set Ω) (B : ℝ)
    (hB : 0 ≤ B) (hY : ∀ x y, ‖Y x y‖ ≤ B) (x y : Ω × Bool) :
    ‖charge Y I P U x y‖ ≤ B := by
  have h := hY x.1 y.1
  rw [Real.norm_eq_abs, abs_le] at h ⊢
  unfold charge
  split_ifs
  · exact ⟨by linarith, hB⟩
  · exact ⟨le_min h.1 (by linarith), (min_le_right _ _).trans hB⟩
  · exact h
private theorem pairCharge_le_filter {α : Type*} [Fintype α] [DecidableEq α]
    (Y Z : α → α → ℝ) (P : α → Prop) [DecidablePred P]
    (hkeep : ∀ i j, P i → P j → Y i j ≤ Z i j)
    (hdrop : ∀ i j, ¬(P i ∧ P j) → Y i j ≤ 0) :
    FiniteArity.pairCharge Finset.univ Y ≤ FiniteArity.pairCharge (Finset.univ.filter P) Z := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  unfold FiniteArity.crossSum
  calc
    _ ≤ ∑ i, ∑ j, if P i ∧ P j then Z i j else 0 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : P i ∧ P j
      · rw [ite_eq_left h]
        exact hkeep i j h.1 h.2
      · rw [ite_eq_right h]
        exact hdrop i j h
    _ = _ := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P i <;> simp [hi]
theorem tuple_test {n : ℕ} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I P U : Set Ω)
    (hU : U ⊆ exterior I P) (hIP : Disjoint I P)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (v : Fin n → Ω × Bool)
    (hIPmiss : ∀ i j, i ≠ j → (v i).1 ∈ I → (v j).1 ∈ P → A (v i).1 (v j).1 = false)
    (hUPmiss : ∀ i j, i ≠ j → (v i).1 ∈ U → (v j).1 ∈ P → A (v i).1 (v j).1 = false)
    (hzero : ∀ i j, i ≠ j → A (v i).1 (v j).1 = false → Y (v i).1 (v j).1 = 0)
    (hfull : ∀ k, k ≤ n → ∀ e : Fin k ↪ Fin n,
      FiniteArity.TupleClique A (fun i => (v (e i)).1) →
        FiniteArity.tupleCharge Y (fun i => (v (e i)).1) ≤ 1)
    (hv : FiniteArity.TupleClique (adjacency A P U) v) :
    FiniteArity.tupleCharge (charge Y I P U) v ≤ 1 := by
  have hUnI {x : Ω} (hx : x ∈ U) : x ∉ I := fun hi => hU hx (Or.inl hi)
  have hUnP {x : Ω} (hx : x ∈ U) : x ∉ P := fun hp => hU hx (Or.inr hp)
  have hle (i j : Fin n) (hij : i ≠ j) :
      charge Y I P U (v i) (v j) ≤ Y (v i).1 (v j).1 := by
    unfold charge
    split_ifs with hf hc
    · rcases hf with hf | hf
      · rw [hzero i j hij (hUPmiss i j hij hf.1.1 hf.2)]
      · rw [hzero i j hij ((hAsym _ _).trans (hUPmiss j i hij.symm hf.1.1 hf.2))]
    · exact min_le_left _ _
    · exact le_rfl
  by_cases hex : ∃ p, (v p).1 ∈ P
  · obtain ⟨p, hp⟩ := hex
    have hnoI (i : Fin n) : (v i).1 ∉ I := by
      by_cases hip : i = p
      · subst i
        exact disjoint_right.mp hIP hp
      · intro hi
        have hf : ¬filled P U (v i) (v p) := by
          rintro (hf | hf)
          · exact hUnI hf.1.1 hi
          · exact hUnP hf.1.1 hp
        have hc := hv i p hip
        simp [adjacency, hf, hIPmiss i p hip hi hp] at hc
    let Q : Fin n → Prop := fun i => ¬MarkedMissingEdit.active U (v i)
    let T := Finset.univ.filter Q
    let e := (T.orderEmbOfFin rfl).toEmbedding
    have he (i : Fin T.card) : Q (e i) := (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl i)).2
    have hold : FiniteArity.TupleClique A (fun i => (v (e i)).1) := by
      intro i j hij
      have hf : ¬filled P U (v (e i)) (v (e j)) := by
        rintro (h | h)
        · exact he i h.1
        · exact he j h.1
      simpa only [adjacency, hf, ite_false] using hv (e i) (e j) (fun h => hij (e.injective h))
    have ht := hfull T.card (by simpa using Finset.card_le_univ T) e hold
    rw [FiniteArity.tupleCharge_subtuple Y (fun i => (v i).1) e,
      Finset.map_orderEmbOfFin_univ T rfl] at ht
    have hrow {i : Fin n} (hi : ¬Q i) (j : Fin n) : charge Y I P U (v i) (v j) ≤ 0 := by
      have hactive : MarkedMissingEdit.active U (v i) := not_not.mp hi
      by_cases hjP : (v j).1 ∈ P
      · have hf : filled P U (v i) (v j) := Or.inl ⟨hactive, hjP⟩
        simp [charge, hf]
      · have hc : clipped I P U (v i) (v j) :=
          Or.inl ⟨hactive, fun h => h.elim (hnoI j) hjP⟩
        unfold charge
        split_ifs <;> first | exact le_rfl | exact min_le_right _ _
    change FiniteArity.pairCharge Finset.univ
      (fun i j => if i = j then 0 else charge Y I P U (v i) (v j)) ≤ 1
    refine (pairCharge_le_filter _ (fun i j => if i = j then 0 else Y (v i).1 (v j).1) Q ?_ ?_).trans ht
    · intro i j _ _
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij] using hle i j hij
    · intro i j hij
      by_cases heq : i = j
      · simp [heq]
      · rw [ite_eq_right heq]
        by_cases hi : Q i
        · have hj : ¬Q j := fun hj => hij ⟨hi, hj⟩
          rw [charge_symm Y I P U hYsym]
          exact hrow hj i
        · exact hrow hi j
  · have hnP (i : Fin n) : (v i).1 ∉ P := fun hp => hex ⟨i, hp⟩
    have hf (i j : Fin n) : ¬filled P U (v i) (v j) := by
      rintro (h | h)
      · exact hnP j h.2
      · exact hnP i h.2
    have hold : FiniteArity.TupleClique A (fun i => (v i).1) := by
      intro i j hij
      simpa [adjacency, hf i j] using hv i j hij
    have ht := hfull n le_rfl (Function.Embedding.refl _) hold
    refine le_trans ?_ ht
    unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using hle i j hij
variable [MeasurableSpace Ω]
private theorem measurableSet_incidence (U E : Set Ω) (hU : MeasurableSet U) (hE : MeasurableSet E) :
    MeasurableSet {p : (Ω × Bool) × (Ω × Bool) |
      (MarkedMissingEdit.active U p.1 ∧ p.2.1 ∈ E) ∨
        (MarkedMissingEdit.active U p.2 ∧ p.1.1 ∈ E)} := by
  have hU1 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.1.1 ∈ U} :=
    hU.preimage (measurable_fst.comp measurable_fst)
  have hU2 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.2.1 ∈ U} :=
    hU.preimage (measurable_fst.comp measurable_snd)
  have hE1 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.1.1 ∈ E} :=
    hE.preimage (measurable_fst.comp measurable_fst)
  have hE2 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.2.1 ∈ E} :=
    hE.preimage (measurable_fst.comp measurable_snd)
  have hb1 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.1.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const
  have hb2 : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.2.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  exact ((hU1.inter hb1).inter hE2).union ((hU2.inter hb2).inter hE1)
theorem measurable_adjacency (A : Ω → Ω → Bool) (P U : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hP : MeasurableSet P) (hU : MeasurableSet U) :
    Measurable (Function.uncurry (adjacency A P U)) := by
  exact measurable_const.ite (measurableSet_incidence U P hU hP)
    (hA.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
theorem measurable_charge (Y : Ω → Ω → ℝ) (I P U : Set Ω)
    (hY : Measurable (Function.uncurry Y))
    (hI : MeasurableSet I) (hP : MeasurableSet P) (hU : MeasurableSet U) :
    Measurable (Function.uncurry (charge Y I P U)) := by
  have h : Measurable (fun p : (Ω × Bool) × (Ω × Bool) => Y p.1.1 p.2.1) :=
    hY.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  exact measurable_const.ite (measurableSet_incidence U P hU hP)
    ((h.min measurable_const).ite (measurableSet_incidence U (exterior I P) hU (hI.union hP).compl) h)
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem feasibleOrder_ac (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I P U : Set Ω)
    (hU : U ⊆ exterior I P) (hIP : Disjoint I P)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (hIPmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ P → A p.1 p.2 = false)
    (hUPmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ U → p.2 ∈ P → A p.1 p.2 = false)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hac : ν ≪ μ) (alpha : unitInterval) (n : ℕ) :
    FiniteArity.FeasibleOrder (CappedModel.universalMeasure ν alpha)
      (adjacency A P U) (charge Y I P U) n := by
  have hfull' (k : ℕ) : FiniteArity.FeasibleOrder ν A Y k :=
    (DecoratedKernel.pi_absolutelyContinuous hac k).ae_le (hfull k)
  have hpairs := FiniteArity.ae_all_pairs ν n _
    ((hac.prod hac).ae_le (hIPmiss.and (hUPmiss.and hzero)))
  have hsub := FiniteArity.ae_all_subtuples ν n n
    (fun _ v => FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1) (fun k _ => hfull' k)
  have hmp := measurePreserving_pi (fun _ : Fin n => CappedModel.universalMeasure ν alpha)
    (fun _ => ν) (fun _ => CappedModel.universal_fst_measurePreserving (μ := ν) alpha)
  filter_upwards [hmp.quasiMeasurePreserving.ae hpairs,
    hmp.quasiMeasurePreserving.ae hsub] with v hp hs hv
  apply tuple_test A Y I P U hU hIP hAsym hYsym v
    (fun i j hij => (hp i j hij).1)
    (fun i j hij => (hp i j hij).2.1)
    (fun i j hij => (hp i j hij).2.2) _ hv
  intro k hk e
  exact hs k hk e
theorem objective_le_densityLimit_ac
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I P U : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hY : Measurable (Function.uncurry Y))
    (hI : MeasurableSet I) (hP : MeasurableSet P) (hUmeas : MeasurableSet U)
    (hU : U ⊆ exterior I P) (hIP : Disjoint I P)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hzero : ∀ x y, A x y = false → Y x y = 0)
    (hIPmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ P → A p.1 p.2 = false)
    (hUPmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ U → p.2 ∈ P → A p.1 p.2 = false)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hac : ν ≪ μ) (alpha : unitInterval) :
    FiniteCappedSamplingCost.physicalObjective (CappedModel.universalMeasure ν alpha) (charge Y I P U) ≤
      FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity
        (CappedModel.universalMeasure ν alpha) (adjacency A P U)) := by
  exact FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
    _ (adjacency_symm A P U hAsym) (measurable_adjacency A P U hA hP hUmeas)
    _ (measurable_charge Y I P U hY hI hP hUmeas) B (fun p => charge_bound Y I P U B hB hbound p.1 p.2)
    (Eventually.of_forall (fun p => charge_symm Y I P U hYsym p.1 p.2))
    (Eventually.of_forall (fun p => charge_zero_of_nonedge A Y I P U hzero p.1 p.2))
    (fun n => feasibleOrder_ac A Y I P U hU hIP hAsym hYsym hIPmiss hUPmiss
      (Eventually.of_forall (fun p => hzero p.1 p.2)) hfull ν hac alpha n)
end Erdos1017.DominantAtomMarkedEdit
end
end
-- DominantAtomMarkedEditValues
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.DominantAtomMarkedEdit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def densityLinear (A : Ω → Ω → Bool) (P U : Set Ω) (x y : Ω) : ℝ :=
  (U ×ˢ P).indicator (fun p => 1 - if A p.1 p.2 = true then 1 else 0) (x, y)
def costLinear (Y : Ω → Ω → ℝ) (I P U : Set Ω) (x y : Ω) : ℝ :=
  (U ×ˢ P).indicator (Function.uncurry Y) (x, y) +
    (U ×ˢ exterior I P).indicator (fun p => max (Y p.1 p.2) 0) (x, y)
def costQuadratic (Y : Ω → Ω → ℝ) (U : Set Ω) (x y : Ω) : ℝ :=
  (U ×ˢ U).indicator (fun p => max (Y p.1 p.2) 0) (x, y) / 2
private theorem integral_marked (alpha : unitInterval) (H : (Ω × Bool) → (Ω × Bool) → ℝ)
    (hH : Measurable (Function.uncurry H)) (B : ℝ) (hB : ∀ x y, ‖H x y‖ ≤ B) :
    (∫ p, H p.1 p.2 ∂(CappedModel.universalMeasure μ alpha).prod
      (CappedModel.universalMeasure μ alpha)) =
      ∫ p : Ω × Ω, (alpha : ℝ) ^ 2 * H (p.1, true) (p.2, true) +
        (alpha : ℝ) * (1 - (alpha : ℝ)) * H (p.1, true) (p.2, false) +
        (1 - (alpha : ℝ)) * (alpha : ℝ) * H (p.1, false) (p.2, true) +
        (1 - (alpha : ℝ)) ^ 2 * H (p.1, false) (p.2, false) ∂μ.prod μ := by
  let F : (Ω × Ω) × (Bool × Bool) → ℝ :=
    fun p => H (p.1.1, p.2.1) (p.1.2, p.2.2)
  have hF : Measurable F := hH.comp
    (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have hi : Integrable F ((μ.prod μ).prod
      ((bernoulliMeasure true false alpha).prod (bernoulliMeasure true false alpha))) :=
    Integrable.of_bound hF.aestronglyMeasurable B (Eventually.of_forall (fun p => hB _ _))
  have hm := integral_map_of_stronglyMeasurable
    (μ := (CappedModel.universalMeasure μ alpha).prod (CappedModel.universalMeasure μ alpha))
    (CappedModel.universal_pair_shuffle (μ := μ) alpha).measurable hF.stronglyMeasurable
  rw [(CappedModel.universal_pair_shuffle (μ := μ) alpha).map_eq] at hm
  change (∫ p, F ((p.1.1, p.2.1), (p.1.2, p.2.2))
    ∂(CappedModel.universalMeasure μ alpha).prod (CappedModel.universalMeasure μ alpha)) = _
  rw [← hm, integral_prod _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  dsimp only [F]
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_bernoulliMeasure, smul_eq_mul]
  ring
theorem measurable_densityLinear (A : Ω → Ω → Bool) (P U : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hP : MeasurableSet P) (hU : MeasurableSet U) :
    Measurable (Function.uncurry (densityLinear A P U)) := by
  have hG : Measurable (fun p : Ω × Ω => if A p.1 p.2 = true then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_eq_fun hA measurable_const) measurable_const
  exact (measurable_const.sub hG).indicator (hU.prod hP)
theorem measurable_costLinear (Y : Ω → Ω → ℝ) (I P U : Set Ω)
    (hY : Measurable (Function.uncurry Y))
    (hI : MeasurableSet I) (hP : MeasurableSet P) (hU : MeasurableSet U) :
    Measurable (Function.uncurry (costLinear Y I P U)) := by
  exact (hY.indicator (hU.prod hP)).add
    ((hY.max measurable_const).indicator (hU.prod (hI.union hP).compl))
theorem measurable_costQuadratic (Y : Ω → Ω → ℝ) (U : Set Ω)
    (hY : Measurable (Function.uncurry Y)) (hU : MeasurableSet U) :
    Measurable (Function.uncurry (costQuadratic Y U)) :=
  ((hY.max measurable_const).indicator (hU.prod hU)).div_const 2
omit [MeasurableSpace Ω] in
private theorem density_coins (A : Ω → Ω → Bool) (P U : Set Ω) (hdis : Disjoint U P)
    (hAsym : ∀ x y, A x y = A y x) (alpha : ℝ) (x y : Ω) :
    alpha ^ 2 * (if adjacency A P U (x, true) (y, true) = true then 1 else 0) +
      alpha * (1 - alpha) * (if adjacency A P U (x, true) (y, false) = true then 1 else 0) +
      (1 - alpha) * alpha * (if adjacency A P U (x, false) (y, true) = true then 1 else 0) +
      (1 - alpha) ^ 2 * (if adjacency A P U (x, false) (y, false) = true then 1 else 0) =
      (if A x y = true then 1 else 0) +
        alpha * (densityLinear A P U x y + densityLinear A P U y x) := by
  by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U <;>
    by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
  all_goals first
    | exact False.elim (disjoint_left.mp hdis hxU hxP)
    | exact False.elim (disjoint_left.mp hdis hyU hyP)
    | skip
  all_goals cases ha : A x y <;>
    simp [adjacency, filled, MarkedMissingEdit.active, densityLinear,
      Set.indicator, hxU, hyU, hxP, hyP, hAsym y x, ha] <;> ring
omit [MeasurableSpace Ω] in
private theorem objective_coins (Y : Ω → Ω → ℝ) (I P U : Set Ω)
    (hU : U ⊆ exterior I P) (hYsym : ∀ x y, Y x y = Y y x) (alpha : ℝ) (x y : Ω) :
    alpha ^ 2 * charge Y I P U (x, true) (y, true) +
      alpha * (1 - alpha) * charge Y I P U (x, true) (y, false) +
      (1 - alpha) * alpha * charge Y I P U (x, false) (y, true) +
      (1 - alpha) ^ 2 * charge Y I P U (x, false) (y, false) =
      Y x y - alpha * (costLinear Y I P U x y + costLinear Y I P U y x) +
        alpha ^ 2 * (2 * costQuadratic Y U x y) := by
  have hUnP {x : Ω} (hx : x ∈ U) : x ∉ P := fun hp => hU hx (Or.inr hp)
  have hPE {x : Ω} (hx : x ∈ P) : x ∉ exterior I P := fun he => he (Or.inr hx)
  by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U <;>
    by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P <;>
    by_cases hxE : x ∈ exterior I P <;> by_cases hyE : y ∈ exterior I P
  all_goals first
    | exact False.elim (hUnP hxU hxP)
    | exact False.elim (hUnP hyU hyP)
    | exact False.elim (hxE (hU hxU))
    | exact False.elim (hyE (hU hyU))
    | exact False.elim (hPE hxP hxE)
    | exact False.elim (hPE hyP hyE)
    | skip
  all_goals
    have hmin : min (Y x y) 0 = Y x y - max (Y x y) 0 := by
      linarith only [min_add_max (Y x y) 0]
    simp [charge, filled, clipped, MarkedMissingEdit.active, costLinear, costQuadratic,
      Set.indicator, hxU, hyU, hxP, hyP, hxE, hyE, hYsym y x, hmin]
    ring
omit [MeasurableSpace Ω] in
theorem densityLinear_bound (A : Ω → Ω → Bool) (P U : Set Ω) (x y : Ω) :
    ‖densityLinear A P U x y‖ ≤ 1 := by
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ P <;>
    cases ha : A x y <;> norm_num [densityLinear, Set.indicator, hx, hy, ha]
omit [MeasurableSpace Ω] in
theorem costLinear_bound (Y : Ω → Ω → ℝ) (I P U : Set Ω) (B : ℝ)
    (hB : 0 ≤ B) (hY : ∀ x y, ‖Y x y‖ ≤ B) (x y : Ω) :
    ‖costLinear Y I P U x y‖ ≤ 2 * B := by
  have hmax : ‖max (Y x y) 0‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hY _ _)) hB
  unfold costLinear
  refine (norm_add_le _ _).trans ?_
  have hfirst : ‖(U ×ˢ P).indicator (Function.uncurry Y) (x, y)‖ ≤ B := by
    by_cases h : (x, y) ∈ U ×ˢ P
    · simpa only [Set.indicator_of_mem h, Function.uncurry_apply_pair] using hY x y
    · simp only [Set.indicator_of_notMem h, norm_zero]
      exact hB
  have hsecond : ‖(U ×ˢ exterior I P).indicator (fun p => max (Y p.1 p.2) 0) (x, y)‖ ≤ B := by
    by_cases h : (x, y) ∈ U ×ˢ exterior I P
    · simpa only [Set.indicator_of_mem h] using hmax
    · simp only [Set.indicator_of_notMem h, norm_zero]
      exact hB
  linarith only [hfirst, hsecond]
omit [MeasurableSpace Ω] in
theorem costQuadratic_bound (Y : Ω → Ω → ℝ) (U : Set Ω) (B : ℝ)
    (hB : 0 ≤ B) (hY : ∀ x y, ‖Y x y‖ ≤ B) (x y : Ω) :
    ‖costQuadratic Y U x y‖ ≤ B := by
  have hmax : ‖max (Y x y) 0‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hY _ _)) hB
  by_cases h : (x, y) ∈ U ×ˢ U
  · simp only [costQuadratic, Set.indicator_of_mem h, norm_div, Real.norm_ofNat]
    linarith only [hmax, hB]
  · simp [costQuadratic, Set.indicator, h, hB]
theorem objective_marked (alpha : unitInterval) (Y : Ω → Ω → ℝ) (I P U : Set Ω)
    (hY : Measurable (Function.uncurry Y))
    (hI : MeasurableSet I) (hP : MeasurableSet P) (hUmeas : MeasurableSet U)
    (hU : U ⊆ exterior I P) (hYsym : ∀ x y, Y x y = Y y x)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x y, ‖Y x y‖ ≤ B) :
    FiniteCappedSamplingCost.physicalObjective (CappedModel.universalMeasure μ alpha) (charge Y I P U) =
      FiniteCappedSamplingCost.physicalObjective μ Y -
        (alpha : ℝ) * (∫ p : Ω × Ω, costLinear Y I P U p.1 p.2 ∂μ.prod μ) +
        (alpha : ℝ) ^ 2 * (∫ p : Ω × Ω, costQuadratic Y U p.1 p.2 ∂μ.prod μ) := by
  have hi : Integrable (fun p : Ω × Ω => Y p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound hY.aestronglyMeasurable B (Eventually.of_forall (fun p => hbound _ _))
  have hlin : Integrable (fun p : Ω × Ω => costLinear Y I P U p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (measurable_costLinear Y I P U hY hI hP hUmeas).aestronglyMeasurable
      (2 * B) (Eventually.of_forall (fun p => costLinear_bound Y I P U B hB hbound _ _))
  have hquad : Integrable (fun p : Ω × Ω => costQuadratic Y U p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (measurable_costQuadratic Y U hY hUmeas).aestronglyMeasurable
      B (Eventually.of_forall (fun p => costQuadratic_bound Y U B hB hbound _ _))
  have hlinSwap : Integrable (fun p : Ω × Ω => costLinear Y I P U p.2 p.1) (μ.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_of_integrable hlin
  have hswap : (∫ p : Ω × Ω, costLinear Y I P U p.2 p.1 ∂μ.prod μ) =
      ∫ p : Ω × Ω, costLinear Y I P U p.1 p.2 ∂μ.prod μ :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
      (MeasurableEquiv.prodComm (α := Ω) (β := Ω)).measurableEmbedding
      (fun p : Ω × Ω => costLinear Y I P U p.1 p.2)
  unfold FiniteCappedSamplingCost.physicalObjective
  rw [integral_marked alpha _ (measurable_charge Y I P U hY hI hP hUmeas) B
    (charge_bound Y I P U B hB hbound)]
  simp_rw [objective_coins Y I P U hU hYsym]
  have htotal := integral_add (hi.sub ((hlin.add hlinSwap).const_mul (alpha : ℝ)))
    ((hquad.const_mul 2).const_mul ((alpha : ℝ) ^ 2))
  simp only [Pi.add_apply, Pi.sub_apply] at htotal
  have hsub := integral_sub hi ((hlin.add hlinSwap).const_mul (alpha : ℝ))
  have hadd := integral_add hlin hlinSwap
  simp only [Pi.add_apply] at hsub hadd
  rw [htotal, hsub, integral_const_mul, hadd, integral_const_mul, integral_const_mul, hswap]
  ring
theorem density_marked (alpha : unitInterval) (A : Ω → Ω → Bool) (P U : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hP : MeasurableSet P) (hU : MeasurableSet U)
    (hdis : Disjoint U P) (hAsym : ∀ x y, A x y = A y x) :
    FiniteCappedSamplingCost.physicalDensity (CappedModel.universalMeasure μ alpha) (adjacency A P U) =
      FiniteCappedSamplingCost.physicalDensity μ A +
        (alpha : ℝ) * (∫ p : Ω × Ω, densityLinear A P U p.1 p.2 ∂μ.prod μ) := by
  let G : Ω × Ω → ℝ := fun p => if A p.1 p.2 = true then 1 else 0
  have hGmeas : Measurable G :=
    measurable_const.ite (measurableSet_eq_fun hA measurable_const) measurable_const
  have hG : Integrable G (μ.prod μ) := Integrable.of_bound hGmeas.aestronglyMeasurable 1
    (Eventually.of_forall (fun p => by cases ha : A p.1 p.2 <;> norm_num [G, ha]))
  have hlin : Integrable (fun p : Ω × Ω => densityLinear A P U p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (measurable_densityLinear A P U hA hP hU).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => densityLinear_bound A P U _ _))
  have hlinSwap : Integrable (fun p : Ω × Ω => densityLinear A P U p.2 p.1) (μ.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_of_integrable hlin
  have hswap : (∫ p : Ω × Ω, densityLinear A P U p.2 p.1 ∂μ.prod μ) =
      ∫ p : Ω × Ω, densityLinear A P U p.1 p.2 ∂μ.prod μ :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
      (MeasurableEquiv.prodComm (α := Ω) (β := Ω)).measurableEmbedding
      (fun p : Ω × Ω => densityLinear A P U p.1 p.2)
  have hAdj := measurable_adjacency A P U hA hP hU
  have hAdjReal : Measurable (fun p : (Ω × Bool) × (Ω × Bool) =>
      if adjacency A P U p.1 p.2 = true then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_eq_fun hAdj measurable_const) measurable_const
  unfold FiniteCappedSamplingCost.physicalDensity
  rw [integral_marked alpha (fun x y => if adjacency A P U x y = true then (1 : ℝ) else 0) hAdjReal 1
    (fun x y => by cases ha : adjacency A P U x y <;> norm_num [ha])]
  simp_rw [density_coins A P U hdis hAsym]
  have he := integral_add hG ((hlin.add hlinSwap).const_mul (alpha : ℝ))
  simp only [Pi.add_apply, G] at he
  rw [he, integral_const_mul, integral_add hlin hlinSwap, hswap]
  ring
end Erdos1017.DominantAtomMarkedEdit
end
end
-- DominantAtomMarkedEditCorrection
section
noncomputable section
open Filter
open scoped Topology
namespace Erdos1017.Variation
def markingCorrectionFactor (a b c d e t : ℝ) : ℝ :=
  correctionFactor a (b + c * t ^ 2) 0 (d + e * t ^ 2) t
theorem markingCorrectionFactor_continuousAt_zero (a b c d e : ℝ) (hb : 0 < b) :
    ContinuousAt (markingCorrectionFactor a b c d e) 0 := by
  exact editCorrectionFactor_continuousAt_zero a b c d e hb
theorem markingCorrectionFactor_solves_eventually (a b c d e : ℝ) (hb : 0 < b) :
    ∀ᶠ t in 𝓝 (0 : ℝ), a * t ^ 2 +
      (b + c * t ^ 2) * (t ^ 2 * markingCorrectionFactor a b c d e t) +
      (d + e * t ^ 2) * (t ^ 2 * markingCorrectionFactor a b c d e t) ^ 2 = 0 := by
  have hdisc : Continuous (fun t : ℝ =>
      (b + c * t ^ 2) ^ 2 - 4 * (d + e * t ^ 2) * a * t ^ 2) := by fun_prop
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < (b + c * t ^ 2) ^ 2 - 4 * (d + e * t ^ 2) * a * t ^ 2 :=
    hdisc.continuousAt.eventually (lt_mem_nhds (by simpa using sq_pos_of_pos hb))
  have hden : Continuous (fun t : ℝ => b + c * t ^ 2 +
      Real.sqrt ((b + c * t ^ 2) ^ 2 - 4 * (d + e * t ^ 2) * a * t ^ 2)) := by fun_prop
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), b + c * t ^ 2 +
      Real.sqrt ((b + c * t ^ 2) ^ 2 - 4 * (d + e * t ^ 2) * a * t ^ 2) ≠ 0 := by
    apply hden.continuousAt.eventually_ne
    simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
      sub_zero, Real.sqrt_sq hb.le]
    linarith
  filter_upwards [hd, hn] with t ht hne
  have hs := Real.sq_sqrt ht.le
  dsimp only [markingCorrectionFactor, correctionFactor]
  simp only [mul_zero, zero_mul, add_zero]
  generalize hr : Real.sqrt ((b + c * t ^ 2) ^ 2 - 4 * (d + e * t ^ 2) * a * t ^ 2) = r at hs hne ⊢
  generalize hq : b + c * t ^ 2 = q at hs hne ⊢
  generalize hv : d + e * t ^ 2 = v at hs ⊢
  field_simp [hne]
  linear_combination a * t ^ 2 * hs
set_option maxHeartbeats 620000 in
theorem marking_sign_of_local_max
    (a b c d e A A₂ B C C₂ D E E₂ m : ℝ) (hb : 0 < b) (hB : B = m * b)
    (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ alpha s : ℝ, 0 ≤ alpha → alpha < ε → |s| < ε →
      a * alpha + (b + c * alpha) * s + (d + e * alpha) * s ^ 2 = 0 →
      A * alpha + A₂ * alpha ^ 2 + (B + C * alpha + C₂ * alpha ^ 2) * s +
        (D + E * alpha + E₂ * alpha ^ 2) * s ^ 2 ≤ 0) : A - m * a ≤ 0 := by
  let k := markingCorrectionFactor a b c d e
  have hk : ContinuousAt k 0 := markingCorrectionFactor_continuousAt_zero a b c d e hb
  have hsmallalpha : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 < ε :=
    (show ContinuousAt (fun t : ℝ => t ^ 2) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hε))
  have hsmalls : ∀ᶠ t in 𝓝 (0 : ℝ), |t ^ 2 * k t| < ε :=
    (show ContinuousAt (fun t : ℝ => |t ^ 2 * k t|) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hε))
  let H : ℝ → ℝ := fun t => (A - m * a) + A₂ * t ^ 2 +
    (C - m * c) * t ^ 2 * k t + C₂ * t ^ 4 * k t +
    (D - m * d) * t ^ 2 * (k t) ^ 2 +
    (E - m * e) * t ^ 4 * (k t) ^ 2 + E₂ * t ^ 6 * (k t) ^ 2
  have continuousPoly (g : ℝ → ℝ) (hg : ContinuousAt g 0) :
      ContinuousAt (fun t => (A - m * a) + A₂ * t ^ 2 +
    (C - m * c) * t ^ 2 * g t + C₂ * t ^ 4 * g t +
    (D - m * d) * t ^ 2 * (g t) ^ 2 +
    (E - m * e) * t ^ 4 * (g t) ^ 2 + E₂ * t ^ 6 * (g t) ^ 2) 0 := by fun_prop
  have hH : ContinuousAt H 0 := continuousPoly k hk
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 (A - m * a)) := by
    simpa [H] using hH.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, hsmallalpha.filter_mono nhdsWithin_le_nhds,
    hsmalls.filter_mono nhdsWithin_le_nhds,
    (markingCorrectionFactor_solves_eventually a b c d e hb).filter_mono nhdsWithin_le_nhds]
    with t ht hsmallalpha hsmalls hroot
  have hcost := hmax (t ^ 2) (t ^ 2 * k t) (sq_nonneg t) hsmallalpha hsmalls hroot
  have hmul : t ^ 2 * H t ≤ 0 := by
    dsimp only [H]
    rw [hB] at hcost
    linear_combination hcost - m * hroot
  exact nonpos_of_mul_nonpos_right hmul (sq_pos_of_pos ht)
end Erdos1017.Variation
end
end
-- DominantAtomMarkedEditVariation
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem pairIntegral_vertexWeight_curve (u : Variation.WeightDirections μ) (s : ℝ)
    (hs : ‖s • u‖ < 1) (K : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (B : ℝ) (hB : ∀ x y, ‖K x y‖ ≤ B) :
    (∫ p : Ω × Ω, K p.1 p.2
      ∂(weightedMeasure (μ := μ) (Variation.vertexWeight (s • u))).prod
        (weightedMeasure (μ := μ) (Variation.vertexWeight (s • u)))) =
      (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) +
        s * (∫ p : Ω × Ω, K p.1 p.2 * Variation.directionToL2 u p.1 +
          K p.1 p.2 * Variation.directionToL2 u p.2 ∂μ.prod μ) +
        s ^ 2 * (∫ p : Ω × Ω, K p.1 p.2 * Variation.directionToL2 u p.2 *
          Variation.directionToL2 u p.1 ∂μ.prod μ) := by
  have hbound : ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B := Eventually.of_forall (fun p => hB _ _)
  have hu := (Lp.memLp (Variation.directionToL2 u)).integrable (by norm_num)
  have hi : Integrable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound hK.aestronglyMeasurable B hbound
  have hfirst : Integrable (fun p : Ω × Ω => K p.1 p.2 * Variation.directionToL2 u p.1) (μ.prod μ) := by
    simpa only [mul_one] using KernelOperator.integrable_kernel_bilinear hK.aestronglyMeasurable
      hbound (integrable_const (1 : ℝ)) hu
  have hsecond : Integrable (fun p : Ω × Ω => K p.1 p.2 * Variation.directionToL2 u p.2) (μ.prod μ) := by
    simpa only [mul_one] using KernelOperator.integrable_kernel_bilinear hK.aestronglyMeasurable
      hbound hu (integrable_const (1 : ℝ))
  have hquad := KernelOperator.integrable_kernel_bilinear hK.aestronglyMeasurable hbound hu hu
  rw [integral_weightedMeasure_prod _ (Lp.aestronglyMeasurable _).aemeasurable
    (Variation.vertexWeight_nonnegative _ hs)]
  have he : (fun p : Ω × Ω => K p.1 p.2 * Variation.vertexWeight (s • u) p.2 *
      Variation.vertexWeight (s • u) p.1) =ᵐ[μ.prod μ]
      fun p => K p.1 p.2 + s * (K p.1 p.2 * Variation.directionToL2 u p.1 +
        K p.1 p.2 * Variation.directionToL2 u p.2) +
        s ^ 2 * (K p.1 p.2 * Variation.directionToL2 u p.2 * Variation.directionToL2 u p.1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (vertexWeight_curve_ae u s),
      Measure.quasiMeasurePreserving_snd.ae (vertexWeight_curve_ae u s)] with p hp hq
    rw [hp, hq]
    ring
  have hadd := integral_add (hi.add ((hfirst.add hsecond).const_mul s)) (hquad.const_mul (s ^ 2))
  have hfirstadd := integral_add hi ((hfirst.add hsecond).const_mul s)
  simp only [Pi.add_apply] at hadd hfirstadd
  rw [integral_congr_ae he, hadd, hfirstadd, integral_const_mul, integral_const_mul]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem dominant_marked_cost_payment (W : Model Ω μ) {m d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (I P U : Set Ω)
    (hI : MeasurableSet I) (hP : MeasurableSet P) (hUmeas : MeasurableSet U)
    (hU : U ⊆ DominantAtomMarkedEdit.exterior I P) (hIP : Disjoint I P)
    (hIPmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ P →
      PhysicalRepresentative.adjacency W m p.1 p.2 = false)
    (hUPmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ U → p.2 ∈ P →
      PhysicalRepresentative.adjacency W m p.1 p.2 = false) :
    -m * (∫ p : Ω × Ω, DominantAtomMarkedEdit.densityLinear
      (PhysicalRepresentative.adjacency W m) P U p.1 p.2 ∂μ.prod μ) ≤
        ∫ p : Ω × Ω, DominantAtomMarkedEdit.costLinear
          (PhysicalRepresentative.charge W m) I P U p.1 p.2 ∂μ.prod μ := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let K := DominantAtomMarkedEdit.densityLinear A P U
  let R := DominantAtomMarkedEdit.costLinear Y I P U
  let Q := DominantAtomMarkedEdit.costQuadratic Y U
  have hA := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hK := DominantAtomMarkedEdit.measurable_densityLinear A P U hA hP hUmeas
  have hR := DominantAtomMarkedEdit.measurable_costLinear Y I P U hY hI hP hUmeas
  have hQ := DominantAtomMarkedEdit.measurable_costQuadratic Y U hY hUmeas
  have hstructure := hW.strict_gap_structure hd hgap
  have hdis : Disjoint U P := disjoint_left.mpr (fun _ hu hp => hU hu (Or.inr hp))
  have hfull := PhysicalRepresentative.full_feasible W hW.full m hstructure.strict_support hW.deterministic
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
  let first := fun H : Ω → Ω → ℝ => ∫ p : Ω × Ω,
    H p.1 p.2 * Variation.directionToL2 u p.1 + H p.1 p.2 * Variation.directionToL2 u p.2 ∂μ.prod μ
  let second := fun H : Ω → Ω → ℝ => ∫ p : Ω × Ω,
    H p.1 p.2 * Variation.directionToL2 u p.2 * Variation.directionToL2 u p.1 ∂μ.prod μ
  let a := ∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ
  let R₀ := ∫ p : Ω × Ω, R p.1 p.2 ∂μ.prod μ
  let Q₀ := ∫ p : Ω × Ω, Q p.1 p.2 ∂μ.prod μ
  let b := Variation.weightFirstVariation (adjacencyOperator W) u / 2
  let d₂ := Variation.weightSecondVariation (adjacencyOperator W) u u / 2
  let B := Variation.weightFirstVariation (chargeOperator W) u / 2
  let D := Variation.weightSecondVariation (chargeOperator W) u u / 2
  let ε := 1 / (‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  have hεeq : ε * (‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity)
  have hεle : ε ≤ 1 := (div_le_one (by positivity : 0 < ‖u‖ + 1)).mpr (by linarith [norm_nonneg u])
  have hsign : -R₀ - m * a ≤ 0 := by
    apply Variation.marking_sign_of_local_max a b (first K) d₂ (second K)
      (-R₀) Q₀ B (-first R) (first Q) D (-second R) (second Q) m
      (by dsimp only [b]; linarith) (by dsimp only [B, b]; linarith) ε hε
    intro alpha s halpha hsmallalpha hs hroot
    have hnorm : ‖s • u‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_right hs.le (norm_nonneg u)
      nlinarith only [hmul, hεeq, hs, norm_nonneg u]
    let ν := weightedMeasure (μ := μ) (Variation.vertexWeight (s • u))
    let : IsProbabilityMeasure ν := weightedMeasure_probability
      ((Lp.memLp (Variation.vertexWeight (s • u))).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative _ hnorm) (Variation.vertexWeight_integral _)
    have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
    let alpha' : unitInterval := ⟨alpha, halpha, hsmallalpha.le.trans hεle⟩
    have hden := DominantAtomMarkedEdit.density_marked (μ := ν) alpha' A P U hA hP hUmeas hdis
      (PhysicalRepresentative.adjacency_symm W m)
    have hcost := DominantAtomMarkedEdit.objective_marked (μ := ν) alpha' Y I P U hY hI hP hUmeas
      hU (PhysicalRepresentative.charge_symm W m) 3 (by norm_num) (PhysicalRepresentative.charge_bound W m)
    have hdold := physicalDensity_vertexWeight_curve W m hstructure.strict_support u s hnorm
    have hcold := physicalObjective_vertexWeight_curve W m hstructure.strict_support u s hnorm
    have hKcurve := pairIntegral_vertexWeight_curve u s hnorm K hK 1
      (DominantAtomMarkedEdit.densityLinear_bound A P U)
    have hRcurve := pairIntegral_vertexWeight_curve u s hnorm R hR 6
      (by
        intro x y
        simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using
          DominantAtomMarkedEdit.costLinear_bound Y I P U 3 (by norm_num)
            (PhysicalRepresentative.charge_bound W m) x y)
    have hQcurve := pairIntegral_vertexWeight_curve u s hnorm Q hQ 3
      (DominantAtomMarkedEdit.costQuadratic_bound Y U 3 (by norm_num) (PhysicalRepresentative.charge_bound W m))
    rw [hW.density_eq] at hdold
    rw [hW.objective_eq] at hcold
    change FiniteCappedSamplingCost.physicalDensity ν A = d + _ at hdold
    change FiniteCappedSamplingCost.physicalObjective ν Y = c + _ at hcold
    change (∫ p : Ω × Ω, K p.1 p.2 ∂ν.prod ν) = a + s * first K + s ^ 2 * second K at hKcurve
    change (∫ p : Ω × Ω, R p.1 p.2 ∂ν.prod ν) = R₀ + s * first R + s ^ 2 * second R at hRcurve
    change (∫ p : Ω × Ω, Q p.1 p.2 ∂ν.prod ν) = Q₀ + s * first Q + s ^ 2 * second Q at hQcurve
    rw [hdold, hKcurve] at hden
    rw [hcold, hRcurve, hQcurve] at hcost
    have hdeneq : FiniteCappedSamplingCost.physicalDensity (universalMeasure ν alpha')
        (DominantAtomMarkedEdit.adjacency A P U) = d := by
      rw [hden]
      change d + _ + alpha * (a + s * first K + s ^ 2 * second K) = d
      dsimp only [b, d₂] at hroot
      nlinarith only [hroot]
    have hmax := DominantAtomMarkedEdit.objective_le_densityLimit_ac A Y I P U hA hY hI hP hUmeas hU hIP
      (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.charge_symm W m)
      3 (by norm_num) (PhysicalRepresentative.charge_bound W m)
      (PhysicalRepresentative.charge_zero_of_nonedge W m) hIPmiss hUPmiss hfull ν hac alpha'
    rw [hdeneq, ← hW.optimal, hcost] at hmax
    dsimp only [R₀, Q₀, B, D]
    change _ ≤ c at hmax
    nlinarith only [hmax]
  change -m * a ≤ R₀
  linarith only [hsign]
end Erdos1017.CappedModel
end
end
-- BenchmarkSplitCubicEnvelopes
section
namespace Erdos1017.Benchmark
private theorem splitPolynomial_le_cell_cubic (j : ℕ) (hj : 1 ≤ j) {r : ℝ}
    (hr : r ∈ Set.Icc (1 / ((j : ℝ) + 1)) (1 / (j : ℝ))) :
    splitPolynomial j r ≤ r ^ 2 - r ^ 3 + r ^ 3 / (4 * ((j : ℝ) + 1)) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hr1 : r ≤ 1 := hr.2.trans (by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hj1)
  have hlow : 0 ≤ ((j : ℝ) + 1) * r - 1 := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mp hr.1
    nlinarith
  have hid : 4 * (j : ℝ) * ((j : ℝ) + 1) *
      (r ^ 2 - r ^ 3 + r ^ 3 / (4 * ((j : ℝ) + 1)) - splitPolynomial j r) =
        r ^ 2 * (((j : ℝ) + 1) * r - 1) +
          (1 - r) * ((2 * (j : ℝ) + 1) * r - 2) ^ 2 := by
    unfold splitPolynomial
    have hjn : (j : ℝ) ≠ 0 := ne_of_gt hj0
    have hjn1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hnonneg := add_nonneg (mul_nonneg (sq_nonneg r) hlow)
    (mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg ((2 * (j : ℝ) + 1) * r - 2)))
  rw [← hid] at hnonneg
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity :
    (0 : ℝ) < 4 * (j : ℝ) * ((j : ℝ) + 1))).mp hnonneg)
private theorem exists_closed_cell_above_index (k : ℕ) (hk : 1 ≤ k) {r : ℝ}
    (hr0 : 0 < r) (hrk : r ≤ 1 / (k : ℝ)) :
    ∃ j : ℕ, k ≤ j ∧ r ∈ Set.Icc (1 / ((j : ℝ) + 1)) (1 / (j : ℝ)) := by
  let j := ⌊1 / r⌋₊
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkr : (k : ℝ) ≤ 1 / r := by
    apply (le_div_iff₀ hr0).mpr
    have h := (le_div_iff₀ hk0).mp hrk
    nlinarith
  have hjk : k ≤ j := Nat.le_floor hkr
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  refine ⟨j, hjk, ?_, ?_⟩
  · apply le_of_lt
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr
    have h := (div_lt_iff₀ hr0).mp (Nat.lt_floor_add_one (1 / r))
    nlinarith
  · apply (le_div_iff₀ hj0).mpr
    have h := (le_div_iff₀ hr0).mp (Nat.floor_le (one_div_nonneg.mpr hr0.le))
    nlinarith
private theorem splitValue_le_indexed_cubic (k : ℕ) (hk : 1 ≤ k) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / (k : ℝ))) :
    splitValue r ≤ r ^ 2 * (1 - (1 - 1 / (4 * ((k : ℝ) + 1))) * r) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · norm_num [splitValue]
  obtain ⟨j, hjk, hcell⟩ := exists_closed_cell_above_index k hk hr0 hr.2
  have hj : 1 ≤ j := hk.trans hjk
  have hvalue : splitValue r = splitPolynomial j r := by
    have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj
    have hcell' : r ∈ Set.Icc
        (1 / (((j - 1 : ℕ) : ℝ) + 2)) (1 / (((j - 1 : ℕ) : ℝ) + 1)) := by
      rw [Nat.cast_sub hj, Nat.cast_one]
      convert hcell using 1
      congr 1 <;> ring
    simpa only [hsub] using splitValue_on_cell (j - 1) hcell'
  have hden : 4 * ((k : ℝ) + 1) ≤ 4 * ((j : ℝ) + 1) := by
    have hcast : (k : ℝ) ≤ j := by exact_mod_cast hjk
    linarith
  have hrecip := one_div_le_one_div_of_le
    (by positivity : (0 : ℝ) < 4 * ((k : ℝ) + 1)) hden
  have hcorrection := mul_le_mul_of_nonneg_left hrecip (pow_nonneg hr.1 3)
  calc
    splitValue r = splitPolynomial j r := hvalue
    _ ≤ r ^ 2 - r ^ 3 + r ^ 3 / (4 * ((j : ℝ) + 1)) :=
      splitPolynomial_le_cell_cubic j hj hcell
    _ ≤ r ^ 2 - r ^ 3 + r ^ 3 / (4 * ((k : ℝ) + 1)) := by
      simpa only [div_eq_mul_inv, one_mul] using add_le_add (le_refl (r ^ 2 - r ^ 3)) hcorrection
    _ = r ^ 2 * (1 - (1 - 1 / (4 * ((k : ℝ) + 1))) * r) := by ring
theorem splitValue_le_seven_eighths {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    splitValue r ≤ r ^ 2 * (1 - (7 / 8) * r) := by
  have h := splitValue_le_indexed_cubic 1 (by norm_num) (r := r) (by simpa using hr)
  norm_num at h
  exact h
theorem splitValue_le_fifteen_sixteenths {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    splitValue r ≤ r ^ 2 * (1 - (15 / 16) * r) := by
  have h := splitValue_le_indexed_cubic 3 (by norm_num) hr
  norm_num at h
  exact h
theorem splitValue_le_nineteen_twentieths {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    splitValue r ≤ r ^ 2 * (1 - (19 / 20) * r) := by
  have h := splitValue_le_indexed_cubic 4 (by norm_num) hr
  norm_num at h
  exact h
end Erdos1017.Benchmark
end
-- BenchmarkCuspThreePeakFloor
section
namespace Erdos1017.Benchmark
theorem splitValue_theta_le_one_twentySeventh {A : ℝ}
    (hA : A ∈ Set.Icc (0 : ℝ) (11 / 39)) :
    2 * splitValue A - A ^ 2 ≤ 1 / 27 := by
  rcases le_total A (1 / 4) with hsmall | hlarge
  · have hcurve := splitValue_le_nineteen_twentieths ⟨hA.1, hsmall⟩
    have hAsq : A ^ 2 ≤ A / 4 := by nlinarith only [hA.1, hsmall]
    have hcoef : 0 ≤ 21 / 160 + (21 / 40) * A - (19 / 10) * A ^ 2 := by
      nlinarith only [hAsq, hA.1]
    have hpaid := mul_nonneg (by linarith only [hsmall] : (0 : ℝ) ≤ 1 / 4 - A) hcoef
    nlinarith only [hcurve, hpaid]
  · have hcell : A ∈ Set.Icc (1 / (((2 : ℕ) : ℝ) + 2)) (1 / (((2 : ℕ) : ℝ) + 1)) :=
      ⟨by linarith only [hlarge], by linarith only [hA.2]⟩
    rw [splitValue_on_cell 2 hcell]
    norm_num [splitPolynomial]
    have hpaid := mul_nonneg (by linarith only [hA.2] : (0 : ℝ) ≤ 11 / 39 - A)
      (by linarith only [hA.2] : (0 : ℝ) ≤ 1 / 3 - A)
    nlinarith only [hpaid]
end Erdos1017.Benchmark
end
-- FullSplitCuspContact
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.split_cusp_strict_slope
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (k : ℕ) (hk : 3 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    -m ∈ Ioo (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)) (2 - 2 / (k : ℝ)) ∧
      2 - 2 / (k : ℝ) < 2 := by
  subst d
  have hband := Benchmark.split_cusp_mem_band k hk
  have hd : (1 - 1 / (k : ℝ) ^ 2) / 2 ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
    ⟨by linarith [hband.1, Benchmark.epsilonStar_lt_tenth], hband.2⟩
  have hleft : HasDerivWithinAt benchmark (-(2 - 2 / (k : ℝ)))
      (Iic ((1 - 1 / (k : ℝ) ^ 2) / 2)) ((1 - 1 / (k : ℝ) ^ 2) / 2) :=
    (Benchmark.split_cusp_left_hasDerivAt k hk).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (Benchmark.benchmark_split_cusp_left_eventually k hk) (Set.mem_Iic.mpr le_rfl)
  have hright : HasDerivWithinAt benchmark
      (-(2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)))
      (Ici ((1 - 1 / (k : ℝ) ^ 2) / 2)) ((1 - 1 / (k : ℝ) ^ 2) / 2) :=
    (Benchmark.split_cusp_right_hasDerivAt k hk).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (Benchmark.benchmark_split_cusp_right_eventually k hk) (Set.mem_Ici.mpr le_rfl)
  have hbracket := hW.multiplier_mem_one_sided_slopes_of_strict_gap
    hd hgap hglobal hleft hright
  have hneleft := hW.multiplier_ne_left_concave_slope_of_strict_gap hd hgap hglobal
    (Benchmark.splitDensityExtension (k - 1))
    (Benchmark.splitDensityExtension_contDiffAt (k - 1) hd.2)
    (Benchmark.splitDensityExtension_second_deriv_neg (k - 1) (by omega) hd.2).le
    (Benchmark.benchmark_split_cusp_left_eventually k hk).symm
  have hneright := hW.multiplier_ne_right_concave_slope_of_strict_gap hd hgap hglobal
    (Benchmark.splitDensityExtension k)
    (Benchmark.splitDensityExtension_contDiffAt k hd.2)
    (Benchmark.splitDensityExtension_second_deriv_neg k (by omega) hd.2).le
    (Benchmark.benchmark_split_cusp_right_eventually k hk).symm
  rw [(Benchmark.split_cusp_left_hasDerivAt k hk).deriv] at hneleft
  rw [(Benchmark.split_cusp_right_hasDerivAt k hk).deriv] at hneright
  have hstrictleft := lt_of_le_of_ne hbracket.1 hneleft.symm
  have hstrictright := lt_of_le_of_ne hbracket.2 hneright
  exact ⟨⟨by linarith, by linarith⟩, Benchmark.split_cusp_upper_slope_lt_two k (by omega)⟩
theorem FullStationaryClass.split_cusp_gamma_margin
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (k : ℕ) (hk : 3 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    0 < (2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2 ∧
      (2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2 < 2 * (c - m * d) + m := by
  have hslope := (hW.split_cusp_strict_slope k hk hdk hgap hglobal).1.2
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hband : d ∈ Ioo (1 / 2 - Benchmark.epsilonStar) (1 / 2) := by
    rw [hdk]
    exact Benchmark.split_cusp_mem_band k hk
  have hsqrt : Real.sqrt (1 - 2 * d) = 1 / (k : ℝ) := by
    rw [hdk]
    have heq : 1 - 2 * ((1 - 1 / (k : ℝ) ^ 2) / 2) = (1 / (k : ℝ)) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hvalue : benchmark d = ((k : ℝ) - 1) / (k : ℝ) ^ 3 := by
    rw [(Benchmark.benchmark_split_eventually hband).eq_of_nhds, hsqrt]
    exact Benchmark.splitValue_reciprocal k (by omega)
  have hmargin : 0 < (2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2 :=
    div_pos (by linarith) (sq_pos_of_pos hk0)
  refine ⟨hmargin, ?_⟩
  have hid : 2 * (c - m * d) + m -
      (2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2 =
        2 * (c - ((k : ℝ) - 1) / (k : ℝ) ^ 3) := by
    rw [hdk]
    field_simp
    ring
  rw [hvalue] at hgap
  linarith
end Erdos1017.CappedModel
end
end
-- SelectedCuspAtomGuards
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.cusp_contact_parameters
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (k : ℕ) (hk : 3 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    d ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      -m ∈ Ioo (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)) (2 - 2 / (k : ℝ)) ∧
      -m ∈ Ioo (5 / 6 : ℝ) 2 ∧ 0 < 2 * (c - m * d) + m ∧
      (2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2 < 2 * (c - m * d) + m := by
  obtain ⟨hslope, hupper⟩ := hW.split_cusp_strict_slope k hk hdk hgap hglobal
  obtain ⟨hmargin, hfloor⟩ := hW.split_cusp_gamma_margin k hk hdk hgap hglobal
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdk]
    have hband := Benchmark.split_cusp_mem_band k hk
    exact ⟨by linarith [hband.1, Benchmark.epsilonStar_lt_tenth], hband.2⟩
  have hlower : 5 / 6 < -m := by
    by_cases hk3 : k = 3
    · subst k
      norm_num at hslope
      exact hslope.1
    · have hlow := Benchmark.split_cusp_lower_slope_ge_eleven_tenths k (by omega)
      linarith [hslope.1]
  exact ⟨hd, hslope, ⟨hlower, hslope.2.trans hupper⟩, hmargin.trans hfloor, hfloor⟩
theorem FullStationaryClass.cusp_independent_set_contact_guards
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (k : ℕ) (hk : 3 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (I : Set Ω) (hI : MeasurableSet I)
    (hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I), adjacencyKernel W p.1 p.2 = 0) :
    -m ∈ Ioo (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)) (2 - 2 / (k : ℝ)) ∧
      -m ∈ Ioo (5 / 6 : ℝ) 2 ∧ 0 < 2 * (c - m * d) + m ∧
      (2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2 < 2 * (c - m * d) + m ∧
      (μ.real I) ^ 2 ≤ 1 / (k : ℝ) ^ 2 ∧ μ.real I ≤ 1 / (k : ℝ) ∧
      μ.real I * (1 + m) < 2 * (2 * (c - m * d) + m) ∧
      μ.real I * (1 + m) / (2 * (c - m * d) + m) < 2 := by
  obtain ⟨_, hslope, hell, hgamma, hfloor⟩ := hW.cusp_contact_parameters k hk hdk hgap hglobal
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsq := independent_set_mass_sq_le_missing_density W I hI hind
  rw [hW.density_eq, hdk] at hsq
  have hsquare : (μ.real I) ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by linarith only [hsq]
  have hrecip : 0 ≤ 1 / (k : ℝ) := by positivity
  have hmass : μ.real I ≤ 1 / (k : ℝ) := by
    apply (sq_le_sq₀ measureReal_nonneg hrecip).mp
    simpa only [one_div_pow] using hsquare
  have hbonus : μ.real I * (1 + m) < 2 * (2 * (c - m * d) + m) := by
    by_cases hdelta : 0 ≤ 1 + m
    · by_cases hk3 : k = 3
      · subst k
        norm_num at hmass hfloor
        have hprod := mul_nonneg (sub_nonneg.mpr hmass) hdelta
        nlinarith only [hprod, hfloor, hell.1]
      · have hlow := Benchmark.split_cusp_lower_slope_ge_eleven_tenths k (by omega)
        have hpenalty : 1 < -m := by linarith [hslope.1]
        linarith
    · have hnonpos := mul_nonpos_of_nonneg_of_nonpos (measureReal_nonneg (μ := μ) (s := I))
        (le_of_not_ge hdelta)
      linarith
  exact ⟨hslope, hell, hgamma, hfloor, hsquare, hmass, hbonus,
    (div_lt_iff₀ hgamma).mpr (by linarith only [hbonus])⟩
end Erdos1017.CappedModel
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {W : Model Ω μ} {m : ℝ}
theorem cusp_atom_contact_guards (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (k : ℕ) (hk : 3 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    -m ∈ Ioo (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)) (2 - 2 / (k : ℝ)) ∧
      -m ∈ Ioo (5 / 6 : ℝ) 2 ∧ 0 < 2 * (c - m * d) + m ∧
      (2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2 < 2 * (c - m * d) + m ∧
      (S.originalAtomMass r) ^ 2 ≤ 1 / (k : ℝ) ^ 2 ∧ S.originalAtomMass r ≤ 1 / (k : ℝ) ∧
      S.originalAtomMass r * (1 + m) < 2 * (2 * (c - m * d) + m) ∧
      S.originalAtomMass r * (1 + m) / (2 * (c - m * d) + m) < 2 :=
  hW.cusp_independent_set_contact_guards k hk hdk hgap hglobal
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1 (S.hfibers r.val r.property).2.2.1
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeLowSlopePeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
theorem cusp_three_low_slope_peak_bounds (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i) :
    -m ∈ Ioo (5 / 6 : ℝ) 1 ∧ 11 / 39 < S.originalAtomMass i ∧
      2 / 9 < 3 * (S.originalAtomMass i) ^ 2 := by
  have hdk' : d = (1 - 1 / (3 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  obtain ⟨hd, hslope, _, _, hmargin⟩ := hW.cusp_contact_parameters 3 (by norm_num) hdk' hgap hglobal
  norm_num at hslope hmargin
  have hc : 2 / 27 < c := by rw [hdk] at hmargin; nlinarith only [hmargin]
  obtain ⟨hDelta, j, hA, hside, hj, _, _, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hret := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  change S.forwardClassMass q i = S.originalAtomMass i at hret
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hmax (j : S.I) : S.forwardClassMass q j ≤ S.forwardClassMass q i := by
    by_cases hji : j = i
    · rw [hji]
    · have hsep := (hpeak q hq).2.2 j hji
      linarith only [hsep, hDelta]
  have hcost := MultipartiteClassMasses.objective_le_split_add_tail hq.endpoint
    (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp) i (hpeak q hq).1 hmax
  change objective hq.endpoint ≤ Benchmark.splitValue (S.forwardClassMass q i) +
    (1 - 2 * density hq.endpoint - (S.forwardClassMass q i) ^ 2) / 2 at hcost
  rw [hret] at hcost
  have hbudget := hq.endpoint_budget hW
  have henergy := hq.energy_nonnegative hW hd hgap
  have hdensity := hq.endpoint_density_gt hW hd hgap
  have htail := mul_pos (by linarith only [hell] : 0 < 1 + m)
    (by rw [hdk] at hdensity; linarith only [hdensity] :
      0 < 1 / 9 - (1 - 2 * density hq.endpoint))
  have hforward : 2 * c + kernelEnergy (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ q) ≤
      (2 * Benchmark.splitValue (S.originalAtomMass i) - (S.originalAtomMass i) ^ 2) + 1 / 9 := by
    rw [hdk] at hbudget
    nlinarith only [hcost, hbudget, htail]
  have hmass : 11 / 39 < S.originalAtomMass i := by
    by_contra hn
    have hcurve := Benchmark.splitValue_theta_le_one_twentySeventh ⟨hA.le, le_of_not_gt hn⟩
    linarith only [hc, hforward, henergy, hcurve]
  refine ⟨⟨hslope.1, hell⟩, hmass, ?_⟩
  nlinarith only [hmass, hA]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeLowSlopeGeometry
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def cuspThreeMissingRegion (S : SelectedHighLowStructure W m) (i : S.I) : Set Ω :=
  {x | S.ρ x = i.val}ᶜ \ S.rootNeighborhood i
theorem measurableSet_cuspThreeMissingRegion (S : SelectedHighLowStructure W m) (i : S.I) :
    MeasurableSet (S.cuspThreeMissingRegion i) :=
  (S.hfibers i.val i.property).1.compl.diff (S.measurableSet_rootNeighborhood i)
theorem cuspThreeMissingRegion_eq_missingSet (S : SelectedHighLowStructure W m) (i : S.I) :
    S.cuspThreeMissingRegion i = wholeFiberMissingSet S.ρ i.val := by
  ext x
  change (S.ρ x ≠ i.val ∧ ¬(S.ρ x ≠ i.val ∧ 0 < i.val x)) ↔
    S.ρ x ≠ i.val ∧ i.val x ≤ 0
  constructor
  · intro hx
    exact ⟨hx.1, le_of_not_gt (fun hp => hx.2 ⟨hx.1, hp⟩)⟩
  · intro hx
    exact ⟨hx.1, fun hp => not_lt_of_ge hx.2 hp.2⟩
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {d c : ℝ}
theorem cusp_three_low_slope_missing_region (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1)) :
    0 < μ.real (S.cuspThreeMissingRegion i) ∧
      (∀ᵐ x ∂μ.restrict (S.cuspThreeMissingRegion i), x ∈ S.L ∧
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x < wholeRowDegree i.val) ∧
      S.originalAtomMass i + μ.real (S.cuspThreeMissingRegion i) < 1 / 3 ∧
      μ.real (S.cuspThreeMissingRegion i) < 2 / 39 ∧
      ∃ (q : Ω × Ω → ℝ) (_hq : S.IsFullForwardFlow q),
        (∀ p, p.2 ∈ S.cuspThreeMissingRegion i → q p =
          {x | S.ρ x = i.val}.indicator (fun _ => 1 / S.originalAtomMass i) p.1) ∧
        (∀ᵐ p ∂μ.prod μ, p.2 ∉ S.cuspThreeMissingRegion i →
          q p ≠ 0 → S.ρ p.1 ≠ i.val) ∧
        S.forwardClassMass q i = S.originalAtomMass i + μ.real (S.cuspThreeMissingRegion i) := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  obtain ⟨_, hfloor, _⟩ := S.cusp_three_low_slope_peak_bounds i hdk hW hgap hglobal hell hpeak
  obtain ⟨hDelta, j, hA, hside, hj, _, _, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  have hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H := by
    rcases hside with hH | hN
    · exact hH
    · exact False.elim (hnonuniv (S.neutral_atom_adjacency i hW hd hgap hN))
  let J := S.cuspThreeMissingRegion i
  have hJpos : 0 < μ.real J := by
    by_contra hn
    have hnull : μ J = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
      (le_antisymm (le_of_not_gt hn) measureReal_nonneg)
    have hnot : ∀ᵐ x ∂μ, x ∉ J := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hnull
    apply hnonuniv
    filter_upwards [S.ae_original_root_adjacency i hW hd hgap,
      Measure.quasiMeasurePreserving_snd.ae hnot] with p hp hj hi
    rw [hp hi]
    by_cases hsame : S.ρ p.2 = i.val
    · have hn : p.2 ∉ S.rootNeighborhood i := fun hn => hn.1 hsame
      simp only [hsame, hn, ite_true, ite_false]
    · have hn : p.2 ∈ S.rootNeighborhood i := by
        by_contra hn
        exact hj ⟨hsame, hn⟩
      simp only [hsame, hn, ite_true, ite_false]
  have hlow : ∀ᵐ x ∂μ.restrict J, x ∈ S.L ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x < wholeRowDegree i.val := by
    dsimp [J]
    rw [S.cuspThreeMissingRegion_eq_missingSet i]
    exact S.ae_missingRegion_low_degree_lt hW i.val i.property hhigh
  obtain ⟨hbase, havoid⟩ := S.highAtomAvoidingFlow_properties hW hd hgap i hhigh
  let q := S.atomRedirect i.val (S.highAtomAvoidingFlow i)
  have hq : S.IsFullForwardFlow q := hbase.atomRedirect_of_stationary hW i.val i.property hhigh
  have hmass : S.forwardClassMass q i = S.originalAtomMass i + μ.real J := by
    rw [S.forwardClassMass_eq_fiber]
    dsimp [q, J]
    rw [S.cuspThreeMissingRegion_eq_missingSet i]
    exact hbase.atomRedirect_endpoint_mass hW i.val i.property hhigh
  have hp := hq.classMass_properties
  have hs : Summable (fun j => (S.forwardClassMass q j) ^ 2) :=
    hp.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      nlinarith only [(hp.1 j).1, (hp.1 j).2])
  have hsingle := hs.le_tsum i (fun _ _ => sq_nonneg _)
  rw [← hq.missing_density_eq_classMass_sq hW hd hgap, hmass] at hsingle
  have hdensity := hq.endpoint_density_gt hW hd hgap
  have hsum : S.originalAtomMass i + μ.real J < 1 / 3 := by
    rw [hdk] at hdensity
    nlinarith only [hsingle, hdensity, hA, hJpos]
  have hsmall : μ.real J < 2 / 39 := by linarith only [hsum, hfloor]
  refine ⟨hJpos, hlow, hsum, hsmall, q, hq, ?_, ?_, hmass⟩
  · intro p hp
    change MissingFlow.redirect μ (S.highAtomAvoidingFlow i) {x | S.ρ x = i.val}
      (wholeFiberMissingSet S.ρ i.val) p = _
    have hp' : p.2 ∈ wholeFiberMissingSet S.ρ i.val := by
      rwa [← S.cuspThreeMissingRegion_eq_missingSet i]
    simp only [MissingFlow.redirect, hp', ite_true, originalAtomMass]
  · filter_upwards [havoid] with p hp hn hne
    apply hp
    have hn' : p.2 ∉ wholeFiberMissingSet S.ρ i.val := by
      rwa [← S.cuspThreeMissingRegion_eq_missingSet i]
    simpa only [q, atomRedirect, MissingFlow.redirect, hn', ite_false] using hne
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeDominantPayment
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def cuspThreeDominantAtom (S : SelectedHighLowStructure W m) (i j : S.I) : Set Ω :=
  {x | S.ρ x = j.val} ∩ S.cuspThreeMissingRegion i
def cuspThreeDominantSource (S : SelectedHighLowStructure W m) (i j : S.I) : Set Ω :=
  S.rootNeighborhood i \ S.rootNeighborhood j
theorem measurableSet_cuspThreeDominantAtom (S : SelectedHighLowStructure W m) (i j : S.I) :
    MeasurableSet (S.cuspThreeDominantAtom i j) :=
  (S.hfibers j.val j.property).1.inter (S.measurableSet_cuspThreeMissingRegion i)
theorem measurableSet_cuspThreeDominantSource (S : SelectedHighLowStructure W m) (i j : S.I) :
    MeasurableSet (S.cuspThreeDominantSource i j) :=
  (S.measurableSet_rootNeighborhood i).diff (S.measurableSet_rootNeighborhood j)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem cusp_three_dominant_atom_payment (S : SelectedHighLowStructure W m) (i j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    let P := S.cuspThreeDominantAtom i j
    let U := S.cuspThreeDominantSource i j
    let D := S.rootNeighborhood i
    let R := S.cuspThreeMissingRegion i \ P
    (-m * μ.real P - μ.real R) * μ.real U ≤
      ∫ p in U ×ˢ D, max (PhysicalRepresentative.charge W m p.1 p.2) 0 ∂μ.prod μ := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = i.val}
  let J := S.cuspThreeMissingRegion i
  let P := S.cuspThreeDominantAtom i j
  let U := S.cuspThreeDominantSource i j
  let D := S.rootNeighborhood i
  let R := J \ P
  let E := DominantAtomMarkedEdit.exterior I P
  let T : Ω × Ω → ℝ := fun p => max (Y p.1 p.2) 0
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hJ : MeasurableSet J := S.measurableSet_cuspThreeMissingRegion i
  have hP : MeasurableSet P := S.measurableSet_cuspThreeDominantAtom i j
  have hUmeas : MeasurableSet U := S.measurableSet_cuspThreeDominantSource i j
  have hD : MeasurableSet D := S.measurableSet_rootNeighborhood i
  have hR : MeasurableSet R := hJ.diff hP
  have hE : MeasurableSet E := (hI.union hP).compl
  have hID : Disjoint I D := S.rootNeighborhood_disjoint i
  have hPsub : P ⊆ J := fun _ hp => hp.2
  have hIP : Disjoint I P := disjoint_left.mpr (fun _ hi hp => hp.2.1 hi)
  have hUD : U ⊆ D := fun _ hu => hu.1
  have hUE : U ⊆ E := by
    intro x hx hn
    rcases hn with hi | hp
    · exact disjoint_left.mp hID hi hx.1
    · exact hp.2.2 hx.1
  have hIPmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ P → A p.1 p.2 = false := by
    filter_upwards [S.ae_root_adjacency i hW hd hgap] with p hp hi hj
    exact Bool.eq_false_iff.mpr (fun ha => hj.2.2 ((hp hi).mp ha))
  have hUPmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ U → p.2 ∈ P → A p.1 p.2 = false := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (S.ae_root_adjacency j hW hd hgap)] with p hp hu hj
    apply Bool.eq_false_iff.mpr
    intro ha
    exact hu.2 ((hp hj.1).mp ((PhysicalRepresentative.adjacency_symm W m _ _).trans ha))
  have hpay := dominant_marked_cost_payment W hW hd hgap I P U hI hP hUmeas hUE hIP hIPmiss hUPmiss
  have hY := PhysicalRepresentative.measurable_charge W m
  have hYint : Integrable (fun p : Ω × Ω => Y p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound hY.aestronglyMeasurable 3
      (Eventually.of_forall (fun p => PhysicalRepresentative.charge_bound W m _ _))
  have hT : Measurable T := hY.max measurable_const
  have hT01 (p : Ω × Ω) : T p ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_right _ _, max_le (PhysicalRepresentative.charge_mem_Icc W m _ _).2 (by norm_num)⟩
  have hTint : Integrable T (μ.prod μ) := Integrable.of_bound hT.aestronglyMeasurable 1
    (Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hT01 p).1]
      exact (hT01 p).2))
  have hlin : (∫ p : Ω × Ω, DominantAtomMarkedEdit.densityLinear A P U p.1 p.2 ∂μ.prod μ) =
      μ.real U * μ.real P := by
    have he : (fun p : Ω × Ω => DominantAtomMarkedEdit.densityLinear A P U p.1 p.2) =ᵐ[μ.prod μ]
        (U ×ˢ P).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hUPmiss] with p hp
      by_cases h : p ∈ U ×ˢ P
      · simp [DominantAtomMarkedEdit.densityLinear, Set.indicator, h, hp h.1 h.2]
      · simp [DominantAtomMarkedEdit.densityLinear, Set.indicator, h]
    rw [integral_congr_ae he, integral_indicator (hUmeas.prod hP), setIntegral_const,
      smul_eq_mul, mul_one, measureReal_prod_prod]
  have hzero : (∫ p in U ×ˢ P, Y p.1 p.2 ∂μ.prod μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hUPmiss, ae_restrict_mem (hUmeas.prod hP)] with p hp hm
    exact PhysicalRepresentative.charge_zero_of_nonedge W m _ _ (hp hm.1 hm.2)
  have hcost : (∫ p : Ω × Ω, DominantAtomMarkedEdit.costLinear Y I P U p.1 p.2 ∂μ.prod μ) =
      ∫ p in U ×ˢ E, T p ∂μ.prod μ := by
    have he := integral_add (hYint.indicator (hUmeas.prod hP)) (hTint.indicator (hUmeas.prod hE))
    rw [integral_indicator (hUmeas.prod hP), integral_indicator (hUmeas.prod hE), hzero, zero_add] at he
    exact he
  have hpartition : E = D ∪ R := by
    ext x
    have hnot : x ∈ D → x ∉ I := fun hd hi => disjoint_left.mp hID hi hd
    change (¬(x ∈ I ∨ x ∈ P)) ↔ (x ∈ D ∨ ((x ∉ I ∧ x ∉ D) ∧ x ∉ P))
    have hpnot : x ∈ P → x ∉ I ∧ x ∉ D := fun hp => hp.2
    tauto
  have hDR : Disjoint D R := disjoint_left.mpr (fun _ hd hr => hr.1.2 hd)
  have hsplit : (∫ p in U ×ˢ E, T p ∂μ.prod μ) =
      (∫ p in U ×ˢ D, T p ∂μ.prod μ) + ∫ p in U ×ˢ R, T p ∂μ.prod μ := by
    rw [hpartition, prod_union]
    exact setIntegral_union
      (disjoint_left.mpr (fun p hp hq => disjoint_left.mp hDR hp.2 hq.2)) (hUmeas.prod hR)
      hTint.integrableOn hTint.integrableOn
  have htax : (∫ p in U ×ˢ R, T p ∂μ.prod μ) ≤ μ.real U * μ.real R := by
    have hb := integral_mono_ae (μ := (μ.prod μ).restrict (U ×ˢ R))
      hTint.integrableOn (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun p => (hT01 p).2))
    simpa only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ,
      measureReal_prod_prod] using hb
  rw [hlin, hcost, hsplit] at hpay
  change (-m * μ.real P - μ.real R) * μ.real U ≤ _
  nlinarith only [hpay, htax]
theorem cusp_three_dominant_source_pos (S : SelectedHighLowStructure W m) (i j : S.I)
    {d c : ℝ} (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1))
    (hPpos : 0 < μ.real (S.cuspThreeDominantAtom i j)) :
    0 < μ.real (S.cuspThreeDominantSource i j) := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  have hdrop := (S.cusp_three_low_slope_missing_region i hdk hW hgap hglobal hell hpeak hnonuniv).2.1
  have hdrop' := (ae_restrict_iff' (S.measurableSet_cuspThreeMissingRegion i)).mp hdrop
  have hdegree := ae_degree_eq_wholeRowDegree W m S.ρ S.hrow (hW.strict_gap_structure hd hgap).strict_support
  have hPne : μ (S.cuspThreeDominantAtom i j) ≠ 0 := by
    intro he
    have hz : μ.real (S.cuspThreeDominantAtom i j) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr he
    linarith only [hPpos, hz]
  obtain ⟨x, hx, hdeg, hdrop⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hPne
    (ae_restrict_of_ae (hdegree.and hdrop'))
  have hlt : wholeRowDegree j.val < wholeRowDegree i.val := by
    rw [hx.1] at hdeg
    exact hdeg ▸ (hdrop hx.2).2
  rw [S.wholeRowDegree_eq_neighborhood_mass j, S.wholeRowDegree_eq_neighborhood_mass i] at hlt
  have hmass := measureReal_inter_add_sdiff (μ := μ) (s := S.rootNeighborhood i)
    (S.measurableSet_rootNeighborhood j)
  have hle : μ.real (S.rootNeighborhood i ∩ S.rootNeighborhood j) ≤ μ.real (S.rootNeighborhood j) :=
    measureReal_mono inter_subset_right
  change 0 < μ.real (S.rootNeighborhood i \ S.rootNeighborhood j)
  linarith only [hmass, hle, hlt]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCommonNeighborhoodCopy
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*}
theorem missing_row_tax_le_one (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hzero : ∀ v w, A v w = false → Y v w = 0)
    (hcap : ∀ v w, Y v w ≤ 1) (x y z : Ω) :
    (missingSection A x).indicator (Y y) z +
      (missingSection A y).indicator (Y x) z ≤ 1 := by
  cases hx : A x z <;> cases hy : A y z
  · simp [missingSection, hx, hy, hzero x z hx, hzero y z hy]
  · simpa [missingSection, hx, hy] using hcap y z
  · simpa [missingSection, hx, hy] using hcap x z
  · simp [missingSection, hx, hy]
end Erdos1017.IndependentAtomCopy
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_common_neighborhood_copy_inequality
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.rootNeighborhood r → p.2 ∈ S.rootNeighborhood r →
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
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_root_adjacency r hW hd hgap)
  have hrow : ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood r →
      ∀ᵐ z ∂μ, z ∈ I → A x z = true := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx hxn
    filter_upwards [hx] with z hz hzi
    change PhysicalRepresentative.adjacency W m x z = true
    rw [PhysicalRepresentative.adjacency_symm W m]
    exact (hz hzi).mpr hxn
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
-- SelectedNeighborhoodCopyBody
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem missing_pair_integral_le_neighborhood (G : Ω → Ω → Bool)
    (hG : Measurable (Function.uncurry G)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (I D : Set Ω)
    (hI : MeasurableSet I) (hD : MeasurableSet D) (hdisj : Disjoint I D)
    (hYB : ∀ x y, ‖Y x y‖ ≤ 3) (hY1 : ∀ x y, Y x y ≤ 1)
    (hzero : ∀ x y, G x y = false → Y x y = 0)
    (hsym : ∀ x y, Y x y = Y y x) (x y : Ω) (hx : x ∈ D) (hy : y ∈ D)
    (hcommon : ∀ᵐ z ∂μ, z ∈ I → G x z = true ∧ G y z = true) :
    (∫ z in missingSection G x, Y y z ∂μ) +
      (∫ z in missingSection G y, Y x z ∂μ) ≤
      KernelOperator.composedKernel (μ := μ) (missingBody G Dᶜ) (positiveBody Y Dᶜ) x y +
      KernelOperator.composedKernel (μ := μ) (missingBody G Dᶜ) (positiveBody Y Dᶜ) y x +
      μ.real (Iᶜ \ D) := by
  let K := positiveBody Y Dᶜ
  let J := missingBody G Dᶜ
  have hK := measurable_positiveBody Y hY Dᶜ hD.compl
  have hJ := measurable_missingBody G hG Dᶜ hD.compl
  have hrow (u : Ω) : Integrable (Y u) μ := Integrable.of_bound
    (hY.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 3
    (Eventually.of_forall (hYB u))
  have hprod (u v : Ω) : Integrable (fun z => J u z * K z v) μ :=
    Integrable.of_bound
      ((hJ.comp (measurable_const.prodMk measurable_id)).mul
        (hK.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
      (Eventually.of_forall (fun z => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (missingBody_mem G Dᶜ u z).1,
          abs_of_nonneg (positiveBody_mem Y Dᶜ hY1 z v).1]
        exact (mul_le_mul (missingBody_mem G Dᶜ u z).2
          (positiveBody_mem Y Dᶜ hY1 z v).2
          (positiveBody_mem Y Dᶜ hY1 z v).1 zero_le_one).trans_eq (mul_one 1)))
  have hmissingX := measurableSet_missingSection G hG x
  have hmissingY := measurableSet_missingSection G hG y
  have htax := (integrable_const (1 : ℝ) (μ := μ)).indicator (hI.compl.diff hD)
  have hprodAdd : Integrable (fun z => J x z * K z y + J y z * K z x) μ :=
    (hprod x y).add (hprod y x)
  have hbound : (∫ z, (missingSection G x).indicator (Y y) z +
      (missingSection G y).indicator (Y x) z ∂μ) ≤
      ∫ z, J x z * K z y + J y z * K z x +
        (Iᶜ \ D).indicator (fun _ => (1 : ℝ)) z ∂μ := by
    apply integral_mono_ae ((hrow y).indicator hmissingX |>.add ((hrow x).indicator hmissingY))
      (((hprod x y).add (hprod y x)).add htax)
    filter_upwards [hcommon] with z hz
    by_cases hzi : z ∈ I
    · have hzd : z ∉ D := fun h => Set.disjoint_left.mp hdisj hzi h
      obtain ⟨hGx, hGy⟩ := hz hzi
      simp [J, K, missingSection, missingBody, positiveBody, hzi, hzd, hGx, hGy]
    · by_cases hzd : z ∈ D
      · cases hGx : G x z <;> cases hGy : G y z <;>
          simp [J, K, missingSection, missingBody, positiveBody, hx, hy, hzi, hzd,
            hGx, hGy, hsym z x, hsym z y]
        exact add_le_add (le_max_left _ _) (le_max_left _ _)
      · simpa [J, K, missingBody, positiveBody, hzi, hzd] using
          missing_row_tax_le_one G Y hzero hY1 x y z
  rw [integral_add ((hrow y).indicator hmissingX) ((hrow x).indicator hmissingY),
    integral_indicator hmissingX, integral_indicator hmissingY,
    integral_add hprodAdd htax,
    integral_add (hprod x y) (hprod y x), integral_indicator (hI.compl.diff hD),
    setIntegral_const, smul_eq_mul, mul_one] at hbound
  exact hbound
end Erdos1017.IndependentAtomCopy
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_neighborhood_positive_body_row (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    let D := S.rootNeighborhood r
    let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m) Dᶜ
    let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m) Dᶜ
    ∀ᵐ p ∂μ.prod μ, μ.real {x | S.ρ x = r.val} * (K p.1 p.2) ^ 2 +
      (2 * (c - m * d) + m - μ.real ({x | S.ρ x = r.val}ᶜ \ D)) * K p.1 p.2 ≤
      K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
        KernelOperator.composedKernel (μ := μ) J K p.2 p.1) := by
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = r.val}
  let D := S.rootNeighborhood r
  let K := IndependentAtomCopy.positiveBody Y Dᶜ
  let J := IndependentAtomCopy.missingBody G Dᶜ
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_root_adjacency r hW hd hgap)
  have hrows : ∀ᵐ x ∂μ, x ∈ D → ∀ᵐ z ∂μ, z ∈ I → G x z = true := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx hxn
    filter_upwards [hx] with z hz hzi
    change PhysicalRepresentative.adjacency W m x z = true
    rw [PhysicalRepresentative.adjacency_symm W m]
    exact (hz hzi).mpr hxn
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  filter_upwards [S.ae_common_neighborhood_copy_inequality r hW hd hgap,
    Measure.quasiMeasurePreserving_fst.ae hrows, Measure.quasiMeasurePreserving_snd.ae hrows]
    with p hp hx hy
  change μ.real I * (K p.1 p.2) ^ 2 +
    (2 * (c - m * d) + m - μ.real (Iᶜ \ D)) * K p.1 p.2 ≤
    K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
      KernelOperator.composedKernel (μ := μ) J K p.2 p.1)
  by_cases hpos : 0 < K p.1 p.2
  · have hout : p.1 ∈ D ∧ p.2 ∈ D := by
      by_contra h
      simp [K, IndependentAtomCopy.positiveBody, h] at hpos
    have hKeq : K p.1 p.2 = Y p.1 p.2 := by
      have hmax : 0 < max (Y p.1 p.2) 0 := by
        simpa [K, IndependentAtomCopy.positiveBody, hout] using hpos
      have hypos : 0 < Y p.1 p.2 := by
        simpa only [lt_max_iff, lt_self_iff_false, or_false] using hmax
      simp [K, IndependentAtomCopy.positiveBody, hout, max_eq_left hypos.le]
    have hypos : 0 < Y p.1 p.2 := by rwa [hKeq] at hpos
    have hc := hp hout.1 hout.2 hypos
    have hcommon : ∀ᵐ z ∂μ, z ∈ I → G p.1 z = true ∧ G p.2 z = true := by
      filter_upwards [hx hout.1, hy hout.2] with z hx hy hi
      exact ⟨hx hi, hy hi⟩
    have hpair := IndependentAtomCopy.missing_pair_integral_le_neighborhood G
      (PhysicalRepresentative.measurable_adjacency W m) Y
      (PhysicalRepresentative.measurable_charge W m) I D (S.hfibers r.val r.property).1
      (S.measurableSet_rootNeighborhood r) (S.rootNeighborhood_disjoint r)
      (PhysicalRepresentative.charge_bound W m) hY1
      (PhysicalRepresentative.charge_zero_of_nonedge W m)
      (PhysicalRepresentative.charge_symm W m) p.1 p.2 hout.1 hout.2 hcommon
    have hmass : 0 ≤ μ.real (IndependentAtomCopy.missingSection G p.1 ∩
        IndependentAtomCopy.missingSection G p.2) := measureReal_nonneg
    have hbound : μ.real I * K p.1 p.2 + (2 * (c - m * d) + m - μ.real (Iᶜ \ D)) ≤
        KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
          KernelOperator.composedKernel (μ := μ) J K p.2 p.1 := by
      change μ.real I * Y p.1 p.2 + _ - m * μ.real _ ≤ _ at hc
      rw [hKeq]
      dsimp only [J, K] at *
      nlinarith only [hc, hpair, mul_nonpos_of_nonpos_of_nonneg hm.le hmass]
    have h := mul_le_mul_of_nonneg_right hbound hpos.le
    nlinarith only [h]
  · have hzero : K p.1 p.2 = 0 := le_antisymm (le_of_not_gt hpos)
      (IndependentAtomCopy.positiveBody_mem Y Dᶜ hY1 p.1 p.2).1
    rw [hzero]
    simp
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- KernelSignedCopyTrace
section
noncomputable section
open MeasureTheory Filter
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem signed_integrated_copy_row_bound (K J : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (hK01 : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1)
    (hJB : ∀ x y, ‖J x y‖ ≤ 1) (hsym : ∀ x y, K x y = K y x)
    (a g : ℝ)
    (hrow : ∀ᵐ p ∂μ.prod μ, a * (K p.1 p.2) ^ 2 + g * K p.1 p.2 ≤
      K p.1 p.2 * (composedKernel (μ := μ) J K p.1 p.2 +
        composedKernel (μ := μ) J K p.2 p.1)) :
    a * (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
      g * (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) ≤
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
  linarith only [hbound]
theorem signed_copy_row_trace_bound [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K J : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (hK01 : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1)
    (hJB : ∀ x y, ‖J x y‖ ≤ 1) (hsym : ∀ x y, K x y = K y x)
    (a g : ℝ)
    (hpositive : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)
    (horthogonal : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0)
    (hrow : ∀ᵐ p ∂μ.prod μ, a * (K p.1 p.2) ^ 2 + g * K p.1 p.2 ≤
      K p.1 p.2 * (composedKernel (μ := μ) J K p.1 p.2 +
        composedKernel (μ := μ) J K p.2 p.1)) :
    (a - Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ))) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
      g * (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) ≤ 0 := by
  have hKB : ∀ x y, ‖K x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hK01 x y).1]
    exact (hK01 x y).2
  have hcopy := signed_integrated_copy_row_bound K J hK hJ hK01 hJB hsym a g hrow
  have hsharp := orthogonal_composed_pairing_sq_le K J hK hJ 1 1 zero_le_one hKB hJB
    (Eventually.of_forall (fun p => hsym p.1 p.2)) hpositive horthogonal
  have hH : 0 ≤ ∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ :=
    integral_nonneg (fun p => sq_nonneg _)
  have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH)
  have hsharp' :
      (2 * (∫ p : Ω × Ω, J p.1 p.2 * composedKernel (μ := μ) K K p.1 p.2 ∂μ.prod μ)) ^ 2 ≤
      (Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ)) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)) ^ 2 := by
    simpa only [mul_pow, hsqrt] using hsharp
  have hupper := le_of_sq_le_sq hsharp' (mul_nonneg (Real.sqrt_nonneg _) hpositive.le)
  nlinarith only [hcopy, hupper]
end Erdos1017.KernelOperator
end
end
-- SelectedCuspThreeNeighborhoodTrace
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem neighborhood_missing_body_square_le (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    (∫ p : Ω × Ω, (IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
      (S.rootNeighborhood r)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ) ≤
        1 - 2 * d - (S.originalAtomMass r) ^ 2 := by
  let G := PhysicalRepresentative.adjacency W m
  let I := {x | S.ρ x = r.val}
  let D := S.rootNeighborhood r
  let J := IndependentAtomCopy.missingBody G Dᶜ
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hD : MeasurableSet D := S.measurableSet_rootNeighborhood r
  have hJ := IndependentAtomCopy.measurable_missingBody G
    (PhysicalRepresentative.measurable_adjacency W m) Dᶜ hD.compl
  have hJsq : Integrable (fun p : Ω × Ω => (J p.1 p.2) ^ 2) (μ.prod μ) :=
    Integrable.of_bound (hJ.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => by
        dsimp [J, IndependentAtomCopy.missingBody]
        split_ifs <;> norm_num))
  have hII := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hI.prod hI)
  have hG : Integrable (fun p : Ω × Ω => if G p.1 p.2 = true then (1 : ℝ) else 0)
      (μ.prod μ) := Integrable.of_bound
    (Measurable.ite ((PhysicalRepresentative.measurable_adjacency W m)
      (measurableSet_singleton true)) measurable_const measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall (fun p => by split_ifs <;> norm_num))
  have hpoint : ∀ᵐ p ∂μ.prod μ, (J p.1 p.2) ^ 2 +
      (I ×ˢ I).indicator (fun _ => (1 : ℝ)) p ≤
      1 - (if G p.1 p.2 = true then (1 : ℝ) else 0) := by
    filter_upwards [S.ae_root_fiber_physical_independent r hW hd hgap] with p hp
    by_cases hxi : p.1 ∈ I
    · by_cases hyi : p.2 ∈ I
      · have hxd : p.1 ∉ D := fun h => Set.disjoint_left.mp (S.rootNeighborhood_disjoint r) hxi h
        have hzero : G p.1 p.2 = false := hp hxi hyi
        simp [J, IndependentAtomCopy.missingBody, hxi, hyi, hxd, hzero]
      · cases hxy : G p.1 p.2 <;> by_cases hxd : p.1 ∈ D <;>
          by_cases hyd : p.2 ∈ D <;>
          simp [J, IndependentAtomCopy.missingBody, hxi, hyi, hxd, hyd, hxy]
    · cases hxy : G p.1 p.2 <;> by_cases hxd : p.1 ∈ D <;>
        by_cases hyd : p.2 ∈ D <;>
        simp [J, IndependentAtomCopy.missingBody, hxi, hxd, hyd, hxy]
  have hbound := integral_mono_ae (hJsq.add hII) ((integrable_const 1).sub hG) hpoint
  simp only [Pi.add_apply, Pi.sub_apply] at hbound
  rw [integral_add hJsq hII, integral_indicator (hI.prod hI), setIntegral_const,
    smul_eq_mul, mul_one, measureReal_prod_prod,
    integral_sub (integrable_const 1) hG, integral_const, probReal_univ, smul_eq_mul, mul_one]
    at hbound
  have hdensity := PhysicalRepresentative.density_eq W m
    (hW.strict_gap_structure hd hgap).strict_support
  rw [hW.density_eq] at hdensity
  unfold FiniteCappedSamplingCost.physicalDensity at hdensity
  change (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ) ≤ 1 - 2 * d - (μ.real I) ^ 2
  dsimp only [G] at hbound
  nlinarith only [hbound, hdensity]
theorem neighborhood_positive_body_signed_trace (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpositive : 0 < ∫ p : Ω × Ω,
      (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        (S.rootNeighborhood r)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ) :
    let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
      (S.rootNeighborhood r)ᶜ
    let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
      (S.rootNeighborhood r)ᶜ
    (S.originalAtomMass r - Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ))) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
      (2 * (c - m * d) + m - μ.real (S.cuspThreeMissingRegion r)) *
        (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) ≤ 0 := by
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let D := S.rootNeighborhood r
  let K := IndependentAtomCopy.positiveBody Y Dᶜ
  let J := IndependentAtomCopy.missingBody G Dᶜ
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have horth : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0 := by
    calc
      _ = ∫ _p : Ω × Ω, (0 : ℝ) ∂μ.prod μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => IndependentAtomCopy.missingBody_positiveBody_mul
          G Y Dᶜ (PhysicalRepresentative.charge_zero_of_nonedge W m) p.1 p.2)
      _ = 0 := integral_zero _ _
  exact KernelOperator.signed_copy_row_trace_bound K J
    (IndependentAtomCopy.measurable_positiveBody Y (PhysicalRepresentative.measurable_charge W m)
      Dᶜ (S.measurableSet_rootNeighborhood r).compl)
    (IndependentAtomCopy.measurable_missingBody G (PhysicalRepresentative.measurable_adjacency W m)
      Dᶜ (S.measurableSet_rootNeighborhood r).compl)
    (IndependentAtomCopy.positiveBody_mem Y Dᶜ hY1)
    (fun x y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (IndependentAtomCopy.missingBody_mem G Dᶜ x y).1]
      exact (IndependentAtomCopy.missingBody_mem G Dᶜ x y).2)
    (IndependentAtomCopy.positiveBody_symm Y Dᶜ (PhysicalRepresentative.charge_symm W m))
    (S.originalAtomMass r) (2 * (c - m * d) + m - μ.real (S.cuspThreeMissingRegion r))
    hpositive horth (S.ae_neighborhood_positive_body_row r hW hd hgap)
theorem cusp_three_small_missing_body_zero (S : SelectedHighLowStructure W m) (i : S.I)
    {d c : ℝ} (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hsmall : μ.real (S.cuspThreeMissingRegion i) ≤ 2 * (c - m * d) + m) :
    (∫ p : Ω × Ω, (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
      (S.rootNeighborhood i)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ) = 0 := by
  let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
    (S.rootNeighborhood i)ᶜ
  let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
    (S.rootNeighborhood i)ᶜ
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  obtain ⟨_, hA, hfloor⟩ := S.cusp_three_low_slope_peak_bounds i hdk hW hgap hglobal hell hpeak
  have hH := S.neighborhood_missing_body_square_le i hW hd hgap
  have hH0 : 0 ≤ ∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ :=
    integral_nonneg (fun p => sq_nonneg _)
  have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH0)
  have hmargin : 0 < S.originalAtomMass i -
      Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ)) := by
    change (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ) ≤
      1 - 2 * d - (S.originalAtomMass i) ^ 2 at hH
    rw [hdk] at hH
    nlinarith only [hH, hfloor, hA, hsqrt, Real.sqrt_nonneg
      (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ))]
  apply le_antisymm _ (integral_nonneg (fun p => sq_nonneg _))
  by_contra hn
  have hpositive : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ := lt_of_not_ge hn
  have htrace := S.neighborhood_positive_body_signed_trace i hW hd hgap hpositive
  have hlinear := mul_nonneg (sub_nonneg.mpr hsmall)
    (integral_nonneg (μ := μ.prod μ) (fun p : Ω × Ω => (IndependentAtomCopy.positiveBody_mem
      (PhysicalRepresentative.charge W m) (S.rootNeighborhood i)ᶜ
      (fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2) p.1 p.2).1))
  have hstrict := mul_pos hmargin hpositive
  change _ + _ ≤ 0 at htrace
  linarith only [htrace, hlinear, hstrict]
theorem cusp_three_small_missing_body_nonpos (S : SelectedHighLowStructure W m) (i : S.I)
    {d c : ℝ} (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hsmall : μ.real (S.cuspThreeMissingRegion i) ≤ 2 * (c - m * d) + m) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.rootNeighborhood i → p.2 ∈ S.rootNeighborhood i →
      PhysicalRepresentative.charge W m p.1 p.2 ≤ 0 := by
  let Y := PhysicalRepresentative.charge W m
  let D := S.rootNeighborhood i
  let K := IndependentAtomCopy.positiveBody Y Dᶜ
  have hzero := S.cusp_three_small_missing_body_zero i hdk hW hgap hglobal hell hpeak hsmall
  have hK := IndependentAtomCopy.measurable_positiveBody Y
    (PhysicalRepresentative.measurable_charge W m) Dᶜ (S.measurableSet_rootNeighborhood i).compl
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hi : Integrable (fun p : Ω × Ω => (K p.1 p.2) ^ 2) (μ.prod μ) :=
    Integrable.of_bound (hK.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hmem := IndependentAtomCopy.positiveBody_mem Y Dᶜ hY1 p.1 p.2
        nlinarith only [hmem.1, hmem.2]))
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun p : Ω × Ω => sq_nonneg (K p.1 p.2))) hi).mp hzero
  filter_upwards [hae] with p hp hx hy
  have hKzero : K p.1 p.2 = 0 := sq_eq_zero_iff.mp hp
  have hmax : max (Y p.1 p.2) 0 = 0 := by
    simpa [K, IndependentAtomCopy.positiveBody, D, hx, hy] using hKzero
  exact (le_max_left _ _).trans_eq hmax
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- DominantCopyTrace
section
noncomputable section
open MeasureTheory Filter
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem signed_integrated_copy_row_bound_with_tax (K J : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (hK01 : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1)
    (hJB : ∀ x y, ‖J x y‖ ≤ 1) (hsym : ∀ x y, K x y = K y x)
    (a g : ℝ) (F : Ω × Ω → ℝ) (hF : Integrable F (μ.prod μ))
    (hrow : ∀ᵐ p ∂μ.prod μ, a * (K p.1 p.2) ^ 2 + g * K p.1 p.2 ≤
      K p.1 p.2 * (composedKernel (μ := μ) J K p.1 p.2 +
        composedKernel (μ := μ) J K p.2 p.1) + F p) :
    a * (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
      g * (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) ≤
      2 * (∫ p : Ω × Ω, J p.1 p.2 * composedKernel (μ := μ) K K p.1 p.2 ∂μ.prod μ) +
        ∫ p, F p ∂μ.prod μ := by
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
  have hbound := integral_mono_ae hiL (hiR.add hF) hrow
  have htotal := integral_add hiR hF
  simp only [Pi.add_apply] at hbound
  rw [htotal] at hbound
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
  linarith only [hbound]
theorem signed_copy_row_trace_bound_with_tax [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K J : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (hK01 : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1)
    (hJB : ∀ x y, ‖J x y‖ ≤ 1) (hsym : ∀ x y, K x y = K y x)
    (a g : ℝ) (F : Ω × Ω → ℝ) (hF : Integrable F (μ.prod μ))
    (hpositive : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)
    (horthogonal : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0)
    (hrow : ∀ᵐ p ∂μ.prod μ, a * (K p.1 p.2) ^ 2 + g * K p.1 p.2 ≤
      K p.1 p.2 * (composedKernel (μ := μ) J K p.1 p.2 +
        composedKernel (μ := μ) J K p.2 p.1) + F p) :
    (a - Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ))) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
      g * (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) ≤ ∫ p, F p ∂μ.prod μ := by
  have hKB : ∀ x y, ‖K x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hK01 x y).1]
    exact (hK01 x y).2
  have hcopy := signed_integrated_copy_row_bound_with_tax K J hK hJ hK01 hJB hsym a g F hF hrow
  have hsharp := orthogonal_composed_pairing_sq_le K J hK hJ 1 1 zero_le_one hKB hJB
    (Eventually.of_forall (fun p => hsym p.1 p.2)) hpositive horthogonal
  have hH : 0 ≤ ∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ :=
    integral_nonneg (fun p => sq_nonneg _)
  have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH)
  have hsharp' :
      (2 * (∫ p : Ω × Ω, J p.1 p.2 * composedKernel (μ := μ) K K p.1 p.2 ∂μ.prod μ)) ^ 2 ≤
      (Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ)) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)) ^ 2 := by
    simpa only [mul_pow, hsqrt] using hsharp
  have hupper := le_of_sq_le_sq hsharp' (mul_nonneg (Real.sqrt_nonneg _) hpositive.le)
  nlinarith only [hcopy, hupper]
end Erdos1017.KernelOperator
end
end
