import Conjectures.Erdos.P1017.Part018
import Mathlib.Analysis.InnerProductSpace.Basic

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CappedDeterministicTests
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open scoped Classical in
def positiveAdjacency (W : Model Ω μ) (m : ℝ) (x y : Ω) : Bool :=
  if 0 < shiftedMoment W m (x, y) then true else false
theorem positiveAdjacency_value (W : Model Ω μ) (m : ℝ) (p : Ω × Ω) :
    (if positiveAdjacency W m p.1 p.2 then (1 : ℝ) else 0) =
      (if 0 < shiftedMoment W m p then 1 else 0) := by
  classical
  change (if (if 0 < shiftedMoment W m p then true else false) then (1 : ℝ) else 0) = _
  by_cases hp : 0 < shiftedMoment W m p <;> simp [hp]
theorem positiveAdjacency_symm (W : Model Ω μ) (m : ℝ) :
    ∀ᵐ p ∂μ.prod μ, positiveAdjacency W m p.1 p.2 = positiveAdjacency W m p.2 p.1 := by
  filter_upwards [shiftedMoment_symm W m] with p hp
  change (if 0 < shiftedMoment W m p then true else false) =
    (if 0 < shiftedMoment W m p.swap then true else false)
  rw [hp]
theorem boolean_shift_eq (W : Model Ω μ) (m : ℝ)
    (hA : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) :
    ∀ᵐ p ∂μ.prod μ, chargeKernel W p.1 p.2 + (-m) *
      (if positiveAdjacency W m p.1 p.2 then 1 else 0) = shiftedKernel W m p.1 p.2 := by
  filter_upwards [hA] with p hp
  rw [positiveAdjacency_value, ← hp]
  change W.moment CappedColor.charge p + (-m) * W.moment CappedColor.adjacency p = shiftedMoment W m p
  rw [shiftedMoment_eq]
  ring
theorem boolean_missing_charge_zero (W : Model Ω μ) (m : ℝ)
    (hA : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) :
    ∀ᵐ p ∂μ.prod μ, positiveAdjacency W m p.1 p.2 = false → chargeKernel W p.1 p.2 = 0 := by
  filter_upwards [hA] with p hp
  intro hfalse
  have hval := positiveAdjacency_value W m p
  rw [hfalse] at hval
  change (0 : ℝ) = (if 0 < shiftedMoment W m p then 1 else 0) at hval
  have hzero : W.moment CappedColor.adjacency p = 0 := hp.trans hval.symm
  exact charge_moment_of_adjacency_zero W p hzero
theorem ae_deterministic_coordinates (W : Model Ω μ) (m : ℝ)
    (hA : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p,
      CappedColor.adjacency c = (if positiveAdjacency W m p.1 p.2 then 1 else 0) ∧
        CappedColor.charge c = chargeKernel W p.1 p.2 := by
  classical
  filter_upwards [hA, hdet] with p hA hdet
  have ha : ∀ᵐ c ∂W.kernel p, CappedColor.adjacency c = W.moment CappedColor.adjacency p := by
    by_cases hp : 0 < shiftedMoment W m p
    · rw [ite_eq_left hp] at hA
      rw [hA]
      exact ae_adjacency_one_of_moment_one W p hA
    · rw [ite_eq_right hp] at hA
      rw [hA]
      exact ae_adjacency_zero_of_moment_zero W p hA
  filter_upwards [ha, hdet] with c hc hd
  refine ⟨?_, ?_⟩
  · rw [hc, hA]
    change (if 0 < shiftedMoment W m p then 1 else 0) =
      (if (if 0 < shiftedMoment W m p then true else false) then 1 else 0)
    by_cases hp : 0 < shiftedMoment W m p <;> simp [hp]
  · rw [shiftedColor, shiftedMoment_eq, hc] at hd
    change CappedColor.charge c = W.moment CappedColor.charge p
    linarith
omit [MeasurableSpace Ω] in
theorem tupleCharge_eq_upper {n : ℕ} (Y : Ω → Ω → ℝ) (x : Fin n → Ω)
    (hsym : ∀ i j, i ≠ j → Y (x i) (x j) = Y (x j) (x i)) :
    FiniteArity.tupleCharge Y x = ∑ e : CliquePair n, Y (x e.val.1) (x e.val.2) := by
  classical
  let y : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else Y (x i) (x j)
  have hy : ∀ i j, y i j = y j i := by
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · simp only [y, hij, Ne.symm hij, ↓reduceIte]
      exact hsym i j hij
  have hd : ∀ i, y i i = 0 := by intro i; simp [y]
  change (∑ i, ∑ j, y i j) / 2 = _
  rw [ordered_sum_eq_twice_upper y hy hd]
  have hu : (∑ i, ∑ j, if i < j then y i j else 0) =
      ∑ e : CliquePair n, Y (x e.val.1) (x e.val.2) := by
    rw [sum_cliquePair_eq_upper]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp [y, hij, hij.ne]
    · simp [hij]
  rw [hu]
  ring
omit [MeasurableSpace Ω] in
theorem tupleClique_iff_sampled_present {n : ℕ} (A : Ω → Ω → Bool) (x : Fin n → Ω)
    (c : CliquePair n → CappedColor)
    (hsym : ∀ i j, i ≠ j → A (x i) (x j) = A (x j) (x i))
    (hc : ∀ e, CappedColor.adjacency (c e) = (if A (x e.val.1) (x e.val.2) then 1 else 0)) :
    FiniteArity.TupleClique A x ↔ ∀ e, CappedColor.adjacency (c e) = 1 := by
  classical
  constructor
  · intro hclique e
    rw [hc e, hclique _ _ e.property.ne]
    rfl
  · intro hpresent i j hij
    have hupper (e : CliquePair n) : A (x e.val.1) (x e.val.2) = true := by
      have h := hpresent e
      rw [hc e] at h
      cases hA : A (x e.val.1) (x e.val.2) <;> simp_all
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hupper ⟨(i, j), hlt⟩
    · rw [hsym i j hij]
      exact hupper ⟨(j, i), hgt⟩
omit [MeasurableSpace Ω] in
theorem violation_eq_zero_iff_scalar_test {n : ℕ} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (x : Fin n → Ω) (c : CliquePair n → CappedColor)
    (hAsym : ∀ i j, i ≠ j → A (x i) (x j) = A (x j) (x i))
    (hYsym : ∀ i j, i ≠ j → Y (x i) (x j) = Y (x j) (x i))
    (hc : ∀ e, CappedColor.adjacency (c e) = (if A (x e.val.1) (x e.val.2) then 1 else 0) ∧
      CappedColor.charge (c e) = Y (x e.val.1) (x e.val.2)) :
    violation c = 0 ↔ (FiniteArity.TupleClique A x → FiniteArity.tupleCharge Y x ≤ 1) := by
  classical
  have hclique := tupleClique_iff_sampled_present A x c hAsym (fun e => (hc e).1)
  by_cases hpresent : ∀ e, CappedColor.adjacency (c e) = 1
  · have hprod : (∏ e, CappedColor.adjacency (c e)) = 1 := by simp only [hpresent, Finset.prod_const_one]
    have hcharge : (∑ e, CappedColor.charge (c e)) = FiniteArity.tupleCharge Y x := by
      rw [tupleCharge_eq_upper Y x hYsym]
      exact Finset.sum_congr rfl (fun e _ => (hc e).2)
    rw [violation, hprod, mul_one, hcharge]
    simp only [max_eq_right_iff, sub_nonpos, hclique.mpr hpresent, true_implies]
  · have hnot : ¬ FiniteArity.TupleClique A x := fun h => hpresent (hclique.mp h)
    push Not at hpresent
    obtain ⟨e, he⟩ := hpresent
    have hzero : CappedColor.adjacency (c e) = 0 :=
      (CappedColor.adjacency_eq_zero_or_one (c e)).resolve_right he
    have hprod : (∏ e, CappedColor.adjacency (c e)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) hzero
    simp only [violation, hprod, mul_zero, hnot, false_implies]
variable [IsProbabilityMeasure μ]
theorem sampled_test_iff_feasibleOrder (W : Model Ω μ) (m : ℝ)
    (hA : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p)
    (n : ℕ) :
    (∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ᵐ c ∂cliqueLaw W x, violation c = 0) ↔
      FiniteArity.FeasibleOrder μ (positiveAdjacency W m) (chargeKernel W) n := by
  have hcoords := ae_deterministic_coordinates W m hA hdet
  have hpairs := FiniteArity.ae_all_pairs μ n _
    (hcoords.and ((positiveAdjacency_symm W m).and (chargeKernel_symm W)))
  apply Filter.eventually_congr
  filter_upwards [hpairs] with x hx
  have hcolors : ∀ᵐ c ∂cliqueLaw W x, ∀ e,
      CappedColor.adjacency (c e) =
          (if positiveAdjacency W m (x e.val.1) (x e.val.2) then 1 else 0) ∧
        CappedColor.charge (c e) = chargeKernel W (x e.val.1) (x e.val.2) := by
    apply ae_all_iff.mpr
    intro e
    have hμ := measurePreserving_eval (fun e : CliquePair n => W.kernel (x e.val.1, x e.val.2)) e
    exact hμ.quasiMeasurePreserving.ae ((hx e.val.1 e.val.2 e.property.ne).1)
  have hAsym := fun i j hij => (hx i j hij).2.1
  have hYsym := fun i j hij => (hx i j hij).2.2
  constructor
  · intro htest
    obtain ⟨c, hc, hzero⟩ := (hcolors.and htest).exists
    exact (violation_eq_zero_iff_scalar_test _ _ x c hAsym hYsym hc).mp hzero
  · intro htest
    filter_upwards [hcolors] with c hc
    exact (violation_eq_zero_iff_scalar_test _ _ x c hAsym hYsym hc).mpr htest
theorem feasible_iff_scalar_orders (W : Model Ω μ) (m : ℝ)
    (hA : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p)
    (r : ℕ) : Feasible r W ↔ ∀ n, 2 ≤ n → n ≤ r →
      FiniteArity.FeasibleOrder μ (positiveAdjacency W m) (chargeKernel W) n := by
  constructor
  · intro h n hn hnr
    exact (sampled_test_iff_feasibleOrder W m hA hdet n).mp (h n hn hnr)
  · intro h n hn hnr
    exact (sampled_test_iff_feasibleOrder W m hA hdet n).mpr (h n hn hnr)
theorem fullFeasible_of_scalar_orders (W : Model Ω μ) (m : ℝ)
    (hA : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p)
    (htests : ∀ n, FiniteArity.FeasibleOrder μ (positiveAdjacency W m) (chargeKernel W) n) :
    FullFeasible W := by
  intro r
  exact (feasible_iff_scalar_orders W m hA hdet r).mpr (fun n _ _ => htests n)
end Erdos1017.CappedModel
end
end
-- PhysicalPrimalSymmetrization
section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
def permuteTuple {k : ℕ} (σ : Equiv.Perm (Fin k)) (v : Fin k → V) : Fin k → V :=
  fun i => v (σ i)
theorem permuteTuple_measurable {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Measurable (permuteTuple (V := V) σ) :=
  Measurable.of_eval (fun i => measurable_pi_apply (σ i))
private def permutePair {k : ℕ} (σ : Equiv.Perm (Fin k)) : PairIndex k ≃ PairIndex k where
  toFun ij := ⟨(σ ij.val.1, σ ij.val.2), fun h => ij.property (σ.injective h)⟩
  invFun ij := ⟨(σ.symm ij.val.1, σ.symm ij.val.2), fun h => ij.property (σ.symm.injective h)⟩
  left_inv ij := by apply Subtype.ext; simp
  right_inv ij := by apply Subtype.ext; simp
theorem orderOccupation_permute {k : ℕ} (σ : Equiv.Perm (Fin k))
    (ρ : Measure (Fin k → V)) :
    orderOccupation k (ρ.map (permuteTuple σ)) = orderOccupation k ρ := by
  classical
  unfold orderOccupation
  simp_rw [Measure.map_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    (permuteTuple_measurable σ)]
  exact Fintype.sum_equiv (permutePair σ) _ _ (fun _ => rfl)
theorem orderOccupation_smul (k : ℕ) (c : ℝ≥0∞) (ρ : Measure (Fin k → V)) :
    orderOccupation k (c • ρ) = c • orderOccupation k ρ := by
  unfold orderOccupation
  simp_rw [Measure.map_smul _
    (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).aemeasurable)]
  exact Finset.smul_sum.symm
def symmetrize (k : ℕ) (ρ : Measure (Fin k → V)) : Measure (Fin k → V) :=
  (Fintype.card (Equiv.Perm (Fin k)) : ℝ≥0∞)⁻¹ •
    ∑ σ : Equiv.Perm (Fin k), ρ.map (permuteTuple σ)
private theorem perm_card_ne_zero (k : ℕ) :
    (Fintype.card (Equiv.Perm (Fin k)) : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero
theorem symmetrize_invariant (k : ℕ) (ρ : Measure (Fin k → V))
    (τ : Equiv.Perm (Fin k)) :
    (symmetrize k ρ).map (permuteTuple τ) = symmetrize k ρ := by
  classical
  unfold symmetrize
  rw [Measure.map_smul _ (permuteTuple_measurable τ).aemeasurable,
    Measure.map_finset_sum (permuteTuple_measurable τ).aemeasurable]
  simp_rw [Measure.map_map (permuteTuple_measurable τ) (permuteTuple_measurable _)]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
theorem symmetrize_univ (k : ℕ) (ρ : Measure (Fin k → V)) :
    symmetrize k ρ Set.univ = ρ Set.univ := by
  classical
  simp only [symmetrize, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.map_apply (permuteTuple_measurable _) MeasurableSet.univ,
    Set.preimage_univ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (perm_card_ne_zero k) (by finiteness), one_mul]
instance symmetrize_finite (k : ℕ) (ρ : Measure (Fin k → V)) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (symmetrize k ρ) :=
  ⟨by rw [symmetrize_univ]; exact measure_lt_top _ _⟩
@[simp] theorem symmetrize_zero (k : ℕ) : symmetrize k (0 : Measure (Fin k → V)) = 0 := by
  simp [symmetrize]
theorem orderOccupation_symmetrize (k : ℕ) (ρ : Measure (Fin k → V)) :
    orderOccupation k (symmetrize k ρ) = orderOccupation k ρ := by
  classical
  rw [symmetrize, orderOccupation_smul, orderOccupation_finsetSum]
  simp_rw [orderOccupation_permute]
  have hsum : (∑ _ : Equiv.Perm (Fin k), orderOccupation k ρ) =
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ≥0∞) • orderOccupation k ρ := by
    ext s hs
    simp [Measure.smul_apply]
  rw [hsum, smul_smul,
    ENNReal.inv_mul_cancel (perm_card_ne_zero k) (by finiteness), one_smul]
theorem ae_symmetrize (k : ℕ) (ρ : Measure (Fin k → V)) (P : (Fin k → V) → Prop)
    (hPm : MeasurableSet {v | P v})
    (hP : ∀ᵐ v ∂ρ, P v) (hperm : ∀ v σ, P v → P (permuteTuple σ v)) :
    ∀ᵐ v ∂symmetrize k ρ, P v := by
  apply Measure.ae_smul_measure
  rw [← Measure.sum_fintype, Measure.ae_sum_iff]
  intro σ
  apply (ae_map_iff (permuteTuple_measurable σ).aemeasurable hPm).mpr
  exact hP.mono (fun v hv => hperm v σ hv)
theorem symmetrize_absolutelyContinuous (μ : Measure V) [IsProbabilityMeasure μ]
    (k : ℕ) (ρ : Measure (Fin k → V))
    (hρ : ρ ≪ Measure.pi (fun _ : Fin k => μ)) :
    symmetrize k ρ ≪ Measure.pi (fun _ : Fin k => μ) := by
  apply Measure.AbsolutelyContinuous.smul_left
  rw [← Measure.sum_fintype]
  apply Measure.absolutelyContinuous_sum_left
  intro σ
  have h := hρ.map (permuteTuple_measurable σ)
  have heq := (FiniteArity.measurePreserving_subtuple μ σ.toEmbedding).map_eq
  change (Measure.pi (fun _ : Fin k => μ)).map (permuteTuple σ) = _ at heq
  rwa [heq] at h
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalPrimalSampling
section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace Erdos1017.PhysicalPrimalSampling
open PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
open scoped Classical
def sampleGraph {n : ℕ} (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (v : Fin n → V) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ A (v i) (v j) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [hsym (v j) (v i)] using h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩
theorem sampleGraph_event_measurable {n : ℕ} (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A))
    (G : SimpleGraph (Fin n)) :
    MeasurableSet {v : Fin n → V | sampleGraph A hsym v = G} := by
  have heq : {v : Fin n → V | sampleGraph A hsym v = G} =
      {v | ∀ i j, (i ≠ j ∧ A (v i) (v j) = true) ↔ G.Adj i j} := by
    ext v
    exact ⟨fun h i j => by rw [← h]; rfl,
      fun h => SimpleGraph.ext (funext₂ fun i j => propext (h i j))⟩
  rw [heq]
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  exact ((MeasurableSet.const (i ≠ j)).inter
    ((hA.comp (show Measurable (fun v : Fin n → V => (v i, v j)) from
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)))
        (measurableSet_singleton true))).iff (MeasurableSet.const (G.Adj i j))
def graphEventLaw (μ : Measure V) {n : ℕ} (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x) (G : SimpleGraph (Fin n)) : Measure (Fin n → V) :=
  (Measure.pi (fun _ : Fin n => μ)).restrict {v | sampleGraph A hsym v = G}
instance graphEventLaw_finite (μ : Measure V) [IsProbabilityMeasure μ] {n : ℕ}
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x) (G : SimpleGraph (Fin n)) :
    IsFiniteMeasure (graphEventLaw μ A hsym G) := by
  unfold graphEventLaw
  infer_instance
private theorem graphEventLaw_sum (μ : Measure V) {n : ℕ} (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A)) :
    (∑ G : SimpleGraph (Fin n), graphEventLaw μ A hsym G) =
      Measure.pi (fun _ : Fin n => μ) := by
  have hdisj : Pairwise (fun G H : SimpleGraph (Fin n) => Disjoint
      {v : Fin n → V | sampleGraph A hsym v = G}
      {v : Fin n → V | sampleGraph A hsym v = H}) := by
    intro G H hGH
    apply Set.disjoint_left.mpr
    intro v hvG hvH
    exact hGH (hvG.symm.trans hvH)
  have hunion : (⋃ G : SimpleGraph (Fin n), {v : Fin n → V | sampleGraph A hsym v = G}) =
      Set.univ := by ext v; simp
  rw [← Measure.sum_fintype]
  change (Measure.sum (fun G : SimpleGraph (Fin n) =>
    (Measure.pi (fun _ : Fin n => μ)).restrict {v | sampleGraph A hsym v = G})) = _
  simpa only [hunion, Measure.restrict_univ] using
    (Measure.restrict_iUnion (μ := Measure.pi (fun _ : Fin n => μ)) hdisj
      (sampleGraph_event_measurable A hsym hA)).symm
def subsetTuple {n : ℕ} (S : Finset (Fin n)) (v : Fin n → V) : Fin S.card → V :=
  fun i => v (S.orderEmbOfFin rfl i)
theorem subsetTuple_measurable {n : ℕ} (S : Finset (Fin n)) :
    Measurable (subsetTuple (V := V) S) :=
  Measurable.of_eval (fun i => measurable_pi_apply (S.orderEmbOfFin rfl i))
def normalization (n : ℕ) : ℝ≥0 := Real.toNNReal (((n * (n - 1) : ℕ) : ℝ)⁻¹)
def subsetLaw (μ : Measure V) {n : ℕ} (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x)
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    Measure (Fin S.card → V) :=
  normalization n • ∑ G : SimpleGraph (Fin n),
    Real.toNNReal (w G S) • (graphEventLaw μ A hsym G).map (subsetTuple S)
instance subsetLaw_finite (μ : Measure V) [IsProbabilityMeasure μ] {n : ℕ}
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    IsFiniteMeasure (subsetLaw μ A hsym w S) := by
  unfold subsetLaw normalization
  infer_instance
def sampledLaws (μ : Measure V) {n : ℕ} (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x)
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) : Laws V :=
  fun k => symmetrize k (assemble Finset.card (subsetLaw μ A hsym w) k)
instance sampledLaws_finite (μ : Measure V) [IsProbabilityMeasure μ] {n : ℕ}
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) (k : ℕ) :
    IsFiniteMeasure (sampledLaws μ A hsym w k) := by
  have := assemble_finite Finset.card (subsetLaw μ A hsym w) k
  exact symmetrize_finite _ _
theorem sampledLaws_symmetric (μ : Measure V) {n : ℕ} (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x)
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) (k : ℕ)
    (σ : Equiv.Perm (Fin k)) :
    (sampledLaws μ A hsym w k).map (fun v => v ∘ σ) = sampledLaws μ A hsym w k :=
  symmetrize_invariant k _ σ
private theorem sum_subset_enumeration {n : ℕ} {M : Type*} [AddCommMonoid M]
    (S : Finset (Fin n)) (f : Fin n → M) :
    (∑ i : Fin S.card, f (S.orderEmbOfFin rfl i)) = ∑ i ∈ S, f i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
  rw [Finset.sum_map]
  rfl
private theorem orderOccupation_subset {n : ℕ} (ρ : Measure (Fin n → V))
    (S : Finset (Fin n)) :
    orderOccupation S.card (ρ.map (subsetTuple S)) =
      ∑ i, ∑ j, if i ≠ j ∧ i ∈ S ∧ j ∈ S then
        ρ.map (fun v => (v i, v j)) else 0 := by
  classical
  rw [orderOccupation_eq_sum]
  simp_rw [Measure.map_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    (subsetTuple_measurable S)]
  change (∑ i : Fin S.card, ∑ j : Fin S.card, if i ≠ j then
    ρ.map (fun v => (v (S.orderEmbOfFin rfl i), v (S.orderEmbOfFin rfl j))) else 0) = _
  have hfirst : (∑ i : Fin S.card, ∑ j : Fin S.card, if i ≠ j then
      ρ.map (fun v => (v (S.orderEmbOfFin rfl i), v (S.orderEmbOfFin rfl j))) else 0) =
      ∑ i : Fin S.card, ∑ j ∈ S, if S.orderEmbOfFin rfl i ≠ j then
        ρ.map (fun v => (v (S.orderEmbOfFin rfl i), v j)) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    convert sum_subset_enumeration S (fun j => if S.orderEmbOfFin rfl i ≠ j then
      ρ.map (fun v => (v (S.orderEmbOfFin rfl i), v j)) else 0) using 1
    simp only [(S.orderEmbOfFin rfl).injective.ne_iff]
  rw [hfirst, sum_subset_enumeration S (fun i =>
    ∑ j ∈ S, if i ≠ j then ρ.map (fun v => (v i, v j)) else 0)]
  have hind (f : Fin n → Measure (V × V)) : (∑ i ∈ S, f i) =
      ∑ i, if i ∈ S then f i else 0 := by simp
  simp_rw [hind]
  clear hind hfirst
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  · simp [hi]
private theorem subsetLaw_zero (μ : Measure V) {n : ℕ} (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x)
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) (S : Finset (Fin n))
    (hzero : ∀ G, w G S = 0) : subsetLaw μ A hsym w S = 0 := by
  simp [subsetLaw, hzero]
theorem sampledLaws_zero_of_order (μ : Measure V) {n N : ℕ} (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x)
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ)
    (hw : ∀ G, FractionalGraph.SubsetFeasible G (w G))
    (hcap : ∀ G S, w G S ≠ 0 → S.card ≤ N) (k : ℕ) (hk : k < 2 ∨ N < k) :
    sampledLaws μ A hsym w k = 0 := by
  unfold sampledLaws assemble
  have hsum : (∑ S : Finset (Fin n), singleOrder S.card (subsetLaw μ A hsym w S) k) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    by_cases hSk : S.card = k
    · have hzero : ∀ G, w G S = 0 := by
        intro G
        by_contra hz
        have hsize := (hw G).2.1 S hz
        have hN := hcap G S hz
        omega
      rw [subsetLaw_zero μ A hsym w S hzero, singleOrder_zero]
    · exact singleOrder_ne _ _ _ hSk
  rw [hsum, symmetrize_zero]
private theorem subsetLaw_absolutelyContinuous (μ : Measure V) [IsProbabilityMeasure μ]
    {n : ℕ} (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    subsetLaw μ A hsym w S ≪ Measure.pi (fun _ : Fin S.card => μ) := by
  unfold subsetLaw
  apply Measure.AbsolutelyContinuous.smul_left
  rw [← Measure.sum_fintype]
  apply Measure.absolutelyContinuous_sum_left
  intro G
  apply Measure.AbsolutelyContinuous.smul_left
  have h := (Measure.absolutelyContinuous_restrict
    (μ := Measure.pi (fun _ : Fin n => μ))
    (s := {v | sampleGraph A hsym v = G})).map (subsetTuple_measurable S)
  have heq := (FiniteArity.measurePreserving_subtuple μ (S.orderEmbOfFin rfl).toEmbedding).map_eq
  change (Measure.pi (fun _ : Fin n => μ)).map (subsetTuple S) = _ at heq
  rwa [heq] at h
theorem sampledLaws_absolutelyContinuous (μ : Measure V) [IsProbabilityMeasure μ]
    {n : ℕ} (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) (k : ℕ) :
    sampledLaws μ A hsym w k ≪ Measure.pi (fun _ : Fin k => μ) := by
  apply symmetrize_absolutelyContinuous
  unfold assemble
  rw [← Measure.sum_fintype]
  apply Measure.absolutelyContinuous_sum_left
  intro S
  by_cases hSk : S.card = k
  · subst k
    simpa only [singleOrder_self] using subsetLaw_absolutelyContinuous μ A hsym w S
  · rw [singleOrder_ne _ _ _ hSk]
    exact Measure.AbsolutelyContinuous.zero _
omit [MeasurableSpace V] in
private theorem graph_observable_expansion {n : ℕ} (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x) (f : SimpleGraph (Fin n) → ℝ) :
    (fun v : Fin n → V => f (sampleGraph A hsym v)) =
      (fun v => ∑ G : SimpleGraph (Fin n),
        {v : Fin n → V | sampleGraph A hsym v = G}.indicator (fun _ => f G) v) := by
  funext v
  simp only [Set.indicator_apply]
  rw [Finset.sum_eq_single (sampleGraph A hsym v)]
  · simp
  · intro G _ hG
    simp [Ne.symm hG]
  · simp
theorem graph_observable_integrable (μ : Measure V) [IsProbabilityMeasure μ] {n : ℕ}
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A)) (f : SimpleGraph (Fin n) → ℝ) :
    Integrable (fun v : Fin n → V => f (sampleGraph A hsym v))
      (Measure.pi (fun _ : Fin n => μ)) := by
  rw [graph_observable_expansion A hsym f]
  exact integrable_finsetSum Finset.univ (fun G _ =>
    (integrable_const (μ := Measure.pi (fun _ : Fin n => μ)) (f G)).indicator
      (sampleGraph_event_measurable A hsym hA G))
theorem integral_graph_observable (μ : Measure V) [IsProbabilityMeasure μ] {n : ℕ}
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A)) (f : SimpleGraph (Fin n) → ℝ) :
    (∫ v, f (sampleGraph A hsym v) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∑ G : SimpleGraph (Fin n), f G * (graphEventLaw μ A hsym G).real Set.univ := by
  rw [graph_observable_expansion A hsym f]
  rw [integral_finsetSum Finset.univ (fun G _ =>
    (integrable_const (μ := Measure.pi (fun _ : Fin n => μ)) (f G)).indicator
      (sampleGraph_event_measurable A hsym hA G))]
  apply Finset.sum_congr rfl
  intro G _
  rw [integral_indicator (sampleGraph_event_measurable A hsym hA G), integral_const]
  simp only [graphEventLaw, measureReal_def, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul]
  ring
private theorem subsetLaw_mass (μ : Measure V) [IsProbabilityMeasure μ] {n : ℕ}
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ)
    (hw : ∀ G S, 0 ≤ w G S) (S : Finset (Fin n)) :
    (subsetLaw μ A hsym w S).real Set.univ =
      (normalization n : ℝ) * ∑ G : SimpleGraph (Fin n),
        w G S * (graphEventLaw μ A hsym G).real Set.univ := by
  rw [subsetLaw, measureReal_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal]
  congr 1
  rw [Measure.finsetSum_apply]
  rw [ENNReal.toReal_sum (fun G _ => measure_ne_top
    (Real.toNNReal (w G S) • (graphEventLaw μ A hsym G).map (subsetTuple S)) _)]
  apply Finset.sum_congr rfl
  intro G _
  rw [Measure.smul_apply, Measure.map_apply (subsetTuple_measurable S) MeasurableSet.univ]
  simp [Real.coe_toNNReal _ (hw G S), ENNReal.smul_def, measureReal_def]
theorem sampledLaws_cost (μ : Measure V) [IsProbabilityMeasure μ] {n : ℕ}
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A))
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ)
    (hw : ∀ G S, 0 ≤ w G S) :
    cost (sampledLaws μ A hsym w) =
      (∫ v, ∑ S, w (sampleGraph A hsym v) S
        ∂Measure.pi (fun _ : Fin n => μ)) / ((n * (n - 1) : ℕ) : ℝ) := by
  have hraw : cost (sampledLaws μ A hsym w) =
      cost (assemble Finset.card (subsetLaw μ A hsym w)) := by
    unfold cost sampledLaws
    congr 1
    funext k
    simp only [measureReal_def, symmetrize_univ]
  rw [hraw, cost_assemble]
  simp_rw [subsetLaw_mass μ A hsym w hw]
  rw [← Finset.mul_sum, Finset.sum_comm]
  rw [integral_graph_observable μ A hsym hA (fun G => ∑ S, w G S)]
  simp_rw [Finset.sum_mul]
  simp only [normalization, Real.coe_toNNReal _ (inv_nonneg.mpr (Nat.cast_nonneg _))]
  ring
private theorem orderOccupation_nnreal_smul (k : ℕ) (c : ℝ≥0)
    (ρ : Measure (Fin k → V)) : orderOccupation k (c • ρ) = c • orderOccupation k ρ := by
  simpa only [ENNReal.smul_def] using orderOccupation_smul k (c : ℝ≥0∞) ρ
private theorem pairLoad_exact {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Finset (Fin n) → ℝ) (hw : FractionalGraph.SubsetFeasible G w)
    (i j : Fin n) (hij : i ≠ j) :
    FractionalGraph.pairLoad w i j = if G.Adj i j then 1 else 0 := by
  split_ifs with hG
  · exact hw.2.2 i j hG
  · unfold FractionalGraph.pairLoad
    apply Finset.sum_eq_zero
    intro S _
    by_cases hS : i ∈ S ∧ j ∈ S
    · have hz : w S = 0 := by
        by_contra hzero
        exact hG ((hw.2.1 S hzero).2 hS.1 hS.2 hij)
      simp [hS, hz]
    · simp [hS]
private theorem weighted_subset_occupation {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Finset (Fin n) → ℝ) (hw : FractionalGraph.SubsetFeasible G w)
    (ρ : Measure (Fin n → V)) :
    (∑ S : Finset (Fin n), orderOccupation S.card
      (Real.toNNReal (w S) • ρ.map (subsetTuple S))) =
      ∑ i, ∑ j, if G.Adj i j then ρ.map (fun v => (v i, v j)) else 0 := by
  classical
  simp_rw [orderOccupation_nnreal_smul, orderOccupation_subset, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp
  · have hcoeff : (∑ S : Finset (Fin n),
        if i ∈ S ∧ j ∈ S then Real.toNNReal (w S) else 0) =
        if G.Adj i j then (1 : ℝ≥0) else 0 := by
      have hterm (S : Finset (Fin n)) :
          (if i ∈ S ∧ j ∈ S then Real.toNNReal (w S) else 0) =
            Real.toNNReal (if i ∈ S ∧ j ∈ S then w S else 0) := by
        split_ifs <;> simp
      simp_rw [hterm]
      rw [← Real.toNNReal_sum_of_nonneg (by
        intro S _; split_ifs; exact hw.1 S; exact le_rfl)]
      change Real.toNNReal (FractionalGraph.pairLoad w i j) = _
      rw [pairLoad_exact G w hw i j hij]
      split_ifs <;> norm_num
    have hterm (S : Finset (Fin n)) :
        Real.toNNReal (w S) • (if i ≠ j ∧ i ∈ S ∧ j ∈ S then
          ρ.map (fun v => (v i, v j)) else 0) =
        (if i ∈ S ∧ j ∈ S then Real.toNNReal (w S) else 0) •
          ρ.map (fun v => (v i, v j)) := by
      split_ifs <;> simp_all
    simp_rw [hterm]
    rw [← Finset.sum_smul, hcoeff]
    split_ifs <;> simp
private theorem graphEventLaw_edge_sum (μ : Measure V) {n : ℕ}
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A)) (i j : Fin n) (hij : i ≠ j) :
    (∑ G : SimpleGraph (Fin n), if G.Adj i j then graphEventLaw μ A hsym G else 0) =
      (Measure.pi (fun _ : Fin n => μ)).restrict {v | A (v i) (v j) = true} := by
  let E : Set (Fin n → V) := {v | A (v i) (v j) = true}
  have hE : MeasurableSet E :=
    (hA.comp (show Measurable (fun v : Fin n → V => (v i, v j)) from
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)))
        (measurableSet_singleton true)
  have hrestrict (G : SimpleGraph (Fin n)) :
      (graphEventLaw μ A hsym G).restrict E =
        if G.Adj i j then graphEventLaw μ A hsym G else 0 := by
    unfold graphEventLaw
    rw [Measure.restrict_restrict hE]
    by_cases hG : G.Adj i j
    · rw [ite_eq_left hG]
      congr 1
      ext v
      constructor
      · exact fun h => h.2
      · intro hv
        refine ⟨?_, hv⟩
        have h : (sampleGraph A hsym v).Adj i j := hv.symm ▸ hG
        exact h.2
    · rw [ite_eq_right hG]
      have he : E ∩ {v : Fin n → V | sampleGraph A hsym v = G} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have h : (sampleGraph A hsym v).Adj i j := ⟨hij, hv.1⟩
        exact hG (hv.2 ▸ h)
      rw [he, Measure.restrict_empty]
  calc
    _ = ∑ G : SimpleGraph (Fin n), (graphEventLaw μ A hsym G).restrict E := by
      simp_rw [hrestrict]
    _ = (∑ G : SimpleGraph (Fin n), graphEventLaw μ A hsym G).restrict E := by
      ext B hB
      simp [Measure.finsetSum_apply, Measure.restrict_apply hB]
    _ = _ := by rw [graphEventLaw_sum μ A hsym hA]
private theorem averaged_edge_map (μ : Measure V) [IsProbabilityMeasure μ] {n : ℕ}
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A)) (i j : Fin n) (hij : i ≠ j) :
    (∑ G : SimpleGraph (Fin n), if G.Adj i j then
      (graphEventLaw μ A hsym G).map (fun v => (v i, v j)) else 0) =
      (μ.prod μ).restrict {p | A p.1 p.2 = true} := by
  have hf : Measurable (fun v : Fin n → V => (v i, v j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hcomm : (∑ G : SimpleGraph (Fin n),
      if G.Adj i j then graphEventLaw μ A hsym G else 0).map (fun v => (v i, v j)) =
      ∑ G : SimpleGraph (Fin n), if G.Adj i j then
        (graphEventLaw μ A hsym G).map (fun v => (v i, v j)) else 0 := by
    rw [Measure.map_finset_sum hf.aemeasurable]
    apply Finset.sum_congr rfl
    intro G _
    split_ifs <;> simp
  rw [← hcomm, graphEventLaw_edge_sum μ A hsym hA i j hij]
  have hrestrict := Measure.restrict_map (μ := Measure.pi (fun _ : Fin n => μ)) hf
    (hA (measurableSet_singleton true))
  change ((Measure.pi (fun _ : Fin n => μ)).map (fun v => (v i, v j))).restrict
      {p | A p.1 p.2 = true} =
    ((Measure.pi (fun _ : Fin n => μ)).restrict {v | A (v i) (v j) = true}).map
      (fun v => (v i, v j)) at hrestrict
  rw [(FiniteArity.measurePreserving_pair μ i j hij).map_eq] at hrestrict
  exact hrestrict.symm
private theorem ordered_constant_sum (n : ℕ) (ν : Measure (V × V)) :
    (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then ν else 0) = (n * (n - 1)) • ν := by
  have hinner (i : Fin n) : (∑ j : Fin n, if i ≠ j then ν else 0) = (n - 1) • ν := by
    rw [← Finset.sum_filter, Finset.sum_const]
    have heq : (Finset.univ.filter (fun j : Fin n => i ≠ j)) = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_fin, smul_smul]
theorem sampledLaws_occupation (μ : Measure V) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 2 ≤ n) (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A))
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ)
    (hw : ∀ G, FractionalGraph.SubsetFeasible G (w G)) :
    occupation (sampledLaws μ A hsym w) =
      (μ.prod μ).restrict {p | A p.1 p.2 = true} := by
  have hraw : occupation (sampledLaws μ A hsym w) =
      ∑ S : Finset (Fin n), orderOccupation S.card (subsetLaw μ A hsym w S) := by
    unfold occupation sampledLaws
    simp_rw [orderOccupation_symmetrize]
    exact occupation_assemble Finset.card (subsetLaw μ A hsym w)
  rw [hraw]
  simp_rw [subsetLaw, orderOccupation_nnreal_smul, orderOccupation_finsetSum]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [weighted_subset_occupation _ _ (hw _)]
  have hedge : (∑ G : SimpleGraph (Fin n), ∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then (graphEventLaw μ A hsym G).map (fun v => (v i, v j)) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then
        (μ.prod μ).restrict {p | A p.1 p.2 = true} else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      simp
    · rw [ite_eq_left hij]
      exact averaged_edge_map μ A hsym hA i j hij
  rw [hedge, ordered_constant_sum]
  have hpos : (0 : ℝ) < (n * (n - 1) : ℕ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n - 1)
  have hscalar : normalization n * (n * (n - 1) : ℕ) = (1 : ℝ≥0) := by
    apply NNReal.coe_injective
    simp only [normalization, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le), NNReal.coe_one]
    exact inv_mul_cancel₀ hpos.ne'
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul, hscalar, one_smul]
theorem sampledLaws_feasible (μ : Measure V) [IsProbabilityMeasure μ] {n N : ℕ}
    (hn : 2 ≤ n) (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A))
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ)
    (hw : ∀ G, FractionalGraph.SubsetFeasible G (w G))
    (hcap : ∀ G S, w G S ≠ 0 → S.card ≤ N) :
    Feasible (fun x y => A x y = true)
      ((μ.prod μ).restrict {p | A p.1 p.2 = true}) (sampledLaws μ A hsym w) := by
  have hbalance := sampledLaws_occupation μ hn A hsym hA w hw
  refine ⟨sampledLaws_zero_of_order μ A hsym w hw hcap 0 (Or.inl (by omega)),
    sampledLaws_zero_of_order μ A hsym w hw hcap 1 (Or.inl (by omega)), ?_, hbalance⟩
  intro k
  exact ae_all_pairs_of_balance (sampledLaws μ A hsym w)
    ((μ.prod μ).restrict {p | A p.1 p.2 = true}) hbalance
    (fun p => A p.1 p.2 = true) (ae_restrict_mem (hA (measurableSet_singleton true))) k
theorem sampledLaws_distinct [MeasurableEq V] (μ : Measure V)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {n : ℕ}
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (w : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) (k : ℕ) :
    ∀ᵐ v ∂sampledLaws μ A hsym w k, Function.Injective v := by
  have hdiag : (μ.prod μ) (Set.diagonal V) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have hpre (x : V) : Prod.mk x ⁻¹' Set.diagonal V = {x} := by
      ext y
      simp [Set.diagonal, eq_comm]
    simp_rw [hpre, measure_singleton]
    simp
  have hp : ∀ᵐ p : V × V ∂μ.prod μ, p.1 ≠ p.2 := by
    simpa only [ae_iff, not_not, Set.diagonal] using hdiag
  have htuples := FiniteArity.ae_all_pairs μ k (fun p => p.1 ≠ p.2) hp
  have htuples' : ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ), Function.Injective v := by
    filter_upwards [htuples] with v hv
    intro i j hij
    by_contra hne
    exact hv i j hne hij
  exact (sampledLaws_absolutelyContinuous μ A hsym w k).ae_le htuples'
end Erdos1017.PhysicalPrimalSampling
end
end
-- FractionalCappedGraph
section
noncomputable section
namespace Erdos1017.FractionalCappedGraph
open scoped BigOperators
open FractionalGraph (Edge)
variable {n : ℕ}
open scoped Classical
def Clique (G : SimpleGraph (Fin n)) (N : ℕ) :=
  {K : FractionalGraph.Clique G // K.val.card ≤ N}
instance (G : SimpleGraph (Fin n)) (N : ℕ) : Fintype (Clique G N) := by
  unfold Clique
  exact Fintype.ofFinite _
instance (G : SimpleGraph (Fin n)) (N : ℕ) : DecidableEq (Clique G N) :=
  inferInstanceAs (DecidableEq (Subtype _))
def column (G : SimpleGraph (Fin n)) (N : ℕ) (K : Clique G N) : Edge G → ℝ :=
  FractionalGraph.column G K.val
def Feasible (G : SimpleGraph (Fin n)) (N : ℕ) (w : Clique G N → ℝ) : Prop :=
  FinitePrimal.Feasible (column G N) (fun _ => 1) w
def value (G : SimpleGraph (Fin n)) (N : ℕ) : ℝ :=
  sInf {c | ∃ w, Feasible G N w ∧ FinitePrimal.cost w = c}
def edgeClique (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) (e : Edge G) : Clique G N :=
  ⟨FractionalGraph.edgeClique G e, by
    change e.val.toFinset.card ≤ N
    rw [FractionalGraph.edge_toFinset_card]
    exact hN⟩
theorem column_edgeClique (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) (e : Edge G) :
    column G N (edgeClique G N hN e) = Pi.single e 1 :=
  FractionalGraph.column_edgeClique G e
def positiveWeight (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) (K : Clique G N) : ℝ :=
  let ε : ℝ := 1 / (2 * (Fintype.card (Clique G N) + 1))
  ε + ∑ e : Edge G,
    (if K = edgeClique G N hN e then
      1 - ε * ∑ L : Clique G N, column G N L e else 0)
theorem column_le_one (G : SimpleGraph (Fin n)) (N : ℕ) (K : Clique G N) (e : Edge G) :
    column G N K e ≤ 1 := by
  exact FractionalGraph.column_le_one G K.val e
theorem positiveWeight_pos (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) (K : Clique G N) :
    0 < positiveWeight G N hN K := by
  let ε : ℝ := 1 / (2 * (Fintype.card (Clique G N) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsum (e : Edge G) : 0 ≤ 1 - ε * ∑ L : Clique G N, column G N L e := by
    have hcount : (∑ L : Clique G N, column G N L e) ≤ Fintype.card (Clique G N) := by
      calc
        (∑ L : Clique G N, column G N L e) ≤ ∑ _ : Clique G N, (1 : ℝ) :=
          Finset.sum_le_sum (fun L _ => column_le_one G N L e)
        _ = Fintype.card (Clique G N) := by simp
    have hcast : (0 : ℝ) ≤ Fintype.card (Clique G N) := Nat.cast_nonneg _
    have hden : (0 : ℝ) < 2 * (Fintype.card (Clique G N) + 1) := by positivity
    dsimp [ε]
    rw [div_mul_eq_mul_div]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hden).mpr
    nlinarith
  unfold positiveWeight
  apply add_pos_of_pos_of_nonneg hε
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact hsum e
  · exact le_rfl
theorem positiveWeight_moment (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) :
    FinitePrimal.moment (column G N) (positiveWeight G N hN) = (fun _ => 1) := by
  classical
  funext q
  simp only [FinitePrimal.moment, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let ε : ℝ := 1 / (2 * (Fintype.card (Clique G N) + 1))
  change (∑ K : Clique G N, (ε + ∑ e : Edge G,
    if K = edgeClique G N hN e then 1 - ε * ∑ L : Clique G N, column G N L e else 0) *
      column G N K q) = 1
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (e : Edge G) :
      (∑ K : Clique G N,
        (if K = edgeClique G N hN e then
          1 - ε * ∑ L : Clique G N, column G N L e else 0) * column G N K q) =
        (1 - ε * ∑ L : Clique G N, column G N L e) * column G N (edgeClique G N hN e) q := by
    simp
  simp_rw [hterm, column_edgeClique]
  simp only [Pi.single_apply]
  have hsum : (∑ e : Edge G,
      (1 - ε * ∑ L : Clique G N, column G N L e) *
        (if q = e then (1 : ℝ) else 0)) =
      1 - ε * ∑ L : Clique G N, column G N L q := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro e _ he
      simp [Ne.symm he]
    · simp
  rw [hsum, ← Finset.mul_sum]
  ring
theorem columns_span (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) :
    Submodule.span ℝ (Set.range (column G N)) = ⊤ := by
  apply top_unique
  intro v _
  have hbasis (e : Edge G) :
      Pi.single e (1 : ℝ) ∈ Submodule.span ℝ (Set.range (column G N)) := by
    rw [← column_edgeClique G N hN e]
    exact Submodule.subset_span ⟨edgeClique G N hN e, rfl⟩
  have hv := (Pi.basisFun ℝ (Edge G)).sum_repr v
  rw [← hv]
  apply Submodule.sum_mem
  intro e _
  apply Submodule.smul_mem
  simpa only [Pi.basisFun_apply] using hbasis e
theorem exists_linear_primal_dual (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) :
    ∃ w : Clique G N → ℝ, Feasible G N w ∧
      ∃ y : (Edge G → ℝ) →L[ℝ] ℝ,
        (∀ K, y (column G N K) ≤ 1) ∧
        y (fun _ => 1) = FinitePrimal.cost w ∧
        ∀ v, Feasible G N v → FinitePrimal.cost w ≤ FinitePrimal.cost v :=
  FiniteLinearProgram.exists_primal_dual (column G N) (fun _ => 1)
    (positiveWeight G N hN) (positiveWeight_pos G N hN)
    (positiveWeight_moment G N hN) (columns_span G N hN)
theorem exists_optimal (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) :
    ∃ w, Feasible G N w ∧ ∀ v, Feasible G N v → FinitePrimal.cost w ≤ FinitePrimal.cost v := by
  obtain ⟨w, hw, _, _, _, hmin⟩ := exists_linear_primal_dual G N hN
  exact ⟨w, hw, hmin⟩
theorem value_eq_optimal (G : SimpleGraph (Fin n)) (N : ℕ) (w : Clique G N → ℝ)
    (hw : Feasible G N w)
    (hmin : ∀ v, Feasible G N v → FinitePrimal.cost w ≤ FinitePrimal.cost v) :
    value G N = FinitePrimal.cost w := by
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro c ⟨v, hv, rfl⟩
      exact Finset.sum_nonneg (fun K _ => hv.1 K)
    · exact ⟨w, hw, rfl⟩
  · refine le_csInf (s := {c | ∃ v, Feasible G N v ∧ FinitePrimal.cost v = c})
      ⟨FinitePrimal.cost w, w, hw, rfl⟩ ?_
    rintro c ⟨v, hv, rfl⟩
    exact hmin v hv
theorem value_nonneg (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) : 0 ≤ value G N := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal G N hN
  rw [value_eq_optimal G N w hw hmin]
  exact Finset.sum_nonneg (fun K _ => hw.1 K)
theorem moment_apply (G : SimpleGraph (Fin n)) (N : ℕ) (w : Clique G N → ℝ) (e : Edge G) :
    FinitePrimal.moment (column G N) w e = ∑ K, w K * column G N K e := by
  simp only [FinitePrimal.moment, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
theorem weight_mem_Icc (G : SimpleGraph (Fin n)) (N : ℕ) (w : Clique G N → ℝ)
    (hw : Feasible G N w) (K : Clique G N) : w K ∈ Set.Icc 0 1 := by
  obtain ⟨u, hu, v, hv, huv⟩ := (Finset.one_lt_card (s := K.val.val)).mp
    (by have := K.val.property.1; omega)
  have hadj : G.Adj u v := K.val.property.2 hu hv huv
  let e : Edge G := ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr hadj⟩
  have hcol : column G N K e = 1 := by
    simp [column, FractionalGraph.column, e, Sym2.toFinset_mk_eq,
      Finset.insert_subset_iff, Finset.singleton_subset_iff, hu, hv]
  have hnonneg (L : Clique G N) : 0 ≤ column G N L e := by
    unfold column FractionalGraph.column
    split_ifs <;> norm_num
  have hsum := Finset.single_le_sum (s := Finset.univ) (f := fun L => w L * column G N L e)
    (fun L _ => mul_nonneg (hw.1 L) (hnonneg L)) (Finset.mem_univ K)
  have hmoment : (∑ L, w L * column G N L e) = 1 :=
    (moment_apply G N w e).symm.trans (congrFun hw.2 e)
  rw [hcol, mul_one, hmoment] at hsum
  exact ⟨hw.1 K, hsum⟩
end Erdos1017.FractionalCappedGraph
namespace Erdos1017.WeightedGraph
variable {n : ℕ}
def CappedDualFeasible (G : SimpleGraph (Fin n)) (N : ℕ) (y : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, y i j = y j i) ∧ (∀ i j, ¬G.Adj i j → y i j = 0) ∧
    ∀ S : Finset (Fin n), S.card ≤ N → G.IsClique (S : Set (Fin n)) → charge y S ≤ 1
end Erdos1017.WeightedGraph
namespace Erdos1017.FractionalCappedGraph
open FractionalGraph (Edge)
variable {n : ℕ}
theorem functionalMatrix_cappedDualFeasible (G : SimpleGraph (Fin n)) (N : ℕ)
    (y : (Edge G → ℝ) →L[ℝ] ℝ) (hy : ∀ K, y (column G N K) ≤ 1) :
    WeightedGraph.CappedDualFeasible G N (FractionalGraph.functionalMatrix G y) := by
  refine ⟨FractionalGraph.functionalMatrix_symm G y, FractionalGraph.functionalMatrix_nonedge G y, ?_⟩
  intro S hSN hS
  by_cases hcard : 2 ≤ S.card
  · let K : Clique G N := ⟨⟨S, hcard, hS⟩, hSN⟩
    exact (FractionalGraph.functionalMatrix_charge G y K.val).trans_le (hy K)
  · rw [FractionalGraph.functionalMatrix_charge_small G y S (by omega)]
    norm_num
theorem exists_optimal_dual (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) :
    ∃ y : Fin n → Fin n → ℝ, WeightedGraph.CappedDualFeasible G N y ∧
      WeightedGraph.objective (fun _ => 1) y = value G N := by
  obtain ⟨w, hw, y, hy, hcost, hmin⟩ := exists_linear_primal_dual G N hN
  refine ⟨FractionalGraph.functionalMatrix G y, functionalMatrix_cappedDualFeasible G N y hy, ?_⟩
  rw [FractionalGraph.functionalMatrix_objective, hcost, value_eq_optimal G N w hw hmin]
end Erdos1017.FractionalCappedGraph
end
end
-- FractionalCappedBoundedDual
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.FractionalCappedGraph
open FractionalGraph (Edge pairLoad)
variable {n : ℕ}
open scoped Classical
def SubsetFeasible (G : SimpleGraph (Fin n)) (N : ℕ) (w : Finset (Fin n) → ℝ) : Prop :=
  FractionalGraph.SubsetFeasible G w ∧ ∀ S, w S ≠ 0 → S.card ≤ N
theorem sum_clique_subsets (G : SimpleGraph (Fin n)) (N : ℕ) (f : Finset (Fin n) → ℝ)
    (hf : ∀ S : Finset (Fin n), ¬((2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))) ∧ S.card ≤ N) → f S = 0) :
    (∑ K : Clique G N, f K.val.val) = ∑ S, f S := by
  let e : Clique G N ≃ {S : Finset (Fin n) //
      (2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))) ∧ S.card ≤ N} :=
    { toFun K := ⟨K.val.val, K.val.property, K.property⟩
      invFun S := ⟨⟨S.val, S.property.1⟩, S.property.2⟩
      left_inv K := by cases K; rfl
      right_inv S := by cases S; rfl }
  rw [Fintype.sum_equiv e (fun K => f K.val.val) (fun S => f S.val) (fun _ => rfl)]
  rw [← Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin n) =>
      (2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))) ∧ S.card ≤ N) (by simp) f,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : (2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))) ∧ S.card ≤ N
  · simp [hS]
  · simp [hS, hf S hS]
def extendWeights (G : SimpleGraph (Fin n)) (N : ℕ) (w : Clique G N → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  if hS : (2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))) ∧ S.card ≤ N then
    w ⟨⟨S, hS.1⟩, hS.2⟩ else 0
theorem extendWeights_sum (G : SimpleGraph (Fin n)) (N : ℕ) (w : Clique G N → ℝ)
    (f : Finset (Fin n) → ℝ) :
    (∑ S, extendWeights G N w S * f S) = ∑ K : Clique G N, w K * f K.val.val := by
  rw [← sum_clique_subsets G N (fun S => extendWeights G N w S * f S)
    (by intro S hS; simp [extendWeights, hS])]
  apply Finset.sum_congr rfl
  intro K _
  have hK : (⟨⟨K.val.val, K.val.property⟩, K.property⟩ : Clique G N) = K := by cases K; rfl
  have hprop : (2 ≤ K.val.val.card ∧ G.IsClique (K.val.val : Set (Fin n))) ∧ K.val.val.card ≤ N :=
    ⟨K.val.property, K.property⟩
  simp only [extendWeights, dite_eq_left hprop, hK]
theorem extendWeights_feasible (G : SimpleGraph (Fin n)) (N : ℕ) (w : Clique G N → ℝ)
    (hw : Feasible G N w) : SubsetFeasible G N (extendWeights G N w) := by
  have hsupport (S : Finset (Fin n)) (hS : extendWeights G N w S ≠ 0) :
      (2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))) ∧ S.card ≤ N := by
    by_contra hnot
    exact hS (by simp [extendWeights, hnot])
  refine ⟨⟨?_, fun S hS => (hsupport S hS).1, ?_⟩, fun S hS => (hsupport S hS).2⟩
  · intro S
    unfold extendWeights
    split_ifs
    · exact hw.1 _
    · exact le_rfl
  · intro u v huv
    let e : Edge G := ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr huv⟩
    have h := congrFun hw.2 e
    have h' := (moment_apply G N w e).symm.trans h
    unfold FractionalGraph.pairLoad
    have heq : (∑ S, if u ∈ S ∧ v ∈ S then extendWeights G N w S else 0) =
        ∑ S, extendWeights G N w S * (if u ∈ S ∧ v ∈ S then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> simp
    rw [heq, extendWeights_sum]
    simpa [column, FractionalGraph.column, e, Sym2.toFinset_mk_eq,
      Finset.insert_subset_iff, Finset.singleton_subset_iff] using h'
theorem subset_feasible_restrict (G : SimpleGraph (Fin n)) (N : ℕ) (w : Finset (Fin n) → ℝ)
    (hw : SubsetFeasible G N w) : Feasible G N (fun K => w K.val.val) := by
  refine ⟨fun K => hw.1.1 K.val.val, ?_⟩
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h u v =>
    have huv := (SimpleGraph.mem_edgeSet G).mp he
    apply (moment_apply G N (fun K => w K.val.val) ⟨s(u, v), he⟩).trans
    simp only [column, FractionalGraph.column,
      Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [sum_clique_subsets G N (fun S => w S * (if u ∈ S ∧ v ∈ S then 1 else 0))]
    · simpa [FractionalGraph.pairLoad, mul_ite] using hw.1.2.2 u v huv
    · intro S hS
      have hz : w S = 0 := by
        by_contra h
        exact hS ⟨hw.1.2.1 S h, hw.2 S h⟩
      simp [hz]
theorem subset_feasible_cost (G : SimpleGraph (Fin n)) (N : ℕ) (w : Finset (Fin n) → ℝ)
    (hw : SubsetFeasible G N w) : FinitePrimal.cost (fun K : Clique G N => w K.val.val) = ∑ S, w S := by
  apply sum_clique_subsets
  intro S hS
  by_contra h
  exact hS ⟨hw.1.2.1 S h, hw.2 S h⟩
theorem value_le_subset_cost (G : SimpleGraph (Fin n)) (N : ℕ) (w : Finset (Fin n) → ℝ)
    (hw : SubsetFeasible G N w) : value G N ≤ ∑ S, w S := by
  rw [← subset_feasible_cost G N w hw]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨v, hv, rfl⟩
    exact Finset.sum_nonneg (fun K _ => hv.1 K)
  · exact ⟨_, subset_feasible_restrict G N w hw, rfl⟩
theorem repairKernel_subset (S : Finset (Fin n)) (u v : Fin n) (hu : u ∈ S) (hv : v ∈ S)
    (T : Finset (Fin n)) (hT : FractionalGraph.repairKernel S u v T ≠ 0) : T ⊆ S := by
  by_cases hcard : 2 ≤ T.card
  · unfold FractionalGraph.repairKernel FractionalGraph.sampleWeights at hT
    rw [ite_eq_left hcard] at hT
    obtain ⟨ω, _, hω⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
    split_ifs at hω with heq
    · simpa only [heq] using FractionalGraph.repairSelection_subset S u v hu hv ω.1 ω.2
    · exact (hω rfl).elim
  · exact (hT (by simp [FractionalGraph.repairKernel, FractionalGraph.sampleWeights, hcard])).elim
theorem deletionKernel_subset (S : Finset (Fin n)) (u v : Fin n)
    (T : Finset (Fin n)) (hT : FractionalGraph.deletionKernel S u v T ≠ 0) : T ⊆ S := by
  by_cases hcontains : u ∈ S ∧ v ∈ S
  · exact repairKernel_subset S u v hcontains.1 hcontains.2 T
      (by simpa only [FractionalGraph.deletionKernel, ite_eq_left hcontains] using hT)
  · have hTS : T = S := by
      by_contra h
      exact hT (by simp [FractionalGraph.deletionKernel, hcontains, h])
    exact hTS ▸ Finset.Subset.rfl
theorem deleteEdgeWeights_feasible (G : SimpleGraph (Fin n)) (N : ℕ)
    (w : Finset (Fin n) → ℝ) (hw : SubsetFeasible G N w) (u v : Fin n) (huv : u ≠ v) :
    SubsetFeasible (G.deleteEdges {s(u, v)}) N (FractionalGraph.deleteEdgeWeights w u v) := by
  refine ⟨FractionalGraph.deleteEdgeWeights_feasible G w hw.1 u v huv, ?_⟩
  intro T hT
  obtain ⟨S, _, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  have hparts := mul_ne_zero_iff.mp hS
  exact (Finset.card_le_card (deletionKernel_subset S u v T hparts.2)).trans (hw.2 S hparts.1)
theorem value_delete_edge_le (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N)
    (u v : Fin n) (huv : G.Adj u v) :
    value (G.deleteEdges {s(u, v)}) N ≤ value G N + 3 := by
  obtain ⟨w, hw, hmin⟩ := exists_optimal G N hN
  have hext := extendWeights_feasible G N w hw
  have hnew := deleteEdgeWeights_feasible G N (extendWeights G N w) hext u v huv.ne
  have hbound := (value_le_subset_cost _ N _ hnew).trans
    (FractionalGraph.deleteEdgeWeights_cost (extendWeights G N w) hext.1.1 u v)
  rw [hext.1.2.2 u v huv] at hbound
  have hcost : (∑ S, extendWeights G N w S) = FinitePrimal.cost w := by
    simpa [FinitePrimal.cost] using extendWeights_sum G N w (fun _ => 1)
  rw [hcost, ← value_eq_optimal G N w hw hmin] at hbound
  simpa using hbound
end Erdos1017.FractionalCappedGraph
namespace Erdos1017.WeightedGraph
open scoped BigOperators
variable {n : ℕ}
open scoped Classical
theorem capped_dual_objective_le_subset_cost (G : SimpleGraph (Fin n)) (N : ℕ)
    (y : Fin n → Fin n → ℝ) (hy : CappedDualFeasible G N y)
    (w : Finset (Fin n) → ℝ) (hw : FractionalCappedGraph.SubsetFeasible G N w) :
    objective (fun _ => 1) y ≤ ∑ S, w S := by
  have hcharge : objective (fun _ => 1) y = ∑ S, w S * charge y S := by
    rw [weighted_charge_identity]
    unfold objective
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : G.Adj i j
    · simp [hw.1.2.2 i j hij]
    · simp [hy.2.1 i j hij]
  rw [hcharge]
  apply Finset.sum_le_sum
  intro S _
  by_cases hz : w S = 0
  · simp [hz]
  · have hS := hw.1.2.1 S hz
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (hy.2.2 S (hw.2 S hz) hS.2) (hw.1.1 S)
theorem capped_dual_objective_le_value (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N)
    (y : Fin n → Fin n → ℝ) (hy : CappedDualFeasible G N y) :
    objective (fun _ => 1) y ≤ FractionalCappedGraph.value G N := by
  obtain ⟨w, hw, hmin⟩ := FractionalCappedGraph.exists_optimal G N hN
  rw [FractionalCappedGraph.value_eq_optimal G N w hw hmin]
  have h := capped_dual_objective_le_subset_cost G N y hy
    (FractionalCappedGraph.extendWeights G N w) (FractionalCappedGraph.extendWeights_feasible G N w hw)
  have hcost := FractionalCappedGraph.extendWeights_sum G N w (fun _ => 1)
  simp only [mul_one] at hcost
  simpa only [hcost, FinitePrimal.cost] using h
private theorem capped_isSelectedEdge_swap (u v i j : Fin n) :
    isSelectedEdge u v i j ↔ isSelectedEdge u v j i := by
  simp only [isSelectedEdge]
  tauto
theorem capped_dualFeasible_eraseEdge (G : SimpleGraph (Fin n)) (N : ℕ)
    (y : Fin n → Fin n → ℝ) (hy : CappedDualFeasible G N y) (u v : Fin n)
    (huv : G.Adj u v) :
    CappedDualFeasible (G.deleteEdges {s(u, v)}) N (eraseEdge y u v) := by
  classical
  have hnot_selected {i j : Fin n} (h : ¬isSelectedEdge u v i j)
      (hij : G.Adj i j) : (G.deleteEdges {s(u, v)}).Adj i j := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hij, ?_⟩
    intro heq
    exact h (by simpa [isSelectedEdge, Sym2.eq_iff] using heq)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases h : isSelectedEdge u v i j
    · have h' := (capped_isSelectedEdge_swap u v i j).mp h
      simp [eraseEdge, h, h']
    · have h' := (capped_isSelectedEdge_swap u v i j).mpr.mt h
      simp [eraseEdge, h, h', hy.1 i j]
  · intro i j hij
    by_cases h : isSelectedEdge u v i j
    · simp [eraseEdge, h]
    · have hG : ¬G.Adj i j := fun hadj => hij (hnot_selected h hadj)
      simp [eraseEdge, h, hy.2.1 i j hG]
  · intro S hSN hS
    have hG : G.IsClique (S : Set (Fin n)) := by
      intro i hi j hj hij
      exact (SimpleGraph.deleteEdges_adj.mp (hS hi hj hij)).1
    have hno : ¬(u ∈ S ∧ v ∈ S) := by
      intro h
      have hadj := hS h.1 h.2 huv.ne
      exact (SimpleGraph.deleteEdges_adj.mp hadj).2 (Set.mem_singleton_iff.mpr rfl)
    have hsame : ∀ i ∈ S, ∀ j ∈ S, eraseEdge y u v i j = y i j := by
      intro i hi j hj
      have h : ¬isSelectedEdge u v i j := by
        intro h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno ⟨hi, hj⟩
        · exact hno ⟨hj, hi⟩
      simp [eraseEdge, h]
    calc
      charge (eraseEdge y u v) S = charge y S := by
        rw [charge_eq_sum, charge_eq_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        exact hsame i hi j hj
      _ ≤ 1 := hy.2.2 S hSN hG
private theorem capped_dualFeasible_entry_le_one (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N)
    (y : Fin n → Fin n → ℝ) (hy : CappedDualFeasible G N y) (i j : Fin n) :
    y i j ≤ 1 := by
  by_cases hij : G.Adj i j
  · have hclique : G.IsClique (({i, j} : Finset (Fin n)) : Set (Fin n)) := by
      simpa using (SimpleGraph.isClique_pair).mpr (fun _ => hij)
    have h := hy.2.2 {i, j} (by simpa [Finset.card_pair hij.ne] using hN) hclique
    have hdiagᵢ : y i i = 0 := hy.2.1 i i (fun h => G.irrefl h)
    have hdiagⱼ : y j j = 0 := hy.2.1 j j (fun h => G.irrefl h)
    have hcharge : charge y {i, j} = y i j := by
      rw [charge_eq_sum]
      simp [Finset.sum_pair hij.ne, hdiagᵢ, hdiagⱼ, hy.1 j i]
    rwa [hcharge] at h
  · rw [hy.2.1 i j hij]
    norm_num
theorem optimal_capped_dual_mem_Icc (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N)
    (y : Fin n → Fin n → ℝ) (hy : CappedDualFeasible G N y)
    (hopt : objective (fun _ => 1) y = FractionalCappedGraph.value G N) (i j : Fin n) :
    y i j ∈ Set.Icc (-3 : ℝ) 1 := by
  constructor
  · by_cases hij : G.Adj i j
    · have hnew := capped_dualFeasible_eraseEdge G N y hy i j hij
      have hweak := capped_dual_objective_le_value (G.deleteEdges {s(i, j)}) N hN
        (eraseEdge y i j) hnew
      have hdelete := FractionalCappedGraph.value_delete_edge_le G N hN i j hij
      rw [objective_eraseEdge y hy.1 i j hij.ne, hopt] at hweak
      linarith
    · rw [hy.2.1 i j hij]
      norm_num
  · exact capped_dualFeasible_entry_le_one G N hN y hy i j
theorem capped_dualFeasible_comap {k : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ) (π : Fin k → Fin n)
    (y : Fin n → Fin n → ℝ) (hy : CappedDualFeasible G N y) :
    CappedDualFeasible (G.comap π) N (fun i j => y (π i) (π j)) := by
  refine ⟨fun i j => hy.1 _ _, fun i j hij => hy.2.1 _ _ hij, ?_⟩
  intro S hSN hS
  rw [charge_comap G π y S hS]
  exact hy.2.2 _ ((Finset.card_image_le).trans hSN) (image_clique_of_comap G π S hS)
end Erdos1017.WeightedGraph
namespace Erdos1017.FractionalCappedGraph
variable {n : ℕ}
theorem exists_bounded_dual (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) :
    ∃ y : Fin n → Fin n → ℝ,
      WeightedGraph.CappedDualFeasible G N y ∧
      (∀ i j, y i j ∈ Set.Icc (-3 : ℝ) 1) ∧
      WeightedGraph.objective (fun _ => 1) y = value G N := by
  obtain ⟨y, hy, hopt⟩ := exists_optimal_dual G N hN
  exact ⟨y, hy, fun i j => WeightedGraph.optimal_capped_dual_mem_Icc G N hN y hy hopt i j, hopt⟩
end Erdos1017.FractionalCappedGraph
end
end
-- FiniteCappedGraphRealization
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.FiniteCappedRealization
variable {n N : ℕ}
variable {k : ℕ}
theorem violation_eq_zero_of_capped_configuration
    (c : CliquePair k → CappedColor) (hkN : k ≤ N)
    (hc : WeightedGraph.CappedDualFeasible (configurationGraph c) N (chargeMatrix c)) :
    violation c = 0 := by
  classical
  by_cases hz : ∃ p, CappedColor.adjacency (c p) = 0
  · obtain ⟨p, hp⟩ := hz
    have hprod : (∏ q, CappedColor.adjacency (c q)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) hp
    simp only [violation, hprod, mul_zero]
  · have hA (p : CliquePair k) : CappedColor.adjacency (c p) = 1 :=
      (CappedColor.adjacency_eq_zero_or_one _).resolve_left (fun hp => hz ⟨p, hp⟩)
    have hclique : (configurationGraph c).IsClique
        ((Finset.univ : Finset (Fin k)) : Set (Fin k)) := by
      intro i _ j _ hij
      change CappedColor.adjacency (pairColor c i j) = 1
      rcases lt_or_gt_of_ne hij with h | h
      · rw [pairColor_lt c i j h]
        exact hA _
      · rw [pairColor_symm, pairColor_lt c j i h]
        exact hA _
    have hcharge := hc.2.2 Finset.univ (by simpa using hkN) hclique
    have hobj : WeightedGraph.charge (chargeMatrix c) Finset.univ =
        WeightedGraph.objective (fun _ => 1) (chargeMatrix c) := by
      simp [WeightedGraph.charge_eq_sum, WeightedGraph.objective]
    rw [hobj, chargeMatrix_objective] at hcharge
    simp only [violation, hA, Finset.prod_const_one, mul_one,
      max_eq_right (sub_nonpos.mpr hcharge)]
private def labelMeasure (n : ℕ) : Measure (Fin n) := uniformOn Set.univ
private theorem labelMeasure_real_singleton (i : Fin n) :
    (labelMeasure n).real {i} = 1 / (n : ℝ) := by
  rw [Measure.real, labelMeasure, uniformOn_univ]
  simp [Fintype.card_fin]
private theorem integral_labelMeasure (hn : 0 < n) (f : Fin n → ℝ) :
    (∫ i, f i ∂labelMeasure n) = (∑ i, f i) / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsProbabilityMeasure (labelMeasure n) := by unfold labelMeasure; infer_instance
  have hf : Integrable f (labelMeasure n) := Integrable.of_finite
  rw [integral_fintype hf]
  simp_rw [labelMeasure_real_singleton, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring
private theorem integral_labelPair (hn : 0 < n) (f : Fin n × Fin n → ℝ) :
    (∫ p, f p ∂(labelMeasure n).prod (labelMeasure n)) =
      (∑ i : Fin n, ∑ j : Fin n, f (i, j)) / (n : ℝ) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsProbabilityMeasure (labelMeasure n) := by unfold labelMeasure; infer_instance
  have hf : Integrable f ((labelMeasure n).prod (labelMeasure n)) := Integrable.of_finite
  rw [integral_prod _ hf]
  simp_rw [integral_labelMeasure hn]
  rw [← Finset.sum_div]
  ring
private def graphColor (G : SimpleGraph (Fin n)) (y : Fin n → Fin n → ℝ)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (i j : Fin n) : CappedColor := by
  classical
  exact if h : G.Adj i j then CappedColor.present (y i j) (hyIcc i j)
    else CappedColor.absent
private theorem graphColor_symm (G : SimpleGraph (Fin n)) (y : Fin n → Fin n → ℝ)
    (hy : WeightedGraph.CappedDualFeasible G N y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (i j : Fin n) :
    graphColor G y hyIcc i j = graphColor G y hyIcc j i := by
  classical
  by_cases hij : G.Adj i j
  · have hji : G.Adj j i := G.adj_symm hij
    simp [graphColor, hij, hji, hy.1 i j]
  · have hji : ¬G.Adj j i := fun h => hij (G.adj_symm h)
    simp [graphColor, hij, hji]
private theorem graphColor_adjacency (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1)
    (i j : Fin n) : CappedColor.adjacency (graphColor G y hyIcc i j) =
      if G.Adj i j then 1 else 0 := by
  classical
  split_ifs with hij <;>
    simp [graphColor, hij, CappedColor.adjacency, CappedColor.present, CappedColor.absent]
private theorem graphColor_charge (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.CappedDualFeasible G N y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (i j : Fin n) :
    CappedColor.charge (graphColor G y hyIcc i j) = y i j := by
  classical
  by_cases hij : G.Adj i j
  · simp [graphColor, hij, CappedColor.charge, CappedColor.present]
  · simp [graphColor, hij, hy.2.1 i j hij]
private def graphModel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Fin n × Ω)) (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.CappedDualFeasible G N y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) : Model (Fin n × Ω) μ := by
  let labels : ((Fin n × Ω) × (Fin n × Ω)) → Fin n × Fin n :=
    fun p => (p.1.1, p.2.1)
  have hlabels : Measurable labels :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  let color : ((Fin n × Ω) × (Fin n × Ω)) → CappedColor :=
    fun p => graphColor G y hyIcc p.1.1 p.2.1
  have hcolor : Measurable color :=
    (measurable_of_finite (fun q : Fin n × Fin n => graphColor G y hyIcc q.1 q.2)).comp hlabels
  exact {
    kernel := Kernel.deterministic color hcolor
    markov := by infer_instance
    symm := Filter.Eventually.of_forall (fun p => by
      simp only [Kernel.deterministic_apply]
      exact congrArg Measure.dirac (graphColor_symm G y hy hyIcc p.1.1 p.2.1).symm) }
private theorem graphModel_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Fin n × Ω)) (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.CappedDualFeasible G N y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1)
    (f : CappedColor → ℝ) (p : (Fin n × Ω) × (Fin n × Ω)) :
    (graphModel μ G y hy hyIcc).moment f p =
      f (graphColor G y hyIcc p.1.1 p.2.1) := by
  simp [DecoratedKernel.moment, graphModel, Kernel.deterministic_apply]
private def sampledGraphColors {k : ℕ} (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1)
    (π : Fin k → Fin n) (e : CliquePair k) : CappedColor :=
  graphColor G y hyIcc (π e.val.1) (π e.val.2)
private theorem pairColor_sampledGraphColors {k : ℕ} (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.CappedDualFeasible G N y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (π : Fin k → Fin n)
    (i j : Fin k) :
    pairColor (sampledGraphColors G y hyIcc π) i j =
      graphColor G y hyIcc (π i) (π j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [pairColor, sampledGraphColors, hij]
  · simp [pairColor, graphColor]
  · rw [pairColor_symm]
    rw [graphColor_symm G y hy hyIcc (π i) (π j)]
    simp [pairColor, sampledGraphColors, hji]
private theorem sampledGraphColors_dualFeasible {k : ℕ} (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.CappedDualFeasible G N y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (π : Fin k → Fin n) :
    WeightedGraph.CappedDualFeasible
      (configurationGraph (sampledGraphColors G y hyIcc π)) N
      (chargeMatrix (sampledGraphColors G y hyIcc π)) := by
  have hgraph : configurationGraph (sampledGraphColors G y hyIcc π) = G.comap π := by
    ext i j
    change CappedColor.adjacency
      (pairColor (sampledGraphColors G y hyIcc π) i j) = 1 ↔ G.Adj (π i) (π j)
    rw [pairColor_sampledGraphColors G y hy hyIcc π i j,
      graphColor_adjacency]
    simp
  have hmatrix : chargeMatrix (sampledGraphColors G y hyIcc π) =
      (fun i j => y (π i) (π j)) := by
    funext i j
    rw [chargeMatrix, pairColor_sampledGraphColors G y hy hyIcc π i j,
      graphColor_charge G y hy hyIcc]
  rw [hgraph, hmatrix]
  exact WeightedGraph.capped_dualFeasible_comap G N π y hy
private theorem graphModel_cliqueLaw_ae {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Fin n × Ω)) (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.CappedDualFeasible G N y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (x : Fin k → Fin n × Ω) :
    ∀ᵐ c ∂cliqueLaw (graphModel μ G y hy hyIcc) x,
      c = sampledGraphColors G y hyIcc (fun i => (x i).1) := by
  change ∀ᵐ c ∂Measure.pi (fun e : CliquePair k =>
      Measure.dirac (sampledGraphColors G y hyIcc (fun i => (x i).1) e)),
    c = sampledGraphColors G y hyIcc (fun i => (x i).1)
  have h := Measure.ae_eq_pi
    (μ := fun e : CliquePair k =>
      Measure.dirac (sampledGraphColors G y hyIcc (fun i => (x i).1) e))
    (f := fun _ => id)
    (f' := fun e _ => sampledGraphColors G y hyIcc (fun i => (x i).1) e)
    (fun _ => ae_eq_dirac (fun c : CappedColor => c))
  filter_upwards [h] with c hc
  exact hc
private theorem graphModel_feasible {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Fin n × Ω)) (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.CappedDualFeasible G N y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) :
    Feasible N (graphModel μ G y hy hyIcc) := by
  intro k _ hkN
  filter_upwards with x
  filter_upwards [graphModel_cliqueLaw_ae μ G y hy hyIcc x] with c hc
  subst c
  exact violation_eq_zero_of_capped_configuration _ hkN
    (sampledGraphColors_dualFeasible G y hy hyIcc (fun i => (x i).1))
private theorem integral_labelProduct {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 0 < n)
    (f : Fin n × Fin n → ℝ) :
    (∫ p : (Fin n × Ω) × (Fin n × Ω), f (p.1.1, p.2.1)
      ∂((labelMeasure n).prod μ).prod ((labelMeasure n).prod μ)) =
      (∑ i : Fin n, ∑ j : Fin n, f (i, j)) / (n : ℝ) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsProbabilityMeasure (labelMeasure n) := by unfold labelMeasure; infer_instance
  let ν : Measure (Fin n × Ω) := (labelMeasure n).prod μ
  have hfst : MeasurePreserving (fun p : Fin n × Ω => p.1) ν (labelMeasure n) :=
    measurePreserving_fst
  have hpair := hfst.prod hfst
  have hf : StronglyMeasurable f := (measurable_of_finite f).stronglyMeasurable
  have he := integral_map_of_stronglyMeasurable (μ := ν.prod ν) hpair.measurable hf
  rw [hpair.map_eq] at he
  exact he.symm.trans (integral_labelPair hn f)
private theorem graphModel_density {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (G : SimpleGraph (Fin n))
    (hn : 0 < n) (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.CappedDualFeasible G N y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) :
    density (graphModel ((labelMeasure n).prod μ) G y hy hyIcc) =
      (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 := by
  have hsum : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0) / 2 =
      (G.edgeSet.ncard : ℝ) := by
    simpa [WeightedGraph.objective, WeightedGraph.adjacencyMatrix] using
      WeightedGraph.adjacency_objective G
  calc
    density (graphModel ((labelMeasure n).prod μ) G y hy hyIcc) =
        ((∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0) /
          (n : ℝ) ^ 2) / 2 := by
      unfold density
      simp_rw [graphModel_moment, graphColor_adjacency]
      exact congrArg (fun z : ℝ => z / 2)
        (integral_labelProduct (Ω := Ω) (μ := μ) hn
          (fun p : Fin n × Fin n => if G.Adj p.1 p.2 then 1 else 0))
    _ = (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 := by
      rw [← hsum]
      ring
private theorem graphModel_objective {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (G : SimpleGraph (Fin n))
    (hn : 0 < n) (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.CappedDualFeasible G N y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) :
    objective (graphModel ((labelMeasure n).prod μ) G y hy hyIcc) =
      WeightedGraph.objective (fun _ => 1) y / (n : ℝ) ^ 2 := by
  calc
    objective (graphModel ((labelMeasure n).prod μ) G y hy hyIcc) =
        ((∑ i : Fin n, ∑ j : Fin n, y i j) / (n : ℝ) ^ 2) / 2 := by
      unfold objective
      simp_rw [graphModel_moment, graphColor_charge G y hy hyIcc]
      exact congrArg (fun z : ℝ => z / 2)
        (integral_labelProduct (Ω := Ω) (μ := μ) hn
          (fun p : Fin n × Fin n => y p.1 p.2))
    _ = WeightedGraph.objective (fun _ => 1) y / (n : ℝ) ^ 2 := by
      simp [WeightedGraph.objective]
      ring
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem exists_capped_realization (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.CappedDualFeasible G N y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) :
    ∃ W : Model Ω μ, Feasible N W ∧
      density W = (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 ∧
      objective W = WeightedGraph.objective (fun _ => 1) y / (n : ℝ) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsProbabilityMeasure (labelMeasure n) := by unfold labelMeasure; infer_instance
  let ν : Measure (Fin n × Ω) := (labelMeasure n).prod μ
  have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have : NullSingletonClass ν := by dsimp [ν]; infer_instance
  obtain ⟨h, hh⟩ := exists_measurePreserving (μ := μ) (ν := ν)
  let W₀ : Model (Fin n × Ω) ν := graphModel ν G y hy hyIcc
  let W : Model Ω μ := W₀.pullback h hh
  refine ⟨W, ?_, ?_, ?_⟩
  · exact feasible_pullback W₀ (graphModel_feasible ν G y hy hyIcc) h hh
  · exact (density_pullback W₀ h hh).trans
      (graphModel_density (μ := μ) G hn y hy hyIcc)
  · exact (objective_pullback W₀ h hh).trans
      (graphModel_objective (μ := μ) G hn y hy hyIcc)
end Erdos1017.CappedModel.FiniteCappedRealization
namespace Erdos1017.FractionalCappedGraph
open CappedModel
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem value_le_capValue (G : SimpleGraph (Fin n)) (hn : 0 < n) (N : ℕ) (hN : 2 ≤ N) :
    value G N / (n : ℝ) ^ 2 ≤ capValue Ω μ N ((G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2) := by
  obtain ⟨y, hy, hIcc, hopt⟩ := exists_bounded_dual G N hN
  obtain ⟨W, hW, hdW, hoW⟩ := FiniteCappedRealization.exists_capped_realization (μ := μ) G hn y hy hIcc
  obtain ⟨V, _, hdV, hoV, hmax⟩ := exists_fixedMeasureMaximizer (μ := μ) N (density W) (density_mem W)
  have hcompare := hmax.2 W hW hdV.symm
  rw [hoV, hdW, hoW, hopt] at hcompare
  exact hcompare
end Erdos1017.FractionalCappedGraph
end
end
-- CappedValueContinuity
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem capValue_le_add_three_mul_abs_sub (r : ℕ) (d e : ℝ)
    (hd : d ∈ Icc 0 (1 / 2)) (he : e ∈ Icc 0 (1 / 2)) :
    capValue Ω μ r d ≤ capValue Ω μ r e + 3 * |d - e| := by
  obtain ⟨W, _, hdW, hoW, hmax⟩ := exists_fixedMeasureMaximizer (μ := μ) r e he
  obtain ⟨V, hV, hdV, hoV, _⟩ := exists_fixedMeasureMaximizer (μ := μ) r d hd
  obtain ⟨U, hU, hdU, hcost⟩ := exists_density_restoration V hV e he
  have hcompare := hmax.2 U hU (hdU.trans hdW.symm)
  rw [hoV, hdV] at hcost
  rw [hoW] at hcompare
  linarith
theorem capValue_abs_sub_le (r : ℕ) (d e : ℝ)
    (hd : d ∈ Icc 0 (1 / 2)) (he : e ∈ Icc 0 (1 / 2)) :
    |capValue Ω μ r d - capValue Ω μ r e| ≤ 3 * |d - e| := by
  have hde := capValue_le_add_three_mul_abs_sub (μ := μ) r d e hd he
  have hed := capValue_le_add_three_mul_abs_sub (μ := μ) r e d he hd
  rw [abs_sub_comm e d] at hed
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem capValue_lipschitzOnWith (r : ℕ) :
    LipschitzOnWith 3 (capValue Ω μ r) (Icc 0 (1 / 2)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro d hd e he
  simpa only [Real.dist_eq, NNReal.coe_ofNat] using capValue_abs_sub_le (μ := μ) r d e hd he
theorem capValue_continuousOn (r : ℕ) :
    ContinuousOn (capValue Ω μ r) (Icc 0 (1 / 2)) :=
  (capValue_lipschitzOnWith (μ := μ) r).continuousOn
end Erdos1017.CappedModel
end
end
-- FiniteCappedSamplingCost
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology
namespace Erdos1017.FiniteCappedSamplingCost
open PhysicalPrimalSampling CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open scoped Classical
theorem measurable_graph_observable {n : ℕ} (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A))
    (F : SimpleGraph (Fin n) → ℝ) :
    Measurable (fun v : Fin n → Ω => F (sampleGraph A hsym v)) := by
  have heq : (fun v : Fin n → Ω => F (sampleGraph A hsym v)) =
      fun v => ∑ G : SimpleGraph (Fin n),
        {v : Fin n → Ω | sampleGraph A hsym v = G}.indicator (fun _ => F G) v := by
    funext v
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    simp
  rw [heq]
  exact Finset.measurable_sum _ (fun G _ =>
    measurable_const.indicator (sampleGraph_event_measurable A hsym hA G))
theorem integrable_graph_observable {n : ℕ} (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A))
    (F : SimpleGraph (Fin n) → ℝ) :
    Integrable (fun v : Fin n → Ω => F (sampleGraph A hsym v))
      (Measure.pi (fun _ : Fin n => μ)) := by
  apply Integrable.of_bound (measurable_graph_observable A hsym hA F).aestronglyMeasurable
    (∑ G : SimpleGraph (Fin n), ‖F G‖)
  exact Filter.Eventually.of_forall (fun v => Finset.single_le_sum
    (fun G _ => norm_nonneg (F G)) (Finset.mem_univ (sampleGraph A hsym v)))
def sampleGraphDensity {n : ℕ} (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (v : Fin n → Ω) : ℝ :=
  ((sampleGraph A hsym v).edgeSet.ncard : ℝ) / (n : ℝ) ^ 2
def physicalDensity (μ : Measure Ω) (A : Ω → Ω → Bool) : ℝ :=
  (∫ p, if A p.1 p.2 = true then (1 : ℝ) else 0 ∂μ.prod μ) / 2
def physicalObjective (μ : Measure Ω) (Y : Ω → Ω → ℝ) : ℝ :=
  (∫ p, Y p.1 p.2 ∂μ.prod μ) / 2
def expectedCappedCost (μ : Measure Ω) (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (N n : ℕ) : ℝ :=
  (∫ v : Fin n → Ω, FractionalCappedGraph.value (sampleGraph A hsym v) N
    ∂Measure.pi (fun _ : Fin n => μ)) / ((n * (n - 1) : ℕ) : ℝ)
private def adjacencyColor (A : Ω → Ω → Bool) (p : Ω × Ω) : CappedColor :=
  if A p.1 p.2 = true then CappedColor.present 0 (by norm_num) else CappedColor.absent
private theorem measurable_adjacencyColor (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) : Measurable (adjacencyColor A) :=
  Measurable.ite (hA (measurableSet_singleton true)) measurable_const measurable_const
omit [IsProbabilityMeasure μ] in
private def adjacencyModel (μ : Measure Ω) (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A)) : Model Ω μ where
  kernel := Kernel.deterministic (adjacencyColor A) (measurable_adjacencyColor A hA)
  markov := by infer_instance
  symm := Filter.Eventually.of_forall (fun p => by
    simp only [Kernel.deterministic_apply]
    congr 1
    change adjacencyColor A (p.2, p.1) = adjacencyColor A p
    simp only [adjacencyColor, hsym p.2 p.1])
omit [IsProbabilityMeasure μ] in
private theorem adjacencyModel_moment (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A)) (p : Ω × Ω) :
    (adjacencyModel μ A hsym hA).moment CappedColor.adjacency p =
      if A p.1 p.2 = true then 1 else 0 := by
  by_cases h : A p.1 p.2 = true <;>
    simp [DecoratedKernel.moment, adjacencyModel, Kernel.deterministic_apply,
      adjacencyColor, h, CappedColor.adjacency, CappedColor.present, CappedColor.absent]
omit [IsProbabilityMeasure μ] in
private theorem density_adjacencyModel (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A)) :
    density (adjacencyModel μ A hsym hA) = physicalDensity μ A := by
  unfold density physicalDensity
  simp_rw [adjacencyModel_moment]
private def sampledColors {n : ℕ} (A : Ω → Ω → Bool) (x : Fin n → Ω)
    (e : CliquePair n) : CappedColor := adjacencyColor A (x e.val.1, x e.val.2)
omit [IsProbabilityMeasure μ] in
private theorem adjacencyModel_cliqueLaw_ae {n : ℕ} (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A)) (x : Fin n → Ω) :
    ∀ᵐ c ∂cliqueLaw (adjacencyModel μ A hsym hA) x, c = sampledColors A x := by
  change ∀ᵐ c ∂Measure.pi (fun e : CliquePair n => Measure.dirac (sampledColors A x e)),
    c = sampledColors A x
  have h := Measure.ae_eq_pi
    (μ := fun e : CliquePair n => Measure.dirac (sampledColors A x e))
    (f := fun _ => id) (f' := fun e _ => sampledColors A x e)
    (fun _ => ae_eq_dirac (fun c : CappedColor => c))
  filter_upwards [h] with c hc
  exact hc
omit [MeasurableSpace Ω] in
private theorem configurationGraph_sampledColors {n : ℕ} (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (x : Fin n → Ω) :
    configurationGraph (sampledColors A x) = sampleGraph A hsym x := by
  ext i j
  change CappedColor.adjacency (pairColor (sampledColors A x) i j) = 1 ↔
    i ≠ j ∧ A (x i) (x j) = true
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases h : A (x i) (x j) = true <;>
      simp [pairColor, hij, sampledColors, adjacencyColor, h,
        CappedColor.adjacency, CappedColor.present, CappedColor.absent, ne_of_lt hij]
  · simp
  · rw [pairColor_symm]
    by_cases h : A (x i) (x j) = true <;>
      simp [pairColor, hji, sampledColors, adjacencyColor, h,
        CappedColor.adjacency, CappedColor.present, CappedColor.absent, ne_of_gt hji,
        hsym (x j) (x i)]
omit [MeasurableSpace Ω] in
private theorem sampleDensity_sampledColors {n : ℕ} (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (x : Fin n → Ω) :
    sampleDensity (sampledColors A x) = sampleGraphDensity A hsym x := by
  rw [sampleDensity, configuration_adjacency_sum, configurationGraph_sampledColors]
  rfl
private theorem integral_adjacencyModel_sampledColorLaw {n : ℕ} (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A))
    (F : C(CliquePair n → CappedColor, ℝ)) :
    (∫ c, F c ∂(sampledColorLaw (adjacencyModel μ A hsym hA) n :
      Measure (CliquePair n → CappedColor))) =
      ∫ x : Fin n → Ω, F (sampledColors A x) ∂Measure.pi (fun _ : Fin n => μ) := by
  rw [integral_sampledColorLaw, continuousTestIntegral]
  apply integral_congr_ae
  filter_upwards with x
  calc
    (∫ c, F c ∂cliqueLaw (adjacencyModel μ A hsym hA) x) =
        ∫ _c, F (sampledColors A x) ∂cliqueLaw (adjacencyModel μ A hsym hA) x :=
      integral_congr_ae (by
        filter_upwards [adjacencyModel_cliqueLaw_ae A hsym hA x] with c hc
        rw [hc])
    _ = _ := by simp
theorem sampleGraphDensity_abs_error_tendsto (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A)) :
    Tendsto (fun n => ∫ x : Fin n → Ω, |sampleGraphDensity A hsym x - physicalDensity μ A|
      ∂Measure.pi (fun _ : Fin n => μ)) atTop (𝓝 0) := by
  have h := sampleDensity_abs_error_tendsto (adjacencyModel μ A hsym hA)
  have heq (n : ℕ) :
      (∫ c, |sampleDensity c - density (adjacencyModel μ A hsym hA)|
        ∂(sampledColorLaw (adjacencyModel μ A hsym hA) n : Measure (CliquePair n → CappedColor))) =
      ∫ x : Fin n → Ω, |sampleGraphDensity A hsym x - physicalDensity μ A|
        ∂Measure.pi (fun _ : Fin n => μ) := by
    let F : C(CliquePair n → CappedColor, ℝ) :=
      ⟨fun c => |sampleDensity c - density (adjacencyModel μ A hsym hA)|, by
        unfold sampleDensity CappedColor.adjacency
        fun_prop⟩
    have hi := integral_adjacencyModel_sampledColorLaw (μ := μ) A hsym hA F
    simpa only [F, ContinuousMap.coe_mk, sampleDensity_sampledColors A hsym,
      density_adjacencyModel] using hi
  simpa only [heq] using h
theorem ae_sampled_capped_dual (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (Y : Ω → Ω → ℝ)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0) (N n : ℕ)
    (hcap : ∀ k, 2 ≤ k → k ≤ N → FiniteArity.FeasibleOrder μ A Y k) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      WeightedGraph.CappedDualFeasible (sampleGraph A hsym v) N
        (fun i j => if i = j then 0 else Y (v i) (v j)) := by
  have htests : ∀ k, k ≤ N → ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ),
      FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1 := by
    intro k hk
    by_cases h2 : 2 ≤ k
    · exact hcap k h2 hk
    · exact Filter.Eventually.of_forall (fun v _ => by
        rw [FiniteArity.tupleCharge_small (by omega) Y v]
        norm_num)
  have hsub := FiniteArity.ae_all_subtuples μ N n
    (fun _ v => FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1) htests
  have hpairs := FiniteArity.ae_all_pairs μ n _ (hYsym.and hzero)
  filter_upwards [hsub, hpairs] with v hv hpairs
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      exact (hpairs i j hij).1
  · intro i j hij
    by_cases heq : i = j
    · simp [heq]
    · have ha : A (v i) (v j) = false := Bool.eq_false_iff.mpr
        (fun h => hij ⟨heq, h⟩)
      simp only [heq, ↓reduceIte]
      exact (hpairs i j heq).2 ha
  · intro S hSN hS
    let e := (S.orderEmbOfFin rfl).toEmbedding
    have hclique : FiniteArity.TupleClique A (fun i => v (e i)) := by
      intro i j hij
      exact (hS (by simp [e]) (by simp [e]) (fun h => hij (e.injective h))).2
    have ht := hv S.card hSN e hclique
    rw [FiniteArity.tupleCharge_subtuple, Finset.map_orderEmbOfFin_univ S rfl] at ht
    rw [charge_eq_pairCharge]
    exact ht
theorem ae_tupleCharge_le_value (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (Y : Ω → Ω → ℝ)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0) (N n : ℕ) (hN : 2 ≤ N)
    (hcap : ∀ k, 2 ≤ k → k ≤ N → FiniteArity.FeasibleOrder μ A Y k) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      FiniteArity.tupleCharge Y v ≤ FractionalCappedGraph.value (sampleGraph A hsym v) N := by
  filter_upwards [ae_sampled_capped_dual A hsym Y hYsym hzero N n hcap] with v hv
  have h := WeightedGraph.capped_dual_objective_le_value (sampleGraph A hsym v) N hN _ hv
  simpa only [WeightedGraph.objective, one_mul, mul_one, FiniteArity.tupleCharge,
    FiniteArity.pairCharge, FiniteArity.crossSum] using h
private theorem integrable_pair_sample {n : ℕ} (Y : Ω → Ω → ℝ)
    (hY : Integrable (Function.uncurry Y) (μ.prod μ)) (e : CliquePair n) :
    Integrable (fun v : Fin n → Ω => Y (v e.val.1) (v e.val.2))
      (Measure.pi (fun _ : Fin n => μ)) := by
  have hp := FiniteArity.measurePreserving_pair μ e.val.1 e.val.2 (ne_of_lt e.property)
  exact hp.integrable_comp_of_integrable hY
private theorem integral_pair_sample {n : ℕ} (Y : Ω → Ω → ℝ)
    (hY : Integrable (Function.uncurry Y) (μ.prod μ)) (e : CliquePair n) :
    (∫ v : Fin n → Ω, Y (v e.val.1) (v e.val.2) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ p, Y p.1 p.2 ∂μ.prod μ := by
  have hp := FiniteArity.measurePreserving_pair μ e.val.1 e.val.2 (ne_of_lt e.property)
  have hi := integral_map (μ := Measure.pi (fun _ : Fin n => μ)) hp.measurable.aemeasurable
    (f := Function.uncurry Y) (by simpa only [hp.map_eq] using hY.aestronglyMeasurable)
  rw [hp.map_eq] at hi
  exact hi.symm
private theorem ae_tupleCharge_eq_upper (Y : Ω → Ω → ℝ)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1) (n : ℕ) :
    (fun v : Fin n → Ω => FiniteArity.tupleCharge Y v) =ᵐ[Measure.pi (fun _ : Fin n => μ)]
      fun v => ∑ e : CliquePair n, Y (v e.val.1) (v e.val.2) := by
  filter_upwards [FiniteArity.ae_all_pairs μ n _ hYsym] with v hv
  exact tupleCharge_eq_upper Y v hv
theorem integral_tupleCharge (Y : Ω → Ω → ℝ)
    (hY : Integrable (Function.uncurry Y) (μ.prod μ))
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1) (n : ℕ) :
    (∫ v : Fin n → Ω, FiniteArity.tupleCharge Y v ∂Measure.pi (fun _ : Fin n => μ)) =
      (n.choose 2 : ℝ) * (2 * physicalObjective μ Y) := by
  rw [integral_congr_ae (ae_tupleCharge_eq_upper Y hYsym n)]
  rw [integral_finsetSum Finset.univ (fun e _ => integrable_pair_sample Y hY e)]
  simp_rw [integral_pair_sample Y hY]
  simp only [Finset.sum_const, Finset.card_univ, card_cliquePair, nsmul_eq_mul]
  unfold physicalObjective
  ring
theorem physicalObjective_le_expectedCappedCost (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Integrable (Function.uncurry Y) (μ.prod μ))
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0) (N n : ℕ) (hN : 2 ≤ N) (hn : 2 ≤ n)
    (hcap : ∀ k, 2 ≤ k → k ≤ N → FiniteArity.FeasibleOrder μ A Y k) :
    physicalObjective μ Y ≤ expectedCappedCost μ A hsym N n := by
  have hcharge : Integrable (fun v : Fin n → Ω => FiniteArity.tupleCharge Y v)
      (Measure.pi (fun _ : Fin n => μ)) := by
    exact (integrable_finsetSum _ (fun e _ => integrable_pair_sample Y hY e)).congr
      (ae_tupleCharge_eq_upper Y hYsym n).symm
  have hbound := integral_mono_ae hcharge
    (integrable_graph_observable A hsym hA (fun G => FractionalCappedGraph.value G N))
    (ae_tupleCharge_le_value A hsym Y hYsym hzero N n hN hcap)
  rw [integral_tupleCharge Y hY hYsym n] at hbound
  have hn1 : 1 ≤ n := by omega
  have hden : (0 : ℝ) < ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (show 0 < n by omega) (show 0 < n - 1 by omega))
  have hchoose : (n.choose 2 : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one, Nat.cast_choose_two]
    ring
  rw [← mul_assoc, hchoose] at hbound
  exact (le_div_iff₀ hden).mpr (by simpa only [mul_comm] using hbound)
omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem finiteGraphDensity_mem_Icc {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 ∈ Icc (0 : ℝ) (1 / 2) := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (∑ _i : Fin n, (1 : ℝ) / (n : ℝ)) = 1 := by simp [ne_of_gt hnreal]
  have h := WeightedGraph.density_mem_Icc G (fun _ => (1 : ℝ) / (n : ℝ))
    (fun _ => by positivity) hs
  simpa only [WeightedGraph.density, WeightedGraph.objective_div,
    WeightedGraph.adjacency_objective] using h
theorem physicalDensity_mem_Icc (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A)) :
    physicalDensity μ A ∈ Icc (0 : ℝ) (1 / 2) := by
  rw [← density_adjacencyModel A hsym hA]
  exact density_mem _
section CappedComparison
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
theorem expectedCappedCost_le (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A))
    (N n : ℕ) (hN : 2 ≤ N) (hn : 2 ≤ n) (d : ℝ) (hd : d ∈ Icc 0 (1 / 2)) :
    expectedCappedCost μ A hsym N n ≤
      ((n : ℝ) / ((n : ℝ) - 1)) * (capValue Ω μ N d +
        3 * ∫ v : Fin n → Ω, |sampleGraphDensity A hsym v - d|
          ∂Measure.pi (fun _ : Fin n => μ)) := by
  have hn0 : 0 < n := by omega
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn1 : 1 ≤ n := by omega
  have hcost := integrable_graph_observable (μ := μ) A hsym hA
    (fun G : SimpleGraph (Fin n) => FractionalCappedGraph.value G N)
  have herror := integrable_graph_observable (μ := μ) A hsym hA
    (fun G : SimpleGraph (Fin n) => |(G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 - d|)
  have hpoint (v : Fin n → Ω) :
      FractionalCappedGraph.value (sampleGraph A hsym v) N / (n : ℝ) ^ 2 ≤
        capValue Ω μ N d + 3 * |sampleGraphDensity A hsym v - d| := by
    exact (FractionalCappedGraph.value_le_capValue (Ω := Ω) (μ := μ)
      (sampleGraph A hsym v) hn0 N hN).trans
      (capValue_le_add_three_mul_abs_sub (μ := μ) N _ d
        (finiteGraphDensity_mem_Icc _ hn0) hd)
  have hi := integral_mono (hcost.div_const ((n : ℝ) ^ 2))
    ((integrable_const (capValue Ω μ N d)).add (herror.const_mul 3)) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_div, integral_add (integrable_const _) (herror.const_mul 3),
    integral_const, integral_const_mul] at hi
  simp only [probReal_univ, one_smul] at hi
  have hden : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
  calc
    expectedCappedCost μ A hsym N n = ((n : ℝ) / ((n : ℝ) - 1)) *
        ((∫ v : Fin n → Ω, FractionalCappedGraph.value (sampleGraph A hsym v) N
          ∂Measure.pi (fun _ : Fin n => μ)) / (n : ℝ) ^ 2) := by
      unfold expectedCappedCost
      rw [hden]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
theorem normalization_ratio_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds.sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have heq : ∀ᶠ n : ℕ in atTop,
      (1 - 1 / (n : ℝ))⁻¹ = (n : ℝ) / ((n : ℝ) - 1) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    field_simp
  simpa only [sub_zero, inv_one] using h.congr' heq
theorem expectedCappedCost_tendsto (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Integrable (Function.uncurry Y) (μ.prod μ))
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0) (N : ℕ) (hN : 2 ≤ N)
    (hcap : ∀ k, 2 ≤ k → k ≤ N → FiniteArity.FeasibleOrder μ A Y k)
    (hopt : physicalObjective μ Y = capValue Ω μ N (physicalDensity μ A)) :
    Tendsto (fun n => expectedCappedCost μ A hsym N n) atTop (𝓝 (physicalObjective μ Y)) := by
  have hupper : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - 1)) *
      (capValue Ω μ N (physicalDensity μ A) +
        3 * ∫ v : Fin n → Ω, |sampleGraphDensity A hsym v - physicalDensity μ A|
          ∂Measure.pi (fun _ : Fin n => μ))) atTop (𝓝 (physicalObjective μ Y)) := by
    simpa only [mul_zero, add_zero, one_mul, ← hopt] using
      normalization_ratio_tendsto.mul
        (tendsto_const_nhds.add ((sampleGraphDensity_abs_error_tendsto A hsym hA).const_mul 3))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact physicalObjective_le_expectedCappedCost A hsym hA Y hY hYsym hzero N n hN hn hcap
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact expectedCappedCost_le A hsym hA N n hN hn _ (physicalDensity_mem_Icc A hsym hA)
theorem expectedCappedCost_tendsto_densityLimit (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Integrable (Function.uncurry Y) (μ.prod μ))
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0) (N : ℕ) (hN : 2 ≤ N)
    (hcap : ∀ k, 2 ≤ k → k ≤ N → FiniteArity.FeasibleOrder μ A Y k)
    (hobjective : physicalObjective μ Y = FractionalGraph.densityLimit (physicalDensity μ A))
    (hvalue : capValue Ω μ N (physicalDensity μ A) =
      FractionalGraph.densityLimit (physicalDensity μ A)) :
    Tendsto (fun n => expectedCappedCost μ A hsym N n) atTop
      (𝓝 (FractionalGraph.densityLimit (physicalDensity μ A))) := by
  rw [← hobjective]
  exact expectedCappedCost_tendsto A hsym hA Y hY hYsym hzero N hN hcap
    (hobjective.trans hvalue.symm)
end CappedComparison
end Erdos1017.FiniteCappedSamplingCost
end
end
-- CappedPhysicalRepresentative
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1017.CappedModel.PhysicalRepresentative
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def adjacency (W : Model Ω μ) (m : ℝ) (x y : Ω) : Bool :=
  positiveAdjacency W m x y && positiveAdjacency W m y x
def charge (W : Model Ω μ) (m : ℝ) (x y : Ω) : ℝ :=
  if adjacency W m x y = true then (chargeKernel W x y + chargeKernel W y x) / 2 else 0
theorem adjacency_symm (W : Model Ω μ) (m : ℝ) (x y : Ω) :
    adjacency W m x y = adjacency W m y x := Bool.and_comm _ _
private theorem measurable_positiveAdjacency (W : Model Ω μ) (m : ℝ) :
    Measurable (Function.uncurry (positiveAdjacency W m)) := by
  classical
  have hm : Measurable (shiftedMoment W m) :=
    (W.stronglyMeasurable_moment (continuous_shiftedColor m).measurable.stronglyMeasurable).measurable
  exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const
theorem measurable_adjacency (W : Model Ω μ) (m : ℝ) :
    Measurable (Function.uncurry (adjacency W m)) := by
  have hp := measurable_positiveAdjacency W m
  exact (measurable_of_finite (fun p : Bool × Bool => p.1 && p.2)).comp
    (hp.prodMk (hp.comp measurable_swap))
theorem measurable_charge (W : Model Ω μ) (m : ℝ) :
    Measurable (Function.uncurry (charge W m)) := by
  have hy : Measurable (Function.uncurry (chargeKernel W)) :=
    (W.stronglyMeasurable_moment CappedColor.continuous_charge.measurable.stronglyMeasurable).measurable
  exact Measurable.ite ((measurable_adjacency W m) (measurableSet_singleton true))
    ((hy.add (hy.comp measurable_swap)).div_const 2) measurable_const
theorem charge_symm (W : Model Ω μ) (m : ℝ) (x y : Ω) :
    charge W m x y = charge W m y x := by
  simp only [charge, adjacency_symm W m x y, add_comm]
theorem charge_zero_of_nonedge (W : Model Ω μ) (m : ℝ) (x y : Ω)
    (h : adjacency W m x y = false) : charge W m x y = 0 := by
  simp only [charge, h, Bool.false_eq_true, ↓reduceIte]
private theorem chargeKernel_mem_Icc (W : Model Ω μ) (x y : Ω) :
    chargeKernel W x y ∈ Icc (-3 : ℝ) 1 := by
  have ha := adjacency_moment_mem W (x, y)
  have hlo := neg_three_adjacency_moment_le_charge W (x, y)
  have hhi := charge_moment_le_adjacency W (x, y)
  change W.moment CappedColor.charge (x, y) ∈ Icc (-3 : ℝ) 1
  constructor <;> linarith [ha.1, ha.2]
theorem charge_mem_Icc (W : Model Ω μ) (m : ℝ) (x y : Ω) :
    charge W m x y ∈ Icc (-3 : ℝ) 1 := by
  have hxy := chargeKernel_mem_Icc W x y
  have hyx := chargeKernel_mem_Icc W y x
  unfold charge
  split_ifs <;> constructor <;> linarith [hxy.1, hxy.2, hyx.1, hyx.2]
theorem charge_bound (W : Model Ω μ) (m : ℝ) (x y : Ω) : |charge W m x y| ≤ 3 :=
  abs_le.mpr ⟨(charge_mem_Icc W m x y).1, (charge_mem_Icc W m x y).2.trans (by norm_num)⟩
theorem adjacency_ae_eq (W : Model Ω μ) (m : ℝ) :
    ∀ᵐ p ∂μ.prod μ, adjacency W m p.1 p.2 = positiveAdjacency W m p.1 p.2 := by
  filter_upwards [positiveAdjacency_symm W m] with p hp
  simp only [adjacency, hp, Bool.and_self]
theorem adjacency_moment_ae_eq (W : Model Ω μ) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if adjacency W m p.1 p.2 = true then 1 else 0 := by
  filter_upwards [hsupport, adjacency_ae_eq W m] with p hp hrep
  rw [hrep]
  exact hp.trans (positiveAdjacency_value W m p).symm
theorem charge_ae_eq (W : Model Ω μ) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) :
    ∀ᵐ p ∂μ.prod μ, charge W m p.1 p.2 = chargeKernel W p.1 p.2 := by
  filter_upwards [adjacency_ae_eq W m, chargeKernel_symm W,
    boolean_missing_charge_zero W m hsupport] with p hrep hsym hzero
  unfold charge
  rw [hrep]
  by_cases h : positiveAdjacency W m p.1 p.2 = true
  · rw [ite_eq_left h, ← hsym]
    ring
  · rw [ite_eq_right h]
    exact (hzero (Bool.eq_false_iff.mpr h)).symm
variable [IsProbabilityMeasure μ]
theorem integrable_charge (W : Model Ω μ) (m : ℝ) :
    Integrable (Function.uncurry (charge W m)) (μ.prod μ) := by
  apply Integrable.of_bound (measurable_charge W m).aestronglyMeasurable 3
  exact Filter.Eventually.of_forall (fun p => by
    rw [Real.norm_eq_abs]
    exact charge_bound W m p.1 p.2)
omit [IsProbabilityMeasure μ] in
theorem density_eq (W : Model Ω μ) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) :
    FiniteCappedSamplingCost.physicalDensity μ (adjacency W m) = density W := by
  unfold FiniteCappedSamplingCost.physicalDensity density
  congr 1
  apply integral_congr_ae
  filter_upwards [adjacency_moment_ae_eq W m hsupport] with p hp
  exact hp.symm
omit [IsProbabilityMeasure μ] in
theorem objective_eq (W : Model Ω μ) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) :
    FiniteCappedSamplingCost.physicalObjective μ (charge W m) = objective W := by
  unfold FiniteCappedSamplingCost.physicalObjective objective
  congr 1
  exact integral_congr_ae (charge_ae_eq W m hsupport)
theorem feasibleOrder (W : Model Ω μ) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p)
    (n : ℕ) (htest : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ᵐ c ∂cliqueLaw W x, violation c = 0) :
    FiniteArity.FeasibleOrder μ (adjacency W m) (charge W m) n := by
  have hold := (sampled_test_iff_feasibleOrder W m hsupport hdet n).mp htest
  have hpairs := FiniteArity.ae_all_pairs μ n _
    ((adjacency_ae_eq W m).and (charge_ae_eq W m hsupport))
  filter_upwards [hold, hpairs] with x hx hpairs hclique
  have hclique' : FiniteArity.TupleClique (positiveAdjacency W m) x := by
    intro i j hij
    rw [← (hpairs i j hij).1]
    exact hclique i j hij
  have hcharge : FiniteArity.tupleCharge (charge W m) x =
      FiniteArity.tupleCharge (chargeKernel W) x := by
    unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
    · simp only [hij, ↓reduceIte, (hpairs i j hij).2]
  rw [hcharge]
  exact hx hclique'
theorem full_feasible (W : Model Ω μ) (hW : FullFeasible W) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ n, FiniteArity.FeasibleOrder μ (adjacency W m) (charge W m) n := by
  intro n
  by_cases hn : 2 ≤ n
  · exact feasibleOrder W m hsupport hdet n (hW n n hn le_rfl)
  · exact Filter.Eventually.of_forall (fun x _ => by
      rw [FiniteArity.tupleCharge_small (by omega) (charge W m) x]
      norm_num)
end Erdos1017.CappedModel.PhysicalRepresentative
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem exists_physical_representative (W : Model Ω μ) (hW : FullFeasible W) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∃ (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ),
      Measurable (Function.uncurry A) ∧ (∀ x y, A x y = A y x) ∧
      Measurable (Function.uncurry Y) ∧ (∀ x y, Y x y = Y y x) ∧
      (∀ x y, Y x y ∈ Icc (-3 : ℝ) 1) ∧ (∀ x y, A x y = false → Y x y = 0) ∧
      Integrable (Function.uncurry Y) (μ.prod μ) ∧
      (∀ n, FiniteArity.FeasibleOrder μ A Y n) ∧
      FiniteCappedSamplingCost.physicalDensity μ A = density W ∧
      FiniteCappedSamplingCost.physicalObjective μ Y = objective W := by
  exact ⟨PhysicalRepresentative.adjacency W m, PhysicalRepresentative.charge W m,
    PhysicalRepresentative.measurable_adjacency W m, PhysicalRepresentative.adjacency_symm W m,
    PhysicalRepresentative.measurable_charge W m, PhysicalRepresentative.charge_symm W m,
    PhysicalRepresentative.charge_mem_Icc W m, PhysicalRepresentative.charge_zero_of_nonedge W m,
    PhysicalRepresentative.integrable_charge W m, PhysicalRepresentative.full_feasible W hW m hsupport hdet,
    PhysicalRepresentative.density_eq W m hsupport, PhysicalRepresentative.objective_eq W m hsupport⟩
end Erdos1017.CappedModel
end
end
-- CappedScalarModel
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017.CappedModel.ScalarModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def presentColor (Z : Ω × Ω → Icc (-3 : ℝ) 1) (p : Ω × Ω) : CappedColor :=
  CappedColor.present (Z p) (Z p).property
theorem measurable_presentColor (Z : Ω × Ω → Icc (-3 : ℝ) 1) (hZ : Measurable Z) :
    Measurable (presentColor Z) :=
  (measurable_const.prodMk hZ.subtype_val).subtype_mk
def kernel (P : Ω × Ω → unitInterval) (Z : Ω × Ω → Icc (-3 : ℝ) 1)
    (hP : Measurable P) (hZ : Measurable Z) : Kernel (Ω × Ω) CappedColor where
  toFun p := bernoulliMeasure (presentColor Z p) CappedColor.absent (P p)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [bernoulliMeasure_def, Measure.add_apply, Measure.smul_apply]
    have hC := (Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp (measurable_presentColor Z hZ))
    have hc : Measurable (fun p => (unitInterval.toNNReal (P p) : ℝ≥0∞)) := by fun_prop
    have hd : Measurable (fun p =>
        (unitInterval.toNNReal (unitInterval.symm (P p)) : ℝ≥0∞)) := by fun_prop
    change Measurable (fun p => (unitInterval.toNNReal (P p) : ℝ≥0∞) *
      Measure.dirac (presentColor Z p) s +
        (unitInterval.toNNReal (unitInterval.symm (P p)) : ℝ≥0∞) *
          Measure.dirac CappedColor.absent s)
    exact (hc.mul hC).add (hd.mul measurable_const)
instance (P : Ω × Ω → unitInterval) (Z : Ω × Ω → Icc (-3 : ℝ) 1)
    (hP : Measurable P) (hZ : Measurable Z) : IsMarkovKernel (kernel P Z hP hZ) := by
  constructor
  intro p
  change IsProbabilityMeasure (bernoulliMeasure (presentColor Z p) CappedColor.absent (P p))
  infer_instance
def model (P : Ω × Ω → unitInterval) (Z : Ω × Ω → Icc (-3 : ℝ) 1)
    (hP : Measurable P) (hZ : Measurable Z)
    (hPsym : ∀ᵐ p ∂μ.prod μ, P p.swap = P p)
    (hZsym : ∀ᵐ p ∂μ.prod μ, Z p.swap = Z p) : Model Ω μ where
  kernel := kernel P Z hP hZ
  markov := by infer_instance
  symm := by
    filter_upwards [hPsym, hZsym] with p hp hz
    have hc : presentColor Z p.swap = presentColor Z p := by simp only [presentColor, hz]
    change bernoulliMeasure _ _ _ = bernoulliMeasure _ _ _
    rw [hp, hc]
variable (P : Ω × Ω → unitInterval) (Z : Ω × Ω → Icc (-3 : ℝ) 1)
  (hP : Measurable P) (hZ : Measurable Z)
  (hPsym : ∀ᵐ p ∂μ.prod μ, P p.swap = P p)
  (hZsym : ∀ᵐ p ∂μ.prod μ, Z p.swap = Z p)
theorem adjacency_moment (p : Ω × Ω) :
    (model P Z hP hZ hPsym hZsym).moment CappedColor.adjacency p = (P p : ℝ) := by
  change (∫ c, CappedColor.adjacency c ∂bernoulliMeasure (presentColor Z p)
    CappedColor.absent (P p)) = _
  rw [integral_bernoulliMeasure]
  simp [presentColor, CappedColor.present, CappedColor.adjacency, CappedColor.absent, smul_eq_mul]
theorem charge_moment (p : Ω × Ω) :
    (model P Z hP hZ hPsym hZsym).moment CappedColor.charge p = (P p : ℝ) * (Z p : ℝ) := by
  change (∫ c, CappedColor.charge c ∂bernoulliMeasure (presentColor Z p)
    CappedColor.absent (P p)) = _
  rw [integral_bernoulliMeasure]
  simp [presentColor, CappedColor.present, CappedColor.charge, CappedColor.absent, smul_eq_mul]
theorem shifted_moment (m : ℝ) (p : Ω × Ω) :
    shiftedMoment (model P Z hP hZ hPsym hZsym) m p = (P p : ℝ) * ((Z p : ℝ) - m) := by
  rw [shiftedMoment_eq, charge_moment, adjacency_moment]
  ring
theorem density_model : density (model P Z hP hZ hPsym hZsym) =
    (∫ p, (P p : ℝ) ∂μ.prod μ) / 2 := by
  unfold density
  simp_rw [adjacency_moment]
theorem objective_model : objective (model P Z hP hZ hPsym hZsym) =
    (∫ p, (P p : ℝ) * (Z p : ℝ) ∂μ.prod μ) / 2 := by
  unfold objective
  simp_rw [charge_moment]
theorem deterministic_charge (p : Ω × Ω) :
    ∀ᵐ c ∂(model P Z hP hZ hPsym hZsym).kernel p,
      CappedColor.charge c = (Z p : ℝ) * CappedColor.adjacency c := by
  have hs : MeasurableSet {c : CappedColor |
      CappedColor.charge c = (Z p : ℝ) * CappedColor.adjacency c} :=
    measurableSet_eq_fun CappedColor.continuous_charge.measurable
      (measurable_const.mul CappedColor.continuous_adjacency.measurable)
  rw [ae_iff]
  change bernoulliMeasure (presentColor Z p) CappedColor.absent (P p)
    {c | ¬(CappedColor.charge c = (Z p : ℝ) * CappedColor.adjacency c)} = 0
  apply bernoulliMeasure_apply_of_notMem_of_notMem _ hs.compl
  · simp [presentColor, CappedColor.present, CappedColor.charge, CappedColor.adjacency]
  · simp
theorem kernel_eq_dirac_of_zero (p : Ω × Ω) (hp : P p = 0) :
    (model P Z hP hZ hPsym hZsym).kernel p = Measure.dirac CappedColor.absent := by
  change bernoulliMeasure (presentColor Z p) CappedColor.absent (P p) = _
  rw [hp, bernoulliMeasure_zero]
theorem present_implies_probability_ne_zero (p : Ω × Ω) :
    ∀ᵐ c ∂(model P Z hP hZ hPsym hZsym).kernel p,
      CappedColor.adjacency c = 1 → P p ≠ 0 := by
  by_cases hp : P p = 0
  · rw [kernel_eq_dirac_of_zero P Z hP hZ hPsym hZsym p hp]
    simp
  · exact Filter.Eventually.of_forall (fun _ _ => hp)
variable [IsProbabilityMeasure μ]
theorem sampled_test_of_feasibleOrder (H : Ω → Ω → Bool)
    (hoff : ∀ᵐ p ∂μ.prod μ, H p.1 p.2 = false → P p = 0) {n : ℕ}
    (hcap : FiniteArity.FeasibleOrder μ H (fun x y => (Z (x, y) : ℝ)) n) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ᵐ c ∂cliqueLaw (model P Z hP hZ hPsym hZsym) x, violation c = 0 := by
  classical
  have hpair := FiniteArity.ae_all_pairs μ n
    (fun p => P p.swap = P p ∧ Z p.swap = Z p ∧ (H p.1 p.2 = false → P p = 0))
    (hPsym.and (hZsym.and hoff))
  filter_upwards [hcap, hpair] with x hx hp
  let W := model P Z hP hZ hPsym hZsym
  have hc : ∀ᵐ c ∂cliqueLaw W x, ∀ e : CliquePair n,
      CappedColor.charge (c e) = (Z (x e.val.1, x e.val.2) : ℝ) * CappedColor.adjacency (c e) ∧
      (CappedColor.adjacency (c e) = 1 → P (x e.val.1, x e.val.2) ≠ 0) := by
    change ∀ᵐ c ∂Measure.pi (fun e : CliquePair n => W.kernel (x e.val.1, x e.val.2)), _
    apply ae_all_iff.mpr
    intro e
    exact (measurePreserving_eval (fun e : CliquePair n => W.kernel (x e.val.1, x e.val.2))
      e).quasiMeasurePreserving.ae
      ((deterministic_charge P Z hP hZ hPsym hZsym _).and
        (present_implies_probability_ne_zero P Z hP hZ hPsym hZsym _))
  filter_upwards [hc] with c hc
  by_cases hzero : ∃ e, CappedColor.adjacency (c e) = 0
  · obtain ⟨e, he⟩ := hzero
    have hprod : (∏ f, CappedColor.adjacency (c f)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) he
    simp only [violation, hprod, mul_zero]
  · have hA (e : CliquePair n) : CappedColor.adjacency (c e) = 1 :=
      (CappedColor.adjacency_eq_zero_or_one (c e)).resolve_left (fun he => hzero ⟨e, he⟩)
    have hnz (i j : Fin n) (hij : i ≠ j) : P (x i, x j) ≠ 0 := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hc ⟨(i, j), h⟩).2 (hA _)
      · have hji := (hc ⟨(j, i), h⟩).2 (hA _)
        intro he
        apply hji
        exact (hp i j hij).1.trans he
    have hclique : FiniteArity.TupleClique H x := by
      intro i j hij
      apply Bool.eq_true_of_not_eq_false
      intro he
      exact hnz i j hij ((hp i j hij).2.2 he)
    have hcharge := hx hclique
    rw [tupleCharge_eq_upper _ x (fun i j hij => congrArg
      (fun z : Icc (-3 : ℝ) 1 => (z : ℝ)) (hp i j hij).2.1.symm)] at hcharge
    have hy (e : CliquePair n) : CappedColor.charge (c e) = (Z (x e.val.1, x e.val.2) : ℝ) := by
      simpa only [hA e, mul_one] using (hc e).1
    simp only [violation, hy, hA, Finset.prod_const_one, mul_one,
      max_eq_right (sub_nonpos.mpr hcharge)]
theorem feasible_model (H : Ω → Ω → Bool)
    (hoff : ∀ᵐ p ∂μ.prod μ, H p.1 p.2 = false → P p = 0) {r : ℕ}
    (hcap : ∀ n, 2 ≤ n → n ≤ r →
      FiniteArity.FeasibleOrder μ H (fun x y => (Z (x, y) : ℝ)) n) :
    Feasible r (model P Z hP hZ hPsym hZsym) := by
  intro n hn hnr
  exact sampled_test_of_feasibleOrder P Z hP hZ hPsym hZsym H hoff (hcap n hn hnr)
theorem fullFeasible_model (H : Ω → Ω → Bool)
    (hoff : ∀ᵐ p ∂μ.prod μ, H p.1 p.2 = false → P p = 0)
    (hcap : ∀ n, 2 ≤ n → FiniteArity.FeasibleOrder μ H (fun x y => (Z (x, y) : ℝ)) n) :
    FullFeasible (model P Z hP hZ hPsym hZsym) := by
  intro r
  exact feasible_model P Z hP hZ hPsym hZsym H hoff (fun n hn _ => hcap n hn)
end Erdos1017.CappedModel.ScalarModel
end
end
-- FeatureSupportSampling
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology RealInnerProductSpace
namespace Erdos1017.FiniteArity
theorem mem_support_pi_of_coordinate_support
    {ι E : Type*} [Fintype ι] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ν : ι → Measure E) [∀ i, SigmaFinite (ν i)]
    (w : ι → E) (hw : ∀ i, w i ∈ (ν i).support) :
    w ∈ (Measure.pi ν).support := by
  classical
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨O, hOU, hO, hwO⟩ := mem_nhds_iff.mp hU
  obtain ⟨s, hs, hsO⟩ := isOpen_pi_iff'.mp hO w hwO
  have hpos (i : ι) : 0 < ν i (s i) :=
    (Measure.mem_support_iff_forall (w i)).mp (hw i) (s i) ((hs i).1.mem_nhds (hs i).2)
  calc
    0 < ∏ i, ν i (s i) := pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (hpos i).ne'))
    _ = Measure.pi ν (univ.pi s) := (Measure.pi_pi ν s).symm
    _ ≤ Measure.pi ν U := measure_mono (hsO.trans hOU)
theorem continuous_test_le_on_support
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) (Q : E → ℝ) (hQ : Continuous Q) (O : Set E) (hO : IsOpen O)
    (b : ℝ) (htest : ∀ᵐ x ∂ν, x ∈ O → Q x ≤ b)
    (w : E) (hw : w ∈ ν.support) (hwO : w ∈ O) : Q w ≤ b := by
  by_contra hnot
  have hlt : b < Q w := lt_of_not_ge hnot
  let U := O ∩ {x | b < Q x}
  have hU : IsOpen U := hO.inter (isOpen_lt continuous_const hQ)
  have hpos : 0 < ν U :=
    (Measure.mem_support_iff_forall w).mp hw U (hU.mem_nhds ⟨hwO, hlt⟩)
  have hzero : ν U = 0 := compl_mem_ae_iff.mp (htest.mono (fun x hx hmem =>
    (not_lt_of_ge (hx hmem.1)) hmem.2))
  rw [hzero] at hpos
  exact (lt_irrefl 0) hpos
theorem continuous_test_le_of_restricted_feature_support
    {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω]
    [TopologicalSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → E) (hF : Measurable F)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i))
    (Q : (ι → E) → ℝ) (hQ : Continuous Q)
    (O : Set (ι → E)) (hO : IsOpen O) (b : ℝ)
    (htest : ∀ᵐ v ∂Measure.pi (fun _ : ι => μ),
      (∀ i, v i ∈ s i) → (fun i => F (v i)) ∈ O → Q (fun i => F (v i)) ≤ b)
    (w : ι → E) (hw : ∀ i, w i ∈ ((μ.restrict (s i)).map F).support)
    (hwO : w ∈ O) : Q w ≤ b := by
  let ρ := Measure.pi (fun i => μ.restrict (s i))
  have hrestricted : ∀ᵐ v ∂ρ,
      (fun i => F (v i)) ∈ O → Q (fun i => F (v i)) ≤ b := by
    have ht : ∀ᵐ v ∂(Measure.pi (fun _ : ι => μ)).restrict (univ.pi s),
        (fun i => F (v i)) ∈ O → Q (fun i => F (v i)) ≤ b := by
      apply (ae_restrict_iff' (MeasurableSet.univ_pi hs)).mpr
      filter_upwards [htest] with v hv hvs
      exact hv (fun i => hvs i (mem_univ i))
    simpa only [Measure.restrict_pi_pi] using ht
  have hmap : Measurable (fun v : ι → Ω => fun i => F (v i)) :=
    Measurable.of_eval (fun i => hF.comp (measurable_pi_apply i))
  have hpush : ∀ᵐ v ∂Measure.pi (fun i => (μ.restrict (s i)).map F),
      v ∈ O → Q v ≤ b := by
    rw [← Measure.pi_map_pi (fun _ => hF.aemeasurable)]
    exact (ae_map_iff hmap.aemeasurable
      (show MeasurableSet {v : ι → E | v ∈ O → Q v ≤ b} from by
        convert hO.measurableSet.compl.union
          (measurableSet_le hQ.measurable (measurable_const (a := b))) using 1
        ext v
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or])).mpr hrestricted
  exact continuous_test_le_on_support _ Q hQ O hO b hpush w
    (mem_support_pi_of_coordinate_support _ w hw) hwO
theorem tuple_test_le_of_feature_support
    {Ω E κ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (F : Ω → E) (hF : Measurable F) (J : E →ₗᵢ[ℝ] E) (ℓ : ℝ)
    (n : ℕ) (label : Fin n → κ) (C : κ → Set Ω) (hC : ∀ k, MeasurableSet (C k))
    (hclique : ∀ i j, i ≠ j → label i = label j → ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ C (label i) → p.2 ∈ C (label i) → A p.1 p.2 = true)
    (hstrict : ∀ᵐ p ∂μ.prod μ, 0 < ⟪J (F p.1), F p.2⟫ → A p.1 p.2 = true)
    (hcharge : ∀ᵐ p ∂μ.prod μ,
      A p.1 p.2 = true → Y p.1 p.2 = ⟪J (F p.1), F p.2⟫ - ℓ)
    (htest : FeasibleOrder μ A Y n) (w : κ → E)
    (hw : ∀ i, w (label i) ∈ ((μ.restrict (C (label i))).map F).support)
    (hpositive : ∀ i j, i ≠ j → label i ≠ label j →
      0 < ⟪J (w (label i)), w (label j)⟫) :
    tupleCharge (fun x y : E => ⟪J x, y⟫ - ℓ) (fun i => w (label i)) ≤ 1 := by
  classical
  let Q : (Fin n → E) → ℝ := tupleCharge (fun x y : E => ⟪J x, y⟫ - ℓ)
  let O : Set (Fin n → E) :=
    {v | ∀ i j, i ≠ j → label i ≠ label j → 0 < ⟪J (v i), v j⟫}
  have hQ : Continuous Q := by
    unfold Q tupleCharge pairCharge crossSum
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    by_cases hij : i = j
    · simp only [hij, ite_true]
      exact continuous_const
    · simp only [hij, ite_false]
      exact ((J.continuous.comp (continuous_apply i)).inner (continuous_apply j)).sub
        continuous_const
  have hO : IsOpen O := by
    simp only [O, ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun j =>
      isOpen_iInter_of_finite (fun _ => isOpen_iInter_of_finite (fun _ =>
        isOpen_lt continuous_const ((J.continuous.comp (continuous_apply i)).inner
          (continuous_apply j))))))
  apply continuous_test_le_of_restricted_feature_support μ F hF
    (fun i => C (label i)) (fun i => hC (label i)) Q hQ O hO 1 _
    (fun i => w (label i)) hw hpositive
  have hpairs := ae_all_pairs μ n (fun p =>
    (0 < ⟪J (F p.1), F p.2⟫ → A p.1 p.2 = true) ∧
      (A p.1 p.2 = true → Y p.1 p.2 = ⟪J (F p.1), F p.2⟫ - ℓ))
    (hstrict.and hcharge)
  have hsides : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      ∀ i j, i ≠ j → label i = label j →
        v i ∈ C (label i) → v j ∈ C (label i) → A (v i) (v j) = true := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro hij
    apply ae_all_iff.mpr
    intro heq
    exact (measurePreserving_pair μ i j hij).quasiMeasurePreserving.ae (hclique i j hij heq)
  filter_upwards [htest, hpairs, hsides] with v hv hp hs
  intro hvs hvO
  have hc : TupleClique A v := by
    intro i j hij
    by_cases heq : label i = label j
    · exact hs i j hij heq (hvs i) (heq ▸ hvs j)
    · exact (hp i j hij).1 (hvO i j hij heq)
  have heq : Q (fun i => F (v i)) = tupleCharge Y v := by
    unfold Q tupleCharge
    congr 1
    funext i j
    by_cases hij : i = j
    · simp only [hij, ite_true]
    · simp only [hij, ite_false]
      exact ((hp i j hij).2 (hc i j hij)).symm
  rw [heq]
  exact hv hc
end Erdos1017.FiniteArity
end
end
