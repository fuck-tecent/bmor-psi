import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDilationMixtureEnergy
import Mathlib.Data.Nat.Factorial.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactUnitaryCharacters
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticAbelianExtension
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHigherVerticalDifferences
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAbelianCornerCover

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem small_complement_of_monotone_cover (E : ℕ → Set X) (hm : ∀ k, MeasurableSet (E k))
    (hi : Monotone E) (hc : ∀ᵐ x ∂μ, ∃ k, x ∈ E k) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, μ.real (E k)ᶜ < ε := by
  have hν : μ (⋂ k, (E k)ᶜ) = 0 := by
    have h : ∀ᵐ x ∂μ, x ∉ ⋂ k, (E k)ᶜ := hc.mono fun x ⟨k,hk⟩ hx => (mem_iInter.mp hx k) hk
    simpa only [not_not,ofPred_mem_eq] using ae_iff.mp h
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun k => (hm k).compl.nullMeasurableSet)
    (fun i j hij => compl_subset_compl.mpr (hi hij)) ⟨0,measure_ne_top _ _⟩
  rw [hν] at ht
  have h : Tendsto (fun k => μ.real (E k)ᶜ) atTop (𝓝 0) := by
    simpa only [Measure.real,ENNReal.toReal_zero,Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  exact (h.eventually_lt_const hε).exists

private theorem measurableSet_eventual_bound (f : ℕ → X → ℝ) (hm : ∀ n, Measurable (f n)) (b : ℝ) :
    MeasurableSet {x | ∀ᶠ n in atTop, f n x ≤ b} := by
  have e : {x | ∀ᶠ n in atTop, f n x ≤ b} = ⋃ k : ℕ, ⋂ n : ℕ, ⋂ (_ : k ≤ n), {x | f n x ≤ b} := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_iInter,eventually_atTop]
  rw [e]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => measurableSet_le (hm n) measurable_const

/-- Bounded probability mixtures preserve integer dilation cancellation.
The common modulus and cardinality are obtained before the prime and
finite prime family are fixed. Neither witnesses nor models are selected
measurably for each point. -/
theorem integer_cancellation_fiberIntegral {u : X → ℕ → ℝ} {B : ℝ}
    (hu : ∀ n, Measurable (fun x => u x n)) (hb : ∀ x n, |u x n| ≤ B)
    (hc : ∀ᵐ x ∂μ, IntegerDilationCancellation (u x)) :
    IntegerDilationCancellation (fiberIntegral μ u) := by
  classical
  intro δ hδ
  let A (p : Nat.Primes) (Q : Finset Nat.Primes) (L : ℕ) (x : X) := integerSquareMean (dilationDifference (u x) p Q) L
  let E (k : ℕ) : Set X := ⋂ (p : Nat.Primes) (_ : (p.val : ZMod (Nat.factorial k)) = 1),
    ⋂ (Q : Finset Nat.Primes) (_ : k ≤ Q.card), {x | ∀ᶠ L in atTop, A p Q L x ≤ δ/4}
  have hE (k : ℕ) : MeasurableSet (E k) := MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun Q => MeasurableSet.iInter fun _ => measurableSet_eventual_bound _ (measurable_dilation_energy hu p Q) _
  have memE (k : ℕ) (x : X) : x ∈ E k ↔ ∀ p : Nat.Primes, (p.val : ZMod (Nat.factorial k)) = 1 →
      ∀ Q : Finset Nat.Primes, k ≤ Q.card → ∀ᶠ L in atTop, A p Q L x ≤ δ/4 := by simp only [E,mem_iInter,mem_ofPred_eq]
  have hEm : Monotone E := fun k l hkl x hx => (memE l x).mpr (fun p hp Q hQ =>
    (memE k x).mp hx p (dilation_cast_one_of_dvd (Nat.factorial_dvd_factorial hkl) hp) Q (hkl.trans hQ))
  have hcover : ∀ᵐ x ∂μ, ∃ k, x ∈ E k := hc.mono fun x hx => by
    obtain ⟨M,hM,J,h⟩ := hx (δ/4) (by positivity)
    refine ⟨max M J,(memE _ _).mpr fun p hp Q hQ => ?_⟩
    exact h p (dilation_cast_one_of_dvd (Nat.dvd_factorial hM (le_max_left M J)) hp) Q ((le_max_right M J).trans hQ)
  let C := (2*B)^2
  have hC : 0 ≤ C := sq_nonneg _
  let ε := (δ/8)/(C+1)
  have hpos : 0 < C+1 := by linarith
  have hε : 0 < ε := div_pos (by positivity) hpos
  have hεC : ε*(C+1) = δ/8 := div_mul_cancel₀ _ hpos.ne'
  obtain ⟨k,hk⟩ := small_complement_of_monotone_cover μ E hE hEm hcover hε
  refine ⟨Nat.factorial k,Nat.factorial_pos k,max 1 k,?_⟩
  intro p hp Q hQ
  have hQ0 : 0 < Q.card := by omega
  let R (t : ℕ) : Set X := (E k)ᶜ ∪ ⋂ L : ℕ, ⋂ (_ : t ≤ L), {x | A p Q L x ≤ δ/4}
  have hR (t : ℕ) : MeasurableSet (R t) := (hE k).compl.union (MeasurableSet.iInter fun L =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_dilation_energy hu p Q L) measurable_const)
  have hRm : Monotone R := by
    intro i j hij x hx
    apply hx.elim Or.inl
    intro h
    exact Or.inr (mem_iInter.mpr fun L => mem_iInter.mpr fun hL => mem_iInter.mp (mem_iInter.mp h L) (hij.trans hL))
  have hfull (x : X) : ∃ t, x ∈ R t := by
    by_cases hx : x ∈ E k
    · obtain ⟨t,ht⟩ := eventually_atTop.mp ((memE k x).mp hx p hp Q (by omega))
      exact ⟨t,Or.inr (mem_iInter.mpr fun L => mem_iInter.mpr fun hL => ht L hL)⟩
    · exact ⟨0,Or.inl hx⟩
  obtain ⟨t,ht⟩ := small_complement_of_monotone_cover μ R hR hRm (ae_of_all _ hfull) hε
  let bad := (E k)ᶜ ∪ (R t)ᶜ
  have hbad : MeasurableSet bad := (hE k).compl.union (hR t).compl
  have hrare : μ.real bad ≤ 2*ε := (measureReal_union_le _ _).trans (by linarith only [ht,hk])
  filter_upwards [eventually_ge_atTop t] with L hL
  apply (dilation_energy_fiberIntegral_le μ hu hb p Q hQ0 L).trans
  have hbound (x : X) : A p Q L x ≤ C := dilation_energy_bound p Q hQ0 hb x L
  have hint : Integrable (A p Q L) μ := (integrable_const C).mono' (measurable_dilation_energy hu p Q L).aestronglyMeasurable
    (ae_of_all _ fun x => by
      have hn : 0 ≤ A p Q L x := integerSquareMean_nonneg _ _
      rw [Real.norm_eq_abs,abs_of_nonneg hn]
      exact hbound x)
  have hbint : Integrable (bad.indicator (fun _ : X => C)) μ := (integrable_const C).indicator hbad
  have hle (x : X) : A p Q L x ≤ δ/4 + bad.indicator (fun _ => C) x := by
    by_cases hx : x ∈ bad
    · rw [indicator_of_mem hx]
      linarith only [hbound x,hδ]
    · rw [indicator_of_notMem hx]
      have he : x ∈ E k := by_contra fun h => hx (Or.inl h)
      have hr : x ∈ R t := by_contra fun h => hx (Or.inr h)
      exact (mem_iInter.mp (mem_iInter.mp (hr.resolve_left (not_not.mpr he)) L) hL).trans (le_of_eq (add_zero _).symm)
  have h := integral_mono hint ((integrable_const (δ/4)).add hbint) hle
  change (∫ x, A p Q L x ∂μ) ≤ ∫ x, δ/4 + bad.indicator (fun _ => C) x ∂μ at h
  rw [integral_add (integrable_const (δ/4)) hbint,integral_const,integral_indicator_const C hbad] at h
  simp only [probReal_univ,smul_eq_mul] at h
  have hprod := mul_le_mul_of_nonneg_right hrare hC
  change (∫ x, A p Q L x ∂μ) ≤ δ
  linarith [show 2*ε*C ≤ δ/4 by nlinarith only [hεC,hε.le]]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Submodule Finset

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Record the test and positive cutoff for each summand. Arbitrary
corner-factor observations are norm limits of finite sums of actual
conditioned cuts, with the witnesses still available for constructing
their common measured factor. -/
theorem exists_finite_conditioned_cuts_approx (d : ℕ) (T : StationaryIntAction X μ) (f : Lp ℂ 2 μ)
    (hf : f ∈ lpMeas ℂ ℂ (cornerFactor (d+1) T) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (v : Fin n → UnitObservation (fullCubeCoordinates d T).cube.Space)
      (t : Fin n → ℝ) (w : Fin n → Lp ℂ 2 μ), (∀ i, 0 < t i) ∧
      (∀ i, w i ∈ kernelCut (conditionedCubeKernel d T (v i)) (t i)) ∧ ‖f-∑ i, w i‖ < ε := by
  classical
  let S : Set (Lp ℂ 2 μ) := {w | ∃ v t, 0 < t ∧ w ∈ kernelCut (conditionedCubeKernel d T v) t}
  let H := (Submodule.span ℂ S).topologicalClosure
  have hH : IsClosed (H : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have hker (v) (g) : conditionedCubeKernel d T v g ∈ H := by
    let K := conditionedCubeKernel d T v
    apply Metric.mem_closure_iff.mpr
    intro η hη
    let δ := η/(‖g‖+1)
    have hden : 0 < ‖g‖+1 := by positivity
    have hδ : 0 < δ := div_pos hη hden
    let M := kernelCut K (δ^2)
    let y := M.starProjection (K g)
    refine ⟨y,Submodule.subset_span (show y ∈ S from ⟨v,δ^2,sq_pos_of_pos hδ,M.starProjection_apply_mem _⟩),?_⟩
    rw [dist_eq_norm]
    have h := kernelCut_approximation K (sq_nonneg δ) g
    rw [Real.sqrt_sq hδ.le] at h
    apply h.trans_lt
    calc
      δ*‖g‖ < δ*(‖g‖+1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = η := div_mul_cancel₀ _ hden.ne'
  have hm := cornerFactor_le_of_conditionedKernel_range_le d T H hH hker hf
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hm ε hε
  have hy' : y ∈ Submodule.span ℂ (range (Subtype.val : S → Lp ℂ 2 μ)) := by simpa using hy
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy'
  let I := ↥(c.support)
  let E := (Fintype.equivFin I).symm
  let W (i : I) := c i.val • i.val.val
  have hw (i : I) : ∃ v t, 0 < t ∧ W i ∈ kernelCut (conditionedCubeKernel d T v) t := by
    obtain ⟨v,t,ht,hi⟩ := i.val.property
    exact ⟨v,t,ht,(kernelCut _ _).smul_mem _ hi⟩
  choose v t ht hw' using hw
  have hsum : (∑ i : I, W i) = y := by
    rw [←hc]
    exact Finset.sum_coe_sort (f := fun i : S => c i • i.val) (s := c.support)
  refine ⟨_,v ∘ E,t ∘ E,W ∘ E,fun i => ht (E i),fun i => hw' (E i),?_⟩
  simp only [Function.comp_apply]
  rw [E.sum_comp W,hsum]
  simpa only [dist_eq_norm] using he

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function MeasureTheory Filter

noncomputable section

local instance cutMatrixMetric (n : ℕ) : MetricSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (MetricSpace (Fin n → Fin n → ℂ))
local instance cutMatrixBorel (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
local instance cutUnitaryCompact (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := finiteUnitary_compact n
local instance cutBallCompact (n : ℕ) : CompactSpace (CoordinateBall n) := coordinateBall_compact n
local instance cutBallNonempty (n : ℕ) : Nonempty (CoordinateBall n) := ⟨coordinateBallZero n⟩
local instance cutBallAction (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := coordinateBallAction n
local instance cutBallContinuousAction (n : ℕ) : ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := continuous_coordinateBallAction n

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

abbrev observedCutFrameAt (d : ℕ) (T : StationaryIntAction X μ) (v : UnitObservation (fullCubeCoordinates (d+1) T).cube.Space)
    {t : ℝ} (ht : 0 < t) :=
  let P := fullCubeCoordinates (d+1) T
  P.cutFrame (v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))) ht

abbrev CutTuple {n : ℕ} (t : Fin n → ℝ) := (i : Fin n) → CoordinateBall ⌊(t i)⁻¹⌋₊

abbrev CutTupleGroup {n : ℕ} (t : Fin n → ℝ) := (i : Fin n) → Matrix.unitaryGroup (Fin ⌊(t i)⁻¹⌋₊) ℂ

instance cutTupleAction {n : ℕ} (t : Fin n → ℝ) : MulAction (CutTupleGroup t) (CutTuple t) :=
  Pi.mulAction'

instance cutTupleContinuousAction {n : ℕ} (t : Fin n → ℝ) : ContinuousSMul (CutTupleGroup t) (CutTuple t) where
  continuous_smul := continuous_pi fun i => ((continuous_apply i).comp continuous_fst).smul
    ((continuous_apply i).comp continuous_snd)

variable (d : ℕ) (T : StationaryIntAction X μ) {n : ℕ} (v : Fin n → UnitObservation (fullCubeCoordinates (d+1) T).cube.Space)
  (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)

def jointCutCodeAt (x : X) : LawSignal × CutTuple t :=
  (T.factorCode (cornerFactor (d+1) T) x,fun i => (observedCutFrameAt d T (v i) (ht i)).compactCoordinates x)

theorem jointCutCodeAt_upper_measurable : Measurable[cornerFactor (d+2) T] (jointCutCodeAt d T v t ht) := by
  have hb := (T.measurable_factorCode (cornerFactor_invariant (d+1) T)).mono (cornerFactor_le_succ (d+1) T) le_rfl
  have hc (i : Fin n) : Measurable[cornerFactor (d+2) T] (observedCutFrameAt d T (v i) (ht i)).compactCoordinates :=
    (observedCutFrameAt d T (v i) (ht i)).compactCoordinates_in_corner T (d+2) ((fullCubeCoordinates (d+1) T).conditionedKernel_cut_le (v i) (ht i))
  let : MeasurableSpace X := cornerFactor (d+2) T
  exact hb.prodMk (Measurable.of_eval hc)

theorem measurable_jointCutCodeAt : Measurable (jointCutCodeAt d T v t ht) :=
  (jointCutCodeAt_upper_measurable d T v t ht).mono (cornerFactor_le (d+2) T) le_rfl

/-- Jointly cover the actual law of all the cuts at the same original
point. Coordinatewise dynamics combine to one strict compact group
cocycle, and the joint law retains the given upper cube order. -/
theorem joint_conditioned_cut_factor_at (hE : Ergodic (T.shift 1) μ) :
    let p := T.factorCode (cornerFactor (d+1) T)
    let S := T.codedBase (cornerFactor_le (d+1) T) (cornerFactor_invariant (d+1) T)
    let hp := (T.measurable_factorCode (cornerFactor_invariant (d+1) T)).mono (cornerFactor_le (d+1) T) le_rfl
    letI : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
    let a := jointCutCodeAt d T v t ht
    letI : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff (measurable_jointCutCodeAt d T v t ht).aemeasurable).mpr inferInstance
    ∃ (C : StrictFactorCocycle S (inferInstance : MeasurableSpace LawSignal) (CutTupleGroup t))
      (A : HaarCoordinateCover.{0} S C (μ.map a)),
      cornerFactor (d+2) A.coordinateAction = (inferInstance : MeasurableSpace (LawSignal × CutTuple t)) ∧
      ∀ k, a ∘ T.shift k =ᵐ[μ] A.coordinateAction.shift k ∘ a := by
  dsimp only
  let P := fullCubeCoordinates (d+1) T
  let p := T.factorCode (cornerFactor (d+1) T)
  let S := T.codedBase (cornerFactor_le (d+1) T) (cornerFactor_invariant (d+1) T)
  have hp : Measurable p := (T.measurable_factorCode (cornerFactor_invariant (d+1) T)).mono (cornerFactor_le _ T) le_rfl
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let J (i : Fin n) := (v i).conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
  let u (x : X) : CutTuple t := fun i => (observedCutFrameAt d T (v i) (ht i)).compactCoordinates x
  have hm : Measurable u := Measurable.of_eval fun i => (observedCutFrameAt d T (v i) (ht i)).measurable_compactCoordinates
  have hex (i : Fin n) : ∃ C : StrictFactorCocycle S (inferInstance : MeasurableSpace LawSignal)
      (Matrix.unitaryGroup (Fin ⌊(t i)⁻¹⌋₊) ℂ), ∀ k, ∀ᵐ x ∂μ, u (T.shift k x) i = C.val k (p x) • u x i := by
    obtain ⟨_,C,hC,_⟩ := cube_cut_ergodic_haar_cover T hE d (J i)
      (fun k => ae_of_all _ ((v i).conditioned_invariant P.cube.diagonal k)) (ht i)
    exact ⟨C,hC⟩
  choose Cs hCs using hex
  let C : StrictFactorCocycle S (inferInstance : MeasurableSpace LawSignal) (CutTupleGroup t) := {
    val k y i := (Cs i).val k y
    measurable k := Measurable.of_eval (fun i => (Cs i).measurable k)
    add k l y := funext (fun i => (Cs i).add k l y) }
  let : MulAction (CutTupleGroup t) (CutTuple t) := cutTupleAction t
  have he (k : ℤ) : ∀ᵐ x ∂μ, u (T.shift k x) = fun i => (Cs i).val k (p x) • u x i :=
    (ae_all_iff.mpr fun i => hCs i k).mono fun x hx => funext hx
  let a := jointCutCodeAt d T v t ht
  have hmp : MeasurePreserving a μ (μ.map a) := ⟨measurable_jointCutCodeAt d T v t ht,rfl⟩
  let : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff hmp.measurable.aemeasurable).mpr inferInstance
  obtain ⟨A⟩ := exists_ergodic_haar_coordinate_cover T S hE (show MeasurePreserving p μ (μ.map p) from ⟨hp,rfl⟩)
    T.factorCode_shift hm C he
  have htime (k : ℤ) : a ∘ T.shift k =ᵐ[μ] A.coordinateAction.shift k ∘ a :=
    (he k).mono fun x hx => Prod.ext (T.factorCode_shift k x) hx
  exact ⟨C,A,cornerFactor_eq_of_measurable_ae_factor T A.coordinateAction (d+1) hmp htime
    (jointCutCodeAt_upper_measurable d T v t ht),htime⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function MeasureTheory Filter

noncomputable section

local instance (n : ℕ) : MetricSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (MetricSpace (Fin n → Fin n → ℂ))
local instance (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
local instance (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := finiteUnitary_compact n
local instance (n : ℕ) : CompactSpace (CoordinateBall n) := coordinateBall_compact n
local instance (n : ℕ) : Nonempty (CoordinateBall n) := ⟨coordinateBallZero n⟩
local instance (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := coordinateBallAction n
local instance (n : ℕ) : ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := continuous_coordinateBallAction n

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

abbrev observedCutFrame (T : StationaryIntAction X μ) (v : UnitObservation (fullCubeCoordinates 2 T).cube.Space)
    {t : ℝ} (ht : 0 < t) :=
  observedCutFrameAt 1 T v ht

variable (T : StationaryIntAction X μ) {n : ℕ} (v : Fin n → UnitObservation (fullCubeCoordinates 2 T).cube.Space)
  (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)

def jointCutCode (x : X) : LawSignal × CutTuple t :=
  jointCutCodeAt 1 T v t ht x

theorem jointCutCode_upper_measurable : Measurable[cornerFactor 3 T] (jointCutCode T v t ht) :=
  jointCutCodeAt_upper_measurable 1 T v t ht

theorem measurable_jointCutCode : Measurable (jointCutCode T v t ht) :=
  measurable_jointCutCodeAt 1 T v t ht

/-- Jointly cover the actual law of all the cuts at the same original
point. Coordinatewise dynamics combine to one strict compact group
cocycle, and the joint factor is still of order two. -/
theorem joint_conditioned_cut_factor (hE : Ergodic (T.shift 1) μ) :
    let p := T.factorCode (cornerFactor 2 T)
    let S := T.codedBase (cornerFactor_le 2 T) (cornerFactor_invariant 2 T)
    let hp := (T.measurable_factorCode (cornerFactor_invariant 2 T)).mono (cornerFactor_le 2 T) le_rfl
    letI : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
    let a := jointCutCode T v t ht
    letI : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff (measurable_jointCutCode T v t ht).aemeasurable).mpr inferInstance
    ∃ (C : StrictFactorCocycle S (inferInstance : MeasurableSpace LawSignal) (CutTupleGroup t))
      (A : HaarCoordinateCover.{0} S C (μ.map a)),
      cornerFactor 3 A.coordinateAction = (inferInstance : MeasurableSpace (LawSignal × CutTuple t)) ∧
      ∀ k, a ∘ T.shift k =ᵐ[μ] A.coordinateAction.shift k ∘ a :=
  joint_conditioned_cut_factor_at 1 T v t ht hE

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory

noncomputable section

/-- Radial projection onto the closed unit disk. -/
def unitDiskClip (z : ℂ) : ℂ := (max 1 ‖z‖)⁻¹ • z

theorem continuous_unitDiskClip : Continuous unitDiskClip := by
  unfold unitDiskClip
  exact ((continuous_const.max continuous_norm).inv₀ (fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)))).smul continuous_id

theorem unitDiskClip_norm (z : ℂ) : ‖unitDiskClip z‖ ≤ 1 := by
  have hpos : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [unitDiskClip,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hpos,←div_eq_inv_mul]
  exact (div_le_iff₀ hpos).mpr (by simp)

/-- Clipping a continuous approximation costs at most twice its error from
any point already in the disk. -/
theorem unitDiskClip_error (w z : ℂ) (hw : ‖w‖ ≤ 1) : ‖w - unitDiskClip z‖ ≤ 2 * ‖w-z‖ := by
  by_cases h : ‖z‖ ≤ 1
  · simp [unitDiskClip,max_eq_left h,two_mul]
  have hp : 0 < ‖z‖ := lt_trans zero_lt_one (lt_of_not_ge h)
  have hi : ‖z‖⁻¹ ≤ 1 := by simpa [one_div] using one_div_le_one_div_of_le zero_lt_one (le_of_not_ge h)
  have he : z - unitDiskClip z = (1-‖z‖⁻¹) • z := by simp [unitDiskClip,max_eq_right (le_of_not_ge h),sub_smul]
  have hn : ‖z - unitDiskClip z‖ = ‖z‖ - 1 := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hi),sub_mul,one_mul,inv_mul_cancel₀ hp.ne']
  have hd := norm_sub_norm_le z w
  rw [norm_sub_rev z w] at hd
  have ht := dist_triangle w z (unitDiskClip z)
  simp only [dist_eq_norm] at ht
  linarith

theorem continuous_disk_approximation {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X,ℂ), ‖g‖ ≤ 1 ∧ (∫ x, ‖f x - g x‖ ∂μ) ≤ ε := by
  have hfi : Integrable f μ := memLp_one_iff_integrable.mp (MemLp.of_bound hf 1 hb)
  obtain ⟨a,ha,hint⟩ := hfi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  let g : C(X,ℂ) := ⟨unitDiskClip ∘ a,continuous_unitDiskClip.comp a.continuous⟩
  refine ⟨g,(ContinuousMap.norm_le _ zero_le_one).mpr (fun _ => unitDiskClip_norm _),?_⟩
  have hg : Integrable g μ := g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ x, 2 * ‖f x-a x‖ ∂μ := integral_mono_ae (hfi.sub hg).norm ((hfi.sub hint).norm.const_mul 2)
      (hb.mono fun x hx => unitDiskClip_error (f x) (a x) hx)
    _ = 2 * ∫ x, ‖f x-a x‖ ∂μ := integral_const_mul _ _
    _ ≤ ε := by linarith

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (d : ℕ) (T : StationaryIntAction X μ)

/-- Recover each cut vector from the lower code and its actual compact frame coordinates. -/
theorem observedCutFrame_recovery_at (v : UnitObservation (fullCubeCoordinates (d+1) T).cube.Space) {t : ℝ}
    (ht : 0 < t) {w : Lp ℂ 2 μ} (hw : w ∈ kernelCut (conditionedCubeKernel (d+1) T v) t) :
    ∃ g : LawSignal × CoordinateBall ⌊t⁻¹⌋₊ → ℂ, Measurable g ∧
      (w : X → ℂ) =ᵐ[μ] fun x => g (T.factorCode (cornerFactor (d+1) T) x,(observedCutFrameAt d T v ht).compactCoordinates x) := by
  classical
  let P := fullCubeCoordinates (d+1) T
  let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
  let B := observedCutFrameAt d T v ht
  have hcoeff (i : Fin ⌊t⁻¹⌋₊) : Measurable[cornerFactor (d+1) T] (condInner μ (cornerFactor (d+1) T) (B.vector i) w) :=
    stronglyMeasurable_condExp.measurable
  choose b hb hbe using fun i => T.exists_factorCode_version (cornerFactor_le (d+1) T) (hcoeff i)
  let g (y : LawSignal × CoordinateBall ⌊t⁻¹⌋₊) := ∑ i, b i y.1 * y.2.val i
  have hg : Measurable g := Finset.measurable_sum _ fun i _ => ((hb i).comp measurable_fst).mul
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd))
  have he := finite_frame_expansion (cornerFactor_le (d+1) T) B.vector B.support B.unit B.orthogonal (B.spans.le hw)
  have hJ (k : ℤ) : J.val ∘ P.cube.diagonal.shift k =ᵐ[P.cube.measure] J.val := ae_of_all _ (v.conditioned_invariant P.cube.diagonal k)
  have hc := B.compactCoordinates_ae T (invariants_le_cornerFactor T d) (cornerFactor_invariant (d+1) T)
    (fun k _ h => P.kernelCut_time J hJ t k h)
  refine ⟨g,hg,?_⟩
  filter_upwards [he,ae_all_iff.mpr hbe,hc] with x hx hcoef hcoord
  rw [hx]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (hcoef i) (congrFun hcoord i).symm

/-- A finite sum of cut vectors descends to a single observation of the joint code. -/
theorem joint_cut_sum_recovery_at {n : ℕ} (v : Fin n → UnitObservation (fullCubeCoordinates (d+1) T).cube.Space)
    (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (w : Fin n → Lp ℂ 2 μ)
    (hw : ∀ i, w i ∈ kernelCut (conditionedCubeKernel (d+1) T (v i)) (t i)) :
    ∃ g : LawSignal × CutTuple t → ℂ, Measurable g ∧
      ((∑ i, w i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] g ∘ jointCutCodeAt d T v t ht := by
  choose b hb he using fun i => observedCutFrame_recovery_at d T (v i) (ht i) (hw i)
  refine ⟨fun y => ∑ i, b i (y.1,y.2 i),Finset.measurable_sum _ (fun i _ =>
    (hb i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))),?_⟩
  exact (Lp.coeFn_fun_finsetSum _ _).trans ((ae_all_iff.mpr he).mono fun x hx =>
    Finset.sum_congr rfl fun i _ => hx i)

theorem observedCutFrame_recovery (v : UnitObservation (fullCubeCoordinates 2 T).cube.Space) {t : ℝ}
    (ht : 0 < t) {w : Lp ℂ 2 μ} (hw : w ∈ kernelCut (conditionedCubeKernel 2 T v) t) :
    ∃ g : LawSignal × CoordinateBall ⌊t⁻¹⌋₊ → ℂ, Measurable g ∧
      (w : X → ℂ) =ᵐ[μ] fun x => g (T.factorCode (cornerFactor 2 T) x,(observedCutFrame T v ht).compactCoordinates x) :=
  observedCutFrame_recovery_at 1 T v ht hw

theorem joint_cut_sum_recovery {n : ℕ} (v : Fin n → UnitObservation (fullCubeCoordinates 2 T).cube.Space)
    (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (w : Fin n → Lp ℂ 2 μ)
    (hw : ∀ i, w i ∈ kernelCut (conditionedCubeKernel 2 T (v i)) (t i)) :
    ∃ g : LawSignal × CutTuple t → ℂ, Measurable g ∧
      ((∑ i, w i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] g ∘ jointCutCode T v t ht :=
  joint_cut_sum_recovery_at 1 T v t ht w hw

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter TopologicalSpace

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

variable (d : ℕ) (T : StationaryIntAction X μ) {n : ℕ × ℕ → ℕ}
  (v : (i : ℕ × ℕ) → Fin (n i) → UnitObservation (fullCubeCoordinates (d+1) T).cube.Space)
  (t : (i : ℕ × ℕ) → Fin (n i) → ℝ) (ht : ∀ i j, 0 < t i j)

def countableJointCutCode (x : X) : LawSignal × ((i : ℕ × ℕ) → CutTuple (t i)) :=
  (T.factorCode (cornerFactor (d+1) T) x,fun i => (jointCutCodeAt d T (v i) (t i) (ht i) x).2)

theorem measurable_countableJointCutCode : Measurable (countableJointCutCode d T v t ht) :=
  ((T.measurable_factorCode (cornerFactor_invariant (d+1) T)).mono (cornerFactor_le _ T) le_rfl).prodMk
    (Measurable.of_eval fun i => measurable_snd.comp (measurable_jointCutCodeAt d T (v i) (t i) (ht i)))

/-- Countably many genuine conditioned cuts, evaluated on the same point,
recover the whole pure system by a Borel map under their joint law. -/
theorem exists_generating_joint_cut_code (ho : cornerFactor (d+2) T = mX) :
    ∃ (n : ℕ × ℕ → ℕ)
      (v : (i : ℕ × ℕ) → Fin (n i) → UnitObservation (fullCubeCoordinates (d+1) T).cube.Space)
      (t : (i : ℕ × ℕ) → Fin (n i) → ℝ) (ht : ∀ i j, 0 < t i j)
      (r : LawSignal × ((i : ℕ × ℕ) → CutTuple (t i)) → X),
      Measurable r ∧ r ∘ countableJointCutCode d T v t ht =ᵐ[μ] id := by
  classical
  let E := ↥(Lp ℂ 2 μ)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let f := denseSeq E
  have hf (j : ℕ) : f j ∈ lpMeas ℂ ℂ (cornerFactor (d+2) T) 2 μ := by
    rw [ho]
    exact mem_lpMeas_self μ _
  have hpos (k : ℕ) : 0 < 1/((k:ℝ)+1) := by positivity
  choose n v t w ht hw herr using fun i : ℕ × ℕ =>
    exists_finite_conditioned_cuts_approx (d+1) T (f i.1) (hf i.1) (hpos i.2)
  let a := countableJointCutCode d T v t ht
  have ha : Measurable a := measurable_countableJointCutCode d T v t ht
  let m := (inferInstance : MeasurableSpace (LawSignal × ((i : ℕ × ℕ) → CutTuple (t i)))).comap a
  let : MeasurableSpace X := mX
  let N := lpMeas ℂ ℂ m 2 μ
  have hc : IsClosed (N : Set E) := isClosed_aestronglyMeasurable ha.comap_le
  have hm : Measurable[m] a := Measurable.of_comap_le le_rfl
  have hsum (i : ℕ × ℕ) : (∑ j, w i j) ∈ N := by
    obtain ⟨g,hg,he⟩ := joint_cut_sum_recovery_at d T (v i) (t i) (ht i) (w i) (hw i)
    have hpr : Measurable[m] (jointCutCodeAt d T (v i) (t i) (ht i)) :=
      ((measurable_fst.comp hm).prodMk ((measurable_pi_apply i).comp (measurable_snd.comp hm)))
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((hg.comp hpr).stronglyMeasurable.aestronglyMeasurable.congr he.symm)
  have hd (j : ℕ) : f j ∈ N := by
    apply hc.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    exact ⟨_,hsum (j,k),by simpa only [dist_eq_norm] using (herr (j,k)).trans hk⟩
  refine ⟨n,v,t,ht,spatial_inverse_of_full_lp (p := a) (fun z => ?_)⟩
  exact mem_lpMeas_iff_aestronglyMeasurable.mp
    ((denseRange_denseSeq E).induction_on (p := fun z => z ∈ N) z hc hd)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

variable {X W : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace W] [StandardBorelSpace W]
  {μ : Measure X} [IsProbabilityMeasure μ] {γ : Measure W} [IsProbabilityMeasure γ]

/-- In an isomorphic presentation over the source's own coded factor, every
lower corner projection on the presentation depends only on the specified base map. -/
theorem projections_in_rebased_model (E : StationaryIntAction X μ) (T : StationaryIntAction W γ) (s : ℕ)
    {q : W → X} {r : X → W} {p : W → LawSignal} (hq : MeasurePreserving q γ μ) (hr : MeasurePreserving r μ γ)
    (hi : r ∘ q =ᵐ[γ] id) (ht : ∀ k, q ∘ T.shift k =ᵐ[γ] E.shift k ∘ q)
    (hb : E.factorCode (cornerFactor s E) ∘ q =ᵐ[γ] p) :
    ∀ j < s, ∀ a : UnitObservation W, ∃ b : UnitObservation LawSignal,
      (cornerProjection (j+1) T a).val =ᵐ[γ] b.val ∘ p := by
  intro j hj a
  let F := cornerProjection (j+1) T a
  let u := F.pullback r hr.measurable
  have ht' (k : ℤ) := inverse_ae_intertwines hq hr.measurable hi (T.preserves k) (E.preserves k).measurable (ht k)
  have hF : Measurable[cornerFactor (j+1) T] F.val := a.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  have hlow := hF.comp (measurable_cornerFactor_map_ae (T := E) (S := T) hr ht' (j+1))
  have hle : cornerFactor (j+1) E ≤ cornerFactor s E :=
    (monotone_nat_of_le_succ fun n => cornerFactor_le_succ n E) hj
  have hu : Measurable[cornerFactor s E] u.val := hlow.mono hle le_rfl
  obtain ⟨b,he⟩ := E.bounded_factorCode_version (cornerFactor_le s E) u hu
  refine ⟨b,?_⟩
  filter_upwards [hi,hb,hq.quasiMeasurePreserving.ae he] with z hz hp h
  change r (q z) = z at hz
  change E.factorCode (cornerFactor s E) (q z) = p z at hp
  change F (r (q z)) = b (E.factorCode (cornerFactor s E) (q z)) at h
  rwa [hz,hp] at h

end

end OddLogChowla

end
