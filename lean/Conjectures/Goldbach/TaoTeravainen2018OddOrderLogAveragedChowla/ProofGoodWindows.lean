import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofModuleOrbits
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRectangleTests
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.PSeries
import Mathlib.Tactic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDilationComparison

section

namespace OddLogChowla

open Set MeasureTheory Filter

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : StationaryIntAction X μ}

def CubeCoordinates.dualOperator (P : CubeCoordinates T) :
    Lp ℝ 2 (P.cube.measure.map P.puncture) →L[ℝ] Lp ℝ 2 μ :=
  let hp : MeasurePreserving P.puncture P.cube.measure (P.cube.measure.map P.puncture) := ⟨P.measurable,rfl⟩
  (factorAdjoint P.cube.preserves).comp (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) P.puncture hp).toContinuousLinearMap

theorem CubeCoordinates.dualOperator_observation (P : CubeCoordinates T) (b : UnitObservation P.Other) :
    P.dualOperator (b.toL2 (P.cube.measure.map P.puncture)) = (P.originDual b).toL2 μ := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  let hp : MeasurePreserving P.puncture P.cube.measure (P.cube.measure.map P.puncture) := ⟨P.measurable,rfl⟩
  change factorAdjoint P.cube.preserves (Lp.compMeasurePreserving _ hp _) = _
  rw [toL2_pullback,factorAdjoint_observation]
  rfl

/-- If an origin observation also has a puncture representative, the dual of that
representative gives back the original observation in L². -/
theorem CubeCoordinates.dual_eq_of_recovered (P : CubeCoordinates T) (a : UnitObservation X) (b : UnitObservation P.Other)
    (hab : a.val ∘ P.cube.origin =ᵐ[P.cube.measure] b.val ∘ P.puncture) :
    (P.originDual b).toL2 μ = a.toL2 μ := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  apply UnitObservation.toL2_congr
  apply observations_ae_eq_of_all_pairings
  intro v
  calc
    _ = observationPairing P.cube.measure (b.pullback P.puncture P.measurable) (v.pullback P.cube.origin P.cube.preserves.measurable) :=
      (observationPairing_conditional P.cube.preserves _ v).symm
    _ = observationPairing P.cube.measure (a.pullback P.cube.origin P.cube.preserves.measurable)
        (v.pullback P.cube.origin P.cube.preserves.measurable) := observationPairing_congr hab.symm EventuallyEq.rfl
    _ = _ := observationPairing_pullback P.cube.preserves a v

variable [StandardBorelSpace X]

/-- Tensor density on the full puncture extends the orbit approximation from
separated half-tests to the dual of every L² puncture input. -/
theorem dualOperator_mem_lower_moduleApprox (d : ℕ) (T : StationaryIntAction X μ)
    (w : Lp ℝ 2 ((fullCubeCoordinates (d+1) T).cube.measure.map (fullCubeCoordinates (d+1) T).puncture)) :
    (fullCubeCoordinates (d+1) T).dualOperator w ∈ moduleApproxSubspace T ⟨cornerFactor d T,cornerFactor_le d T⟩ := by
  let P := fullCubeCoordinates d T
  let Q := P.step
  let η : Measure (P.Other × P.cube.Space) := Q.cube.measure.map Q.puncture
  let : IsProbabilityMeasure η := (show IsProbabilityMeasure (Q.cube.measure.map Q.puncture) from inferInstance)
  let M := moduleApproxSubspace T ⟨cornerFactor d T,cornerFactor_le d T⟩
  have hc : IsClosed (M : Set (Lp ℝ 2 μ)) := moduleApproxSubspace_closed T _
  let D : Lp ℝ 2 η →L[ℝ] Lp ℝ 2 μ := Q.dualOperator
  let A : Submodule ℝ (Lp ℝ 2 η) := M.comap D.toLinearMap
  have hclosed : IsClosed (A : Set (Lp ℝ 2 η)) := hc.preimage D.continuous
  let F (ij : UnitObservation P.Other × UnitObservation P.cube.Space) := (ij.1.tensor ij.2).toL2 η
  have hspan : Submodule.span ℝ (range F) ≤ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,v⟩,rfl⟩
    let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
    have he : D ((g.tensor v).toL2 η) = (P.crossKernel J g).toL2 μ :=
      (Q.dualOperator_observation (show UnitObservation Q.Other from g.tensor v)).trans
        (UnitObservation.toL2_congr (P.originDual_step g v))
    change D ((g.tensor v).toL2 η) ∈ M
    rw [he]
    exact invariantKernel_mem_moduleApprox T d J (fun k => ae_of_all _ (v.conditioned_invariant P.cube.diagonal k)) g
  have hd : Dense (Submodule.span ℝ (range F) : Set (Lp ℝ 2 η)) := separated_tensor_dense η
  exact closure_minimal hspan hclosed (hd w)

omit [StandardBorelSpace X] in
private theorem indicatorConst_eq_smul_obs {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) (c : ℝ) :
    indicatorConstLp 2 hs hμs c = c • (UnitObservation.indicatorOne s hs).toL2 μ := by
  apply Lp.ext
  filter_upwards [@indicatorConstLp_coeFn X _ _ 2 μ _ s hs hμs c,Lp.coeFn_smul c ((UnitObservation.indicatorOne s hs).toL2 μ),
    (UnitObservation.indicatorOne s hs).coe_toL2 μ] with x h1 h2 h3
  rw [h1,h2,Pi.smul_apply,h3]
  by_cases hx : x ∈ s <;> simp [UnitObservation.indicatorOne,hx]

/-- Every function on the higher recoverable field has a signed orbit uniformly
approximable in L² by a finitely generated module over the lower recoverable field.
This conclusion is valid also on nonergodic systems. -/
theorem cornerFactor_lpMeas_hasModuleApprox (d : ℕ) (T : StationaryIntAction X μ) (f : Lp ℝ 2 μ)
    (hf : AEStronglyMeasurable[cornerFactor (d+1) T] f μ) :
    HasModuleApprox T ⟨cornerFactor d T,cornerFactor_le d T⟩ f := by
  let Q := fullCubeCoordinates (d+1) T
  let M := moduleApproxSubspace T ⟨cornerFactor d T,cornerFactor_le d T⟩
  have hM : IsClosed (M : Set (Lp ℝ 2 μ)) := moduleApproxSubspace_closed T _
  apply Lp.induction_stronglyMeasurable_aux (cornerFactor_le (d+1) T) (by norm_num : (2:ENNReal) ≠ ⊤)
    (fun v => v ∈ M) _ (fun _ _ _ _ _ _ _ hu hv => M.add_mem hu hv) (hM.preimage continuous_subtype_val) f hf
  intro c s hs hμs
  obtain ⟨hs,t,ht,he⟩ := hs
  let a := UnitObservation.indicatorOne s hs
  let b := UnitObservation.indicatorOne t ht
  have hab : a.val ∘ Q.cube.origin =ᵐ[Q.cube.measure] b.val ∘ Q.puncture := by
    filter_upwards [he] with z hz
    change Q.cube.origin z ∈ s ↔ Q.puncture z ∈ t at hz
    by_cases hx : Q.cube.origin z ∈ s <;>
      simp [a,b,Function.comp_apply,UnitObservation.indicatorOne,hx,hz.mp,mt hz.mpr]
  have hD := dualOperator_mem_lower_moduleApprox d T (b.toL2 (Q.cube.measure.map Q.puncture))
  change Q.dualOperator _ ∈ M at hD
  rw [Q.dualOperator_observation,Q.dual_eq_of_recovered a b hab] at hD
  change indicatorConstLp 2 hs hμs.ne c ∈ M
  rw [indicatorConst_eq_smul_obs]
  exact M.smul_mem c hD

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A closed complex-linear subspace containing every real unit observation is all of L². -/
theorem eq_top_of_complex_observations (A : Submodule ℂ (Lp ℂ 2 μ)) (hA : IsClosed (A : Set (Lp ℂ 2 μ)))
    (h : ∀ u : UnitObservation X, u.toComplexL2 μ ∈ A) : A = ⊤ := by
  let : CompleteSpace A := hA.completeSpace_coe
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro w hw
  apply complex_eq_of_observation_tests
  intro a
  rw [inner_zero_right]
  exact hw _ (h a)

variable {T : StationaryIntAction X μ}

/-- Every output of a kernel made from the invariant projection of a half-cube
test lives in the next recoverable field, including for arbitrary complex inputs. -/
theorem CubeCoordinates.conditionedKernel_range (P : CubeCoordinates T) (v : UnitObservation P.cube.Space) :
    let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
    let Q := P.step
    (P.complexKernel J).range ≤ lpMeas ℂ ℂ (recoverableField Q.cube.measure Q.cube.origin Q.puncture) 2 μ := by
  let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
  let Q := P.step
  let m := recoverableField Q.cube.measure Q.cube.origin Q.puncture
  let : MeasurableSpace X := mX
  let U := lpMeas ℂ ℂ m 2 μ
  let K := P.complexKernel J
  let A := U.comap K.toLinearMap
  have hU : IsClosed (U : Set (Lp ℂ 2 μ)) := isClosed_aestronglyMeasurable (μ := μ) (F := ℂ) (p := 2) (recoverableField_le Q.cube.measure Q.cube.origin Q.puncture)
  have hA : A = ⊤ := by
    apply eq_top_of_complex_observations A (hU.preimage K.continuous)
    intro g
    change P.complexKernel J (g.toComplexL2 _) ∈ U
    rw [P.complexKernel_observation]
    let a : UnitObservation X := Q.originDual (g.tensor v)
    have ha : Measurable[m] a.val := Q.originDual_measurable _
    apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    refine (Complex.continuous_ofReal.comp_stronglyMeasurable ha.stronglyMeasurable).aestronglyMeasurable.congr ?_
    exact ((P.originDual_step g v).fun_comp Complex.ofReal).trans ((P.crossKernel J g).coe_toComplexL2 μ).symm
  change K.range ≤ U
  rintro _ ⟨g,rfl⟩
  change g ∈ A
  rw [hA]
  trivial

/-- The spectral cut of such a kernel is a subspace of the upper factor itself. -/
theorem CubeCoordinates.conditionedKernel_cut_le (P : CubeCoordinates T) (v : UnitObservation P.cube.Space)
    {t : ℝ} (ht : 0 < t) :
    let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
    let Q := P.step
    kernelCut (P.complexKernel J) t ≤ lpMeas ℂ ℂ (recoverableField Q.cube.measure Q.cube.origin Q.puncture) 2 μ :=
  kernelCut_le_of_range_le _ _ (isClosed_aestronglyMeasurable (recoverableField_le _ _ _))
    (P.conditionedKernel_range v) ht

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

/-- Closed complex span of the finite invariant modules over the lower field m,
with every module required to be contained in the specified upper space U. -/
def finiteInvariantHull (T : StationaryIntAction X μ) (hm : m ≤ mX)
    (U : Submodule ℂ (Lp ℂ 2 μ)) : Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ {w | ∃ (n : ℕ) (e : Fin n → Lp ℂ 2 μ),
    let M := factorSpan hm (range e)
    w ∈ M ∧ M ≤ U ∧ ∀ (k : ℤ) (x : Lp ℂ 2 μ), x ∈ M → pullComplex (T.preserves k) x ∈ M}).topologicalClosure

theorem finiteInvariantHull_closed (T : StationaryIntAction X μ) (hm : m ≤ mX)
    (U : Submodule ℂ (Lp ℂ 2 μ)) : IsClosed (finiteInvariantHull T hm U : Set (Lp ℂ 2 μ)) :=
  Submodule.isClosed_topologicalClosure _

theorem finiteInvariantHull_le (T : StationaryIntAction X μ) (hm : m ≤ mX)
    (U : Submodule ℂ (Lp ℂ 2 μ)) (hU : IsClosed (U : Set (Lp ℂ 2 μ))) : finiteInvariantHull T hm U ≤ U := by
  apply Submodule.topologicalClosure_minimal _ _ hU
  apply Submodule.span_le.mpr
  rintro x ⟨n,e,hx,hsub,_⟩
  exact hsub hx

variable [IsProbabilityMeasure μ] [StandardBorelSpace X] {T : StationaryIntAction X μ}

/-- A conditioned cube kernel takes values in the span of finite invariant
modules inside the next factor. This uses spectral approximation for all L² inputs. -/
theorem conditionedKernel_mem_finiteInvariantHull (d : ℕ) (T : StationaryIntAction X μ)
    (v : UnitObservation (fullCubeCoordinates d T).cube.Space)
    (g : Lp ℂ 2 ((fullCubeCoordinates d T).cube.measure.map (fullCubeCoordinates d T).puncture)) :
    let P := fullCubeCoordinates d T
    let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
    P.complexKernel J g ∈ finiteInvariantHull T (cornerFactor_le d T) (lpMeas ℂ ℂ (cornerFactor (d+1) T) 2 μ) := by
  let P := fullCubeCoordinates d T
  let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
  let K := P.complexKernel J
  let U := lpMeas ℂ ℂ (cornerFactor (d+1) T) 2 μ
  let H := finiteInvariantHull T (cornerFactor_le d T) U
  change K g ∈ H
  have hH := finiteInvariantHull_closed T (cornerFactor_le d T) U
  change K g ∈ (H : Set (Lp ℂ 2 μ))
  rw [← hH.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε / (‖g‖+1)
  have hden : 0 < ‖g‖+1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  let M := kernelCut K (δ^2)
  have ht : 0 < δ^2 := sq_pos_of_pos hδ
  obtain ⟨e,_,he⟩ := P.kernelCut_finitely_generated J ht
  let y := M.starProjection (K g)
  have hy : y ∈ M := M.starProjection_apply_mem _
  have htime (k : ℤ) (x : Lp ℂ 2 μ) (hx : x ∈ M) : pullComplex (T.preserves k) x ∈ M :=
    P.kernelCut_time J (fun k => ae_of_all _ (v.conditioned_invariant P.cube.diagonal k)) _ k hx
  refine ⟨y,?_,?_⟩
  · apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨_,e,?_⟩
    change y ∈ factorSpan _ (range e) ∧ _ ∧ _
    rw [←he]
    exact ⟨hy,P.conditionedKernel_cut_le v ht,htime⟩
  · rw [dist_eq_norm]
    have hb := kernelCut_approximation K ht.le g
    rw [Real.sqrt_sq hδ.le] at hb
    apply lt_of_le_of_lt hb
    calc
      δ * ‖g‖ < δ * (‖g‖+1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε := div_mul_cancel₀ ε hden.ne'

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory

noncomputable section

universe u

/-- The origin projection and the product on the remaining vertices of a Host–Kra cube. -/
structure RootedCube (X : Type u) [MeasurableSpace X] (μ : Measure X) where
  Space : Type u
  [spaceMeasurable : MeasurableSpace Space]
  [standard : StandardBorelSpace Space]
  measure : Measure Space
  [probability : IsProbabilityMeasure measure]
  origin : Space → X
  preserves : MeasurePreserving origin measure μ
  punctured : UnitObservation X → UnitObservation Space

instance RootedCube.spaceMeasurableInstance.{proofLevel1} :
    {X : Type proofLevel1} → [_inst : MeasurableSpace X] → {μ : MeasureTheory.Measure X} → (self : RootedCube X μ) → MeasurableSpace self.Space := @RootedCube.spaceMeasurable
instance RootedCube.standardInstance.{proofLevel1} :
    ∀ {X : Type proofLevel1} [_inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} (self : RootedCube X μ), StandardBorelSpace self.Space := @RootedCube.standard
instance RootedCube.probabilityInstance.{proofLevel1} :
    ∀ {X : Type proofLevel1} [_inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} (self : RootedCube X μ), MeasureTheory.IsProbabilityMeasure self.measure := @RootedCube.probability

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- At each doubling, the left vertex of the origin pair remains the origin. Its right vertex
is transferred to the punctured product. The origin marginal is the original measure. -/
def rootedCube (d : ℕ) {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (T : StationaryIntAction X μ) : RootedCube X μ :=
  match d with
  | 0 => {Space := X, measure := μ, origin := id, preserves := MeasurePreserving.id μ,
          punctured := fun _ => ⟨fun _ => 1,measurable_const,fun _ => by simp⟩}
  | k+1 =>
    let C := rootedCube k T.cubeStep
    {Space := C.Space, measure := C.measure, origin := Prod.fst ∘ C.origin,
     preserves := (show MeasurePreserving Prod.fst _ μ from ⟨measurable_fst,relativeSquare_map_fst μ _⟩).comp C.preserves,
     punctured := fun f => (f.pullback (Prod.snd ∘ C.origin) (measurable_snd.comp C.preserves.measurable)).mul
       (C.punctured f.squareTensor)}

/-- The ordinary cube integral factors at the distinguished vertex in every dimension. -/
theorem cubeMoment_eq_origin_integral (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) :
    cubeMoment d T f = ∫ z, f ((rootedCube d T).origin z) * (rootedCube d T).punctured f z
      ∂(rootedCube d T).measure := by
  induction d generalizing X with
  | zero =>
    change (∫ x, f x ∂μ) = ∫ x, f x * 1 ∂μ
    simp only [mul_one]
  | succ d ih =>
    change cubeMoment d T.cubeStep f.squareTensor = _
    rw [ih]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      let C := rootedCube d T.cubeStep
      change (f (C.origin z).1 * f (C.origin z).2) * C.punctured f.squareTensor z =
        f (C.origin z).1 * (f (C.origin z).2 * C.punctured f.squareTensor z)
      exact mul_assoc ..

/-- The cube dual function is a bounded measurable function on the original space. -/
def cubeDual (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) : UnitObservation X := by
  let C := rootedCube d T
  let : Nonempty C.Space := nonempty_of_isProbabilityMeasure C.measure
  exact (C.punctured f).conditionalOn C.measure C.origin

theorem cubeMoment_eq_integral_cubeDual (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) :
    cubeMoment d T f = ∫ x, f x*cubeDual d T f x ∂μ := by
  rw [cubeMoment_eq_origin_integral]
  let C := rootedCube d T
  let : Nonempty C.Space := nonempty_of_isProbabilityMeasure C.measure
  exact integral_mul_conditionalOn C.measure μ C.origin C.preserves f (C.punctured f)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- The smallest σ-algebra making all integer translates of a family of observables measurable. -/
abbrev translatedObservableField {ι : Type*} (T : StationaryIntAction X μ) (v : ι → UnitObservation X) :
    MeasurableSpace X := ⨆ i, ⨆ k : ℤ, (inferInstance : MeasurableSpace ℝ).comap ((v i).val ∘ T.shift k)

theorem translatedObservableField_le {ι : Type*} (T : StationaryIntAction X μ) (v : ι → UnitObservation X) :
    translatedObservableField T v ≤ mX :=
  iSup_le fun i => iSup_le fun k => ((v i).measurable.comp (T.preserves k).measurable).comap_le

theorem measurable_translatedObservableField {ι : Type*} (T : StationaryIntAction X μ) (v : ι → UnitObservation X) (i : ι) :
    Measurable[translatedObservableField T v] (v i).val := by
  apply Measurable.of_comap_le
  apply le_iSup_of_le i
  apply le_iSup_of_le (0 : ℤ)
  have he : (v i).val ∘ T.shift 0 = (v i).val := funext fun x => by simp only [Function.comp_apply,T.shift_zero]
  rw [he]

theorem shift_measurable_translatedObservableField {ι : Type*} (T : StationaryIntAction X μ)
    (v : ι → UnitObservation X) (a : ℤ) :
    @Measurable X X (translatedObservableField T v) (translatedObservableField T v) (T.shift a) := by
  apply Measurable.of_comap_le
  simp only [translatedObservableField,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
  refine iSup_le fun i => iSup_le fun k => le_iSup_of_le i (le_iSup_of_le (k+a) ?_)
  have he : ((v i).val ∘ T.shift k) ∘ T.shift a = (v i).val ∘ T.shift (k+a) :=
    funext fun x => by simp only [Function.comp_apply,T.shift_add]
  rw [he]

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

/-- The invariant σ-algebra generated by the conditional means of punctured cube products. -/
abbrev cubeDualField (d : ℕ) (T : StationaryIntAction X μ) : MeasurableSpace X :=
  translatedObservableField T (cubeDual d T)

theorem cubeDualField_le (d : ℕ) (T : StationaryIntAction X μ) : cubeDualField d T ≤ mX :=
  translatedObservableField_le T _

def cubeFactorProjection (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) : UnitObservation X :=
  f.conditioned μ (cubeDualField_le d T)

theorem cubeFactorProjection_measurable (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) :
    Measurable[cubeDualField d T] (cubeFactorProjection d T f).val :=
  f.measurable.stronglyMeasurable.integral_condExpKernel.measurable

/-- Conditioning on this explicitly constructed invariant field kills the normalized residual
in the matching Host–Kra power. This conclusion uses no nilsystem representation. -/
theorem cubeFactorProjection_residual (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) :
    realHostKraPower T (d+1) (f.halfDiff (cubeFactorProjection (d+1) T f)) = 0 := by
  let r := f.halfDiff (cubeFactorProjection (d+1) T f)
  change realHostKraPower T (d+1) r = 0
  rw [realHostKraPower_eq_cubeMoment d T r,cubeMoment_eq_integral_cubeDual]
  exact integral_conditioned_halfDiff_mul μ (cubeDualField_le _ T) f (cubeDual _ T r)
    (measurable_translatedObservableField T _ r)

/-- For three signed distinct slopes all three observations may be projected onto the same
constructed field. The discarded part of their correlation has zero integer square mean. -/
theorem threeOrbitCorrelation_cubeFactor (T : StationaryIntAction X μ) (a b c : ℤ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f g h : UnitObservation X) :
    IntegerMeanNull (fun n => threeOrbitCorrelation T a b c f g h n -
      threeOrbitCorrelation T a b c (cubeFactorProjection 3 T f) (cubeFactorProjection 3 T g)
        (cubeFactorProjection 3 T h) n) :=
  threeOrbitCorrelation_replacement T a b c hab hac hbc f g h _ _ _
    (cubeFactorProjection_residual 2 T f) (cubeFactorProjection_residual 2 T g) (cubeFactorProjection_residual 2 T h)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Filter GreenTao

noncomputable section

/-- At any cycle size between the dyadic scale and a fixed multiple of it,
the sieve level stays below the scale and its prime mass grows linearly in the
dyadic exponent. Only the threshold depends on the modulus. -/
theorem eventually_sieve_level (k : ℕ) (hk : 3 ≤ k) (W K : ℕ) (hW : 0 < W) :
    ∀ᶠ t : ℕ in atTop, ∀ N : ℕ, 2^t ≤ N → N ≤ K*2^t →
      gtR k N < 2^t ∧
      ((W.totient : ℝ)/(W:ℝ)) * (Real.log 2 / (2*(gtExpo k:ℝ))) * (t:ℝ) ≤
        selbergG W (gtR k N) := by
  let E : ℝ := gtExpo k
  let ρ := (W.totient : ℝ)/(W : ℝ)
  have hφ : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hE : 2 ≤ E := by
    change (2:ℝ) ≤ (gtExpo k:ℝ)
    have hpow : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast (show 2 ≤ gtExpo k by unfold gtExpo; nlinarith)
  have hEpos : 0 < E := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C,_,hG⟩ := TZPS.sqfHarmonic_approx hW
  have hfac : 0 < ρ * (Real.log 2 / (2*E)) := by positivity
  have hinc := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hfac
  have hpowinc := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  filter_upwards [hinc.eventually (eventually_ge_atTop (C+ρ*Real.log 2)),
    hpowinc.eventually (eventually_gt_atTop K)] with t ht hbig
  intro N hL hU
  have hL1 : 1 ≤ 2^t := Nat.one_le_pow _ _ (by decide)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (hL1.trans hL)
  have hNp : (0:ℝ) < N := by linarith
  have hrpow : 1 ≤ (N:ℝ) ^ (1/E) := Real.one_le_rpow hN (by positivity)
  have hR : 1 ≤ gtR k N := Nat.le_floor (by exact_mod_cast hrpow)
  have hR' : (1:ℝ) ≤ gtR k N := by exact_mod_cast hR
  have hRpos : 0 < (gtR k N : ℝ) := by linarith
  constructor
  · have hsmall : (1:ℝ)/E ≤ 1/2 := by
      exact one_div_le_one_div_of_le (by norm_num) hE
    have hfloor : (gtR k N : ℝ) ≤ Real.sqrt N :=
      (Nat.floor_le (Real.rpow_nonneg (by positivity) (1/E))).trans
        ((Real.rpow_le_rpow_of_exponent_le hN hsmall).trans_eq (Real.sqrt_eq_rpow _).symm)
    have hNN : N < (2^t)^2 := hU.trans_lt (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hbig hL1)
    have hs : Real.sqrt N < ((2^t:ℕ):ℝ) := (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast hNN)
    exact_mod_cast hfloor.trans_lt hs
  · have hupper : (N:ℝ)^(1/E) ≤ 2*(gtR k N:ℝ) := by
      have ht' : (N:ℝ)^(1/E) < (gtR k N:ℝ)+1 := Nat.lt_floor_add_one _
      linarith
    have hG' := (abs_le.mp (hG (gtR k N) hR)).1
    change -C ≤ selbergG W (gtR k N) - ρ * Real.log (gtR k N : ℝ) at hG'
    have hlogR := Real.log_le_log (Real.rpow_pos_of_pos hNp (1/E)) hupper
    rw [Real.log_rpow hNp, Real.log_mul (by norm_num) hRpos.ne'] at hlogR
    have hlogN : (t:ℝ)*Real.log 2 ≤ Real.log (N:ℝ) := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast hL
    have he : (1/E)*((t:ℝ)*Real.log 2) ≤ (1/E)*Real.log N :=
      mul_le_mul_of_nonneg_left hlogN (by positivity)
    have hrl : ρ*((1/E)*((t:ℝ)*Real.log 2) - Real.log 2) ≤ ρ*Real.log (gtR k N : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith only [he,hlogR]) hρ.le
    change ρ * (Real.log 2/(2*E))*(t:ℝ) ≤ selbergG W (gtR k N)
    change C+ρ*Real.log 2 ≤ ρ * (Real.log 2/(2*E))*(t:ℝ) at ht
    rw [show ρ * (Real.log 2/(2*E))*(t:ℝ) = (ρ*((1/E)*((t:ℝ)*Real.log 2)))/2
      by ring] at ht ⊢
    linarith only [ht,hrl,hG']

end

end OddLogChowla

end

section

namespace OddLogChowla

open Filter Finset
open scoped Topology

noncomputable section

def primeClassUpTo (W X : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter (fun n => n.Prime ∧ n ≡ 1 [MOD W])

def primeClassBlock (W t : ℕ) : Finset ℕ :=
  primeClassUpTo W (W*2^(t+1)) \ primeClassUpTo W (W*2^t)

theorem mem_primeClassBlock {W t p : ℕ} :
    p ∈ primeClassBlock W t ↔ W*2^t < p ∧ p ≤ W*2^(t+1) ∧ p.Prime ∧ p ≡ 1 [MOD W] := by
  simp only [primeClassBlock, primeClassUpTo, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hp,hhi⟩,hpr,he⟩,hn⟩
    exact ⟨lt_of_not_ge (fun hlo => hn ⟨⟨hp,hlo⟩,hpr,he⟩),hhi,hpr,he⟩
  · rintro ⟨hlo,hhi,hpr,he⟩
    exact ⟨⟨⟨hpr.pos,hhi⟩,hpr,he⟩, fun hu => hlo.not_ge hu.1.2⟩

theorem primeClassBlock_disjoint (W : ℕ) {s t : ℕ} (hst : s ≠ t) :
    Disjoint (primeClassBlock W s) (primeClassBlock W t) := by
  apply disjoint_left.mpr
  intro p hps hpt
  rw [mem_primeClassBlock] at hps hpt
  rcases lt_or_gt_of_ne hst with hs | ht
  · have he := Nat.mul_le_mul_left W (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
    exact (not_lt_of_ge (hps.2.1.trans he)) hpt.1
  · have he := Nat.mul_le_mul_left W (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
    exact (not_lt_of_ge (hpt.2.1.trans he)) hps.1

private theorem log_two_scale (W : ℕ) (hW : 0 < W) :
    Tendsto (fun t : ℕ => (t : ℝ) / Real.log ((W * 2^t : ℕ) : ℝ))
      atTop (𝓝 (Real.log 2)⁻¹) := by
  have hw : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hl : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Real.log (W : ℝ))
  have h := (hz.add_const (Real.log 2)).inv₀ (by simpa using hl)
  apply (show Tendsto (fun t : ℕ => (Real.log (W : ℝ)/(t : ℝ) + Real.log 2)⁻¹)
    atTop (𝓝 (Real.log 2)⁻¹) by simpa using h).congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul hw (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)),
    Real.log_pow]
  rw [show Real.log (W : ℝ)/(t : ℝ)+Real.log 2 =
    (Real.log (W : ℝ)+(t : ℝ)*Real.log 2)/(t : ℝ) by field_simp, inv_div]

/-- In the fixed reduced class one, the normalized number of primes in each
geometric interval tends to the full prime-number-theorem constant. -/
theorem primeClassBlock_count (W : ℕ) [NeZero W] :
    Tendsto (fun t : ℕ => ((primeClassBlock W t).card : ℝ)*(t : ℝ)/((W*2^t : ℕ) : ℝ))
      atTop (𝓝 (((W.totient : ℝ) * Real.log 2)⁻¹)) := by
  let X (t : ℕ) := W*2^t
  let C (t : ℕ) : ℝ := (primeClassUpTo W (X t)).card
  let c : ℝ := ((W.totient : ℝ) * Real.log 2)⁻¹
  have hW := Nat.pos_of_ne_zero (NeZero.ne W)
  have hx : Tendsto (fun t => (X t : ℝ)) atTop atTop := by
    simp only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop
      (by exact_mod_cast hW)
  have hp := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := W) (a := 1)
    (by simp)).comp hx
  have hC : Tendsto (fun t : ℕ => C t*(t : ℝ)/(X t : ℝ)) atTop (𝓝 c) := by
    have hh := hp.mul (log_two_scale W hW)
    apply (show Tendsto (fun t : ℕ => (C t*Real.log (X t : ℝ)/(X t : ℝ)) *
      ((t : ℝ)/Real.log (X t : ℝ))) atTop (𝓝 c) by
      simpa only [Function.comp_apply, Nat.floor_natCast, C, primeClassUpTo, c, mul_inv_rev,
        mul_comm ((Real.log 2)⁻¹)] using hh).congr'
    filter_upwards [hx.eventually (eventually_gt_atTop 1)] with t ht
    have hlog := (Real.log_pos ht).ne'
    field_simp
  have hsucc : Tendsto (fun t : ℕ => (t : ℝ)/((t : ℝ)+1)) atTop (𝓝 1) := by
    have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    apply (show Tendsto (fun t : ℕ => 1 - 1/((t : ℝ)+1)) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hz).congr
    intro t
    field_simp
    ring
  have hnext := (hC.comp (tendsto_add_atTop_nat 1)).mul (hsucc.const_mul 2)
  have hstep : Tendsto (fun t : ℕ => C (t+1)*(t:ℝ)/(X t : ℝ)) atTop (𝓝 (2*c)) := by
    apply (show Tendsto (fun t : ℕ => C (t+1)*((t+1 : ℕ):ℝ)/(X (t+1):ℝ) *
      (2*((t:ℝ)/((t:ℝ)+1)))) atTop (𝓝 (2*c)) by simpa [mul_comm c] using hnext).congr
    intro t
    simp only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add_one, pow_succ]
    field_simp
  apply (show Tendsto (fun t : ℕ => C (t+1)*(t:ℝ)/(X t : ℝ)-C t*(t:ℝ)/(X t:ℝ))
    atTop (𝓝 c) by simpa only [show 2*c-c = c by ring] using hstep.sub hC).congr
  intro t
  have hin : primeClassUpTo W (X t) ⊆ primeClassUpTo W (X (t+1)) := by
    intro p hp'
    simp only [primeClassUpTo, mem_filter, mem_Ioc] at hp' ⊢
    exact ⟨⟨hp'.1.1, hp'.1.2.trans (Nat.mul_le_mul_left W
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ t)))⟩, hp'.2⟩
  change _ = (((primeClassUpTo W (X (t+1)) \ primeClassUpTo W (X t)).card : ℕ):ℝ)*_ / _
  rw [card_sdiff_of_subset hin, Nat.cast_sub (card_le_card hin)]
  dsimp [C,X]
  ring

private theorem frequently_small_summable {f : ℕ → ℝ} (hf : Summable f)
    {ε : ℝ} (hε : 0 < ε) : ∃ᶠ t : ℕ in atTop, (t : ℝ)*f t ≤ ε := by
  by_contra hn
  have hh := not_frequently.mp hn
  apply Real.not_summable_natCast_inv
  apply (hf.div_const ε).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hh,eventually_ge_atTop 1] with t ht hn'
  have hp : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← one_div]
  exact (div_le_div_iff₀ hp hε).mpr (by simpa [mul_comm] using (lt_of_not_ge ht).le)

/-- Disjoint geometric intervals contain at most the whole summable budget. -/
private theorem summable_block_sum (W : ℕ) {f : ℕ → ℝ} (hf : Summable f) (hn : ∀ n, 0 ≤ f n) :
    Summable (fun t => ∑ p ∈ primeClassBlock W t, f p) := by
  apply summable_of_sum_le (c := ∑' n, f n) (fun t => sum_nonneg fun p _ => hn p)
  intro S
  rw [← sum_biUnion (fun _ _ _ _ hne => primeClassBlock_disjoint W hne)]
  exact hf.sum_le_tsum _ fun n _ => hn n

/-- Removing a set with finite reciprocal mass preserves a positive fraction
of the prime-number-theorem mass on arbitrarily large dyadic intervals. -/
theorem frequently_many_good_primes (W : ℕ) [NeZero W] (B : ℕ → Prop) [DecidablePred B]
    (hb : Summable (fun p : ℕ => if B p then (1 : ℝ)/p else 0)) :
    ∃ᶠ t : ℕ in atTop, (((W.totient : ℝ)*Real.log 2)⁻¹)/4 ≤
      (((primeClassBlock W t).filter (fun p => ¬ B p)).card : ℝ)*(t : ℝ)/((W*2^t : ℕ) : ℝ) := by
  let e (p : ℕ) : ℝ := if B p then 1/(p:ℝ) else 0
  let c := ((W.totient : ℝ)*Real.log 2)⁻¹
  have hW := Nat.pos_of_ne_zero (NeZero.ne W)
  have hφ : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
  have hc : 0 < c := by dsimp [c]; positivity
  have he (p : ℕ) : 0 ≤ e p := by dsimp [e]; split <;> positivity
  have hs := summable_block_sum W (f := e) hb he
  have hr := frequently_small_summable hs (show 0 < c/8 by positivity)
  have htot := (primeClassBlock_count W).eventually_const_le (show c/2 < c by linarith)
  refine (hr.and_eventually htot).mono ?_
  rintro t ⟨ht, hcount⟩
  let S := primeClassBlock W t
  let X : ℕ := W*2^t
  have hX : 0 < (X : ℝ) := by dsimp [X]; positivity
  have hbad : ((S.filter B).card : ℝ) ≤ (2*(X : ℝ)) * (∑ p ∈ S, e p) := by
    calc
      _ = ∑ p ∈ S, (if B p then (1 : ℝ) else 0) := by simp
      _ ≤ ∑ p ∈ S, (2*(X:ℝ)) * e p := by
        refine sum_le_sum fun p hp => ?_
        have hp' := mem_primeClassBlock.mp hp
        have hpos : (0:ℝ) < p := by exact_mod_cast hp'.2.2.1.pos
        by_cases hbp : B p
        · simp only [e,hbp,ite_true,mul_one_div]
          apply (le_div_iff₀ hpos).mpr
          exact_mod_cast (show 1*p ≤ 2*X by simpa [X, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hp'.2.1)
        · simp [e,hbp]
      _ = _ := (mul_sum ..).symm
  have hbn : ((S.filter B).card : ℝ)*(t : ℝ)/(X : ℝ) ≤ c/4 := by
    apply (div_le_iff₀ hX).mpr
    have h₁ := mul_le_mul_of_nonneg_right hbad (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
    have h₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*(X:ℝ) by positivity)
    change (2*(X:ℝ))*((t:ℝ)* ∑ p ∈ S, e p) ≤ _ at h₂
    linarith only [h₁,h₂]
  have hct : ((S.filter B).card : ℝ) + ((S.filter (fun p => ¬ B p)).card : ℝ) = (S.card : ℝ) :=
    by exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (p := B)
  change c/2 ≤ (S.card : ℝ)*(t:ℝ)/(X:ℝ) at hcount
  change c/4 ≤ _*(t:ℝ)/(X:ℝ)
  rw [← hct,add_mul,add_div] at hcount
  linarith only [hcount,hbn]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter

noncomputable section

private def badPrime (F : ℕ → ℝ) (A : Finset ℕ) (ε : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ a ∈ A, ε ≤ |F a + F (p*a)|

private theorem IsCorrelationLimit.badPrime_summable {k : ℕ} {h : Fin (2*k+1) → ℕ}
    {F : ℕ → ℝ} (hF : IsCorrelationLimit h F) (A : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    letI := Classical.propDecidable
    Summable (fun p : ℕ => if badPrime F A ε p then (1:ℝ)/p else 0) := by
  classical
  let e (a : ℕ) (p : Nat.Primes) := ((F a+F ((p:ℕ)*a))^2/(p:ℝ))/ε^2
  have he (a : ℕ) (p : Nat.Primes) : 0 ≤ e a p := by dsimp [e]; positivity
  have hs (S : Finset ℕ) : Summable (fun p => ∑ a ∈ S, e a p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simpa only [sum_insert ha] using ((hF.summable_prime_errors a).div_const (ε^2)).add ih
  let g (n : ℕ) : ℝ := if badPrime F A ε n then 1/(n:ℝ) else 0
  have hp : Summable (fun p : Nat.Primes => g p) := by
    apply (hs A).of_nonneg_of_le (fun p => by dsimp [g]; split <;> positivity)
    intro p
    by_cases hb : badPrime F A ε p
    · obtain ⟨a,ha,ha'⟩ := hb.2
      have hsq := pow_le_pow_left₀ hε.le ha' 2
      rw [sq_abs] at hsq
      change g (p:ℕ) ≤ _
      simp only [g, hb, ite_true]
      refine (show 1/(p:ℝ) ≤ e a p from ?_).trans (single_le_sum (fun i _ => he i p) ha)
      apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
      calc
        _ = ε^2/(p:ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hsq (by positivity)
    · simpa only [g, hb, ite_false] using sum_nonneg (s := A) (fun a _ => he a p)
  have hh := (summable_subtype_iff_indicator (s := {n : ℕ | n.Prime}) (f := g)).mp hp
  apply hh.congr
  intro n
  by_cases hpr : n.Prime
  · exact Set.indicator_of_mem hpr g
  · simp only [show ¬ badPrime F A ε n from fun hn => hpr hn.1, ite_false]
    exact Set.indicator_of_notMem (show n ∉ {j : ℕ | j.Prime} from hpr) g

private theorem discrepancy_prime (F : ℕ → ℝ) (p : Nat.Primes) (Q : Finset Nat.Primes)
    (hQ : 0 < Q.card) (r : ℕ) {ε : ℝ}
    (hgood : ∀ q ∈ Q, |F q+F (r*q)| ≤ ε ∧ |F ((p:ℕ)*q)+F (r*((p:ℕ)*q))| ≤ ε) :
    |dilationDifference F p Q r + dilationDifference F p Q 1| ≤ 2*ε := by
  let e (q : Nat.Primes) := (F q+F (r*q)) - (F ((p:ℕ)*q)+F (r*((p:ℕ)*q)))
  have h (q : Nat.Primes) (hq : q ∈ Q) : |e q| ≤ 2*ε := by
    exact (abs_sub _ _).trans (by linarith only [(hgood q hq).1, (hgood q hq).2])
  have hsum : |∑ q ∈ Q, e q| ≤ (Q.card : ℝ)*(2*ε) := by
    calc
      _ ≤ ∑ q ∈ Q, |e q| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _q ∈ Q, (2*ε) := sum_le_sum h
      _ = _ := by simp
  have hcard : 0 < (Q.card : ℝ) := by exact_mod_cast hQ
  have hid : dilationDifference F p Q r + dilationDifference F p Q 1 = (∑ q ∈ Q, e q)/(Q.card:ℝ) := by
    simp only [dilationDifference, Nat.mul_one, ← add_div, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    dsimp [e]
    rw [Nat.mul_comm (q:ℕ) r, Nat.mul_comm ((p:ℕ)*q) r]
    ring
  rw [hid, abs_div, abs_of_pos hcard]
  exact (div_le_iff₀ hcard).mpr (by rwa [mul_comm])

/-- In the class one, arbitrarily large prime blocks contain a positive
uniform proportion carrying at least a quarter of the target square. -/
theorem IsCorrelationLimit.frequent_prime_square {k : ℕ} {h : Fin (2*k+1) → ℕ}
    {F : ℕ → ℝ} (hF : IsCorrelationLimit h F) (W : ℕ) [NeZero W]
    (p : Nat.Primes) (Q : Finset Nat.Primes) (hQ : 0 < Q.card)
    (hn : dilationDifference F p Q 1 ≠ 0) :
    ∃ᶠ t : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ primeClassBlock W t ∧
      (((W.totient:ℝ)*Real.log 2)⁻¹)/4 ≤ (S.card:ℝ)*(t:ℝ)/((W*2^t : ℕ):ℝ) ∧
      ∀ r ∈ S, (dilationDifference F p Q 1)^2/4 ≤ (dilationDifference F p Q r)^2 := by
  classical
  let D := dilationDifference F p Q
  let ε := |D 1|/4
  let A := Q.image (fun q : Nat.Primes => (q:ℕ)) ∪ Q.image (fun q : Nat.Primes => (p:ℕ)*(q:ℕ))
  have hε : 0 < ε := div_pos (abs_pos.mpr hn) (by norm_num)
  refine (frequently_many_good_primes W (badPrime F A ε) (hF.badPrime_summable A hε)).mono ?_
  intro t ht
  refine ⟨_,filter_subset _ _,ht,?_⟩
  intro r hr
  obtain ⟨hrS,hgood⟩ := mem_filter.mp hr
  have hpr := (mem_primeClassBlock.mp hrS).2.2.1
  have hsmall (a : ℕ) (ha : a ∈ A) : |F a + F (r*a)| ≤ ε :=
    (lt_of_not_ge (fun he => hgood ⟨hpr,a,ha,he⟩)).le
  have happ : |D r+D 1| ≤ 2*ε := discrepancy_prime F p Q hQ r (fun q hq =>
    ⟨hsmall _ (mem_union_left _ (mem_image_of_mem (fun q : Nat.Primes => (q:ℕ)) hq)),
     hsmall _ (mem_union_right _ (mem_image_of_mem (fun q : Nat.Primes => (p:ℕ)*(q:ℕ)) hq))⟩)
  have htri : |D 1| ≤ |D r+D 1| + |D r| := by simpa using abs_sub (D r + D 1) (D r)
  have hhalf : |D 1|/2 ≤ |D r| := by dsimp only [ε] at happ; linarith
  have hs := pow_le_pow_left₀ (by positivity) hhalf 2
  simpa only [div_pow, sq_abs, show (2 : ℝ)^2=4 by norm_num] using hs

end

end OddLogChowla

end
