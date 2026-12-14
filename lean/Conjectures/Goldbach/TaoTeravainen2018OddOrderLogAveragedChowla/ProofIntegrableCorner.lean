import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofKernelEquivariance
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

section

namespace OddLogChowla

open Set MeasureTheory Filter

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def UnitObservation.toL2 (u : UnitObservation X) (μ : Measure X) [IsProbabilityMeasure μ] : Lp ℝ 2 μ :=
  (boundedReal_memLp_two u.measurable.aestronglyMeasurable u.unit).toLp u.val

theorem UnitObservation.coe_toL2 (u : UnitObservation X) (μ : Measure X) [IsProbabilityMeasure μ] :
    (u.toL2 μ : X → ℝ) =ᵐ[μ] u.val := MemLp.coeFn_toLp _

/-- Rectangles detect any integrable signed density, including unbounded densities
and probabilities supported on a proper subset of the product. -/
private theorem ae_zero_of_rectangle_integrals (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (w : X × Y → ℝ) (hw : Integrable w ρ)
    (hrect : ∀ (s : Set X) (t : Set Y), MeasurableSet s → MeasurableSet t → ∫ z in s ×ˢ t, w z ∂ρ = 0) :
    w =ᵐ[ρ] 0 := by
  have huniv : ∫ z, w z ∂ρ = 0 := by simpa only [univ_prod_univ,setIntegral_univ] using hrect univ univ .univ .univ
  apply hw.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro t ht _
  suffices ∀ s : Set (X × Y), MeasurableSet s → ∫ z in s, w z ∂ρ = 0 from this t ht
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic _ hs => obtain ⟨s,hs,t,ht,rfl⟩ := hs; exact hrect s t hs ht
  | compl s hs ih => rw [setIntegral_compl hs hw,huniv,ih,sub_zero]
  | iUnion g hdisj hg ih => rw [integral_iUnion hg hdisj hw.integrableOn]; simp [ih]

/-- Bounded separated functions span a dense subspace for every probability
measure on a product. No product-measure hypothesis enters the argument. -/
theorem separated_tensor_dense (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    Dense (Submodule.span ℝ (range (fun ab : UnitObservation X × UnitObservation Y =>
      (ab.1.tensor ab.2).toL2 ρ)) : Set (Lp ℝ 2 ρ)) := by
  let F (ab : UnitObservation X × UnitObservation Y) := (ab.1.tensor ab.2).toL2 ρ
  let S := Submodule.span ℝ (range F)
  let M := S.topologicalClosure
  have htop : M = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro W hW
    have hi (a : UnitObservation X) (b : UnitObservation Y) : inner ℝ W (F (a,b)) = 0 :=
      M.inner_left_of_mem_orthogonal (S.le_topologicalClosure (Submodule.subset_span ⟨(a,b),rfl⟩)) hW
    have h0 : (W : X × Y → ℝ) =ᵐ[ρ] 0 := by
      apply ae_zero_of_rectangle_integrals ρ _ ((Lp.memLp W).integrable (by norm_num))
      intro s t hs ht
      let a := UnitObservation.indicatorOne s hs
      let b := UnitObservation.indicatorOne t ht
      have h := hi a b
      rw [L2.inner_def] at h
      rw [←integral_indicator (hs.prod ht)]
      refine (integral_congr_ae ?_).trans h
      filter_upwards [(a.tensor b).coe_toL2 ρ] with z hz
      change (F (a,b)) z = a z.1 * b z.2 at hz
      rw [Real.inner_apply,hz]
      by_cases hx : z.1 ∈ s <;> by_cases hy : z.2 ∈ t <;>
        simp [a,b,UnitObservation.indicatorOne,Set.indicator,Set.mem_prod,hx,hy]
    exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 ρ).symm)
  apply dense_iff_closure_eq.mpr
  change (M : Set (Lp ℝ 2 ρ)) = univ
  rw [htop,Submodule.top_coe]

/-- The finite set of tensor generators can be chosen before testing the kernel
against any bounded puncture input. -/
theorem exists_finite_tensor_approx (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (W : Lp ℝ 2 ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (UnitObservation X × UnitObservation Y) →₀ ℝ,
      ‖W-c.sum (fun ab t => t • (ab.1.tensor ab.2).toL2 ρ)‖ < ε := by
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp (separated_tensor_dense ρ W) ε hε
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  exact ⟨c,by simpa only [dist_eq_norm] using hd⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter
open scoped ENNReal

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ρ : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

theorem inner_observations_toL2 (a b : UnitObservation X) :
    inner ℝ (a.toL2 μ) (b.toL2 μ) = observationPairing μ a b := realInner_toLp _ _

theorem toL2_pullback (a : UnitObservation X) {p : Y → X} (hp : MeasurePreserving p ρ μ) :
    Lp.compMeasurePreserving p hp (a.toL2 μ) = (a.pullback p hp.measurable).toL2 ρ :=
  Lp.ext (((Lp.coeFn_compMeasurePreserving _ hp).trans (hp.quasiMeasurePreserving.ae_eq_comp (a.coe_toL2 μ))).trans
    ((a.pullback p hp.measurable).coe_toL2 ρ).symm)

theorem lp_eq_of_observation_tests (U V : Lp ℝ 2 μ)
    (h : ∀ a : UnitObservation X, inner ℝ (a.toL2 μ) U = inner ℝ (a.toL2 μ) V) : U = V := by
  let W := U-V
  have hw : Integrable (W : X → ℝ) μ := (Lp.memLp W).integrable (by norm_num)
  have hz : (W : X → ℝ) =ᵐ[μ] 0 := by
    apply hw.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro s hs _
    let a := UnitObservation.indicatorOne s hs
    have ha : a.toL2 μ = indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℝ) :=
      Lp.ext ((a.coe_toL2 μ).trans indicatorConstLp_coeFn.symm)
    rw [←L2.inner_indicatorConstLp_one (𝕜 := ℝ) hs (measure_ne_top μ s) W,←ha]
    exact (inner_sub_right ..).trans (sub_eq_zero.mpr (h a))
  exact sub_eq_zero.mp (Lp.ext (hz.trans (Lp.coeFn_zero ℝ 2 μ).symm))

/-- The adjoint of pullback is conditional expectation onto the projected space. -/
def factorAdjoint {p : Y → X} (hp : MeasurePreserving p ρ μ) : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) p hp).toContinuousLinearMap.adjoint

theorem factorAdjoint_observation [StandardBorelSpace Y] [Nonempty Y] {p : Y → X} (hp : MeasurePreserving p ρ μ)
    (H : UnitObservation Y) : factorAdjoint hp (H.toL2 ρ) = (H.conditionalOn ρ p).toL2 μ := by
  apply lp_eq_of_observation_tests
  intro a
  rw [factorAdjoint,ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ (Lp.compMeasurePreserving p hp (a.toL2 μ)) (H.toL2 ρ) = _
  rw [toL2_pullback,inner_observations_toL2,inner_observations_toL2]
  exact integral_mul_conditionalOn _ _ _ hp a H

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem factorAdjoint_norm_le {p : Y → X} (hp : MeasurePreserving p ρ μ) (v : Lp ℝ 2 ρ) :
    ‖factorAdjoint hp v‖ ≤ ‖v‖ := by
  let U := (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) p hp).toContinuousLinearMap
  calc
    _ ≤ ‖U.adjoint‖*‖v‖ := U.adjoint.le_opNorm v
    _ ≤ 1*‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = _ := one_mul _

private def UnitObservation.toLinf (u : UnitObservation X) (μ : Measure X) : Lp ℝ ∞ μ :=
  (memLp_top_of_bound u.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x => u.unit x)).toLp u.val

/-- Multiplication by a real unit observation is a contraction on L². -/
def UnitObservation.multL2 (u : UnitObservation X) (μ : Measure X) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (u.toLinf μ)

omit [IsProbabilityMeasure μ] in
theorem UnitObservation.multL2_apply (u : UnitObservation X) (v : Lp ℝ 2 μ) :
    (u.multL2 μ v : X → ℝ) =ᵐ[μ] fun x => u x*v x := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (u.toLinf μ) v
  have hu : (u.toLinf μ : X → ℝ) =ᵐ[μ] u.val := MemLp.coeFn_toLp _
  exact h.trans (hu.mul EventuallyEq.rfl)

omit [IsProbabilityMeasure μ] in
theorem UnitObservation.multL2_norm_le (u : UnitObservation X) (v : Lp ℝ 2 μ) : ‖u.multL2 μ v‖ ≤ ‖v‖ := by
  have he : ∀ᵐ x ∂μ, ‖u.multL2 μ v x‖ ≤ 1*‖v x‖ := by
    filter_upwards [u.multL2_apply v] with x hx
    rw [hx,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (u.unit x) (abs_nonneg _)
  simpa only [one_mul] using Lp.norm_le_mul_norm_of_ae_le_mul he

theorem UnitObservation.multL2_observation (u v : UnitObservation X) :
    u.multL2 μ (v.toL2 μ) = (u.mul v).toL2 μ := by
  apply Lp.ext
  exact ((u.multL2_apply _).trans (EventuallyEq.rfl.mul (v.coe_toL2 μ))).trans ((u.mul v).coe_toL2 μ).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter

noncomputable section

universe u

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : StationaryIntAction X μ}

theorem UnitObservation.toL2_congr {a b : UnitObservation X} (h : a.val =ᵐ[μ] b.val) :
    a.toL2 μ = b.toL2 μ := Lp.ext (((a.coe_toL2 μ).trans h).trans (b.coe_toL2 μ).symm)

/-- With bounded input fixed, the relative kernel construction is a contraction
in its weight, including for singular origin–puncture joinings. -/
def CubeCoordinates.weightOperator (P : CubeCoordinates T) (g : UnitObservation P.Other) :
    Lp ℝ 2 P.cube.measure →L[ℝ] Lp ℝ 2 μ :=
  (factorAdjoint P.cube.preserves).comp ((g.pullback P.puncture P.measurable).multL2 P.cube.measure)

omit [IsProbabilityMeasure μ] in
theorem CubeCoordinates.weightOperator_norm_le (P : CubeCoordinates T) (g : UnitObservation P.Other)
    (W : Lp ℝ 2 P.cube.measure) : ‖P.weightOperator g W‖ ≤ ‖W‖ :=
  (factorAdjoint_norm_le P.cube.preserves _).trans ((g.pullback P.puncture P.measurable).multL2_norm_le W)

theorem CubeCoordinates.weightOperator_observation (P : CubeCoordinates T) (g : UnitObservation P.Other) (J : UnitObservation P.cube.Space) :
    P.weightOperator g (J.toL2 P.cube.measure) = (P.crossKernel J g).toL2 μ := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  let b := g.pullback P.puncture P.measurable
  change factorAdjoint P.cube.preserves (b.multL2 P.cube.measure (J.toL2 P.cube.measure)) = _
  rw [b.multL2_observation,factorAdjoint_observation]
  have he : b.mul J = J.mul b := UnitObservation.ext fun z => mul_comm (b z) (J z)
  rw [he]
  rfl

variable [StandardBorelSpace X]

/-- A single finite list of origin generators approximates the kernel outputs
simultaneously for all bounded puncture inputs. Only the recoverable coefficients
vary with the input. -/
theorem cubeKernel_uniform_module_approx (d : ℕ) (T : StationaryIntAction X μ)
    (J : UnitObservation (fullCubeCoordinates d T).cube.Space) {ε : ℝ} (hε : 0 < ε) :
    let P := fullCubeCoordinates d T
    ∃ c : (UnitObservation X × UnitObservation P.Other) →₀ ℝ, ∀ g : UnitObservation P.Other,
      ‖(P.crossKernel J g).toL2 μ - c.sum (fun ab t => t • (ab.1.mul (P.originDual (ab.2.mul g))).toL2 μ)‖ < ε := by
  let P := fullCubeCoordinates d T
  let e := fullCubeSplit d T
  let ν := P.cube.measure.map e
  have he : MeasurePreserving e P.cube.measure ν := ⟨e.measurable,rfl⟩
  let W := J.pullback e.symm e.symm.measurable
  obtain ⟨c,hc⟩ := exists_finite_tensor_approx ν (W.toL2 ν) hε
  refine ⟨c,fun g => ?_⟩
  let B := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) e he
  let K := (P.weightOperator g).comp B.toContinuousLinearMap
  have hK (v : Lp ℝ 2 ν) : ‖K v‖ ≤ ‖v‖ := (P.weightOperator_norm_le g (B v)).trans_eq (B.norm_map v)
  have hW : K (W.toL2 ν) = (P.crossKernel J g).toL2 μ := by
    change P.weightOperator g (Lp.compMeasurePreserving e he (W.toL2 ν)) = _
    rw [toL2_pullback]
    have hW : W.pullback e he.measurable = J := UnitObservation.ext fun z => congrArg J.val (e.symm_apply_apply z)
    rw [hW,P.weightOperator_observation]
  have hsep (a : UnitObservation X) (b : UnitObservation P.Other) :
      K ((a.tensor b).toL2 ν) = (a.mul (P.originDual (b.mul g))).toL2 μ := by
    change P.weightOperator g (Lp.compMeasurePreserving e he ((a.tensor b).toL2 ν)) = _
    rw [toL2_pullback,P.weightOperator_observation]
    have hpair : (a.tensor b).pullback e he.measurable =
        (a.pullback P.cube.origin P.cube.preserves.measurable).mul (b.pullback P.puncture P.measurable) := by
      apply UnitObservation.ext
      intro z
      exact congrArg (a.tensor b).val (fullCubeSplit_apply d T z)
    rw [hpair]
    exact UnitObservation.toL2_congr (P.crossKernel_separated a b g)
  have h := (hK _).trans_lt hc
  rw [map_sub,hW] at h
  simpa only [Finsupp.sum,map_sum,map_smul,hsep] using h

/-- All signed translates share the same finite generators. The coefficients are
bounded functions on the canonical lower factor; the error is global L². -/
theorem invariantKernel_orbit_module_approx (d : ℕ) (T : StationaryIntAction X μ)
    (J : UnitObservation (fullCubeCoordinates d T).cube.Space)
    (hJ : ∀ k : ℤ, J.val ∘ (fullCubeCoordinates d T).cube.diagonal.shift k =ᵐ[(fullCubeCoordinates d T).cube.measure] J.val)
    (g : UnitObservation (fullCubeCoordinates d T).Other) {ε : ℝ} (hε : 0 < ε) :
    let P := fullCubeCoordinates d T
    ∃ c : (UnitObservation X × UnitObservation P.Other) →₀ ℝ, ∀ k : ℤ,
      ∃ v : UnitObservation X × UnitObservation P.Other → UnitObservation X,
        (∀ ab, Measurable[cornerFactor d T] (v ab).val) ∧
        ‖((P.crossKernel J g).pullback (T.shift k) (T.preserves k).measurable).toL2 μ -
          c.sum (fun ab t => t • (ab.1.mul (v ab)).toL2 μ)‖ < ε := by
  let P := fullCubeCoordinates d T
  obtain ⟨c,hc⟩ := cubeKernel_uniform_module_approx d T J hε
  refine ⟨c,fun k => ?_⟩
  let gk := g.pullback (P.diagonal k) (P.diagonal_measurable k)
  refine ⟨fun ab => P.originDual (ab.2.mul gk),fun ab => P.originDual_measurable _,?_⟩
  have he : (P.crossKernel J gk).toL2 μ = ((P.crossKernel J g).pullback (T.shift k) (T.preserves k).measurable).toL2 μ :=
    UnitObservation.toL2_congr (P.crossKernel_intertwines J g k (hJ k))
  rw [←he]
  exact hc gk

end

end OddLogChowla

end

section

namespace OddLogChowla

open scoped InnerProductSpace
open ContinuousLinearMap

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The shifted positive operator on the target of a relative kernel. -/
def kernelShift (K : E →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  K.comp K.adjoint - (t : ℂ) • 1

theorem kernelShift_selfAdjoint (K : E →L[ℂ] H) (t : ℝ) : IsSelfAdjoint (kernelShift K t) := by
  apply (K.isPositive_self_comp_adjoint.isSelfAdjoint).sub
  simp [IsSelfAdjoint]

/-- The strict spectral cut at t, defined without a Borel calculus. -/
def kernelCut (K : E →L[ℂ] H) (t : ℝ) : Submodule ℂ H :=
  ((kernelShift K t)⁺).range.topologicalClosure

instance (K : E →L[ℂ] H) (t : ℝ) : CompleteSpace (kernelCut K t) :=
  inferInstanceAs (CompleteSpace ((kernelShift K t)⁺).range.topologicalClosure)

theorem kernelCut_invariant (K : E →L[ℂ] H) (t : ℝ) (U : H →L[ℂ] H)
    (hU : Commute (K.comp K.adjoint) U) {x : H} (hx : x ∈ kernelCut K t) :
    U x ∈ kernelCut K t := by
  let A := kernelShift K t
  have hc : Commute A U := hU.sub_left ((Commute.one_left U).smul_left (t : ℂ))
  have hp : Commute A⁺ U := hc.cfcₙ_real (·⁺)
  have hmap : A⁺.range ∈ Module.End.invtSubmodule U.toLinearMap := by
    rintro _ ⟨v,rfl⟩
    exact ⟨U v, DFunLike.congr_fun hp.eq v⟩
  exact (Submodule.topologicalClosure_mem_invtSubmodule (f := U) hmap) hx

private theorem kernelShift_form (K : E →L[ℂ] H) (t : ℝ) (x : H) :
    (inner ℂ (kernelShift K t x) x).re = ‖K.adjoint x‖^2 - t*‖x‖^2 := by
  change (inner ℂ (K (K.adjoint x) - (t : ℂ) • x) x).re = _
  rw [inner_sub_left, ← K.adjoint_inner_right, inner_smul_left, Complex.sub_re]
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

/-- On the cut, positivity of the positive part gives a lower energy bound. -/
theorem kernelCut_coercive (K : E →L[ℂ] H) (t : ℝ) {x : H} (hx : x ∈ kernelCut K t) :
    t * ‖x‖^2 ≤ ‖K.adjoint x‖^2 := by
  let A := kernelShift K t
  have hsub : A⁺.range.topologicalClosure ≤ A⁻.ker := by
    apply Submodule.topologicalClosure_minimal _ _ A⁻.isClosed_ker
    rintro _ ⟨v,rfl⟩
    exact DFunLike.congr_fun (CFC.negPart_mul_posPart A) v
  have hn : A⁻ x = 0 := hsub hx
  have hP := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg A)).re_inner_nonneg_left x
  rw [← sub_nonneg, ← kernelShift_form]
  change 0 ≤ (inner ℂ (A x) x).re
  have he := DFunLike.congr_fun (CFC.posPart_sub_negPart A (kernelShift_selfAdjoint K t)) x
  change A⁺ x - A⁻ x = A x at he
  rw [hn,sub_zero] at he
  change 0 ≤ (inner ℂ (A⁺ x) x).re at hP
  rwa [← he]

/-- On the orthogonal complement, the energy obeys the reverse bound. -/
theorem kernelCut_complement (K : E →L[ℂ] H) (t : ℝ) {x : H} (hx : x ∈ (kernelCut K t)ᗮ) :
    ‖K.adjoint x‖^2 ≤ t * ‖x‖^2 := by
  let A := kernelShift K t
  have h := Submodule.orthogonal_le A⁺.range.le_topologicalClosure hx
  rw [A⁺.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint,
    (CFC.posPart_nonneg A).isSelfAdjoint.star_eq] at h
  have hp : A⁺ x = 0 := h
  have hn := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg A)).re_inner_nonneg_left x
  rw [← sub_nonpos, ← kernelShift_form]
  change (inner ℂ (A x) x).re ≤ 0
  have he := DFunLike.congr_fun (CFC.posPart_sub_negPart A (kernelShift_selfAdjoint K t)) x
  change A⁺ x - A⁻ x = A x at he
  rw [hp,zero_sub] at he
  change 0 ≤ (inner ℂ (A⁻ x) x).re at hn
  rwa [← he,inner_neg_left,Complex.neg_re,neg_nonpos]

/-- The orthogonal projection of each output to the strict cut has error at most
`sqrt t * ‖g‖`. The estimate is uniform in the input and the operator. -/
theorem kernelCut_approximation (K : E →L[ℂ] H) {t : ℝ} (ht : 0 ≤ t) (g : E) :
    ‖K g - (kernelCut K t).starProjection (K g)‖ ≤ Real.sqrt t * ‖g‖ := by
  let M := kernelCut K t
  let r := K g - M.starProjection (K g)
  have hr : r ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have horth : inner ℂ (M.starProjection (K g)) r = 0 :=
    hr _ (M.orthogonalProjectionOnto (K g)).property
  have hg : (inner ℂ (K g) r).re = ‖r‖^2 := by
    have he : K g = r + M.starProjection (K g) := (sub_add_cancel ..).symm
    conv_lhs => rw [he, inner_add_left, horth, add_zero, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hK : ‖K.adjoint r‖ ≤ Real.sqrt t * ‖r‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt ht]
    exact kernelCut_complement K t hr
  have hineq : ‖r‖^2 ≤ ‖g‖ * (Real.sqrt t * ‖r‖) := calc
    ‖r‖^2 = (inner ℂ g (K.adjoint r)).re := by rw [K.adjoint_inner_right,hg]
    _ ≤ ‖inner ℂ g (K.adjoint r)‖ := Complex.re_le_norm _
    _ ≤ ‖g‖*‖K.adjoint r‖ := norm_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (norm_nonneg _)
  change ‖r‖ ≤ _
  by_cases h : ‖r‖ = 0
  · rw [h]; positivity
  · exact le_of_not_gt fun hs => by nlinarith [mul_pos (sub_pos.mpr hs) (lt_of_le_of_ne (norm_nonneg r) (Ne.symm h))]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ρ : Measure Y}

def UnitObservation.toComplexL2 (u : UnitObservation X) (μ : Measure X) [IsProbabilityMeasure μ] : Lp ℂ 2 μ :=
  Complex.ofRealCLM.compLp (u.toL2 μ)

theorem UnitObservation.coe_toComplexL2 (u : UnitObservation X) (μ : Measure X) [IsProbabilityMeasure μ] :
    (u.toComplexL2 μ : X → ℂ) =ᵐ[μ] fun x => (u x : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (u.toL2 μ),u.coe_toL2 μ] with x hx hu
  exact hx.trans (congrArg Complex.ofReal hu)

def pullComplex {p : Y → X} (hp : MeasurePreserving p ρ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ρ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) p hp).toContinuousLinearMap

theorem pullComplex_apply {p : Y → X} (hp : MeasurePreserving p ρ μ) (g : Lp ℂ 2 μ) :
    (pullComplex hp g : Y → ℂ) =ᵐ[ρ] g ∘ p := Lp.coeFn_compMeasurePreserving g hp

private def UnitObservation.complexLinf (u : UnitObservation X) (μ : Measure X) : Lp ℂ ∞ μ :=
  ((memLp_top_of_bound u.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x => u.unit x)).ofReal (K := ℂ)).toLp _

def UnitObservation.complexMult (u : UnitObservation X) (μ : Measure X) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 (u.complexLinf μ)

theorem UnitObservation.complexMult_apply (u : UnitObservation X) (v : Lp ℂ 2 μ) :
    (u.complexMult μ v : X → ℂ) =ᵐ[μ] fun x => (u x : ℂ)*v x := by
  have hw : (u.complexLinf μ : X → ℂ) =ᵐ[μ] fun x => (u x : ℂ) := MemLp.coeFn_toLp _
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (u.complexLinf μ) v).trans (hw.mul EventuallyEq.rfl)

theorem UnitObservation.complexMult_selfAdjoint (u : UnitObservation X) (μ : Measure X) :
    IsSelfAdjoint (u.complexMult μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change inner ℂ (u.complexMult μ f) g = inner ℂ f (u.complexMult μ g)
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [u.complexMult_apply f,u.complexMult_apply g] with x hf hg
  simp only [hf,hg,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

theorem pullComplex_observation {p : Y → X} (hp : MeasurePreserving p ρ μ) (u : UnitObservation X) :
    pullComplex hp (u.toComplexL2 μ) = (u.pullback p hp.measurable).toComplexL2 ρ := by
  apply Lp.ext
  exact ((pullComplex_apply hp _).trans (hp.quasiMeasurePreserving.ae_eq_comp (u.coe_toComplexL2 μ))).trans
    ((u.pullback p hp.measurable).coe_toComplexL2 ρ).symm

theorem UnitObservation.complexMult_observation (u v : UnitObservation X) :
    u.complexMult μ (v.toComplexL2 μ) = (u.mul v).toComplexL2 μ := by
  apply Lp.ext
  filter_upwards [u.complexMult_apply (v.toComplexL2 μ),v.coe_toComplexL2 μ,(u.mul v).coe_toComplexL2 μ] with x hx hv hprod
  rw [hx,hv,hprod]
  exact (Complex.ofReal_mul _ _).symm

theorem inner_complex_observations (a b : UnitObservation X) :
    inner ℂ (a.toComplexL2 μ) (b.toComplexL2 μ) = (observationPairing μ a b : ℂ) := by
  rw [L2.inner_def,observationPairing,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [a.coe_toComplexL2 μ,b.coe_toComplexL2 μ] with x hx hy
  simp [hx,hy,mul_comm]

theorem complex_eq_of_observation_tests (U V : Lp ℂ 2 μ)
    (h : ∀ a : UnitObservation X, inner ℂ (a.toComplexL2 μ) U = inner ℂ (a.toComplexL2 μ) V) : U = V := by
  let W := U-V
  have hw : Integrable (W : X → ℂ) μ := (Lp.memLp W).integrable (by norm_num)
  have hz : (W : X → ℂ) =ᵐ[μ] 0 := by
    apply hw.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro s hs _
    let a := UnitObservation.indicatorOne s hs
    have ha : a.toComplexL2 μ = indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℂ) := by
      apply Lp.ext
      filter_upwards [a.coe_toComplexL2 μ,@indicatorConstLp_coeFn X _ _ 2 μ _ s hs (measure_ne_top μ s) (1:ℂ)] with x h₁ h₂
      rw [h₁,h₂]
      by_cases hxs : x ∈ s <;> simp [a,UnitObservation.indicatorOne,hxs]
    rw [←L2.inner_indicatorConstLp_one (𝕜 := ℂ) hs (measure_ne_top μ s) W,←ha]
    exact (inner_sub_right ..).trans (sub_eq_zero.mpr (h a))
  exact sub_eq_zero.mp (Lp.ext (hz.trans (Lp.coeFn_zero ℂ 2 μ).symm))

theorem complexAdjoint_observation [StandardBorelSpace Y] [Nonempty Y]
    {p : Y → X} (hp : MeasurePreserving p ρ μ) (u : UnitObservation Y) :
    (pullComplex hp).adjoint (u.toComplexL2 ρ) = (u.conditionalOn ρ p).toComplexL2 μ := by
  apply complex_eq_of_observation_tests
  intro a
  rw [ContinuousLinearMap.adjoint_inner_right,pullComplex_observation,inner_complex_observations,inner_complex_observations]
  exact congrArg Complex.ofReal (integral_mul_conditionalOn _ _ _ hp a u)

variable {T : StationaryIntAction X μ}

/-- The actual weighted puncture-to-origin operator on complex L². -/
def CubeCoordinates.complexKernel (P : CubeCoordinates T) (J : UnitObservation P.cube.Space) :
    Lp ℂ 2 (P.cube.measure.map P.puncture) →L[ℂ] Lp ℂ 2 μ :=
  let hp : MeasurePreserving P.puncture P.cube.measure (P.cube.measure.map P.puncture) := ⟨P.measurable,rfl⟩
  (pullComplex P.cube.preserves).adjoint.comp ((J.complexMult P.cube.measure).comp (pullComplex hp))

theorem CubeCoordinates.complexKernel_observation (P : CubeCoordinates T) (J : UnitObservation P.cube.Space)
    (g : UnitObservation P.Other) :
    P.complexKernel J (g.toComplexL2 (P.cube.measure.map P.puncture)) = (P.crossKernel J g).toComplexL2 μ := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  unfold CubeCoordinates.complexKernel
  simp only [ContinuousLinearMap.comp_apply,pullComplex_observation,UnitObservation.complexMult_observation,
    complexAdjoint_observation,CubeCoordinates.crossKernel]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ρ : Measure Y} {ν : Measure Z}

theorem pullComplex_comp {p : Y → X} {q : Z → Y} (hp : MeasurePreserving p ρ μ)
    (hq : MeasurePreserving q ν ρ) :
    (pullComplex hq).comp (pullComplex hp) = pullComplex (hp.comp hq) :=
  ContinuousLinearMap.ext fun f => (Lp.compMeasurePreserving_comp_apply f hp hq).symm

theorem pullComplex_square {p : Y → X} {a : Y → Y} {b : X → X}
    (hp : MeasurePreserving p ρ μ) (ha : MeasurePreserving a ρ ρ) (hb : MeasurePreserving b μ μ)
    (hs : Function.Semiconj p a b) :
    (pullComplex ha).comp (pullComplex hp) = (pullComplex hp).comp (pullComplex hb) := by
  rw [pullComplex_comp,pullComplex_comp]
  congr 1
  exact hs.comp_eq

theorem pullComplex_adjoint_self {p : Y → X} (hp : MeasurePreserving p ρ μ) :
    (pullComplex hp).adjoint.comp (pullComplex hp) = 1 :=
  ((pullComplex hp).norm_map_iff_adjoint_comp_self).mp fun x =>
    Lp.norm_compMeasurePreserving x hp

theorem StationaryIntAction.pullComplex_adjoint (T : StationaryIntAction X μ) (k : ℤ) :
    (pullComplex (T.preserves k)).adjoint = pullComplex (T.preserves (-k)) := by
  let U := pullComplex (T.preserves k)
  let V := pullComplex (T.preserves (-k))
  have hi : U.comp V = 1 := by
    rw [show U.comp V = _ from pullComplex_comp (T.preserves (-k)) (T.preserves k)]
    have hc : T.shift (-k) ∘ T.shift k = id := funext fun x => by
      simp [←T.shift_add,T.shift_zero]
    apply ContinuousLinearMap.ext
    intro f
    change Lp.compMeasurePreserving _ _ f = _
    simp only [hc,Lp.compMeasurePreserving_id_apply,one_apply_eq_self]
  change U.adjoint = V
  calc
    _ = U.adjoint.comp (U.comp V) := by rw [hi]; rfl
    _ = V := by rw [←comp_assoc,pullComplex_adjoint_self]; rfl

theorem pullComplex_mult {p : Y → X} (hp : MeasurePreserving p ρ μ)
    (a : UnitObservation X) (b : UnitObservation Y) (hab : a.val ∘ p =ᵐ[ρ] b.val) :
    (pullComplex hp).comp (a.complexMult μ) = (b.complexMult ρ).comp (pullComplex hp) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  have hm := hp.quasiMeasurePreserving.ae_eq_comp (a.complexMult_apply v)
  filter_upwards [pullComplex_apply hp (a.complexMult μ v),hm,b.complexMult_apply (pullComplex hp v),
    pullComplex_apply hp v,hab] with z h₁ h₂ h₃ h₄ h₅
  exact h₁.trans (h₂.trans ((congrArg₂ (· * ·) (congrArg Complex.ofReal h₅) h₄.symm).trans h₃.symm))

variable {T : StationaryIntAction X μ}

theorem CubeCoordinates.punctureMP (P : CubeCoordinates T) :
    MeasurePreserving P.puncture P.cube.measure (P.cube.measure.map P.puncture) := ⟨P.measurable,rfl⟩

theorem CubeCoordinates.diagonalMP (P : CubeCoordinates T) (k : ℤ) :
    MeasurePreserving (P.diagonal k) (P.cube.measure.map P.puncture) (P.cube.measure.map P.puncture) :=
  P.punctureMP.of_semiconj (P.cube.diagonal.preserves k) (P.diagonal_comm k) (P.diagonal_measurable k)

theorem CubeCoordinates.puncturePull_adjoint (P : CubeCoordinates T) (k : ℤ) :
    (pullComplex (P.diagonalMP k)).adjoint = pullComplex (P.diagonalMP (-k)) := by
  let B := pullComplex P.punctureMP
  let D (j : ℤ) := pullComplex (P.cube.diagonal.preserves j)
  have hcomp (j : ℤ) : B.adjoint.comp ((D j).comp B) = pullComplex (P.diagonalMP j) := by
    change B.adjoint.comp ((pullComplex (P.cube.diagonal.preserves j)).comp (pullComplex P.punctureMP)) = _
    rw [pullComplex_square P.punctureMP _ (P.diagonalMP j) (P.diagonal_comm j),←comp_assoc,pullComplex_adjoint_self]
    rfl
  rw [←hcomp k,adjoint_comp,adjoint_comp,adjoint_adjoint]
  change (B.adjoint.comp (pullComplex (P.cube.diagonal.preserves k)).adjoint).comp B = _
  rw [P.cube.diagonal.pullComplex_adjoint,comp_assoc]
  exact hcomp (-k)

/-- The complex kernel intertwines all signed Koopman maps, including on unbounded L² inputs. -/
theorem CubeCoordinates.complexKernel_time (P : CubeCoordinates T) (J : UnitObservation P.cube.Space)
    (k : ℤ) (hJ : J.val ∘ P.cube.diagonal.shift k =ᵐ[P.cube.measure] J.val) :
    (pullComplex (T.preserves k)).comp (P.complexKernel J) =
      (P.complexKernel J).comp (pullComplex (P.diagonalMP k)) := by
  let O := pullComplex P.cube.preserves
  let B := pullComplex P.punctureMP
  let S := pullComplex (P.cube.diagonal.preserves k)
  let U := pullComplex (T.preserves k)
  let V := pullComplex (P.diagonalMP k)
  let F := J.complexMult P.cube.measure
  have hO : U.comp O.adjoint = O.adjoint.comp S := by
    have hm := pullComplex_square P.cube.preserves (P.cube.diagonal.preserves (-k)) (T.preserves (-k)) (P.origin_comm (-k))
    simpa only [adjoint_comp,T.pullComplex_adjoint,P.cube.diagonal.pullComplex_adjoint,neg_neg] using
      (congrArg ContinuousLinearMap.adjoint hm).symm
  have hM : S.comp F = F.comp S := pullComplex_mult _ J J hJ
  have hB : S.comp B = B.comp V := pullComplex_square P.punctureMP _ _ (P.diagonal_comm k)
  apply ContinuousLinearMap.ext
  intro g
  change U (O.adjoint (F (B g))) = O.adjoint (F (B (V g)))
  calc
    _ = O.adjoint (S (F (B g))) := DFunLike.congr_fun hO _
    _ = O.adjoint (F (S (B g))) := congrArg O.adjoint (DFunLike.congr_fun hM _)
    _ = _ := congrArg (fun v => O.adjoint (F v)) (DFunLike.congr_fun hB g)

/-- The cut of the genuine cube kernel is invariant at every signed time. -/
theorem CubeCoordinates.kernelCut_time (P : CubeCoordinates T) (J : UnitObservation P.cube.Space)
    (hJ : ∀ k : ℤ, J.val ∘ P.cube.diagonal.shift k =ᵐ[P.cube.measure] J.val)
    (t : ℝ) (k : ℤ) {x : Lp ℂ 2 μ} (hx : x ∈ kernelCut (P.complexKernel J) t) :
    pullComplex (T.preserves k) x ∈ kernelCut (P.complexKernel J) t := by
  let K := P.complexKernel J
  let U := pullComplex (T.preserves k)
  let V := pullComplex (P.diagonalMP k)
  have hK : U.comp K = K.comp V := P.complexKernel_time J k (hJ k)
  have hstar : K.adjoint.comp U = V.comp K.adjoint := by
    simpa only [adjoint_comp,T.pullComplex_adjoint,P.puncturePull_adjoint,neg_neg] using
      congrArg ContinuousLinearMap.adjoint (P.complexKernel_time J (-k) (hJ (-k)))
  apply kernelCut_invariant K t U _ hx
  apply ContinuousLinearMap.ext
  intro v
  change K (K.adjoint (U v)) = U (K (K.adjoint v))
  calc
    _ = K (V (K.adjoint v)) := congrArg K (DFunLike.congr_fun hstar v)
    _ = _ := (DFunLike.congr_fun hK _).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter ContinuousLinearMap

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {T : StationaryIntAction X μ} (P : CubeCoordinates T)

/-- Multiplication by a common real factor commutes across the weighted kernel. -/
theorem CubeCoordinates.complexKernel_factor (J : UnitObservation P.cube.Space)
    (a : UnitObservation X) (b : UnitObservation P.Other)
    (hab : a.val ∘ P.cube.origin =ᵐ[P.cube.measure] b.val ∘ P.puncture) :
    (a.complexMult μ).comp (P.complexKernel J) =
      (P.complexKernel J).comp (b.complexMult (P.cube.measure.map P.puncture)) := by
  let O := pullComplex P.cube.preserves
  let B := pullComplex P.punctureMP
  let S := (a.pullback P.cube.origin P.cube.preserves.measurable).complexMult P.cube.measure
  let U := a.complexMult μ
  let V := b.complexMult (P.cube.measure.map P.puncture)
  let F := J.complexMult P.cube.measure
  have ho := pullComplex_mult P.cube.preserves a (a.pullback P.cube.origin P.cube.preserves.measurable) EventuallyEq.rfl
  have ho' : U.comp O.adjoint = O.adjoint.comp S := by
    simpa only [adjoint_comp,←star_eq_adjoint,(a.complexMult_selfAdjoint μ).star_eq,
      ((a.pullback P.cube.origin P.cube.preserves.measurable).complexMult_selfAdjoint _).star_eq] using
      congrArg ContinuousLinearMap.adjoint ho
  have hb : S.comp B = B.comp V := (pullComplex_mult P.punctureMP b _ hab.symm).symm
  have hm (v : Lp ℂ 2 P.cube.measure) : S (F v) = F (S v) := by
    let c := a.pullback P.cube.origin P.cube.preserves.measurable
    apply Lp.ext
    filter_upwards [c.complexMult_apply (F v),J.complexMult_apply (S v),
      c.complexMult_apply v,J.complexMult_apply v] with z hc hj hc' hj'
    exact hc.trans ((congrArg (fun d => (c z : ℂ)*d) hj').trans
      ((mul_left_comm ..).trans ((congrArg (fun d => (J z : ℂ)*d) hc'.symm).trans hj.symm)))
  apply ContinuousLinearMap.ext
  intro g
  change U (O.adjoint (F (B g))) = O.adjoint (F (B (V g)))
  calc
    _ = O.adjoint (S (F (B g))) := DFunLike.congr_fun ho' _
    _ = O.adjoint (F (S (B g))) := congrArg O.adjoint (hm _)
    _ = _ := congrArg (fun v => O.adjoint (F v)) (DFunLike.congr_fun hb g)

/-- Every recoverable indicator preserves the spectral cut, so its elements can
be localized to arbitrary measurable pieces of the lower factor. -/
theorem CubeCoordinates.kernelCut_indicator (J : UnitObservation P.cube.Space)
    {s : Set X} (hs : MeasurableSet[recoverableField P.cube.measure P.cube.origin P.puncture] s)
    (t : ℝ) {x : Lp ℂ 2 μ} (hx : x ∈ kernelCut (P.complexKernel J) t) :
    (UnitObservation.indicatorOne s hs.1).complexMult μ x ∈ kernelCut (P.complexKernel J) t := by
  obtain ⟨s',hs',he⟩ := hs.2
  let a := UnitObservation.indicatorOne s hs.1
  let b := UnitObservation.indicatorOne s' hs'
  let K := P.complexKernel J
  let U := a.complexMult μ
  let V := b.complexMult (P.cube.measure.map P.puncture)
  have hab : a.val ∘ P.cube.origin =ᵐ[P.cube.measure] b.val ∘ P.puncture := by
    filter_upwards [he] with z hz
    change (P.cube.origin z ∈ s) ↔ (P.puncture z ∈ s') at hz
    by_cases h : P.cube.origin z ∈ s
    · simp [a,b,UnitObservation.indicatorOne,h,hz.mp h]
    · simp [a,b,UnitObservation.indicatorOne,h,show P.puncture z ∉ s' from fun h' => h (hz.mpr h')]
  have hK : U.comp K = K.comp V := P.complexKernel_factor J a b hab
  have hU : U.adjoint = U := (a.complexMult_selfAdjoint μ).star_eq
  have hV : V.adjoint = V := (b.complexMult_selfAdjoint _).star_eq
  have hstar : K.adjoint.comp U = V.comp K.adjoint := by
    simpa only [adjoint_comp,hU,hV] using congrArg ContinuousLinearMap.adjoint hK
  apply kernelCut_invariant K t U _ hx
  apply ContinuousLinearMap.ext
  intro v
  change K (K.adjoint (U v)) = U (K (K.adjoint v))
  calc
    _ = K (V (K.adjoint v)) := congrArg K (DFunLike.congr_fun hstar v)
    _ = _ := (DFunLike.congr_fun hK _).symm

/-- A single closed, shift-invariant and localizable subspace approximates all
signed translates of a kernel output at the prescribed spectral accuracy. -/
theorem CubeCoordinates.cut_approximates_orbit (J : UnitObservation P.cube.Space)
    (hJ : ∀ k : ℤ, J.val ∘ P.cube.diagonal.shift k =ᵐ[P.cube.measure] J.val)
    {t : ℝ} (ht : 0 ≤ t) (g : Lp ℂ 2 (P.cube.measure.map P.puncture)) (k : ℤ) :
    ∃ v ∈ kernelCut (P.complexKernel J) t,
      ‖pullComplex (T.preserves k) (P.complexKernel J g) - v‖ ≤ Real.sqrt t * ‖g‖ := by
  let K := P.complexKernel J
  let M := kernelCut K t
  let w := pullComplex (P.diagonalMP k) g
  have hw : ‖w‖ = ‖g‖ := Lp.norm_compMeasurePreserving g (P.diagonalMP k)
  refine ⟨M.starProjection (K w),(M.orthogonalProjectionOnto (K w)).property,?_⟩
  have he := DFunLike.congr_fun (P.complexKernel_time J k (hJ k)) g
  change pullComplex (T.preserves k) (K g) = K w at he
  rw [he,←hw]
  exact kernelCut_approximation K ht w

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Set ContinuousLinearMap

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} {ρ : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

/-- Pulling an adjoint output back gives the ordinary conditional expectation,
as an almost-everywhere identity on the extension. -/
theorem pullComplex_adjoint_condExp {p : Y → X} (hp : MeasurePreserving p ρ μ) (f : Lp ℂ 2 ρ) :
    (pullComplex hp ((pullComplex hp).adjoint f) : Y → ℂ) =ᵐ[ρ] ρ[(f : Y → ℂ) | mX.comap p] := by
  let B := pullComplex hp
  let u := B.adjoint f
  have hmeas : AEStronglyMeasurable[mX.comap p] (B u : Y → ℂ) ρ :=
    ((Lp.stronglyMeasurable u).comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable.congr
      (pullComplex_apply hp u).symm
  have hu := (Lp.memLp (B u)).integrable (by norm_num : (1:ENNReal) ≤ 2)
  apply ae_eq_condExp_of_forall_setIntegral_eq hp.measurable.comap_le ((Lp.memLp f).integrable (by norm_num))
    (fun _ _ _ => hu.integrableOn) _ hmeas
  rintro _ ⟨s,hs,rfl⟩ _
  let I := indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℂ)
  have hi : B I = indicatorConstLp 2 (hp.measurable hs) (measure_ne_top ρ _) (1:ℂ) :=
    Lp.indicatorConstLp_compMeasurePreserving _ _ _ hp
  calc
    _ = inner ℂ (B I) (B u) := by rw [hi,L2.inner_indicatorConstLp_one]
    _ = inner ℂ I u := (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) p hp).inner_map_map I u
    _ = inner ℂ (B I) f := B.adjoint_inner_right I f
    _ = _ := by rw [hi,L2.inner_indicatorConstLp_one]

variable [StandardBorelSpace Y] [Nonempty Y]

omit [IsProbabilityMeasure μ] in
/-- Integrable complex origin weights may be paired against arbitrary real unit
observations on an extension before or after conditional averaging. -/
theorem integral_smul_conditionalOn {p : Y → X} (hp : MeasurePreserving p ρ μ)
    (H : UnitObservation Y) {f : X → ℂ} (hf : StronglyMeasurable f) (hi : Integrable f μ) :
    (∫ z, H z • f (p z) ∂ρ) = ∫ x, H.conditionalOn ρ p x • f x ∂μ := by
  let F := f ∘ p
  have hF : StronglyMeasurable[mX.comap p] F := hf.comp_measurable (Measurable.of_comap_le le_rfl)
  have iF : Integrable F ρ := (hp.integrable_comp hf.aestronglyMeasurable).mpr hi
  have iHF : Integrable (H.val • F) ρ :=
    iF.bdd_smul 1 H.measurable.aestronglyMeasurable (ae_of_all _ H.unit)
  have he := condExp_smul_of_aestronglyMeasurable_right H.integrable iHF hF.aestronglyMeasurable
  have hc := condExp_ae_eq_integral_condDistrib hp.measurable (aemeasurable_id (μ := ρ))
    H.measurable.stronglyMeasurable (show Integrable (H.val ∘ id) ρ from H.integrable)
  let D := H.conditionalOn ρ p
  calc
    _ = ∫ z, ρ[H.val • F | mX.comap p] z ∂ρ := (integral_condExp hp.measurable.comap_le).symm
    _ = ∫ z, D (p z) • f (p z) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [he,hc] with z hz hz'
      change ρ[H.val | mX.comap p] z = D (p z) at hz'
      exact hz.trans (congrArg (fun d : ℝ => d • f (p z)) hz')
    _ = _ := by
      have hmap := integral_map (μ := ρ) (f := D.val • f) hp.measurable.aemeasurable
        (D.measurable.stronglyMeasurable.smul hf).aestronglyMeasurable
      rw [hp.map_eq] at hmap
      exact hmap.symm

variable {T : StationaryIntAction X μ} (P : CubeCoordinates T)

omit [IsProbabilityMeasure μ] in
theorem CubeCoordinates.setIntegral_puncture (s : Set P.Other) (hs : MeasurableSet s)
    {f : X → ℂ} (hf : StronglyMeasurable f) (hi : Integrable f μ) :
    (∫ z in P.puncture ⁻¹' s, f (P.cube.origin z) ∂P.cube.measure) =
      ∫ x, P.originDual (UnitObservation.indicatorOne s hs) x • f x ∂μ := by
  let : Nonempty P.cube.Space := nonempty_of_isProbabilityMeasure P.cube.measure
  let b := UnitObservation.indicatorOne s hs
  let H := b.pullback P.puncture P.measurable
  calc
    _ = ∫ z, H z • f (P.cube.origin z) ∂P.cube.measure := by
      rw [←integral_indicator (P.measurable hs)]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        by_cases hz : P.puncture z ∈ s <;> simp [b,H,UnitObservation.indicatorOne,UnitObservation.pullback,hz]
    _ = _ := integral_smul_conditionalOn P.cube.preserves H hf hi

/-- Relative independence of origin and puncture extends to L¹ products, which
is necessary for possibly unbounded L² Gram vectors. -/
theorem CubeCoordinates.condExp_puncture_of_origin (f g : X → ℂ) (hf : StronglyMeasurable f)
    (hfi : Integrable f μ) (hg : StronglyMeasurable g) (hgi : Integrable g μ)
    (hfg : μ[f | recoverableField P.cube.measure P.cube.origin P.puncture] =ᵐ[μ] g)
    (hgm : AEStronglyMeasurable[(inferInstance : MeasurableSpace P.Other).comap P.puncture]
      (g ∘ P.cube.origin) P.cube.measure) :
    P.cube.measure[f ∘ P.cube.origin | (inferInstance : MeasurableSpace P.Other).comap P.puncture]
      =ᵐ[P.cube.measure] g ∘ P.cube.origin := by
  let m := recoverableField P.cube.measure P.cube.origin P.puncture
  let : MeasurableSpace X := mX
  have hm := recoverableField_le P.cube.measure P.cube.origin P.puncture
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq P.measurable.comap_le
    ((P.cube.preserves.integrable_comp hf.aestronglyMeasurable).mpr hfi)
    (fun _ _ _ => ((P.cube.preserves.integrable_comp hg.aestronglyMeasurable).mpr hgi).integrableOn) _ hgm
  rintro _ ⟨s,hs,rfl⟩ _
  simp only [Function.comp_apply]
  rw [P.setIntegral_puncture s hs hg hgi,P.setIntegral_puncture s hs hf hfi]
  let D := P.originDual (UnitObservation.indicatorOne s hs)
  have hD : StronglyMeasurable[m] D.val := (P.originDual_measurable _).stronglyMeasurable
  have hi : Integrable (D.val • f) μ :=
    hfi.bdd_smul 1 D.measurable.aestronglyMeasurable (ae_of_all _ D.unit)
  have he := condExp_smul_of_aestronglyMeasurable_left hD.aestronglyMeasurable hi hfi
  calc
    _ = ∫ x, μ[D.val • f | m] x ∂μ := by
      apply integral_congr_ae
      filter_upwards [he,hfg] with x hx hx'
      exact (hx.trans (congrArg (D x • ·) hx')).symm
    _ = _ := integral_condExp hm

end

end OddLogChowla

end
