import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactFiberUniqueErgodicity
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactOrbitTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofErgodicEigenlines
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofConditionalCoordinates
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofIntegrableCorner
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSignedSquareCoboundary

section

namespace OddLogChowla

open MeasureTheory Set Function

noncomputable section

variable {U X Y : Type*} [Group U] [MeasurableSpace U] [MeasurableMul₂ U]
  [MeasurableSpace X] [MeasurableSpace Y] [MulAction U X] [MeasurableSMul₂ U X]
  (m : Measure U) [IsProbabilityMeasure m] [m.IsMulRightInvariant] [m.IsMulLeftInvariant]
  (η : Measure Y) [IsProbabilityMeasure η]

include m in
/-- Lift a base law by actual Haar measure on each transitive group fiber.
Every measurable motion commuting with the fiber action preserves the lift
when it preserves the base law. -/
theorem exists_invariant_fiber_haar_lift (p : X → Y) (hp : Measurable p)
    (s : Y → X) (hs : Measurable s) (hr : RightInverse s p)
    (hbase : ∀ u : U, ∀ x, p (u • x) = p x)
    (htrans : ∀ x y : X, p x = p y → ∃ u : U, u • x = y) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving p μ η ∧
      (∀ u : U, MeasurePreserving (fun x : X => u • x) μ μ) ∧
      ∀ (T : X → X) (B : Y → Y), Measurable T → MeasurePreserving B η η → Semiconj p T B →
        (∀ u : U, Function.Commute T (fun x : X => u • x)) → MeasurePreserving T μ μ := by
  let ν := η.map s
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hν : MeasurePreserving p ν η := by
    refine ⟨hp,?_⟩
    change (η.map s).map p = η
    rw [Measure.map_map hp hs,show p ∘ s = id from funext hr,Measure.map_id]
  let F (z : U × X) := z.1 • z.2
  have hF : Measurable F := measurable_fst.smul measurable_snd
  let μ := (m.prod ν).map F
  have hμ : MeasurePreserving F (m.prod ν) μ := ⟨hF,rfl⟩
  refine ⟨μ,(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance,⟨hp,?_⟩,?_,?_⟩
  · change ((m.prod ν).map F).map p = η
    rw [Measure.map_map hp hF,show p ∘ F = p ∘ Prod.snd from funext fun z => hbase z.1 z.2]
    exact (hν.comp measurePreserving_snd).map_eq
  · intro u
    apply hμ.of_semiconj ((measurePreserving_mul_left m u).prod (MeasurePreserving.id ν)) _ (measurable_const_smul u)
    intro z
    exact mul_smul u z.1 z.2
  · intro T B hT hB ht hc
    let τ := ν.map T
    have hτ : MeasurePreserving T ν τ := ⟨hT,rfl⟩
    let : IsProbabilityMeasure τ := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
    have hτp : τ.map p = ν.map p := by
      change (ν.map T).map p = ν.map p
      rw [Measure.map_map hp hT,ht.comp_eq]
      exact (hB.comp hν).map_eq.trans hν.map_eq.symm
    have H : MeasurePreserving (T ∘ F) (m.prod ν) ((m.prod τ).map F) := by
      have hf : MeasurePreserving F (m.prod τ) ((m.prod τ).map F) := ⟨hF,rfl⟩
      have he : T ∘ F = F ∘ Prod.map id T := funext fun z => hc z.1 z.2
      rw [he]
      exact hf.comp ((MeasurePreserving.id m).prod hτ)
    refine ⟨hT,?_⟩
    change ((m.prod ν).map F).map T = μ
    rw [Measure.map_map hT hF,H.map_eq]
    exact fiber_average_eq_of_same_marginal m p hp s hs hr htrans τ ν hτp

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Pullback by a fixed measure-preserving map acts continuously on measurable circle phases. -/
def phasePull {t : X → X} (ht : MeasurePreserving t μ μ) : (X →ₘ[μ] Circle) →* (X →ₘ[μ] Circle) where
  toFun b := b.compMeasurePreserving t ht
  map_one' := rfl
  map_mul' b c := AEEqFun.induction_on₂ b c fun _ _ _ _ => rfl

theorem circlePhaseVector_pull {t : X → X} (ht : MeasurePreserving t μ μ) (b : X →ₘ[μ] Circle) :
    circlePhaseVector μ (phasePull ht b) = Lp.compMeasurePreserving t ht (circlePhaseVector μ b) := by
  apply Lp.ext
  filter_upwards [circlePhaseVector_apply μ (phasePull ht b),AEEqFun.coeFn_compMeasurePreserving b ht,
    ht.quasiMeasurePreserving.ae_eq_comp (circlePhaseVector_apply μ b),Lp.coeFn_compMeasurePreserving (circlePhaseVector μ b) ht]
    with x h₁ h₂ h₃ h₄
  exact h₁.trans ((congrArg Subtype.val h₂).trans (h₃.symm.trans h₄.symm))

theorem continuous_phasePull {t : X → X} (ht : MeasurePreserving t μ μ) : Continuous (phasePull ht) := by
  apply (circlePhaseVector_isometry μ).isEmbedding.isInducing.continuous_iff.mpr
  change Continuous fun b => circlePhaseVector μ (phasePull ht b)
  simp_rw [circlePhaseVector_pull]
  exact (Lp.compMeasurePreservingₗᵢ ℂ t ht (p := 2)).continuous.comp (circlePhaseVector_isometry μ).continuous

variable {Y G : Type*} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

abbrev FiberPhase (η : Measure Y) (G : Type*) [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] := (Y × G) →ₘ[η.prod (compactHaarProbability G)] Circle

def fiberPhasePull (u : G) : FiberPhase η G →* FiberPhase η G := phasePull (measurePreserving_fiberRight u)

theorem fiberPhasePull_one (b : FiberPhase η G) : fiberPhasePull 1 b = b := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_compMeasurePreserving b (measurePreserving_fiberRight (1 : G))] with x hx
  change b.compMeasurePreserving (fiberRight 1) (measurePreserving_fiberRight 1) x = b x
  exact hx.trans (congrArg b (Prod.ext rfl (mul_one x.2)))

theorem fiberPhasePull_mul (u v : G) (b : FiberPhase η G) : fiberPhasePull (u*v) b = fiberPhasePull u (fiberPhasePull v b) := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_compMeasurePreserving b (measurePreserving_fiberRight (u*v)),
    AEEqFun.coeFn_compMeasurePreserving (fiberPhasePull v b) (measurePreserving_fiberRight u),
    (measurePreserving_fiberRight (η := η) u).quasiMeasurePreserving.ae_eq_comp
      (AEEqFun.coeFn_compMeasurePreserving b (measurePreserving_fiberRight v))] with x hx hy hz
  have eqp : fiberRight (u*v) x = fiberRight v (fiberRight u x) := Prod.ext rfl (mul_assoc x.2 u v).symm
  exact hx.trans ((congrArg b eqp).trans (hz.symm.trans hy.symm))

def fiberPhaseAction : G →* MulAut (FiberPhase η G) where
  toFun u := {
    toFun := fiberPhasePull u
    invFun := fiberPhasePull u⁻¹
    left_inv := fun b => by rw [←fiberPhasePull_mul,inv_mul_cancel,fiberPhasePull_one]
    right_inv := fun b => by rw [←fiberPhasePull_mul,mul_inv_cancel,fiberPhasePull_one]
    map_mul' := (fiberPhasePull u).map_mul }
  map_one' := MulEquiv.ext fiberPhasePull_one
  map_mul' u v := MulEquiv.ext (fiberPhasePull_mul u v)

theorem continuous_fiberPhaseAction [StandardBorelSpace Y] :
    Continuous (fun p : G × FiberPhase η G => fiberPhaseAction p.1 p.2) := by
  let := upgradeStandardBorel Y
  let γ := η.prod (compactHaarProbability G)
  let A : C(G × (Y × G), Y × G) := ⟨fun p => fiberRight p.1 p.2,
    (continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).mul continuous_fst)⟩
  have hmp (p : G × FiberPhase η G) : MeasurePreserving (A.curry p.1) γ γ := measurePreserving_fiberRight p.1
  let : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  have hc := ((circlePhaseVector_isometry γ).continuous.comp (continuous_snd (X := G))).compMeasurePreservingLp
    (A.curry.continuous.comp continuous_fst) hmp (by norm_num)
  apply (circlePhaseVector_isometry γ).isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun p : G × FiberPhase η G => circlePhaseVector γ (phasePull (measurePreserving_fiberRight p.1) p.2))
  simp_rw [circlePhaseVector_pull]
  exact hc

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function TopologicalSpace
open scoped ComplexConjugate

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {W : X × X → Circle}

private theorem probability_norm_le (v : Lp ℂ 2 μ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x ∂μ, ‖v x‖ ≤ C) : ‖v‖ ≤ C := by
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hC h

private theorem row_mem (hW : Measurable W) (x : X) :
    MemLp (fun y => conj (W (x,y) : ℂ)) 2 μ := by
  have hm : Measurable (fun y => conj (W (x,y) : ℂ)) :=
    Complex.continuous_conj.measurable.comp (measurable_subtype_coe.comp (hW.comp measurable_prodMk_left))
  exact MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y => by simp)

def circleKernelRow (μ : Measure X) [IsProbabilityMeasure μ] (hW : Measurable W) (x : X) : Lp ℂ 2 μ :=
  (row_mem hW x).toLp _

theorem circleKernelRow_apply (hW : Measurable W) (x : X) :
    (circleKernelRow μ hW x : X → ℂ) =ᵐ[μ] fun y => conj (W (x,y) : ℂ) := (row_mem hW x).coeFn_toLp

theorem circleKernelRow_norm_le (hW : Measurable W) (x : X) : ‖circleKernelRow μ hW x‖ ≤ 1 := by
  apply probability_norm_le _ zero_le_one
  filter_upwards [circleKernelRow_apply hW x] with y hy
  simp [hy]

theorem circleKernelRow_inner (hW : Measurable W) (x : X) (v : Lp ℂ 2 μ) :
    inner ℂ (circleKernelRow μ hW x) v = ∫ y, (W (x,y) : ℂ)*v y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [circleKernelRow_apply hW x] with y hy
  simp [hy,RCLike.inner_apply',mul_comm]

theorem measurable_row_inner (hW : Measurable W) (v : Lp ℂ 2 μ) :
    Measurable (fun x => inner ℂ (circleKernelRow μ hW x) v) := by
  simp_rw [circleKernelRow_inner]
  have hm : StronglyMeasurable (fun z : X × X => (W z : ℂ)*v z.2) :=
    ((measurable_subtype_coe.comp hW).mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).stronglyMeasurable
  exact hm.integral_prod_right'.measurable

private theorem row_inner_bound (hW : Measurable W) (v : Lp ℂ 2 μ) (x : X) :
    ‖inner ℂ (circleKernelRow μ hW x) v‖ ≤ ‖v‖ :=
  (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (circleKernelRow_norm_le hW x) (norm_nonneg v)).trans_eq (one_mul _))

private def rowInnerLp (hW : Measurable W) (v : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (MemLp.of_bound (measurable_row_inner hW v).aestronglyMeasurable ‖v‖ (ae_of_all _ (row_inner_bound hW v))).toLp _

private theorem rowInnerLp_apply (hW : Measurable W) (v : Lp ℂ 2 μ) :
    (rowInnerLp hW v : X → ℂ) =ᵐ[μ] fun x => inner ℂ (circleKernelRow μ hW x) v := MemLp.coeFn_toLp _

/-- Integral operator of a measurable circle kernel on a probability
square. The operator norm is at most one by the rowwise L² bound. -/
def circleProductOperator (μ : Measure X) [IsProbabilityMeasure μ] (hW : Measurable W) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let B : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := rowInnerLp hW
    map_add' := fun v w => by
      apply Lp.ext
      filter_upwards [rowInnerLp_apply hW (v+w),Lp.coeFn_add (rowInnerLp hW v) (rowInnerLp hW w),
        rowInnerLp_apply hW v,rowInnerLp_apply hW w] with x hx hsum hv hw
      exact hx.trans ((inner_add_right _ _ _).trans ((congrArg₂ (·+·) hv.symm hw.symm).trans hsum.symm))
    map_smul' := fun c v => by
      apply Lp.ext
      filter_upwards [rowInnerLp_apply hW (c • v),Lp.coeFn_smul c (rowInnerLp hW v),rowInnerLp_apply hW v] with x hx hsm hv
      exact hx.trans ((inner_smul_right _ _ _).trans ((congrArg (c*·) hv.symm).trans hsm.symm)) }
  B.mkContinuous 1 fun v => by
    rw [one_mul]
    apply probability_norm_le _ (norm_nonneg v)
    filter_upwards [rowInnerLp_apply hW v] with x hx
    exact (congrArg norm hx).le.trans (row_inner_bound hW v x)

theorem circleProductOperator_row (hW : Measurable W) (v : Lp ℂ 2 μ) :
    (circleProductOperator μ hW v : X → ℂ) =ᵐ[μ] fun x => inner ℂ (circleKernelRow μ hW x) v := rowInnerLp_apply hW v

theorem circleProductOperator_apply (hW : Measurable W) (v : Lp ℂ 2 μ) :
    (circleProductOperator μ hW v : X → ℂ) =ᵐ[μ] fun x => ∫ y, (W (x,y) : ℂ)*v y ∂μ :=
  (circleProductOperator_row hW v).mono fun x hx => hx.trans (circleKernelRow_inner hW x v)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter Module InnerProductSpace ContinuousLinearMap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A uniform Bessel bound on images of orthonormal families forces
every positive spectral cut of K* K to have finite dimension. -/
theorem finite_kernel_cut_of_bessel (K : H →L[ℂ] H) (t : ℝ) (ht : 0 < t)
    (bound : ∀ {n : ℕ} (e : Fin n → H), Orthonormal ℂ e → ∑ i, ‖K (e i)‖^2 ≤ 1) :
    FiniteDimensional ℂ (kernelCut K.adjoint t) := by
  classical
  let M := kernelCut K.adjoint t
  obtain ⟨s,B,_⟩ := exists_hilbertBasis ℂ M
  have hfin : Finite s := by
    by_contra hinf
    have : Infinite s := not_finite_iff_infinite.mp hinf
    obtain ⟨n,hn⟩ := exists_nat_gt (1/t)
    let j (i : Fin n) := Infinite.natEmbedding s i.val
    have hj : Injective j := (Infinite.natEmbedding s).injective.comp Fin.val_injective
    let e (i : Fin n) : H := (B (j i)).val
    have ho : Orthonormal ℂ e := B.orthonormal.comp j hj
    have hsmall (i : Fin n) : t ≤ ‖K (e i)‖^2 := by
      have h := kernelCut_coercive K.adjoint t (B (j i)).property
      rw [adjoint_adjoint] at h
      change t*‖e i‖^2 ≤ ‖K (e i)‖^2 at h
      simpa only [ho.norm_eq_one i,one_pow,mul_one] using h
    have hn' : (n:ℝ)*t ≤ 1 := calc
      _ = ∑ _ : Fin n, t := by simp
      _ ≤ ∑ i, ‖K (e i)‖^2 := Finset.sum_le_sum fun i _ => hsmall i
      _ ≤ 1 := bound e ho
    exact (not_lt_of_ge hn') ((div_lt_iff₀ ht).mp hn)
  let : Fintype s := Fintype.ofFinite s
  exact Module.Finite.of_basis B.toOrthonormalBasis.toBasis

/-- A nonzero intertwining product kernel supplies an eigenvector of
the twisted operator, via a nonzero finite-dimensional positive cut. -/
theorem visible_eigenvector_of_bounded_kernel (K U : H →L[ℂ] H) (hK : K ≠ 0)
    (hcomm : Commute (K.adjoint.comp K) U)
    (bound : ∀ {n : ℕ} (e : Fin n → H), Orthonormal ℂ e → ∑ i, ‖K (e i)‖^2 ≤ 1) :
    ∃ (c : ℂ) (v : H), K v ≠ 0 ∧ U v = c • v := by
  classical
  obtain ⟨v,hv⟩ : ∃ v, K v ≠ 0 := by
    by_contra! h
    exact hK (ContinuousLinearMap.ext fun x => h x)
  let t := ‖K v‖^2/(2*(‖v‖^2+1))
  have ht : 0 < t := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) (by positivity)
  let M := kernelCut K.adjoint t
  have hM : M ≠ ⊥ := by
    intro hz
    have hm : v ∈ Mᗮ := by rw [hz]; simp
    have h := kernelCut_complement K.adjoint t hm
    rw [adjoint_adjoint] at h
    have hd : t*(2*(‖v‖^2+1)) = ‖K v‖^2 := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg ht.le (sq_nonneg ‖v‖)]
  have : FiniteDimensional ℂ M := finite_kernel_cut_of_bessel K t ht bound
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM
  have hi : M ∈ Module.End.invtSubmodule U.toLinearMap := fun _ hx =>
    kernelCut_invariant K.adjoint t U (by rwa [adjoint_adjoint]) hx
  let B : M →ₗ[ℂ] M := U.toLinearMap.restrict hi
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue B
  obtain ⟨w,hew,hn⟩ := hc.exists_hasEigenvector
  refine ⟨c,w.val,?_,congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hew)⟩
  intro hz
  have hw : w.val ≠ 0 := fun hh => hn (Subtype.ext hh)
  have hlow := kernelCut_coercive K.adjoint t w.property
  rw [adjoint_adjoint,hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hlow
  exact (not_le_of_gt (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hw)))) hlow

theorem eigenvector_of_bounded_kernel (K U : H →L[ℂ] H) (hK : K ≠ 0)
    (hcomm : Commute (K.adjoint.comp K) U)
    (bound : ∀ {n : ℕ} (e : Fin n → H), Orthonormal ℂ e → ∑ i, ‖K (e i)‖^2 ≤ 1) :
    ∃ (c : ℂ) (v : H), v ≠ 0 ∧ U v = c • v := by
  obtain ⟨c,v,hv,he⟩ := visible_eigenvector_of_bounded_kernel K U hK hcomm bound
  exact ⟨c,v,fun h => hv (by rw [h,map_zero]),he⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function TopologicalSpace
open scoped ComplexConjugate

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {W : X × X → Circle}

/-- Pointwise Bessel inequality on each unit-norm row integrates to the
uniform finite-family bound needed by the positive spectral cuts. -/
theorem circleProductOperator_bessel (hW : Measurable W) {n : ℕ} (e : Fin n → Lp ℂ 2 μ) (he : Orthonormal ℂ e) :
    ∑ i, ‖circleProductOperator μ hW (e i)‖^2 ≤ 1 := by
  let K := circleProductOperator μ hW
  have hi (i : Fin n) : Integrable (fun x => ‖K (e i) x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (K (e i))).aestronglyMeasurable).mp (Lp.memLp _)
  have hnorm (i : Fin n) : ‖K (e i)‖^2 = ∫ x, ‖K (e i) x‖^2 ∂μ := by
    simpa only [Lp.toLp_coeFn] using complex_toLp_norm_sq (Lp.memLp (K (e i)))
  change ∑ i, ‖K (e i)‖^2 ≤ 1
  simp_rw [hnorm]
  rw [←integral_finsetSum _ (fun i _ => hi i)]
  have hpoint : ∀ᵐ x ∂μ, ∑ i, ‖K (e i) x‖^2 ≤ (1:ℝ) := by
    filter_upwards [ae_all_iff.mpr (fun i => circleProductOperator_row hW (e i))] with x hx
    change ∑ i, ‖circleProductOperator μ hW (e i) x‖^2 ≤ 1
    simp_rw [hx]
    have h := he.sum_inner_products_le (s := Finset.univ) (circleKernelRow μ hW x)
    calc
      _ = ∑ i, ‖inner ℂ (e i) (circleKernelRow μ hW x)‖^2 :=
        Finset.sum_congr rfl fun i _ => congrArg (·^2) (norm_inner_symm _ _)
      _ ≤ ‖circleKernelRow μ hW x‖^2 := h
      _ ≤ 1 := by have := circleKernelRow_norm_le (μ := μ) hW x; nlinarith [norm_nonneg (circleKernelRow μ hW x)]
  simpa using integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const (1:ℝ)) hpoint

set_option maxHeartbeats 1200000 in
/-- A circle-valued kernel cannot define the zero operator. A single
conull set tests every row against a countable dense sequence in L². -/
theorem circleProductOperator_ne_zero [StandardBorelSpace X] (hW : Measurable W) :
    circleProductOperator μ hW ≠ 0 := by
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let d := denseSeq (Lp ℂ 2 μ)
  intro hK
  have ht (n : ℕ) : ∀ᵐ x ∂μ, inner ℂ (circleKernelRow μ hW x) (d n) = 0 := by
    have h := circleProductOperator_row hW (d n)
    rw [hK,ContinuousLinearMap.zero_apply] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  obtain ⟨x,hx⟩ := (ae_all_iff.mpr ht).exists
  let r := circleKernelRow μ hW x
  have hclosed : IsClosed {v : Lp ℂ 2 μ | inner ℂ r v = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hh : inner ℂ r r = 0 := (denseRange_denseSeq (Lp ℂ 2 μ)).induction_on
    (p := fun v => inner ℂ r v = 0) r hclosed (fun n => hx n)
  have hz : r = 0 := inner_self_eq_zero.mp hh
  have hrow : (r : X → ℂ) =ᵐ[μ] fun y => conj (W (x,y) : ℂ) := circleKernelRow_apply hW x
  rw [hz] at hrow
  obtain ⟨y,hy⟩ := (hrow.symm.trans (Lp.coeFn_zero ℂ 2 μ)).exists
  change conj (W (x,y) : ℂ) = 0 at hy
  exact (Circle.coe_ne_zero (W (x,y))) (by simpa using congrArg (starRingEnd ℂ) hy)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function ContinuousLinearMap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem unitary_intertwiner_kernel_square (U V : H ≃ₗᵢ[ℂ] H) (K : H →L[ℂ] H)
    (h : ∀ v, U (K v) = K (V v)) : Commute (K.adjoint.comp K) V.toLinearIsometry.toContinuousLinearMap := by
  have hV : U.symm.toLinearIsometry.toContinuousLinearMap.comp K =
      K.comp V.symm.toLinearIsometry.toContinuousLinearMap := by
    ext v : 1
    apply U.injective
    change U (U.symm (K v)) = U (K (V.symm v))
    rw [U.apply_symm_apply,h,V.apply_symm_apply]
  have ha := congrArg ContinuousLinearMap.adjoint hV
  have hU : U.symm.toLinearIsometry.toContinuousLinearMap.adjoint = U.toLinearIsometry.toContinuousLinearMap := U.symm.adjoint_eq_symm
  have hV' : V.symm.toLinearIsometry.toContinuousLinearMap.adjoint = V.toLinearIsometry.toContinuousLinearMap := V.symm.adjoint_eq_symm
  rw [adjoint_comp,adjoint_comp,hU,hV'] at ha
  apply ContinuousLinearMap.ext
  intro v
  change K.adjoint (K (V v)) = V (K.adjoint (K v))
  rw [←h]
  exact congrArg (fun B : H →L[ℂ] H => B (K v)) ha

theorem unitary_commutes_kernel_square (U : H ≃ₗᵢ[ℂ] H) (K : H →L[ℂ] H)
    (h : ∀ v, U (K v) = K (U v)) : Commute (K.adjoint.comp K) U.toLinearIsometry.toContinuousLinearMap :=
  unitary_intertwiner_kernel_square U U K h

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem phase_cancel (a b c : Circle) (v : ℂ) :
    (a:ℂ) * (((b/a*c : Circle) : ℂ)*v) = (c:ℂ)*((b:ℂ)*v) := by
  have h : a*(b/a*c) = c*b := by rw [←mul_assoc,mul_comm a (b/a),div_mul_cancel,mul_comm]
  calc
    _ = ((a*(b/a*c) : Circle) : ℂ)*v := by simp only [Circle.coe_mul,mul_assoc]
    _ = _ := by rw [h,Circle.coe_mul,mul_assoc]

/-- The genuine product-kernel transformation law is exactly what
makes the integral operator commute with the twisted Koopman action. -/
theorem twisted_kernel_intertwines (T : StationaryIntAction X μ) {f g : X → Circle}
    {W : X × X → Circle} (hW : Measurable W)
    (ht : ∀ᵐ z ∂μ.prod μ, W (T.shift 1 z.1,T.shift 1 z.2) = (g z.2/f z.1)*W z)
    (U V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hU : ∀ v : Lp ℂ 2 μ, (U v : X → ℂ) =ᵐ[μ] fun x => (f x:ℂ)*v (T.shift 1 x))
    (hV : ∀ v : Lp ℂ 2 μ, (V v : X → ℂ) =ᵐ[μ] fun x => (g x:ℂ)*v (T.shift 1 x)) :
    ∀ v, U (circleProductOperator μ hW v) = circleProductOperator μ hW (V v) := by
  intro v
  let K := circleProductOperator μ hW
  let S := T.shift 1
  have hs := T.preserves 1
  apply Lp.ext
  filter_upwards [hU (K v),hs.quasiMeasurePreserving.ae (circleProductOperator_apply hW v),
    circleProductOperator_apply hW (V v),Measure.ae_ae_of_ae_prod ht] with x hu hk hl hc
  let F (y : X) := (W (S x,y):ℂ)*v y
  have hm : Measurable F := (measurable_subtype_coe.comp (hW.comp measurable_prodMk_left)).mul (Lp.stronglyMeasurable v).measurable
  have hmap := integral_map (μ := μ) (f := F) hs.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hs.map_eq] at hmap
  calc
    _ = (f x:ℂ)*(∫ y, F y ∂μ) := hu.trans (congrArg ((f x:ℂ)*·) hk)
    _ = ∫ y, (f x:ℂ)*F (S y) ∂μ := (congrArg ((f x:ℂ)*·) hmap).trans (integral_const_mul _ _).symm
    _ = ∫ y, (W (x,y):ℂ)*(V v y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hc,hV v] with y hy hv
      change (f x:ℂ)*((W (S x,S y):ℂ)*v (S y)) = _
      change W (S x,S y) = g y/f x*W (x,y) at hy
      rw [hy,hv]
      exact phase_cancel _ _ _ _
    _ = _ := hl.symm

theorem twisted_kernel_commutes (T : StationaryIntAction X μ) {f : X → Circle} (hf : Measurable f)
    {W : X × X → Circle} (hW : Measurable W)
    (ht : ∀ᵐ z ∂μ.prod μ, W (T.shift 1 z.1,T.shift 1 z.2) = (f z.2/f z.1)*W z)
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hU : ∀ v : Lp ℂ 2 μ, (U v : X → ℂ) =ᵐ[μ] fun x => (f x:ℂ)*v (T.shift 1 x)) :
    ∀ v, U (circleProductOperator μ hW v) = circleProductOperator μ hW (U v) :=
  twisted_kernel_intertwines T hW ht U U hU hU

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped MeasureTheory

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y}

/-- The conditional mean of a complex observable transforming by a base
phase transforms by the same phase. A nonzero integral gives a nonzero
transfer downstairs without identifying the conditional fiber measure. -/
theorem conditional_phase_transfer (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    {p : X → Y} (hp : MeasurePreserving p μ η) (ht : ∀ k x, p (T.shift k x) = S.shift k (p x))
    (c : ℤ → Y → Circle) (hc : ∀ k, Measurable (c k)) (u : X → ℂ) (hu : Measurable u)
    (hi : Integrable u μ) (hn : (∫ x, u x ∂μ) ≠ 0)
    (he : ∀ k, ∀ᵐ x ∂μ, u (T.shift k x) = (c k (p x) : ℂ) * u x) :
    ∃ b : Y → ℂ, Measurable b ∧ ¬ b =ᵐ[η] 0 ∧
      ∀ k, ∀ᵐ y ∂η, b (S.shift k y) = (c k y : ℂ) * b y := by
  let K := condDistrib u p μ
  let b (y : Y) := ∫ z : ℂ, z ∂K y
  have hb : Measurable b := (StronglyMeasurable.integral_kernel (κ := K) (stronglyMeasurable_id : StronglyMeasurable (id : ℂ → ℂ))).measurable
  have hmean : μ[u | mY.comap p] =ᵐ[μ] b ∘ p := condExp_ae_eq_integral_condDistrib' hp.measurable hi
  have hne : ¬ b =ᵐ[η] 0 := by
    intro hz
    apply hn
    rw [←integral_condExp (m := mY.comap p) (μ := μ) (f := u) hp.measurable.comap_le]
    have hzero : μ[u | mY.comap p] =ᵐ[μ] 0 := hmean.trans (hp.quasiMeasurePreserving.ae hz)
    rw [integral_congr_ae hzero]
    simp
  refine ⟨b,hb,hne,?_⟩
  intro k
  let act (a : Circle) (z : ℂ) := (a:ℂ)*z
  have hact : Measurable (uncurry act) := (measurable_subtype_coe.comp measurable_fst).mul measurable_snd
  have hK := T.condDistrib_shift hp.measurable hu S.shift (fun j => (S.preserves j).measurable) ht c hc act hact he k
  rw [hp.map_eq] at hK
  filter_upwards [hK] with y hy
  change (∫ z : ℂ, z ∂K (S.shift k y)) = (c k y : ℂ) * ∫ z : ℂ, z ∂K y
  change K (S.shift k y) = (K y).map (act (c k y)) at hy
  have hg : Measurable (act (c k y)) := hact.comp measurable_prodMk_left
  rw [hy]
  exact (integral_map (μ := K y) (f := fun z : ℂ => z) hg.aemeasurable
    stronglyMeasurable_id.aestronglyMeasurable).trans (integral_const_mul _ _)

/-- Normalize only on the nonzero support of a complex transfer. That
support is invariant and has positive measure whenever the transfer is
nonzero modulo null sets. -/
theorem local_circle_of_complex_transfer {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {T : Z → Z} (c : Z → Circle) (b : Z → ℂ) (hb : Measurable b) (hn : ¬ b =ᵐ[ρ] 0)
    (he : ∀ᵐ z ∂ρ, b (T z) = (c z : ℂ)*b z) :
    ∃ (s : Set Z) (f : Z → Circle), MeasurableSet s ∧ ρ s ≠ 0 ∧ T ⁻¹' s =ᵐ[ρ] s ∧
      Measurable f ∧ ∀ᵐ z ∂ρ, z ∈ s → f (T z) = c z * f z := by
  let s := {z : Z | b z ≠ 0}
  let f (z : Z) := Circle.exp (Complex.arg (b z))
  have hf : Measurable f := Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp hb)
  have hfac (z : Z) : b z = (‖b z‖ : ℂ)*(f z : ℂ) := by
    simpa only [f,Circle.coe_exp] using (Complex.norm_mul_exp_arg_mul_I (b z)).symm
  refine ⟨s,f,(measurableSet_eq_fun hb measurable_const).compl,?_,?_,hf,?_⟩
  · intro hz
    apply hn
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with z hx
    exact not_not.mp hx
  · filter_upwards [he] with z hz
    change b (T z) ≠ 0 ↔ b z ≠ 0
    rw [hz]
    simp
  · filter_upwards [he] with z hz hzn
    have hnorm : ‖b (T z)‖ = ‖b z‖ := by rw [hz,norm_mul,Circle.norm_coe,one_mul]
    apply Circle.ext
    apply mul_left_cancel₀ (show (‖b z‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hzn)
    calc
      (‖b z‖ : ℂ) * (f (T z) : ℂ) = b (T z) := by rw [←hnorm]; exact (hfac _).symm
      _ = (c z : ℂ) * ((‖b z‖ : ℂ) * (f z : ℂ)) := hz.trans (congrArg ((c z : ℂ) * ·) (hfac z))
      _ = _ := by rw [Circle.coe_mul]; ring

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function ContinuousLinearMap

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A measurable circle kernel with the twisted product covariance on
an ergodic system makes the phase a constant times a coboundary. The
skew extension itself need not be ergodic. -/
theorem scalar_coboundary_of_circle_kernel (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (f : X → Circle) (hf : Measurable f) (W : X × X → Circle) (hW : Measurable W)
    (ht : ∀ᵐ z ∂μ.prod μ, W (T.shift 1 z.1,T.shift 1 z.2) = (f z.2 / f z.1)*W z) :
    ∃ (a : Circle) (b : X → Circle), Measurable b ∧ ∀ᵐ x ∂μ, f x = a*(b (T.shift 1 x)/b x) := by
  obtain ⟨U,hU⟩ := exists_twisted_unitary T f hf
  let K := circleProductOperator μ hW
  have hc := unitary_commutes_kernel_square U K (twisted_kernel_commutes T hf hW ht U hU)
  obtain ⟨c,v,hv,hcv⟩ := eigenvector_of_bounded_kernel K U.toLinearIsometry.toContinuousLinearMap
    (circleProductOperator_ne_zero hW) hc (fun e => circleProductOperator_bessel hW e)
  have hn : ‖c‖ = 1 := by
    have he := congrArg norm hcv
    change ‖U v‖ = ‖c • v‖ at he
    rw [U.norm_map,norm_smul] at he
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (by simpa using he.symm : ‖c‖*‖v‖ = 1*‖v‖)
  let a : Circle := ⟨c,mem_sphere_zero_iff_norm.mpr hn⟩
  let q (x : X) := (f x)⁻¹*a
  have hnz : ¬ (v : X → ℂ) =ᵐ[μ] 0 := fun h => hv (Lp.ext (h.trans (Lp.coeFn_zero ℂ 2 μ).symm))
  have htime : ∀ᵐ x ∂μ, v (T.shift 1 x) = (q x : ℂ)*v x := by
    have h := hU v
    change U v = c • v at hcv
    rw [hcv] at h
    filter_upwards [h,Lp.coeFn_smul c v] with x he hsm
    have hh : (f x : ℂ)*v (T.shift 1 x) = c*v x := he.symm.trans hsm
    change v (T.shift 1 x) = (↑((f x)⁻¹*a):ℂ)*v x
    rw [Circle.coe_mul,Circle.coe_inv,mul_assoc]
    change _ = (f x:ℂ)⁻¹*(c*v x)
    rw [←hh,←mul_assoc,inv_mul_cancel₀ (Circle.coe_ne_zero _),one_mul]
  obtain ⟨s,b,hs,hpos,hstab,hb,hstep⟩ :=
    local_circle_of_complex_transfer q (v : X → ℂ) (Lp.stronglyMeasurable v).measurable hnz htime
  have hall : ∀ᵐ x ∂μ, x ∈ s := mem_ae_iff.mpr
    ((hE.toPreErgodic.measure_self_or_compl_eq_zero hs.nullMeasurableSet hstab).resolve_left hpos)
  refine ⟨a,fun x => (b x)⁻¹,hb.inv,?_⟩
  filter_upwards [hstep,hall] with x hx hsx
  rw [hx hsx]
  simp [q,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm]

end

end OddLogChowla

end
