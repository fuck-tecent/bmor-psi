import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTorusMonomialLocalSection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofIntegrableCorner
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel

section

namespace OddLogChowla

open Set Function Filter Topology

noncomputable section

/-- A normalized equivariant retraction from an invariant open
neighborhood of a compact subgroup. The target is the group itself. -/
structure FiberGroupRetraction {U T : Type} [Group U] [TopologicalSpace U] [Group T] [TopologicalSpace T] (i : U →* T) where
  domain : Set T
  isOpen_domain : IsOpen domain
  one_mem : (1 : T) ∈ domain
  stable : ∀ (u : U) z, z ∈ domain → i u*z ∈ domain
  retract : C(domain,U)
  normalized : retract ⟨1,one_mem⟩ = 1
  equivariant : ∀ u (z : domain), retract ⟨i u*z.val,stable u z.val z.property⟩ = u*retract z

variable {T U B : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]
  [Group U] [TopologicalSpace U] [CompactSpace U] [Group B] [TopologicalSpace B]

/-- A local section to a quotient gives an equivariant retraction onto
the kernel, by dividing each point on the right by the chosen section. -/
theorem fiber_retraction_of_kernel_section (p : T →* B) (hp : Continuous p) (hs : HasLocalGroupSection p)
    (i : U →* T) (hi : Continuous i) (hinj : Injective i) (hk : p.ker = i.range) : Nonempty (FiberGroupRetraction i) := by
  obtain ⟨V,hV,s,hs,h1,hr⟩ := hs
  let D := p ⁻¹' interior V
  have hD : (1 : T) ∈ D := by change p 1 ∈ interior V; rw [map_one]; exact mem_interior_iff_mem_nhds.mpr hV
  have hpi (u : U) : p (i u) = 1 := (show i u ∈ p.ker from hk ▸ ⟨u,rfl⟩)
  have hstable (u : U) (z : T) (hz : z ∈ D) : i u*z ∈ D := by
    change p (i u*z) ∈ interior V
    rwa [map_mul,hpi,one_mul]
  let v (z : D) : V := ⟨p z.val,interior_subset z.property⟩
  have hv : Continuous v := (hp.comp continuous_subtype_val).subtype_mk _
  let f (z : D) := z.val*(s (v z))⁻¹
  have hf : Continuous f := continuous_subtype_val.mul (hs.comp hv).inv
  have hfr (z : D) : f z ∈ i.range := by
    rw [←hk]
    change p (z.val*(s (v z))⁻¹) = 1
    rw [map_mul,map_inv,hr]
    exact mul_inv_cancel _
  let e₀ : U ≃ i.range := Equiv.ofBijective i.rangeRestrict ⟨fun _ _ h => hinj (congrArg Subtype.val h),i.rangeRestrict_surjective⟩
  let e : U ≃ₜ i.range := Continuous.homeoOfEquivCompactToT2 (f := e₀) (hi.subtype_mk _)
  let r : C(D,U) := ⟨fun z => e.symm ⟨f z,hfr z⟩,e.symm.continuous.comp (hf.subtype_mk _)⟩
  have hrval (z : D) : i (r z) = f z := congrArg Subtype.val (e.apply_symm_apply ⟨f z,hfr z⟩)
  refine ⟨⟨D,isOpen_interior.preimage hp,hD,hstable,r,?_,?_⟩⟩
  · apply hinj
    rw [hrval,map_one]
    have hv1 : v ⟨1,hD⟩ = ⟨1,mem_of_mem_nhds hV⟩ := Subtype.ext (map_one p)
    change 1*(s (v ⟨1,hD⟩))⁻¹ = 1
    rw [hv1,h1,inv_one,one_mul]
  · intro u z
    apply hinj
    rw [hrval,map_mul,hrval]
    have he : v ⟨i u*z.val,hstable u z.val z.property⟩ = v z := Subtype.ext ((map_mul p _ _).trans (by rw [hpi,one_mul]))
    change (i u*z.val)*(s (v _))⁻¹ = i u*(z.val*(s (v z))⁻¹)
    rw [he,mul_assoc]

/-- Every compact subgroup embedded in a fixed finite torus has an
equivariant neighborhood retraction, also for disconnected subgroups. -/
theorem closed_torus_fiber_retraction {d : Type} [Fintype d] (i : U →* (d → Circle))
    (hi : Continuous i) (hinj : Injective i) : Nonempty (FiberGroupRetraction i) := by
  classical
  obtain ⟨F,hF⟩ := closed_torus_finite_equations i.range (isCompact_range hi).isClosed
  let a (j : F) := j.val
  let p := (torusFrequencyMap a).toMonoidHom.rangeRestrict
  apply fiber_retraction_of_kernel_section p ((torusFrequencyMap a).continuous.subtype_mk _) (torus_frequency_local_section a) i hi hinj
  ext z
  change p z = 1 ↔ z ∈ i.range
  rw [hF]
  refine ⟨fun h k hk => congrFun (congrArg Subtype.val h) ⟨k,hk⟩,?_⟩
  intro h
  exact Subtype.ext (funext (fun k => h k.val k.property))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set ContinuousLinearMap
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private def phaseLinf {f : X → Circle} (hf : Measurable f) : Lp ℂ ∞ μ :=
  (memLp_top_of_bound (measurable_subtype_coe.comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun x => (Circle.norm_coe (f x)).le)).toLp _

def phaseMultiplication {f : X → Circle} (hf : Measurable f) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 (phaseLinf hf)

theorem phaseMultiplication_apply {f : X → Circle} (hf : Measurable f) (v : Lp ℂ 2 μ) :
    (phaseMultiplication hf v : X → ℂ) =ᵐ[μ] fun x => (f x : ℂ)*v x := by
  have h : (phaseLinf hf : X → ℂ) =ᵐ[μ] fun x => (f x : ℂ) := MemLp.coeFn_toLp _
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (phaseLinf hf) v).trans (h.mul EventuallyEq.rfl)

theorem phaseMultiplication_norm {f : X → Circle} (hf : Measurable f) (v : Lp ℂ 2 μ) : ‖phaseMultiplication hf v‖ = ‖v‖ := by
  have h : ∀ᵐ x ∂μ, ‖phaseMultiplication hf v x‖ = ‖v x‖ := by
    filter_upwards [phaseMultiplication_apply hf v] with x hx
    rw [hx,norm_mul,Circle.norm_coe,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.ge))

/-- Multiplication by the phase followed in the formula by pullback
through one step defines a surjective isometry on complex L². -/
theorem exists_twisted_unitary (T : StationaryIntAction X μ) (f : X → Circle) (hf : Measurable f) :
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ, ∀ v : Lp ℂ 2 μ, (U v : X → ℂ) =ᵐ[μ] fun x => (f x : ℂ)*v (T.shift 1 x) := by
  let P := pullComplex (T.preserves 1)
  let B := (phaseMultiplication (μ := μ) hf).comp P
  have hB (v : Lp ℂ 2 μ) : (B v : X → ℂ) =ᵐ[μ] fun x => (f x : ℂ)*v (T.shift 1 x) :=
    (phaseMultiplication_apply hf (P v)).trans (EventuallyEq.rfl.mul (pullComplex_apply (T.preserves 1) v))
  let L : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := {
    toLinearMap := B.toLinearMap
    norm_map' := fun v => (phaseMultiplication_norm hf (P v)).trans
      ((Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) _ (T.preserves 1)).norm_map v) }
  have hs : Surjective L := by
    intro v
    let w := phaseMultiplication hf.inv v
    let z := pullComplex (T.preserves (-1)) w
    refine ⟨z,Lp.ext ?_⟩
    filter_upwards [hB z,(T.preserves 1).quasiMeasurePreserving.ae (pullComplex_apply (T.preserves (-1)) w),
      phaseMultiplication_apply hf.inv v] with x hx hy hw
    change z (T.shift 1 x) = w (T.shift (-1) (T.shift 1 x)) at hy
    rw [←T.shift_add,neg_add_cancel,T.shift_zero] at hy
    change w x = ((f x)⁻¹ : Circle)* (v x : ℂ) at hw
    change B z x = v x
    rw [hx,hy,hw,Circle.coe_inv,←mul_assoc,mul_inv_cancel₀ (Circle.coe_ne_zero _),one_mul]
  exact ⟨LinearIsometryEquiv.ofSurjective L hs,hB⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem phaseCoe_memLp (b : X →ₘ[μ] Circle) : MemLp (fun x => (b x : ℂ)) 2 μ :=
  MemLp.of_bound (measurable_subtype_coe.comp b.measurable).aestronglyMeasurable 1 (ae_of_all _ fun _ => (Circle.norm_coe _).le)

/-- Realize a measurable circle multiplier as an element of complex L². -/
def circlePhaseVector (b : X →ₘ[μ] Circle) : Lp ℂ 2 μ := (phaseCoe_memLp μ b).toLp _

theorem circlePhaseVector_apply (b : X →ₘ[μ] Circle) : (circlePhaseVector μ b : X → ℂ) =ᵐ[μ] fun x => (b x : ℂ) :=
  (phaseCoe_memLp μ b).coeFn_toLp

theorem circlePhaseVector_injective : Injective (circlePhaseVector μ) := by
  intro b c h
  apply AEEqFun.ext
  have hb := circlePhaseVector_apply μ b
  rw [h] at hb
  exact (hb.symm.trans (circlePhaseVector_apply μ c)).mono fun _ hx => Circle.ext hx

theorem mem_range_circlePhaseVector {v : Lp ℂ 2 μ} :
    v ∈ range (circlePhaseVector μ) ↔ ∀ᵐ x ∂μ, ‖v x‖ = 1 := by
  constructor
  · rintro ⟨b,rfl⟩
    exact (circlePhaseVector_apply μ b).mono fun x hx => hx ▸ Circle.norm_coe _
  · intro hv
    let b (x : X) := Circle.exp (Complex.arg (v x))
    have hb : Measurable b := Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp (Lp.stronglyMeasurable v).measurable)
    let a : X →ₘ[μ] Circle := AEEqFun.mk b hb.aestronglyMeasurable
    refine ⟨a,Lp.ext ?_⟩
    filter_upwards [circlePhaseVector_apply μ a,AEEqFun.coeFn_mk b hb.aestronglyMeasurable,hv] with x hx ha hn
    change a x = b x at ha
    rw [hx,ha]
    simpa only [b,Circle.coe_exp,hn,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (v x)

theorem circlePhaseVector_closed : IsClosed (range (circlePhaseVector μ)) := by
  apply IsSeqClosed.isClosed
  intro v w hv hw
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  apply (mem_range_circlePhaseVector μ).mpr
  filter_upwards [hn,ae_all_iff.mpr (fun k => (mem_range_circlePhaseVector μ).mp (hv (n k)))] with x hx hnorm
  have he := hx.norm
  simpa only [hnorm] using tendsto_nhds_unique he (by simpa only [hnorm] using (tendsto_const_nhds (x := (1:ℝ))))

/-- The L² metric on circle-valued functions modulo equality almost everywhere. -/
instance circlePhaseMetric : MetricSpace (X →ₘ[μ] Circle) :=
  MetricSpace.induced (circlePhaseVector μ) (circlePhaseVector_injective μ) inferInstance

theorem circlePhaseVector_isometry : Isometry (circlePhaseVector μ) := fun _ _ => rfl

instance circlePhase_complete : CompleteSpace (X →ₘ[μ] Circle) :=
  (completeSpace_iff_isComplete_range (circlePhaseVector_isometry μ).isUniformInducing).mpr (circlePhaseVector_closed μ).isComplete

instance circlePhase_secondCountable [StandardBorelSpace X] : SecondCountableTopology (X →ₘ[μ] Circle) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact (circlePhaseVector_isometry μ).isEmbedding.isInducing.secondCountableTopology

theorem circlePhaseVector_mul (a b : X →ₘ[μ] Circle) :
    circlePhaseVector μ (a*b) = phaseMultiplication a.measurable (circlePhaseVector μ b) := by
  apply Lp.ext
  filter_upwards [circlePhaseVector_apply μ (a*b),AEEqFun.coeFn_mul a b,
    phaseMultiplication_apply a.measurable (circlePhaseVector μ b),circlePhaseVector_apply μ b] with x h₁ h₂ h₃ h₄
  simp only [h₁,h₂,Pi.mul_apply,Circle.coe_mul,h₃,h₄]

theorem circlePhase_dist_mul_left (a b c : X →ₘ[μ] Circle) : dist (a*b) (a*c) = dist b c := by
  change dist (circlePhaseVector μ (a*b)) (circlePhaseVector μ (a*c)) = dist (circlePhaseVector μ b) (circlePhaseVector μ c)
  simp only [dist_eq_norm,circlePhaseVector_mul,←map_sub,phaseMultiplication_norm]

instance circlePhase_mulIsometric : IsIsometricSMul (X →ₘ[μ] Circle) (X →ₘ[μ] Circle) :=
  ⟨fun a => Isometry.of_dist_eq (circlePhase_dist_mul_left μ a)⟩

instance circlePhase_mulRightIsometric : IsIsometricSMul (X →ₘ[μ] Circle)ᵐᵒᵖ (X →ₘ[μ] Circle) := by
  constructor
  intro a
  apply Isometry.of_dist_eq
  intro b c
  change dist (b*a.unop) (c*a.unop) = _
  simpa only [mul_comm _ a.unop] using circlePhase_dist_mul_left μ a.unop b c

instance circlePhase_topologicalGroup : IsTopologicalGroup (X →ₘ[μ] Circle) where
  continuous_inv := isometry_inv.continuous
  continuous_mul := by
    apply LipschitzWith.continuous (K := 2)
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have ht := dist_triangle (a.1*a.2) (a.1*b.2) (b.1*b.2)
    rw [dist_mul_left,dist_mul_right] at ht
    change dist (a.1*a.2) (b.1*b.2) ≤ 2 * max (dist a.1 b.1) (dist a.2 b.2)
    linarith [le_max_left (dist a.1 b.1) (dist a.2 b.2),le_max_right (dist a.1 b.1) (dist a.2 b.2)]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y A : Type*} [mY : MeasurableSpace Y] {η : Measure Y} (S : StationaryIntAction Y η)

abbrev SquareVertices (Y : Type*) := (Y × Y) × Y × Y

/-- Translate the two origin-fixing time faces by a and b. -/
def squareTimeFaces (a b : ℤ) (z : SquareVertices Y) : SquareVertices Y :=
  ((z.1.1,S.shift b z.1.2),(S.shift a z.2.1,S.shift (a+b) z.2.2))

theorem squareTimeFaces_add (a b c d : ℤ) (z : SquareVertices Y) :
    squareTimeFaces S a b (squareTimeFaces S c d z) = squareTimeFaces S (a+c) (b+d) z := by
  simp only [squareTimeFaces,←S.shift_add]
  rw [show a+b+(c+d) = a+c+(b+d) by omega]

theorem squareTimeFaces_preserves [StandardBorelSpace Y] [IsProbabilityMeasure η] (a b : ℤ) :
    MeasurePreserving (squareTimeFaces S a b) (fullCubeCoordinates 2 S).cube.measure (fullCubeCoordinates 2 S).cube.measure := by
  let P := fullCubeCoordinates 2 S
  have h := ((P.cube.faceAction none).preserves a).comp ((P.cube.faceAction (some none)).preserves b)
  have he : squareTimeFaces S a b = (P.cube.faceAction none).shift a ∘ (P.cube.faceAction (some none)).shift b := by
    funext z
    change ((_,_),(S.shift a z.2.1,S.shift (a+b) z.2.2)) =
      ((_,_),(S.shift a z.2.1,S.shift a (S.shift b z.2.2)))
    rw [S.shift_add]
    rfl
  exact he ▸ h

variable [CommGroup A] [MeasurableSpace A] [MeasurableMul₂ A] [MeasurableInv A]
  {S} (C : StrictFactorCocycle S mY A)

/-- Multiplicative second derivative with the positive sign at the root. -/
def fourVertexDerivative (k : ℤ) (z : SquareVertices Y) : A :=
  (C.val k z.1.1 * C.val k z.2.2) / (C.val k z.1.2 * C.val k z.2.1)

def squareFaceCorrection (a b : ℤ) (z : SquareVertices Y) : A :=
  C.val (a+b) z.2.2 / (C.val a z.2.1 * C.val b z.1.2)

theorem measurable_fourVertexDerivative (k : ℤ) : Measurable (fourVertexDerivative C k) :=
  (((C.measurable k).comp (measurable_fst.comp measurable_fst)).mul
    ((C.measurable k).comp (measurable_snd.comp measurable_snd))).div
    (((C.measurable k).comp (measurable_snd.comp measurable_fst)).mul
    ((C.measurable k).comp (measurable_fst.comp measurable_snd)))

theorem measurable_squareFaceCorrection (a b : ℤ) : Measurable (squareFaceCorrection C a b) :=
  ((C.measurable _).comp (measurable_snd.comp measurable_snd)).div
    (((C.measurable a).comp (measurable_fst.comp measurable_snd)).mul
      ((C.measurable b).comp (measurable_snd.comp measurable_fst)))

omit [MeasurableMul₂ A] [MeasurableInv A] in
/-- Interchanging two integer times in the cocycle fixes the correction
orientation at each translated vertex. -/
theorem StrictFactorCocycle.at_shift (k a : ℤ) (y : Y) :
    C.val k (S.shift a y) = C.val a (S.shift k y) * C.val k y / C.val a y := by
  apply eq_div_of_mul_eq'
  rw [←C.add,add_comm,C.add]

omit [MeasurableMul₂ A] [MeasurableInv A] in
/-- The four-vertex derivative at a translated square differs by the
diagonal coboundary of the explicit face correction. -/
theorem fourVertexDerivative_face (k a b : ℤ) (z : SquareVertices Y) :
    fourVertexDerivative C k (squareTimeFaces S a b z) =
      (squareFaceCorrection C a b (Prod.map (Prod.map (S.shift k) (S.shift k)) (Prod.map (S.shift k) (S.shift k)) z) /
        squareFaceCorrection C a b z) * fourVertexDerivative C k z := by
  simp only [fourVertexDerivative,squareFaceCorrection,squareTimeFaces]
  rw [C.at_shift k (a+b) z.2.2,C.at_shift k b z.1.2,C.at_shift k a z.2.1]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ac_rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]

theorem squareTimeFaces_diagonal_comm (S : StationaryIntAction Y η) (a b k : ℤ) (z : SquareVertices Y) :
    squareTimeFaces S a b ((fullCubeCoordinates 2 S).cube.diagonal.shift k z) =
      (fullCubeCoordinates 2 S).cube.diagonal.shift k (squareTimeFaces S a b z) := by
  change ((S.shift k z.1.1,S.shift b (S.shift k z.1.2)),(S.shift a (S.shift k z.2.1),S.shift (a+b) (S.shift k z.2.2))) =
    ((S.shift k z.1.1,S.shift k (S.shift b z.1.2)),(S.shift k (S.shift a z.2.1),S.shift k (S.shift (a+b) z.2.2)))
  simp only [←S.shift_add,add_comm _ k]

/-- Saturating a positive, diagonally invariant set by the two time faces
of the base parallelogram covers almost every parallelogram. -/
theorem square_face_saturation (S : StationaryIntAction Y η) (hE : Ergodic (S.shift 1) η)
    {s : Set (SquareVertices Y)} (hs : MeasurableSet s) (hpos : (fullCubeCoordinates 2 S).cube.measure s ≠ 0)
    (hdiag : (fullCubeCoordinates 2 S).cube.diagonal.shift 1 ⁻¹' s =ᵐ[(fullCubeCoordinates 2 S).cube.measure] s) :
    ∀ᵐ z ∂(fullCubeCoordinates 2 S).cube.measure, ∃ a b : ℤ, squareTimeFaces S a b z ∈ s := by
  let P := fullCubeCoordinates 2 S
  let ρ : Measure (SquareVertices Y) := P.cube.measure
  let D : SquareVertices Y → SquareVertices Y := P.cube.diagonal.shift 1
  let L := squareTimeFaces S
  let U := ⋃ a : ℤ, ⋃ b : ℤ, L a b ⁻¹' s
  have hu : MeasurableSet U := MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    (squareTimeFaces_preserves S a b).measurable hs
  have mem (z : SquareVertices Y) : z ∈ U ↔ ∃ a b : ℤ, L a b z ∈ s := by simp [U]
  have sub : s ⊆ U := by
    rintro ⟨⟨w,x⟩,⟨y,z⟩⟩ hz
    exact (mem _).mpr ⟨0,0,by simpa [L,squareTimeFaces,S.shift_zero] using hz⟩
  have hUpos : ρ U ≠ 0 := fun h => hpos (measure_mono_null sub h)
  have stable (a b : ℤ) (z : SquareVertices Y) : L a b z ∈ U ↔ z ∈ U := by
    rw [mem,mem]
    constructor
    · rintro ⟨c,d,h⟩
      exact ⟨c+a,d+b,by simpa only [L,squareTimeFaces_add] using h⟩
    · rintro ⟨c,d,h⟩
      exact ⟨c-a,d-b,by simpa only [L,squareTimeFaces_add,sub_add_cancel] using h⟩
  have hface (i : P.cube.Face) : (P.cube.faceAction i).shift 1 ⁻¹' U =ᵐ[P.cube.measure] U := by
    apply ae_of_all
    intro z
    change SquareVertices Y at z
    change (P.cube.faceAction i).shift 1 z ∈ U ↔ z ∈ U
    cases i with
    | none =>
      change ((z.1.1,z.1.2),(S.shift 1 z.2.1,S.shift 1 z.2.2)) ∈ U ↔ z ∈ U
      have h := stable 1 0 z
      simp only [L,squareTimeFaces,S.shift_zero,add_zero] at h
      exact h
    | some i =>
      cases i with
      | none =>
        change ((z.1.1,S.shift 1 z.1.2),(z.2.1,S.shift 1 z.2.2)) ∈ U ↔ z ∈ U
        have h := stable 0 1 z
        simp only [L,squareTimeFaces,S.shift_zero,zero_add] at h
        exact h
      | some e => exact e.elim
  have hshift (a b : ℤ) : ∀ᵐ z ∂ρ, L a b (D z) ∈ s ↔ L a b z ∈ s := by
    filter_upwards [(squareTimeFaces_preserves S a b).quasiMeasurePreserving.ae hdiag] with z hz
    rw [show L a b (D z) = D (L a b z) from squareTimeFaces_diagonal_comm S a b 1 z]
    exact hz
  have hDU : D ⁻¹' U =ᵐ[ρ] U := by
    filter_upwards [ae_all_iff.mpr (fun a : ℤ => ae_all_iff.mpr (hshift a))] with z hz
    change D z ∈ U ↔ z ∈ U
    exact (mem (D z)).trans ((exists_congr fun a => exists_congr (hz a)).trans (mem z).symm)
  exact (cube_face_invariant_full S hE P hu hUpos hface hDU).mono fun z hz => (mem z).mp hz

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

/-- Glue measurable local solutions over a countable conull cover of
invariant sets. Selecting the first applicable index gives a single
measurable transfer even when the local solutions disagree on overlaps. -/
theorem glue_coboundary_family {X A I : Type*} [MeasurableSpace X] [MeasurableSpace A] [Mul A]
    {μ : Measure X} (T : I → X → X) (c : I → X → A) (s : ℕ → Set X) (f : ℕ → X → A)
    (hs : ∀ n, MeasurableSet (s n)) (hf : ∀ n, Measurable (f n))
    (hcover : ∀ᵐ x ∂μ, ∃ n, x ∈ s n)
    (hstable : ∀ i n, T i ⁻¹' s n =ᵐ[μ] s n)
    (hlocal : ∀ i n, ∀ᵐ x ∂μ, x ∈ s n → f n (T i x) = c i x * f n x) :
    ∃ b : X → A, Measurable b ∧ ∀ i, ∀ᵐ x ∂μ, b (T i x) = c i x * b x := by
  classical
  let U := ⋃ n, s n
  let p (n : ℕ) (x : X) := x ∈ s n ∨ x ∉ U
  have hp (n : ℕ) : MeasurableSet {x | p n x} := (hs n).union (MeasurableSet.iUnion hs).compl
  have total (x : X) : ∃ n, p n x := by
    by_cases h : x ∈ U
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr h⟩
  let pick (x : X) := Nat.find (total x)
  refine ⟨fun x => f (pick x) x,Measurable.find hf hp total,fun i => ?_⟩
  filter_upwards [hcover,ae_all_iff.mpr (hstable i),ae_all_iff.mpr (hlocal i)] with x hx hst he
  have inv (n : ℕ) : T i x ∈ s n ↔ x ∈ s n := hst n
  have xU : x ∈ U := mem_iUnion.mpr hx
  have txU : T i x ∈ U := mem_iUnion.mpr (hx.imp fun n hn => (inv n).mpr hn)
  have hidx : pick (T i x) = pick x := Nat.find_congr' (fun {n} => by
    change (T i x ∈ s n ∨ T i x ∉ U) ↔ (x ∈ s n ∨ x ∉ U)
    simp only [inv n,not_true_eq_false,xU,txU,or_false])
  rw [hidx]
  apply he (pick x)
  exact (Nat.find_spec (total x)).resolve_right (not_not.mpr xU)

/-- Specialization to one transformation of the common countable cover. -/
theorem glue_coboundaries {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] [Mul A]
    {μ : Measure X} {T : X → X} (c : X → A) (s : ℕ → Set X) (f : ℕ → X → A)
    (hs : ∀ n, MeasurableSet (s n)) (hf : ∀ n, Measurable (f n))
    (hcover : ∀ᵐ x ∂μ, ∃ n, x ∈ s n)
    (hstable : ∀ n, T ⁻¹' s n =ᵐ[μ] s n)
    (hlocal : ∀ n, ∀ᵐ x ∂μ, x ∈ s n → f n (T x) = c x * f n x) :
    ∃ b : X → A, Measurable b ∧ ∀ᵐ x ∂μ, b (T x) = c x * b x := by
  obtain ⟨b,hb,he⟩ := glue_coboundary_family (fun _ : Unit => T) (fun _ => c) s f hs hf hcover
    (fun _ => hstable) (fun _ => hlocal)
  exact ⟨b,hb,he ()⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y A : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup A] [MeasurableSpace A] [MeasurableMul₂ A] [MeasurableInv A]

/-- A transfer on any positive diagonally invariant piece yields an
everywhere measurable transfer valid almost surely on the genuine
base parallelogram. The correction at a translated face is divided out. -/
theorem fourVertex_transfer_of_local (S : StationaryIntAction Y η) (hE : Ergodic (S.shift 1) η)
    (C : StrictFactorCocycle S mY A) {s : Set (SquareVertices Y)}
    (hs : MeasurableSet s) (hspos : (fullCubeCoordinates 2 S).cube.measure s ≠ 0)
    (hstable : (fullCubeCoordinates 2 S).cube.diagonal.shift 1 ⁻¹' s =ᵐ[(fullCubeCoordinates 2 S).cube.measure] s)
    (f : SquareVertices Y → A) (hf : Measurable f)
    (hlocal : ∀ᵐ z ∂(fullCubeCoordinates 2 S).cube.measure, z ∈ s →
      f ((fullCubeCoordinates 2 S).cube.diagonal.shift 1 z) = fourVertexDerivative C 1 z * f z) :
    ∃ g : SquareVertices Y → A, Measurable g ∧ ∀ᵐ z ∂(fullCubeCoordinates 2 S).cube.measure,
      g ((fullCubeCoordinates 2 S).cube.diagonal.shift 1 z) = fourVertexDerivative C 1 z * g z := by
  let P := fullCubeCoordinates 2 S
  let ρ : Measure (SquareVertices Y) := P.cube.measure
  let T : SquareVertices Y → SquareVertices Y := P.cube.diagonal.shift 1
  obtain ⟨e,honto⟩ := exists_surjective_nat (ℤ × ℤ)
  let L (n : ℕ) := squareTimeFaces S (e n).1 (e n).2
  let B (n : ℕ) := squareFaceCorrection C (e n).1 (e n).2
  let t (n : ℕ) := L n ⁻¹' s
  let g (n : ℕ) (z : SquareVertices Y) := f (L n z) / B n z
  have hL (n : ℕ) : MeasurePreserving (L n) ρ ρ := squareTimeFaces_preserves S _ _
  have comm (n : ℕ) (z : SquareVertices Y) : L n (T z) = T (L n z) := squareTimeFaces_diagonal_comm S _ _ 1 z
  apply glue_coboundaries (fourVertexDerivative C 1) t g (fun n => (hL n).measurable hs)
    (fun n => (hf.comp (hL n).measurable).div (measurable_squareFaceCorrection C _ _))
  · filter_upwards [square_face_saturation S hE hs hspos hstable] with z hz
    obtain ⟨a,b,hab⟩ := hz
    obtain ⟨n,hen⟩ := honto (a,b)
    exact ⟨n,by change squareTimeFaces S (e n).1 (e n).2 z ∈ s; rw [hen]; exact hab⟩
  · intro n
    filter_upwards [(hL n).quasiMeasurePreserving.ae hstable] with z hz
    change L n (T z) ∈ s ↔ L n z ∈ s
    rw [comm]
    exact hz
  · intro n
    filter_upwards [(hL n).quasiMeasurePreserving.ae hlocal] with z hz hzn
    change f (L n (T z)) / B n (T z) = fourVertexDerivative C 1 z * (f (L n z) / B n z)
    rw [comm,hz hzn]
    have hδ : fourVertexDerivative C 1 (L n z) = (B n (T z) / B n z) * fourVertexDerivative C 1 z :=
      fourVertexDerivative_face C 1 _ _ z
    rw [hδ]
    apply div_eq_iff_eq_mul.mpr
    simp only [div_eq_mul_inv]
    ac_rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X A : Type*} [mX : MeasurableSpace X] {μ : Measure X} [CommGroup A] [MeasurableSpace A]
  {T : StationaryIntAction X μ}

theorem StrictFactorCocycle.transfer_all_times (C : StrictFactorCocycle T mX A) (g : X → A)
    (h : ∀ᵐ x ∂μ, g (T.shift 1 x) = C.val 1 x * g x) :
    ∀ᵐ x ∂μ, ∀ k, g (T.shift k x) = C.val k x * g x := by
  let P (k : ℤ) := ∀ᵐ x ∂μ, g (T.shift k x) = C.val k x * g x
  have hp0 : P 0 := ae_of_all _ fun x => by rw [T.shift_zero,C.zero,one_mul]
  have hadd (k l : ℤ) (hk : P k) (hl : P l) : P (k+l) := by
    filter_upwards [hk,(T.preserves k).quasiMeasurePreserving.ae hl] with x h₁ h₂
    have hs : T.shift (k+l) x = T.shift l (T.shift k x) := by rw [add_comm,T.shift_add]
    rw [hs,h₂,h₁,C.add,mul_assoc]
  have hneg (k : ℤ) (hk : P k) : P (-k) := by
    filter_upwards [(T.preserves (-k)).quasiMeasurePreserving.ae hk] with x hx
    change g (T.shift k (T.shift (-k) x)) = C.val k (T.shift (-k) x) * g (T.shift (-k) x) at hx
    rw [←T.shift_add,add_neg_cancel,T.shift_zero] at hx
    have hm : C.val (-k) x * C.val k (T.shift (-k) x) = 1 := by
      rw [mul_comm,←C.add,neg_add_cancel,C.zero]
    rw [hx,←mul_assoc,hm,one_mul]
  have hn : ∀ n : ℕ, P n := by
    intro n
    induction n with
    | zero => exact hp0
    | succ n ih => exact hadd n 1 ih h
  apply ae_all_iff.mpr
  intro k
  cases k with
  | ofNat n => exact hn n
  | negSucc n => exact hneg (n+1 : ℕ) (hn (n+1))

variable [StandardBorelSpace X] [IsProbabilityMeasure μ] [MeasurableMul₂ A] [MeasurableInv A]

/-- The alternating four-vertex phase is itself a strict cocycle over
the diagonal action on the actual second cube. -/
def StrictFactorCocycle.squareDerivative (C : StrictFactorCocycle T mX A) :
    StrictFactorCocycle (fullCubeCoordinates 2 T).cube.diagonal (inferInstance : MeasurableSpace (SquareVertices X)) A where
  val := fourVertexDerivative C
  measurable := measurable_fourVertexDerivative C
  add k l z := by
    change fourVertexDerivative C (k+l) z =
      fourVertexDerivative C l ((T.shift k z.1.1,T.shift k z.1.2),(T.shift k z.2.1,T.shift k z.2.2)) *
        fourVertexDerivative C k z
    unfold fourVertexDerivative
    rw [C.add k l z.1.1,C.add k l z.2.2,C.add k l z.1.2,C.add k l z.2.1]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ac_rfl

end

end OddLogChowla

end
