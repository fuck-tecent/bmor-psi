import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCommonParallelBlockLift
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAllClosedLayerFaceLifts
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantFiberPhaseDescent
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Algebra.Group.Neighborhood
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactOrbitTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasuredPhaseMotionTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRelativeCompactOrbitModel

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X V : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : StationaryIntAction X μ} [MeasurableSpace V] {ζ : Measure V} {R : StationaryIntAction V ζ}
  {d : ℕ} {A : AbelianCornerCover d T R} (F : CriticalCubeTransfer A) {G : Type*} [Group G]
  {M : MeasuredGroupRepresentatives G X μ}

theorem FixesInvariants.invariantCode {u : X → X} (h : FixesInvariants T u) :
    invariantFieldCode T ∘ u =ᵐ[μ] invariantFieldCode T := by
  let p := invariantFieldCode T
  obtain ⟨q,hq⟩ := exists_injective_unitObservation LawSignal
  have hp : Measurable p := (invariantFieldCode_measurable T).mono (MeasurableSpace.invariants_le _) le_rfl
  have hs : p ∘ T.shift 1 =ᵐ[μ] p := ae_of_all _ (invariantFieldCode_shift T 1)
  exact (h (q.pullback p hp) (hs.fun_comp q.val)).mono fun _ hz => hq hz

/-- One group-valued lift on the full critical cube gives a diagonal
which fixes the invariant field of every actual cube of the extension. -/
theorem CriticalCubeTransfer.diagonal_motion_all_cubes (hd : HasDiagonalCubeAction T M)
    (g : G) (b : X → A.Fiber) (hb : Measurable b)
    (h : ∀ᵐ z ∂(fullCubeCoordinates (d+1) T).cube.measure,
      F.val (cubeBlockMap T (d+1) (M.act g) 0 z) = standardBlockMultiplier T (d+1) 0 b z*F.val z) (n : ℕ) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := (fullCubeCoordinates n E).cube
    let U := vertexwiseCubeMap E n (fun _ => fiberPhaseMotion A (M.act g) b)
    MeasurePreserving U P.measure P.measure ∧ FixesInvariants P.diagonal U := by
  let label (k : ℕ) : CubeLiftLabels X A.Fiber k := fun _ => (M.act g,b)
  let fam (k : ℕ) : Set (CubeLiftLabels X A.Fiber k) := {label k}
  apply A.all_cube_face_lifts F.val F.measurable F.signed fam _ _ _ _ _ n (label n) rfl
  · rintro k u (rfl : u = label (k+1)) c
    rfl
  · rintro k u (rfl : u = label k) i
    rfl
  · rintro k u (rfl : u = label k)
    exact ⟨(hd k g).1,(hd k g).2.invariantCode⟩
  · rintro u (rfl : u = label 0) v
    exact hb
  · rintro u (rfl : u = label (d+1))
    exact h

/-- Use the concrete representatives of the new action, which can differ
from the lifted maps on a different null set for each parameter. -/
theorem CriticalCubeTransfer.diagonal_action_of_exact_lifts {H : Type*} [Group H]
    (N : MeasuredGroupRepresentatives H (X × A.Fiber) (μ.prod (compactHaarProbability A.Fiber)))
    (hd : HasDiagonalCubeAction T M) (h : ∀ h : H, ∃ (g : G) (b : X → A.Fiber), Measurable b ∧
      N.act h =ᵐ[μ.prod (compactHaarProbability A.Fiber)] fiberPhaseMotion A (M.act g) b ∧
      ∀ᵐ z ∂(fullCubeCoordinates (d+1) T).cube.measure,
        F.val (cubeBlockMap T (d+1) (M.act g) 0 z) = standardBlockMultiplier T (d+1) 0 b z*F.val z) :
    HasDiagonalCubeAction (A.cocycle.groupLift (compactHaarProbability A.Fiber)) N := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  intro n k
  obtain ⟨g,b,hb,he,hb'⟩ := h k
  have h₀ := F.diagonal_motion_all_cubes hd g b hb hb' n
  have h₁ := vertexwiseCubeMap_congr_ae E n (f := fun _ => N.act k) (g := fun _ => fiberPhaseMotion A (M.act g) b)
    (fun _ => he)
  exact ⟨⟨vertexwiseCubeMap_measurable E _ _ (fun _ => (N.preserves k).measurable),(Measure.map_congr h₁).trans h₀.1.map_eq⟩,
    fun f hf => (h₁.fun_comp f.val).trans (h₀.2 f hf)⟩

/-- Faithfulness and diagonal cube propagation give the required precise
step bound on the actual lifting group. -/
theorem lowerCentral_eq_bot_of_diagonal_action (n : ℕ) (hp : cornerFactor (n+1) T = (inferInstance : MeasurableSpace X))
    (hf : ∀ g : G, M.act g =ᵐ[μ] id → g = 1) (hd : HasDiagonalCubeAction T M) :
    (⊤ : Subgroup G).lowerCentralSeries n = ⊥ := by
  obtain ⟨h,hclass⟩ := pure_cube_face_action_nilpotent T M n hp hf (fun t ht g =>
    (sides_of_diagonal_cube_fix T M n (hd n) t ht g).1)
  let _ := h
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hclass

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {X Z V G ι : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : StationaryIntAction X μ} [MeasurableSpace Z] [StandardBorelSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
  {W : StationaryIntAction Z ν} [MeasurableSpace V] {ζ : Measure V} {R : StationaryIntAction V ζ}
  {d : ℕ} (A : AbelianCornerCover.{0} d T R) [Group G]
  (M : MeasuredGroupRepresentatives G X μ) (B : MeasuredGroupRepresentatives G Z ν)

/-- A synchronized presentation of the actual full diagonal lift group
for one critical transfer in a finite toral extension. -/
structure TorusDiagonalLiftPresentation (ι : Type) [Fintype ι] where
  chart : SpatialFaceLiftChart T W M B
  transfer : CriticalCubeTransfer A
  fiber : A.Fiber ≃* (ι → Circle)
  continuous : Continuous fiber
  continuous_inv : Continuous fiber.symm
  diagonal : HasDiagonalCubeAction T M

variable {A M B} [Fintype ι] (D : TorusDiagonalLiftPresentation (W := W) A M B ι)

namespace TorusDiagonalLiftPresentation

abbrev scalar (i : ι) : Subgroup B.PhaseMotion := D.chart.coordinateFaceGroups D.transfer D.fiber D.continuous (d+1) 0 rfl
  (fun g => (D.diagonal (d+1) g).1) i
abbrev lifts := B.synchronizedFaceLifts D.scalar
abbrev base : D.lifts →* G := B.faceLiftBase D.scalar
abbrev coord (i : ι) : D.lifts →* B.PhaseMotion := B.faceLiftCoord D.scalar i

theorem right (i : ι) (h : D.lifts) : (D.coord i h).right = D.base h := (h.property i).1

def phase (h : D.lifts) (x : X) := D.fiber.symm (fun i => B.sourcePhase (D.coord i h) (D.chart.code x))

theorem phase_measurable (h : D.lifts) : Measurable (D.phase h) := D.continuous_inv.measurable.comp
  (Measurable.of_eval fun i => (B.sourcePhase (D.coord i h)).measurable.comp D.chart.projects.measurable)

theorem exact_phase (h : D.lifts) : ∀ᵐ z ∂(fullCubeCoordinates (d+1) T).cube.measure,
    D.transfer.val (cubeBlockMap T (d+1) (M.act (D.base h)) 0 z) =
      standardBlockMultiplier T (d+1) 0 (D.phase h) z*D.transfer.val z := by
  apply (D.chart.coordinate_faces_iff D.transfer D.fiber D.continuous (d+1) 0 rfl
    (fun g => (D.diagonal (d+1) g).1) (D.base h) (fun i => D.coord i h) (fun i => D.right i h) (D.phase h) ?_).mp
    (fun i => (h.property i).2)
  exact fun i => ae_of_all _ fun x => (congrFun (D.fiber.apply_symm_apply (fun k => B.sourcePhase (D.coord k h) (D.chart.code x))) i).symm

def spatialPhase (b : X → A.Fiber) (hb : Measurable b) (i : ι) : Z →ₘ[ν] Circle :=
  AEEqFun.mk (fun z => D.fiber (b (D.chart.readout z)) i)
    ((measurable_pi_apply i).comp (D.continuous.measurable.comp (hb.comp D.chart.readout_measurable))).aestronglyMeasurable

omit [StandardBorelSpace Z] [IsProbabilityMeasure ν] in
theorem spatialPhase_code (b : X → A.Fiber) (hb : Measurable b) (i : ι) :
    (D.spatialPhase b hb i ∘ D.chart.code) =ᵐ[μ] fun x => D.fiber (b x) i := by
  have hv : (fun z => D.spatialPhase b hb i z) =ᵐ[ν] fun z => D.fiber (b (D.chart.readout z)) i := AEEqFun.coeFn_mk _ _
  filter_upwards [D.chart.projects.quasiMeasurePreserving.ae hv,D.chart.decode] with x hx hy
  exact hx.trans (congrArg (fun y => D.fiber (b y) i) hy)

/-- Install a specified multiplier as an element of the lifting group.
This is used for the actual time, where an arbitrary section would lose the time multiplier. -/
def ofPhase (g : G) (b : X → A.Fiber) (hb : Measurable b)
    (h : ∀ᵐ z ∂(fullCubeCoordinates (d+1) T).cube.measure, D.transfer.val (cubeBlockMap T (d+1) (M.act g) 0 z) =
      standardBlockMultiplier T (d+1) 0 b z*D.transfer.val z) : D.lifts := by
  let m (i : ι) := B.phaseMotionOfSource g (D.spatialPhase b hb i)
  have km := (D.chart.coordinate_faces_iff D.transfer D.fiber D.continuous (d+1) 0 rfl
    (fun t => (D.diagonal (d+1) t).1) g m (fun _ => rfl) b (fun i => by
      rw [show B.sourcePhase (m i) = D.spatialPhase b hb i from B.sourcePhase_ofSource _ _]
      exact D.spatialPhase_code b hb i)).mpr h
  exact ⟨(g,m),fun i => ⟨rfl,km i⟩⟩

theorem phase_ofPhase (g : G) (b : X → A.Fiber) (hb : Measurable b) (h) :
    D.phase (D.ofPhase g b hb h) =ᵐ[μ] b := by
  filter_upwards [ae_all_iff.mpr (D.spatialPhase_code b hb)] with x hx
  apply D.fiber.injective
  funext i
  unfold phase
  rw [D.fiber.apply_symm_apply]
  change B.sourcePhase (B.phaseMotionOfSource g (D.spatialPhase b hb i)) (D.chart.code x) = _
  rw [B.sourcePhase_ofSource]
  exact hx i

def timeLift (a : G) (ha : M.act a =ᵐ[μ] T.shift 1) : D.lifts :=
  D.ofPhase a (A.cocycle.val 1) (A.cocycle.measurable 1) (D.transfer.time_diagonal_exact a ha)

theorem timeLift_phase (a : G) (ha : M.act a =ᵐ[μ] T.shift 1) :
    D.phase (D.timeLift a ha) =ᵐ[μ] A.cocycle.val 1 := D.phase_ofPhase _ _ _ _

end TorusDiagonalLiftPresentation

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter Topology

noncomputable section

variable {X Z V G ι : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : StationaryIntAction X μ} [MeasurableSpace Z] [StandardBorelSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
  {W : StationaryIntAction Z ν} [MeasurableSpace V] {ζ : Measure V} {R : StationaryIntAction V ζ}
  {d : ℕ} {A : AbelianCornerCover.{0} d T R} [Group G]
  {M : MeasuredGroupRepresentatives G X μ} {B : MeasuredGroupRepresentatives G Z ν}
  [Fintype ι] (D : TorusDiagonalLiftPresentation (W := W) A M B ι)

namespace TorusDiagonalLiftPresentation

/-- Actual constant gauges in the common torus, all having trivial base action. -/
def vertical : (ι → Circle) →* D.lifts := by
  let k : Circle →* (Z →ₘ[ν] Circle) := ⟨⟨AEEqFun.const Z,rfl⟩,fun _ _ => rfl⟩
  let m (i : ι) : (ι → Circle) →* B.PhaseMotion := SemidirectProduct.inl.comp (k.comp (Pi.evalMonoidHom _ i))
  let v := (1 : (ι → Circle) →* G).prod (MonoidHom.pi m)
  apply v.codRestrict D.lifts
  intro u i
  refine ⟨rfl,?_⟩
  change m i u ∈ D.chart.scalarFaceGroup (d+1) 0 _ _ _
  apply (D.chart.mem_scalarFaceGroup (d+1) 0 (fun g => (D.diagonal (d+1) g).1)
    (fun z => D.fiber (D.transfer.val z) i) _ (m i u)).mpr
  have h := cubeBlockMap_congr_ae T (d+1) 0 M.one_ae
  rw [cubeBlockMap_identity] at h
  filter_upwards [h] with z hz
  have hsrc : B.sourcePhase (m i u) = AEEqFun.const Z (u i) := rfl
  rw [hsrc,show (⇑(AEEqFun.const Z (u i) : Z →ₘ[ν] Circle) ∘ D.chart.code) = (fun _ : X => u i) from
    funext fun x => AEEqFun.coeFn_const_eq _ _ _]
  change D.fiber (D.transfer.val (cubeBlockMap T (d+1) (M.act 1) 0 z)) i =
    alternatingCubeHom (d+1) (fun _ => u i)*D.fiber (D.transfer.val z) i
  rw [show cubeBlockMap T (d+1) (M.act 1) 0 z = z from hz]
  have eq : alternatingCubeHom (d+1) (fun _ => u i) = 1 := div_self' _
  rw [eq,one_mul]

theorem base_vertical (u : ι → Circle) : D.base (D.vertical u) = 1 := rfl

theorem vertical_left (u : ι → Circle) (i : ι) : (D.coord i (D.vertical u)).left = AEEqFun.const Z (u i) := rfl

theorem vertical_commute (h : D.lifts) (u : ι → Circle) : Commute h (D.vertical u) := by
  apply Subtype.ext
  refine Prod.ext (mul_one _ |>.trans (one_mul _).symm) (funext fun i => SemidirectProduct.ext ?_ ?_)
  · change (D.coord i h).left*B.phaseTranslate _ (AEEqFun.const Z (u i)) =
      AEEqFun.const Z (u i)*B.phaseTranslate 1 (D.coord i h).left
    rw [B.phaseTranslate_const,B.phaseTranslate_one,mul_comm]
  · exact (mul_one _).trans (one_mul _).symm

theorem vertical_injective : Injective D.vertical := by
  intro u v h
  funext i
  have he := congrArg (fun t : D.lifts => (D.coord i t).left) h
  change AEEqFun.const Z (u i) = (AEEqFun.const Z (v i) : Z →ₘ[ν] Circle) at he
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure ν
  simpa only [AEEqFun.coeFn_const_eq] using congrArg (fun k : Z →ₘ[ν] Circle => k z) he

/-- A kernel element satisfies the genuine phase-polynomial identity in
each coordinate on the original base. -/
theorem kernel_polynomial (h : D.base.ker) (i : ι) :
    phasePullAlong D.chart.projects (D.coord i h.val).left ∈ cubePhaseKernel T (d+1) := by
  let m := D.coord i h.val
  let f (z : (fullCubeCoordinates (d+1) T).cube.Space) := D.fiber (D.transfer.val z) i
  let p := phasePullAlong D.chart.projects m.left
  have hr : m.right = 1 := (D.right i _).trans h.property
  have hq : B.sourcePhase m = m.left := by unfold MeasuredGroupRepresentatives.sourcePhase; rw [hr,inv_one,B.phaseTranslate_one]
  have eq := (D.chart.mem_scalarFaceGroup (d+1) 0 (fun g => (D.diagonal (d+1) g).1) f _ m).mp ((h.val.property i).2)
  rw [hr,hq] at eq
  have hb : (fun x => p x) =ᵐ[μ] m.left ∘ D.chart.code := AEEqFun.coeFn_compMeasurePreserving _ D.chart.projects
  have ht := cubeBlockMap_congr_ae T (d+1) 0 M.one_ae
  rw [cubeBlockMap_identity] at ht
  apply AEEqFun.ext
  filter_upwards [cubePhaseHom_value T (d+1) p,standardBlockMultiplier_congr_ae T (d+1) 0 hb,ht,eq] with z h₁ h₂ h₃ h₄
  rw [AEEqFun.coeFn_one_eq]
  change cubePhaseHom T (d+1) p z = 1
  rw [show f (cubeBlockMap T (d+1) (M.act 1) 0 z) = f z from congrArg f h₃] at h₄
  exact h₁.trans (h₂.trans (mul_right_cancel ((h₄.symm).trans (one_mul (f z)).symm)))

theorem mem_vertical_iff (h : D.base.ker) : h.val ∈ D.vertical.range ↔
    ∀ i, phasePullAlong D.chart.projects (D.coord i h.val).left ∈ constantCirclePhases μ := by
  constructor
  · rintro ⟨u,hu⟩ i
    rw [←hu,D.vertical_left]
    exact ⟨u i,rfl⟩
  · intro hh
    choose u hu using hh
    refine ⟨u,Subtype.ext (Prod.ext h.property.symm (funext fun i => SemidirectProduct.ext ?_ (by
      change 1 = (D.coord i h.val).right; exact ((D.right i _).trans h.property).symm)))⟩
    change AEEqFun.const Z (u i) = (D.coord i h.val).left
    apply AEEqFun.ext
    apply ae_eq_of_comp_cover D.chart.projects (AEEqFun.const Z (u i)).measurable (D.coord i h.val).left.measurable
    have hv := AEEqFun.coeFn_compMeasurePreserving (D.coord i h.val).left D.chart.projects
    filter_upwards [hv] with x hx
    change (AEEqFun.const Z (u i) : Z →ₘ[ν] Circle) (D.chart.code x) = _
    rw [AEEqFun.coeFn_const_eq]
    have hu' : (AEEqFun.const X (u i) : X →ₘ[μ] Circle) = phasePullAlong D.chart.projects (D.coord i h.val).left := hu i
    have he := congrArg (fun t : X →ₘ[μ] Circle => t x) hu'
    rw [AEEqFun.coeFn_const_eq] at he
    exact he.trans hx

variable [TopologicalSpace G]

theorem continuous_vertical : Continuous D.vertical := by
  apply Continuous.subtype_mk
  apply continuous_const.prodMk
  apply continuous_pi
  intro i
  apply B.phaseMotionHomeomorph.isInducing.continuous_iff.mpr
  exact ((continuous_circlePhaseConst ν).comp (continuous_apply i)).prodMk continuous_const

theorem open_vertical_kernel (hE : Ergodic (T.shift 1) μ) :
    IsOpen (D.vertical.range.subgroupOf D.base.ker : Set D.base.ker) := by
  let f (i : ι) (h : D.base.ker) : cubePhaseKernel T (d+1) :=
    ⟨phasePullAlong D.chart.projects (D.coord i h.val).left,D.kernel_polynomial h i⟩
  have hc (i : ι) : Continuous (f i) := ((continuous_phasePullAlong D.chart.projects).comp
    (B.continuous_phaseMotion_left.comp ((B.continuous_faceLiftCoord D.scalar i).comp continuous_subtype_val))).subtype_mk _
  have eq : (D.vertical.range.subgroupOf D.base.ker : Set D.base.ker) =
      ⋂ i, f i ⁻¹' ((constantCirclePhases μ).subgroupOf (cubePhaseKernel T (d+1)) : Set _) := by
    ext h
    rw [mem_iInter]
    exact D.mem_vertical_iff h
  rw [eq]
  exact isOpen_iInter_of_finite fun i => (cubePhaseConstants_open T hE (d+1)).preimage (hc i)

end TorusDiagonalLiftPresentation

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology Pointwise

noncomputable section

variable {H G : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A continuous surjection from a Polish group onto a locally compact
Polish group is open. Its Borel section detects the image of every open set. -/
theorem polish_haar_projection_open (p : H →* G) (hp : Continuous p) (hs : Surjective p) : IsOpenMap p := by
  borelize H
  obtain ⟨_,s,hsm,hsp⟩ := polish_lift_borel_section p hp
  have hr (g : G) : p (s g) = g := hsp g (hs g)
  have him (U : Set H) (hU : IsOpen U) : MeasurableSet (p '' U) := by
    have eq : p '' U = s ⁻¹' {x : H | ∃ y ∈ U, p y = p x} := by
      ext g
      change (∃ y ∈ U, p y = g) ↔ ∃ y ∈ U, p y = p (s g)
      rw [hr]
    exact eq ▸ hsm (isOpen_lift_saturation p hU).measurableSet
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one,Filter.le_map_iff]
  intro O hO
  obtain ⟨V,hV,_,hVi,hVV⟩ := exists_closed_nhds_one_inv_eq_mul_subset hO
  let U := interior V
  let E := p '' U
  have hU : U ∈ 𝓝 (1 : H) := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV)
  obtain ⟨D,hD,hcov⟩ : ∃ D : Set H, D.Countable ∧ ⋃ x ∈ D, x • U = univ :=
    countable_cover_nhds (fun x => by simpa using smul_mem_nhds_smul x hU)
  have hcov' : ⋃ x ∈ D, p x • E = univ := by
    apply eq_univ_iff_forall.mpr
    intro g
    obtain ⟨h,rfl⟩ := hs g
    obtain ⟨x,hx,w,hw,hw'⟩ := mem_iUnion₂.mp (show h ∈ ⋃ x ∈ D, x • U from hcov ▸ mem_univ _)
    exact mem_iUnion₂.mpr ⟨x,hx,p w,⟨w,hw,rfl⟩,by rw [←hw']; exact (map_mul p x w).symm⟩
  let m : Measure G := Measure.haar
  have hpos : 0 < m E := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have he : m (⋃ x ∈ D, p x • E) = 0 := (measure_biUnion_null_iff hD).mpr (fun x _ => by rwa [measure_smul])
    have hm : m ≠ 0 := NeZero.ne _
    exact hm (by simpa [hcov'] using he)
  apply mem_of_superset (Measure.div_mem_nhds_one_of_haar_pos m E (him U isOpen_interior) hpos)
  calc
    E / E = p '' (U / U) := (Set.image_div p).symm
    _ ⊆ p '' O := image_mono ((div_subset_div interior_subset interior_subset).trans (by
      simpa only [div_eq_mul_inv,hVi] using hVV))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Topology
open scoped Pointwise

noncomputable section

variable {H G U : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group G] [TopologicalSpace G] [Group U] [TopologicalSpace U] [IsTopologicalGroup U]

/-- A local equivariant gauge and an open kernel subgroup give concrete
product coordinates near the identity. Both the compact and the connected
neighborhoods of the base can consequently be lifted. -/
theorem exists_open_lift_product (p : H →* G) (hp : Continuous p) (ho : IsOpenMap p)
    (i : U →* H) (hi : Continuous i) (hi₀ : ∀ u, p (i u) = 1)
    (hk : ∀ᶠ h in 𝓝 (1:H), p h = 1 → h ∈ i.range)
    (q : H → U) (S : Set H) (hS : IsOpen S) (hS₁ : (1:H) ∈ S)
    (hq : ∀ h ∈ S, ContinuousAt q h) (he : ∀ h ∈ S, ∀ u, q (i u*h) = u*q h) :
    ∃ D : Set H, IsOpen D ∧ (1:H) ∈ D ∧ IsOpenEmbedding (fun z : D => (p z.val,q z.val)) := by
  obtain ⟨V,hV,_,hVi,hVV⟩ := exists_closed_nhds_one_inv_eq_mul_subset hk
  let D := interior V ∩ S
  have hD : IsOpen D := isOpen_interior.inter hS
  have h1 : (1 : H) ∈ D := ⟨mem_interior_iff_mem_nhds.mpr hV,hS₁⟩
  let f (z : D) := (p z.val,q z.val)
  have hq' : Continuous (fun z : D => q z.val) := continuous_iff_continuousAt.mpr fun z =>
    (hq z.val z.property.2).comp continuous_subtype_val.continuousAt
  have hf : Continuous f := (hp.comp continuous_subtype_val).prodMk hq'
  have hinj : Injective f := by
    intro x y h
    have hh : p (x.val/y.val) = 1 := by rw [map_div,show p x.val = p y.val from congrArg Prod.fst h,div_self']
    have hd : x.val/y.val ∈ V/V := div_mem_div (interior_subset x.property.1) (interior_subset y.property.1)
    rw [div_eq_mul_inv,hVi] at hd
    obtain ⟨u,hu⟩ := hVV hd hh
    have hu' : i u*y.val = x.val := (div_eq_iff_eq_mul.mp hu.symm).symm
    have hu₁ : u = 1 := mul_right_cancel ((he y.val y.property.2 u).symm.trans
      ((congrArg q hu').trans ((congrArg Prod.snd h).trans (one_mul _).symm)))
    exact Subtype.ext (by simpa only [hu₁,map_one,one_mul] using hu'.symm)
  refine ⟨D,hD,h1,IsOpenEmbedding.of_continuous_injective_isOpenMap hf hinj ?_⟩
  intro O hO
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let move (z : H × U) := i (z.2/(q z.1))*z.1
  have hm : ContinuousAt move (x.val,q x.val) :=
    (hi.continuousAt.comp (continuous_snd.continuousAt.div' ((hq x.val x.property.2).comp
      (f := Prod.fst) (x := (x.val,q x.val)) continuous_fst.continuousAt))).mul
      continuous_fst.continuousAt
  have hm₀ : move (x.val,q x.val) = x.val := by simp only [move,div_self',map_one,one_mul]
  have hO' := (hD.isOpenMap_subtype_val O hO).mem_nhds (mem_image_of_mem Subtype.val hx)
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hm.preimage_mem_nhds (hm₀.symm ▸ hO'))
  apply mem_nhds_prod_iff.mpr
  refine ⟨p '' (A ∩ S),ho.image_mem_nhds (inter_mem hA (hS.mem_nhds x.property.2)),B,hB,?_⟩
  rintro ⟨_,u⟩ ⟨⟨y,hy,rfl⟩,hu⟩
  obtain ⟨w,hw,hw'⟩ := hAB (show (y,u) ∈ A ×ˢ B from ⟨hy.1,hu⟩)
  refine ⟨w,hw,Prod.ext ?_ ?_⟩
  · change p w.val = p y
    rw [hw']; change p (i (u/q y)*y) = p y
    rw [map_mul,hi₀,one_mul]
  · change q w.val = u
    rw [hw']; exact (he y hy.2 _).trans (div_mul_cancel _ _)

omit [Group G] [Group U] [IsTopologicalGroup U] in
/-- An open product chart at the identity supplies local compactness and
local connectedness throughout the topological group. -/
theorem lift_local_topology_of_product {D : Set H} (hD : IsOpen D) (h1 : (1:H) ∈ D)
    [LocallyCompactSpace G] [LocallyCompactSpace U] [LocallyConnectedSpace G] [LocallyConnectedSpace U]
    {f : D → G × U} (hf : IsOpenEmbedding f) : LocallyCompactSpace H ∧ LocallyConnectedSpace H := by
  let _ : LocallyCompactSpace D := hf.locallyCompactSpace
  let _ : LocallyConnectedSpace D := hf.locallyConnectedSpace
  let x : D := ⟨1,h1⟩
  obtain ⟨K,hK,hx,_⟩ := exists_compact_subset (U := (univ : Set D)) isOpen_univ (mem_univ x)
  have hk' : Subtype.val '' K ∈ 𝓝 (1:H) := hD.isOpenMap_subtype_val.image_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨(hK.image continuous_subtype_val).locallyCompactSpace_of_mem_nhds_of_group hk',locallyConnected_of_one_basis ?_⟩
  intro O hO
  obtain ⟨V,hV,hc,hVO⟩ := locallyConnectedSpace_iff_connected_subsets.mp (inferInstance : LocallyConnectedSpace D) x
    (Subtype.val ⁻¹' O) (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
  exact ⟨Subtype.val '' V,hD.isOpenMap_subtype_val.image_mem_nhds hV,hc.image _ continuous_subtype_val.continuousOn,
    image_subset_iff.mpr hVO⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter Topology

noncomputable section

variable {X Z V G ι : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : StationaryIntAction X μ} [MeasurableSpace Z] [StandardBorelSpace Z] [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
  {ν : Measure Z} [IsProbabilityMeasure ν] {W : StationaryIntAction Z ν} [MeasurableSpace V] {ζ : Measure V}
  {R : StationaryIntAction V ζ} {d : ℕ} {A : AbelianCornerCover.{0} d T R} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {M : MeasuredGroupRepresentatives G X μ} {B : MeasuredGroupRepresentatives G Z ν}
  [Fintype ι] (D : TorusDiagonalLiftPresentation (W := W) A M B ι) (hB : Continuous (fun z : G × Z => B.act z.1 z.2))

namespace TorusDiagonalLiftPresentation

include hB in
omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem polish_lifts : PolishSpace D.lifts :=
  (B.isClosed_synchronizedFaceLifts D.scalar (fun _ =>
    D.chart.isClosed_scalarFaceGroup (d+1) 0 (fun g => (D.diagonal (d+1) g).1) hB _ _)).polishSpace

include hB in
/-- Local product coordinates on the actual synchronized lift group from
the polar directions of its coordinate phase means. -/
theorem local_topology [LocallyConnectedSpace G] (hE : Ergodic (T.shift 1) μ) (hs : Surjective D.base) :
    IsOpenMap D.base ∧ LocallyCompactSpace D.lifts ∧ LocallyConnectedSpace D.lifts := by
  let _ := B.phaseMotion_topologicalGroup hB
  let _ : PolishSpace D.lifts := D.polish_lifts hB
  let U := ι → Circle
  let _ : LocallyConnectedSpace U := locallyConnected_of_torus_embedding (MonoidHom.id U) continuous_id injective_id
  let m (i : ι) (h : D.lifts) := circlePhaseMean ν (D.coord i h).left
  have hm (i : ι) : Continuous (m i) := (continuous_circlePhaseMean ν).comp
    (B.continuous_phaseMotion_left.comp (B.continuous_faceLiftCoord D.scalar i))
  have hscale (i : ι) (u : U) (h : D.lifts) : m i (D.vertical u*h) = (u i:ℂ)*m i h := by
    change circlePhaseMean ν (AEEqFun.const Z (u i)*B.phaseTranslate 1 (D.coord i h).left) = _
    rw [B.phaseTranslate_one,circlePhaseMean_const_mul]
  let S := ⋂ i : ι, {h : D.lifts | m i h ≠ 0}
  have hS : IsOpen S := isOpen_iInter_of_finite fun i => isOpen_ne_fun (hm i) continuous_const
  have hS₁ : (1:D.lifts) ∈ S := mem_iInter.mpr fun i => by
    change circlePhaseMean ν 1 ≠ 0
    rw [circlePhaseMean_one]; exact one_ne_zero
  let q (h : D.lifts) (i : ι) := meanDirection (m i h)
  have hq (h : D.lifts) (hh : h ∈ S) : ContinuousAt q h := continuousAt_pi.mpr fun i =>
    (continuousAt_meanDirection_of_ne (mem_iInter.mp hh i)).comp (hm i).continuousAt
  have hqv (h : D.lifts) (hh : h ∈ S) (u : U) : q (D.vertical u*h) = u*q h := by
    funext i
    exact (congrArg meanDirection (hscale i u h)).trans (meanDirection_circle_mul _ (mem_iInter.mp hh i))
  have hp := B.continuous_faceLiftBase D.scalar
  have ho := polish_haar_projection_open D.base hp hs
  have hk : ∀ᶠ h in 𝓝 (1:D.lifts), D.base h = 1 → h ∈ D.vertical.range := by
    obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp (D.open_vertical_kernel hE)
    have h1 : (1:D.lifts) ∈ O := (Set.ext_iff.mp he (1:D.base.ker)).mpr ((D.vertical.range.subgroupOf D.base.ker).one_mem)
    filter_upwards [hO.mem_nhds h1] with h hh
    intro heq
    exact (Set.ext_iff.mp he (⟨h,heq⟩ : D.base.ker)).mp hh
  obtain ⟨V,hV,h₁,hf⟩ := exists_open_lift_product D.base hp ho D.vertical D.continuous_vertical D.base_vertical hk q S hS hS₁ hq hqv
  exact ⟨ho,lift_local_topology_of_product hV h₁ hf⟩

end TorusDiagonalLiftPresentation

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {H G Y ι : Type} [Group H] [Group G] [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [Fintype ι] (A : MeasuredGroupRepresentatives G Y η)

omit [IsProbabilityMeasure η] in
theorem MeasuredGroupRepresentatives.sourcePhase_mul_value (m n : A.PhaseMotion) :
    ∀ᵐ y ∂η, A.sourcePhase (m*n) y = A.sourcePhase m (A.act n.right y)*A.sourcePhase n y := by
  rw [A.sourcePhase_mul]
  filter_upwards [AEEqFun.coeFn_mul (A.phaseTranslate n.right⁻¹ (A.sourcePhase m)) (A.sourcePhase n),
    AEEqFun.coeFn_compMeasurePreserving (A.sourcePhase m) (A.preserves n.right⁻¹⁻¹)] with y he hg
  have heval : A.phaseTranslate n.right⁻¹ (A.sourcePhase m) y = A.sourcePhase m (A.act n.right y) :=
    hg.trans (congrArg (fun g : G => A.sourcePhase m (A.act g y)) (inv_inv n.right))
  exact he.trans (congrArg (fun v : Circle => v * A.sourcePhase n y) heval)

variable (p : H →* G) (L : ι → H →* A.PhaseMotion) (hp : ∀ i g, (L i g).right = p g)

/-- The concrete spatial representative of synchronized measured phase
motions uses the multiplier at the source in every torus coordinate. -/
def spatialPhaseGauge (g : H) (z : Y × (ι → Circle)) : Y × (ι → Circle) :=
  (A.act (p g) z.1, (fun i => A.sourcePhase (L i g) z.1)*z.2)

/-- The synchronized lifts act in measure on the original full product
Haar extension. Composition holds simultaneously in all coordinates. -/
def measuredPhaseGaugeAction :
    MeasuredGroupRepresentatives H (Y × (ι → Circle)) (η.prod (compactHaarProbability (ι → Circle))) := by
  let ν := η.prod (compactHaarProbability (ι → Circle))
  have hfst : MeasurePreserving Prod.fst ν η := measurePreserving_fst
  refine {
    act := spatialPhaseGauge A p L
    preserves := ?_
    one_ae := ?_
    mul_ae := ?_ }
  · intro g
    apply (A.preserves (p g)).skew_product (g := fun y u => (fun i => A.sourcePhase (L i g) y)*u)
    · apply Measurable.mul _ measurable_snd
      exact Measurable.of_eval (fun i => (A.sourcePhase (L i g)).measurable.comp measurable_fst)
    · exact ae_of_all _ (fun y => (measurePreserving_mul_left (compactHaarProbability (ι → Circle))
        (fun i => A.sourcePhase (L i g) y)).map_eq)
  · filter_upwards [hfst.quasiMeasurePreserving.ae A.one_ae] with z hz
    apply Prod.ext
    · simpa only [spatialPhaseGauge,map_one,id_eq] using hz
    · funext i
      change A.sourcePhase (L i 1) z.1*z.2 i = z.2 i
      rw [map_one,show A.sourcePhase (1 : A.PhaseMotion) = 1 from map_one _,AEEqFun.coeFn_one_eq,one_mul]
  · intro g h
    have hphase (i : ι) := A.sourcePhase_mul_value (L i g) (L i h)
    filter_upwards [hfst.quasiMeasurePreserving.ae (A.mul_ae (p g) (p h)),
      hfst.quasiMeasurePreserving.ae (ae_all_iff.mpr hphase)] with z hbase hz
    apply Prod.ext
    · change A.act (p (g*h)) z.1 = _
      rw [map_mul]
      exact hbase
    · funext i
      change A.sourcePhase (L i (g*h)) z.1 * z.2 i =
        A.sourcePhase (L i g) (A.act (p h) z.1) * (A.sourcePhase (L i h) z.1 * z.2 i)
      rw [map_mul,hz i,hp i h,mul_assoc]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter Topology MeasureTheory TopologicalSpace

noncomputable section

variable {H Y V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (A : MeasuredGroupRepresentatives H X μ) (m : Measure H) [m.IsHaarMeasure] [SFinite m]

/-- A single bounded observable with a continuous Hilbert orbit has a
strict compact code and a Borel decoder of the original observable. -/
theorem MeasuredGroupRepresentatives.decodable_real_orbit
    [MeasurableSpace (WeakTestBall (Lp ℝ 1 m))] [BorelSpace (WeakTestBall (Lp ℝ 1 m))]
    (v : Lp ℝ 2 μ) (hv : ∀ᵐ x ∂μ, |v x| ≤ 1) (hc : Continuous (fun h => A.realKoopman h v)) :
    ∃ b : X → WeakTestBall (Lp ℝ 1 m), Measurable b ∧
      (∀ h, ∀ᵐ x ∂μ, b (A.act h x) = weakTestMove (leftHaarTest m) h (b x)) ∧
      ∃ r : WeakTestBall (Lp ℝ 1 m) → ℝ, Measurable r ∧ r ∘ b =ᵐ[μ] ⇑v := by
  obtain ⟨b,hb,he,hg⟩ := A.exists_weak_orbit_code m v hv hc
  exact ⟨b,hb,hg,recover_weak_test_observable _ b he v (A.mem_closure_range_smoothing m v hc)⟩

variable [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction H Y] [ContinuousSMul H Y] [MeasurableSpace V] [Nonempty V] {η : Measure Y} [η.IsOpenPosMeasure]

/-- It suffices to prove continuity for a separating family of bounded
fiber coordinates. The base is already present as a continuous factor. -/
theorem relative_model_of_fiber_coordinates {ι : Type} [Countable ι] [m.InnerRegularCompactLTTop]
    {ν : Measure (Y × V)} [IsProbabilityMeasure ν] (B : MeasuredGroupRepresentatives H (Y × V) ν)
    (hp : MeasurePreserving Prod.fst ν η) (hpg : ∀ h, ∀ᵐ z ∂ν, (B.act h z).1 = h • z.1)
    (e : V → ι → ℝ) (he : MeasurableEmbedding e) (v : ι → Lp ℝ 2 ν)
    (hval : ∀ i, ∀ᵐ z ∂ν, v i z = e z.2 i) (hv : ∀ i, ∀ᵐ z ∂ν, |v i z| ≤ 1)
    (hc : ∀ i, Continuous (fun g => B.realKoopman g (v i))) : Nonempty (RelativeCompactOrbitModel B Prod.fst η) := by
  let _ : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let W := WeakTestBall (Lp ℝ 1 m)
  let _ : MeasurableSpace W := borel _
  let _ : BorelSpace W := ⟨rfl⟩
  let _ : MulAction H W := haarWeakTestAction m
  let _ : ContinuousSMul H W := ⟨continuous_haar_weakTestMove m⟩
  choose b hb hg d hd hdec using fun i => B.decodable_real_orbit m (v i) (hv i) (hc i)
  let k (z : Y × V) := (z.1,fun i => b i z)
  have hk : Measurable k := measurable_fst.prodMk (Measurable.of_eval hb)
  have hkg (h : H) : ∀ᵐ z ∂ν, k (B.act h z) = h • k z := by
    filter_upwards [hpg h,ae_all_iff.mpr (fun i => hg i h)] with z hy h
    exact Prod.ext hy (funext h)
  obtain ⟨r,hr,hle⟩ := he.exists_measurable_extend (measurable_id : Measurable (id : V → V)) (fun _ => inferInstance)
  let D (z : Y × (ι → W)) := (z.1,r (fun i => d i (z.2 i)))
  have hD : Measurable D := measurable_fst.prodMk (hr.comp (Measurable.of_eval
    (fun i => (hd i).comp ((measurable_pi_apply i).comp measurable_snd))))
  apply relative_compact_model_of_code B Prod.fst hp hpg k hk hkg D hD
  filter_upwards [ae_all_iff.mpr hdec,ae_all_iff.mpr hval] with z hz heq
  exact Prod.ext rfl ((congrArg r (funext (fun i => (hz i).trans (heq i)))).trans (congrFun hle z.2))

end

end OddLogChowla

end
