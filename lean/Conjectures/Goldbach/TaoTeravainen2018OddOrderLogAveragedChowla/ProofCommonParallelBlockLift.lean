import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasurableClosedFiberSelection
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareTypeRootInduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMaskedCubeGroupActions
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCubeBlockGeometry
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentTypeInvariance

section

namespace OddLogChowla

open MeasureTheory Function Filter Set TopologicalSpace
open scoped Topology Pointwise

noncomputable section

variable {H G : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G]

/-- The saturation of an open set by the fibers of a group homomorphism
is open already in its domain. -/
theorem isOpen_lift_saturation (p : H →* G) {U : Set H} (hU : IsOpen U) :
    IsOpen {x : H | ∃ y ∈ U, p y = p x} := by
  have eq : {x : H | ∃ y ∈ U, p y = p x} = ⋃ k : p.ker, (fun x : H => x*k.val) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      refine mem_iUnion.mpr ⟨⟨x⁻¹*y,by rw [MonoidHom.mem_ker,map_mul,map_inv,hxy,inv_mul_cancel]⟩,?_⟩
      simpa only [mem_preimage,mul_inv_cancel_left] using hy
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact ⟨x*k.val,hk,by rw [map_mul,k.property,mul_one]⟩
  rw [eq]
  exact isOpen_iUnion fun k => hU.preimage (continuous_id.mul continuous_const)

variable [PolishSpace H] [MeasurableSpace H] [BorelSpace H] [TopologicalSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace.CountablySeparated G]

/-- A continuous homomorphism from a Polish group has Borel image and
a Borel section on that image. The kernel can be noncompact. -/
theorem polish_lift_borel_section (p : H →* G) (hp : Continuous p) :
    MeasurableSet (p.range : Set G) ∧ ∃ s : G → H, Measurable s ∧ ∀ g ∈ p.range, p (s g) = g := by
  classical
  let _ := upgradeIsCompletelyMetrizable H
  let C (x : H) := {y | p y = p x}
  have hC (x y : H) (h : p x = p y) : C x = C y := by simp only [C,h]
  have hhit (U : Set H) (hU : IsOpen U) : MeasurableSet {x | (C x ∩ U).Nonempty} := by
    convert (isOpen_lift_saturation p hU).measurableSet using 1
    ext x
    exact ⟨fun ⟨y,h,hU⟩ => ⟨y,hU,h⟩,fun ⟨y,hU,h⟩ => ⟨y,h,hU⟩⟩
  obtain ⟨b,hb,hval,hconst⟩ := measurable_closed_fiber_selector C (fun x => ⟨x,rfl⟩)
    (fun x => isClosed_eq hp continuous_const) hhit
  let T := {x : H | b x = x}
  have ht : MeasurableSet T := measurableSet_eq_fun hb measurable_id
  let _ : StandardBorelSpace T := ht.standardBorel
  have hfix (x : H) : b x ∈ T := hconst (b x) x (hC _ _ (hval x))
  let _ : Nonempty T := ⟨⟨b 1,hfix 1⟩⟩
  let f (t : T) := p t.val
  have hf : MeasurableEmbedding f := (hp.measurable.comp measurable_subtype_coe).measurableEmbedding
    (fun x y h => Subtype.ext (x.property.symm.trans ((hconst x.val y.val (hC _ _ h)).trans y.property)))
  have eq : range f = (p.range : Set G) := by
    ext g
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨x.val,rfl⟩
    · rintro ⟨x,rfl⟩; exact ⟨⟨b x,hfix x⟩,hval x⟩
  refine ⟨eq ▸ hf.measurableSet_range,Subtype.val ∘ hf.invFun,measurable_subtype_coe.comp hf.measurable_invFun,?_⟩
  intro g hg
  obtain ⟨t,rfl⟩ : g ∈ range f := eq.symm ▸ hg
  exact congrArg f (hf.leftInverse_invFun t)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X Z V G ι : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : StationaryIntAction X μ} [MeasurableSpace Z] [StandardBorelSpace Z] [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
  {ν : Measure Z} [IsProbabilityMeasure ν] {W : StationaryIntAction Z ν} [MeasurableSpace V] {ζ : Measure V}
  {R : StationaryIntAction V ζ} {d : ℕ} {A : AbelianCornerCover d T R} [Group G] [TopologicalSpace G] [PolishSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {M : MeasuredGroupRepresentatives G X μ} {B : MeasuredGroupRepresentatives G Z ν}
  (C : SpatialFaceLiftChart T W M B) (hB : Continuous (fun z : G × Z => B.act z.1 z.2))
  (F : CriticalCubeTransfer A) [Fintype ι] (e : A.Fiber ≃* (ι → Circle)) (he : Continuous e) (hi : Continuous e.symm)

include C hB he hi in
/-- All parameters admitting an exact lift on this face have one jointly
Borel torus multiplier. Its equation holds on the original cube for every
such parameter, including ones in a Haar-null set. -/
theorem SpatialFaceLiftChart.borel_block_lifts (n j : ℕ) (hs : n+j = d+1)
    (hU : ∀ g, MeasurePreserving (cubeBlockMap T n (M.act g) j) (fullCubeCoordinates (n+j) T).cube.measure
      (fullCubeCoordinates (n+j) T).cube.measure) :
    MeasurableSet {g : G | F.HasBlockLift M n j hs g} ∧ ∃ b : G × X → A.Fiber, Measurable b ∧
      ∀ g, F.HasBlockLift M n j hs g → ∀ᵐ z ∂(fullCubeCoordinates (n+j) T).cube.measure,
        F.atRank hs (cubeBlockMap T n (M.act g) j z) =
          standardBlockMultiplier T n j (fun y => b (g,y)) z*F.atRank hs z := by
  let K := C.coordinateFaceGroups F e he n j hs hU
  let H : Type _ := B.synchronizedFaceLifts K
  let p := B.faceLiftBase K
  let _ := B.phaseMotion_topologicalGroup hB
  let _ : PolishSpace H := (B.isClosed_synchronizedFaceLifts K (fun i =>
    C.isClosed_scalarFaceGroup n j hU hB _ _)).polishSpace
  borelize H
  borelize (Z →ₘ[ν] Circle)
  have hr (g : G) : g ∈ p.range ↔ F.HasBlockLift M n j hs g := C.faceLiftBase_range_iff F e he hi n j hs hU g
  obtain ⟨hpr,s,hsm,hsp⟩ := polish_lift_borel_section (H := H) p (B.continuous_faceLiftBase K)
  let m (i : ι) (g : G) := B.faceLiftCoord K i (s g)
  let β (i : ι) (g : G) := B.sourcePhase (m i g)
  have hm (i : ι) : Measurable (β i) := ((B.continuous_sourcePhase hB).comp (B.continuous_faceLiftCoord K i)).measurable.comp hsm
  choose J hJ hrep using fun i => joint_circle_phase_representative ν (β i) (hm i)
  let b (z : G × X) := e.symm (fun i => J i (z.1,C.code z.2))
  have hb : Measurable b := hi.measurable.comp (Measurable.of_eval fun i =>
    (hJ i).comp (measurable_fst.prodMk (C.projects.measurable.comp measurable_snd)))
  have hset : (p.range : Set G) = {g : G | F.HasBlockLift M n j hs g} := Set.ext fun g => hr g
  refine ⟨hset ▸ hpr,b,hb,?_⟩
  intro g hg
  have hp := hsp g ((hr g).mpr hg)
  have hright (i : ι) : (m i g).right = g := ((s g).property i).1.trans hp
  apply (C.coordinate_faces_iff F e he n j hs hU g (fun i => m i g) hright (fun y => b (g,y)) ?_).mp
    (fun i => ((s g).property i).2)
  intro i
  filter_upwards [C.projects.quasiMeasurePreserving.ae (hrep i g)] with x hx
  exact hx.symm.trans (congrFun (e.apply_symm_apply (fun k => J k (g,C.code x))) i).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped commutatorElement

noncomputable section

variable {X G : Type*} [MeasurableSpace X] {μ : Measure X} (T : StationaryIntAction X μ) [Group G]
  (M : MeasuredGroupRepresentatives G X μ)

/-- Commuting past one time step introduces the actual group commutator,
also when the old group action represents its laws only modulo null sets. -/
theorem MeasuredGroupRepresentatives.time_commutator_ae (a : G) (ha : M.act a =ᵐ[μ] T.shift 1) (g : G) :
    M.act g ∘ T.shift 1 =ᵐ[μ] M.act ⁅g,a⁆ ∘ T.shift 1 ∘ M.act g := by
  have he : g*a = ⁅g,a⁆*(a*g) := by simp [commutatorElement_def,mul_assoc]
  calc
    M.act g ∘ T.shift 1 =ᵐ[μ] M.act g ∘ M.act a := ha.symm.fun_comp _
    _ =ᵐ[μ] M.act (g*a) := (M.mul_ae g a).symm
    _ =ᵐ[μ] M.act ⁅g,a⁆ ∘ M.act (a*g) := he ▸ M.mul_ae _ _
    _ =ᵐ[μ] M.act ⁅g,a⁆ ∘ T.shift 1 ∘ M.act g := ((M.mul_ae a g).trans
      ((M.preserves g).quasiMeasurePreserving.ae_eq_comp ha)).fun_comp _

variable [StandardBorelSpace X] [IsProbabilityMeasure μ] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The precise measure and invariant-field statements required on the two
standard faces at each actual closed lower central layer. -/
def HasClosedLayerFaces : Prop := ∀ n j (g : G), g ∈ closedLowerCentralLayer G j →
    let Q := (fullCubeCoordinates (n+(j+1)) T).cube
    let P := (fullCubeCoordinates (n+1+j) T).cube
    let U := cubeBlockMap T n (M.act g) (j+1)
    let V := cubeBlockMap T (n+1) (M.act g) j
    (MeasurePreserving U Q.measure Q.measure ∧ PullsBackInvariants Q.diagonal U) ∧
      (MeasurePreserving V P.measure P.measure ∧ FixesInvariants P.diagonal V)

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
  {W : StationaryIntAction Z ν} {B : MeasuredGroupRepresentatives G Z ν} {T M}

def SpatialFaceLiftChart.alongHom (C : SpatialFaceLiftChart T W M B) {K : Type*} [Group K] (p : K →* G) :
    SpatialFaceLiftChart T W (M.alongHom p) (B.alongHom p) where
  code := C.code
  readout := C.readout
  projects := C.projects
  readout_measurable := C.readout_measurable
  decode := C.decode
  time := C.time
  motion g := C.motion (p g)

variable [PolishSpace G] [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] [MulAction G Z] [ContinuousSMul G Z]

omit [StandardBorelSpace Z] [IsProbabilityMeasure ν] in
theorem SpatialFaceLiftChart.hasClosedLayerFaces (C : SpatialFaceLiftChart T W M B) (hB : ∀ g z, B.act g z = g • z)
    (hd : HasDiagonalCubeAction T M) : HasClosedLayerFaces T M := fun n j _ hg =>
  spatial_closed_lowerCentral_cube_faces T M C.code C.projects.measurable C.readout C.readout_measurable C.decode
    (fun k => (C.motion k).mono fun x hx => hx.trans (hB k (C.code x))) hd j hg n

variable {V : Type*} [MeasurableSpace V] {ζ : Measure V} {R : StationaryIntAction V ζ} {d : ℕ}
  {A : AbelianCornerCover d T R} (F : CriticalCubeTransfer A)

omit [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] in
theorem CriticalCubeTransfer.time_diagonal_exact (a : G) (ha : M.act a =ᵐ[μ] T.shift 1) :
    ∀ᵐ z ∂(fullCubeCoordinates (d+1+0) T).cube.measure,
      F.atRank rfl (cubeBlockMap T (d+1) (M.act a) 0 z) =
        standardBlockMultiplier T (d+1) 0 (A.cocycle.val 1) z*F.atRank rfl z := by
  have ht : cubeBlockMap T (d+1) (T.shift 1) 0 = (fullCubeCoordinates (d+1) T).cube.diagonal.shift 1 := by
    funext z
    apply cubeVertex_ext T (d+1)
    intro v
    exact (vertexwiseCubeMap_vertex T (d+1) _ v z).trans (cubeVertex_shift T (d+1) v 1 z).symm
  filter_upwards [cubeBlockMap_congr_ae T (d+1) 0 ha,F.signed] with z hz hf
  rw [show cubeBlockMap T (d+1) (M.act a) 0 z = _ from hz,ht]
  exact hf 1

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter MeasureTheory Topology

noncomputable section

/-- The common finite homogeneous model with its action on the original
measure algebra. These are the data used when adjoining one further torus. -/
structure FiniteHomogeneousCubeModel (d : ℕ) (V : BorelStationarySystem) extends FiniteHomogeneousObservationModel V where
  [polish : PolishSpace GroupType]
  [locallyConnected : LocallyConnectedSpace GroupType]
  [groupMeasurable : MeasurableSpace GroupType]
  [groupBorel : BorelSpace GroupType]
  law : Measure Space
  [probability : IsProbabilityMeasure law]
  [fullSupport : law.IsOpenPosMeasure]
  projects : MeasurePreserving code V.law law
  invariant : ∀ g : GroupType, MeasurePreserving (fun z : Space => g • z) law law
  reps : MeasuredGroupRepresentatives GroupType V.Space V.law
  jointlyMeasurable : Measurable (fun p : GroupType × V.Space => reps.act p.1 p.2)
  action_code : ∀ g, ∀ᵐ x ∂V.law, code (reps.act g x) = g • code x
  faithful : ∀ g, reps.act g =ᵐ[V.law] id → g = 1
  diagonals : HasDiagonalCubeAction V.action reps
  representsTime : reps.act time =ᵐ[V.law] V.action.shift 1
  generated : Subgroup.closure (insert time (connectedComponent (1:GroupType))) = ⊤
  class_bound : (⊤ : Subgroup GroupType).lowerCentralSeries d = ⊥

instance FiniteHomogeneousCubeModel.polishInstance :
    ∀ {d : ℕ} {V : BorelStationarySystem} (self : FiniteHomogeneousCubeModel d V), PolishSpace self.GroupType := @FiniteHomogeneousCubeModel.polish
instance FiniteHomogeneousCubeModel.locallyConnectedInstance :
    ∀ {d : ℕ} {V : BorelStationarySystem} (self : FiniteHomogeneousCubeModel d V), LocallyConnectedSpace self.GroupType := @FiniteHomogeneousCubeModel.locallyConnected
instance FiniteHomogeneousCubeModel.groupMeasurableInstance :
    {d : ℕ} → {V : BorelStationarySystem} → (self : FiniteHomogeneousCubeModel d V) → MeasurableSpace self.GroupType := @FiniteHomogeneousCubeModel.groupMeasurable
instance FiniteHomogeneousCubeModel.groupBorelInstance :
    ∀ {d : ℕ} {V : BorelStationarySystem} (self : FiniteHomogeneousCubeModel d V), BorelSpace self.GroupType := @FiniteHomogeneousCubeModel.groupBorel
instance FiniteHomogeneousCubeModel.probabilityInstance :
    ∀ {d : ℕ} {V : BorelStationarySystem} (self : FiniteHomogeneousCubeModel d V), MeasureTheory.IsProbabilityMeasure self.law := @FiniteHomogeneousCubeModel.probability
instance FiniteHomogeneousCubeModel.fullSupportInstance :
    ∀ {d : ℕ} {V : BorelStationarySystem} (self : FiniteHomogeneousCubeModel d V), self.law.IsOpenPosMeasure := @FiniteHomogeneousCubeModel.fullSupport

variable {d : ℕ} {V : BorelStationarySystem} (N : FiniteHomogeneousCubeModel d V)

namespace FiniteHomogeneousCubeModel

def spatialAction : MeasuredGroupRepresentatives N.GroupType N.Space N.law where
  act g x := g • x
  preserves := N.invariant
  one_ae := ae_of_all _ (one_smul _)
  mul_ae g h := ae_of_all _ (mul_smul g h)

def liftChart : SpatialFaceLiftChart V.action (integerTranslation N.time N.invariant) N.reps N.spatialAction where
  code := N.code
  readout := N.readout
  projects := N.projects
  readout_measurable := N.readout_measurable
  decode := N.decode
  time := N.signedTime
  motion := N.action_code

theorem closedFaces : HasClosedLayerFaces V.action N.reps :=
  N.liftChart.hasClosedLayerFaces (fun _ _ => rfl) N.diagonals

end FiniteHomogeneousCubeModel

variable {X K G : Type} [MeasurableSpace X] [MeasurableSpace K] [StandardBorelSpace K]
  {μ : Measure X} {ν : Measure K} [Group G] [MulAction G K]

/-- Conjugate a spatial action by a coding which is invertible modulo zero.
The readout supplies actual representatives on the original space. -/
def codedSpatialRepresentatives (p : X → K) (r : K → X) (hp : MeasurePreserving p μ ν) (hr : Measurable r)
    (hdec : r ∘ p =ᵐ[μ] id) (hact : ∀ g : G, MeasurePreserving (fun k : K => g • k) ν ν) :
    MeasuredGroupRepresentatives G X μ := by
  have hrp : MeasurePreserving r ν μ := ⟨hr,by
    rw [←hp.map_eq,Measure.map_map hr hp.measurable,Measure.map_congr hdec,Measure.map_id]⟩
  have henc : p ∘ r =ᵐ[ν] id := ae_eq_of_comp_cover hp (hp.measurable.comp hr) measurable_id (hdec.fun_comp p)
  let f (g : G) (x : X) := r (g • p x)
  refine { act := f, preserves := fun g => hrp.comp ((hact g).comp hp), one_ae := ?_, mul_ae := ?_ }
  · exact hdec.mono fun x hx => (congrArg r (one_smul G (p x))).trans hx
  · intro g h
    filter_upwards [((hact h).comp hp).quasiMeasurePreserving.ae henc] with x hx
    exact (congrArg r (mul_smul g h (p x))).trans (congrArg (fun z => r (g • z)) hx.symm)

theorem codedSpatialRepresentatives_equivariance (p : X → K) (r : K → X) (hp : MeasurePreserving p μ ν) (hr : Measurable r)
    (hdec : r ∘ p =ᵐ[μ] id) (hact : ∀ g : G, MeasurePreserving (fun k : K => g • k) ν ν) (g : G) :
    ∀ᵐ x ∂μ, p ((codedSpatialRepresentatives p r hp hr hdec hact).act g x) = g • p x := by
  have henc : p ∘ r =ᵐ[ν] id := ae_eq_of_comp_cover hp (hp.measurable.comp hr) measurable_id (hdec.fun_comp p)
  exact ((hact g).comp hp).quasiMeasurePreserving.ae henc

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology

noncomputable section

variable {X G : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : MeasuredGroupRepresentatives G X μ)

omit [IsTopologicalGroup G] in
/-- A continuous dense cyclic family of translations fixes the entire
invariant field of every cube. Closedness is required only for the
admissible tuples acting on the next true cube. -/
theorem diagonal_cube_action_of_dense_time (t : G) (hden : DenseRange (fun k : ℤ => t^k))
    (ht : ∀ k : ℤ, M.act (t^k) =ᵐ[μ] T.shift k)
    (hc : ∀ n, IsClosed (admissibleCubeTuples T M n : Set (CubeAddress n → G))) : HasDiagonalCubeAction T M := by
  classical
  intro n g
  let Q := (fullCubeCoordinates n T).cube
  let U (a : G) := vertexwiseCubeMap T n (fun _ => M.act a)
  let D := {v : CubeAddress (n+1) | v.1 = false}
  let J : G →* (CubeAddress (n+1) → G) := supportedCubeElement D
  have hJ : Continuous J := continuous_supportedCubeElement D
  let V (a : G) := vertexwiseCubeMap T (n+1) (M.act ∘ J a)
  have eq (a : G) : V a =ᵐ[(fullCubeCoordinates (n+1) T).cube.measure] Prod.map (U a) id := by
    let w (v : CubeAddress (n+1)) : X → X := if v.1 then id else M.act a
    have h := vertexwiseCubeMap_congr_ae T (n+1) (f := M.act ∘ J a) (g := w) (fun v => by
      cases h : v.1 with
      | false => simp [J,D,w,Set.mem_ofPred_eq,supportedCubeElement,h]
      | true => simpa [J,D,w,Set.mem_ofPred_eq,supportedCubeElement,h] using M.one_ae)
    have he : vertexwiseCubeMap T (n+1) w = Prod.map (U a) id := by
      funext z
      exact Prod.ext rfl (congrFun (vertexwiseCubeMap_id T n) z.2)
    exact he ▸ h
  have ht' (k : ℤ) : U (t^k) =ᵐ[Q.measure] Q.diagonal.shift k := by
    have he : vertexwiseCubeMap T n (fun _ => T.shift k) = Q.diagonal.shift k := by
      funext z
      apply cubeVertex_ext T n
      exact fun v => (vertexwiseCubeMap_vertex T n _ v z).trans (cubeVertex_shift T n v k z).symm
    rw [←he]; exact vertexwiseCubeMap_congr_ae T n fun _ => ht k
  have fix (k : ℤ) : FixesInvariants Q.diagonal (Q.diagonal.shift k) := by
    intro f hf
    let I : StationaryIntAction ℝ (0 : Measure ℝ) := {
      shift := fun _ => id, shift_zero := fun _ => rfl, shift_add := fun _ _ _ => rfl, preserves := fun _ => MeasurePreserving.id _ }
    exact (Q.diagonal.intertwines_all_of_one I f.val hf).mono fun _ hx => hx k
  have half (k : ℤ) : MeasurePreserving (V (t^k)) (fullCubeCoordinates (n+1) T).cube.measure
      (fullCubeCoordinates (n+1) T).cube.measure := by
    have hm := cube_half_preserves_of_fixing_invariants Q.diagonal (Q.diagonal.preserves k) (fix k)
    have ht₀ := (cubeFstMeasure T n).quasiMeasurePreserving.ae (ht' k)
    have he : V (t^k) =ᵐ[(fullCubeCoordinates (n+1) T).cube.measure] Prod.map (Q.diagonal.shift k) id :=
      (eq _).trans (ht₀.mono fun _ h => Prod.ext h rfl)
    exact ⟨vertexwiseCubeMap_measurable T _ _ (fun _ => (M.preserves _).measurable),(Measure.map_congr he).trans hm.map_eq⟩
  let K := admissibleCubeTuples T M (n+1)
  have mem (k : ℤ) : J (t^k) ∈ K := by
    refine ⟨half k,?_⟩
    have e : (J (t^k))⁻¹ = J (t^(-k)) := by rw [zpow_neg,map_inv]
    rw [e]; exact half (-k)
  have hall : J g ∈ K := hden.induction_on (p := fun x => J x ∈ K) g ((hc (n+1)).preimage hJ) mem
  have h := (admissibleCubeTuples_preserves T M _ (hall : J g ∈ K))
  apply (half_preserves_iff_fixes Q.diagonal (vertexwiseCubeMap_measurable T _ _ fun _ => (M.preserves g).measurable)).mp
  exact ⟨(vertexwiseCubeMap_measurable T n _ fun _ => (M.preserves g).measurable).prodMap measurable_id,
    (Measure.map_congr (eq g)).symm.trans h.map_eq⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function

noncomputable section

/-- Translation on a finite-character rotation supplies the initial common
model. The same construction includes disconnected compact rotation groups. -/
def finite_homogeneous_rotation {G : Type} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (F : Finset (ContinuousMonoidHom G Circle)) (t : FiniteCharacterImage F) :
    FiniteHomogeneousObservationModel (.ofAction (haarRotation t)) := by
  let H := FiniteCharacterImage F
  let Q := (finiteCharacterMap F).range
  classical
  have geom : FinitePowerOrbitGeometry H H := FinitePowerOrbitGeometry.extend
    (1 : H →* PUnit) (fun _ : H => PUnit.unit) continuous_const (fun _ _ => Subsingleton.elim _ _)
    Q.subtype continuous_subtype_val Subtype.val_injective
    (fun x y => ⟨fun _ => ⟨y/x,div_mul_cancel y x⟩,fun _ => rfl⟩)
    (fun _ _ _ h => mul_right_cancel h) (.point PUnit PUnit)
  refine {
    GroupType := H, Space := H, measurable := inferInstanceAs (MeasurableSpace (FiniteCharacterImage F))
    metric := inferInstanceAs (MetricSpace (FiniteCharacterImage F)), step := 0, nilpotent := ?_
    transitive := fun x y => ⟨y/x,div_mul_cancel y x⟩, discrete := ?_
    geometry := geom, time := t
    code := id, code_measurable := measurable_id, readout := id, readout_measurable := measurable_id
    decode := .rfl, signedTime := fun _ => ae_of_all _ fun _ => rfl }
  · rw [Subgroup.top_lowerCentralSeries_one]
    exact eq_bot_iff.mpr (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
      (inferInstance : IsMulCommutative (H ⧸ (⊥ : Subgroup H))))
  · intro x
    have h1 (u : MulAction.stabilizer H x) : u.val = 1 := by
      have h : u.val*x = x := u.property
      exact (mul_right_cancel (h.trans (one_mul x).symm))
    let _ : Subsingleton (MulAction.stabilizer H x) := ⟨fun u v => Subtype.ext ((h1 u).trans (h1 v).symm)⟩
    infer_instance

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Filter Set MeasureTheory Topology

noncomputable section

/-- The base of the spatial cube-model induction, including finite and
disconnected closed subgroups of tori. -/
def finite_rotation_cube_model {G : Type} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (F : Finset (ContinuousMonoidHom G Circle)) (t : FiniteCharacterImage F)
    (hE : Ergodic ((haarRotation t).shift 1) (compactHaarProbability (FiniteCharacterImage F))) :
    FiniteHomogeneousCubeModel 1 (.ofAction (haarRotation t)) := by
  let H := FiniteCharacterImage F
  let η := compactHaarProbability H
  let T := haarRotation t
  let _ : LocallyConnectedSpace H := locallyConnected_of_torus_embedding (finiteCharacterMap F).range.subtype
    continuous_subtype_val Subtype.val_injective
  let M : MeasuredGroupRepresentatives H H η := {
    act := fun g y => g*y
    preserves := measurePreserving_mul_left η
    one_ae := ae_of_all _ one_mul
    mul_ae := fun g h => ae_of_all _ (mul_assoc g h) }
  have hd : DenseRange (fun n : ℤ => t^n) := (ergodic_mul_left_iff_denseRange_zpow η).mp (by
    simpa only [haarRotation,zpow_one] using hE)
  have hdiag : HasDiagonalCubeAction T M := diagonal_cube_action_of_dense_time T M t hd (fun _ => .rfl)
    (isClosed_admissibleCubeTuples_of_code T M id measurable_id id measurable_id .rfl (fun _ => ae_of_all _ fun _ => rfl))
  have hgen : Subgroup.closure (insert t (connectedComponent (1:H))) = ⊤ := by
    let I := Subgroup.closure (insert t (connectedComponent (1:H)))
    have ht : t ∈ I := Subgroup.subset_closure (mem_insert _ _)
    have ho : IsOpen (I : Set H) := I.isOpen_of_mem_nhds (g := (1:H)) (mem_of_superset
      (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := (1:H)))) (fun x hx =>
        Subgroup.subset_closure (mem_insert_of_mem t hx)))
    exact top_unique (fun g _ => hd.induction_on (p := fun h => h ∈ I) g (I.isClosed_of_isOpen ho) (fun n => I.zpow_mem ht n))
  have faith (g : H) (hg : M.act g =ᵐ[η] id) : g = 1 := by
    obtain ⟨y,hy⟩ := hg.exists
    exact mul_right_cancel (hy.trans (one_mul y).symm)
  have htime : M.act t =ᵐ[η] T.shift 1 := ae_of_all _ fun x => by change t*x = t^(1:ℤ)*x; rw [zpow_one]
  let mH : MeasurableSpace H := inferInstance
  exact { toFiniteHomogeneousObservationModel := finite_homogeneous_rotation F t
          polish := (inferInstance : PolishSpace H), locallyConnected := (inferInstance : LocallyConnectedSpace H)
          groupMeasurable := mH, groupBorel := (inferInstance : BorelSpace H)
          law := η, probability := (inferInstance : IsProbabilityMeasure η), fullSupport := (inferInstance : η.IsOpenPosMeasure)
          projects := MeasurePreserving.id _, invariant := measurePreserving_mul_left η
          reps := M, jointlyMeasurable := (measurable_mul : Measurable (fun p : H × H => p.1*p.2))
          action_code := fun _ => ae_of_all _ fun _ => rfl
          faithful := faith, diagonals := hdiag, representsTime := htime, generated := hgen
          class_bound := (finite_homogeneous_rotation F t).nilpotent }

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} {A : AbelianCornerCover d S R} (F : CriticalCubeTransfer A)

theorem CriticalCubeTransfer.blockDefect_measurable (n j : ℕ) (hs : n+j = d+1) {a : Y → Y} {b : Y → A.Fiber}
    (ha : Measurable a) (hb : Measurable b) : Measurable (F.blockDefect n j hs a b) := by
  apply ((F.atRank_measurable hs).comp (cubeBlockMap_measurable S n j ha)).div (F.atRank_measurable hs) |>.div
  exact (measurable_alternatingCubeHom n).comp (Measurable.of_eval fun v =>
    hb.comp ((cubeVertex_preserves S n v).measurable.comp (cubeBlockProjection_preserves S n j).measurable))

/-- The inverse skew motion has the inverted defect transported by the
inverse base face. Its stationarity uses precisely the base normalizer. -/
theorem CriticalCubeTransfer.inverse_block_stationary (n j : ℕ) (hs : n+j = d+1)
    (a v : Y → Y) (b : Y → A.Fiber) (ha : Measurable a) (hb : Measurable b)
    (hav : a ∘ v =ᵐ[η] id)
    (hN : PullsBackInvariants (fullCubeCoordinates (n+j) S).cube.diagonal (cubeBlockMap S n v j))
    (hK : (F.blockDefect n j hs a b) ∘ (fullCubeCoordinates (n+j) S).cube.diagonal.shift 1
      =ᵐ[(fullCubeCoordinates (n+j) S).cube.measure] F.blockDefect n j hs a b) :
    let P := (fullCubeCoordinates (n+j) S).cube
    let L := F.blockDefect n j hs v (fun y => (b (v y))⁻¹)
    L ∘ P.diagonal.shift 1 =ᵐ[P.measure] L := by
  let P := (fullCubeCoordinates (n+j) S).cube
  let B := cubeBlockMap S n a j
  let V := cubeBlockMap S n v j
  let K := F.blockDefect n j hs a b
  let L := F.blockDefect n j hs v (fun y => (b (v y))⁻¹)
  have inv : B ∘ V =ᵐ[P.measure] id := by
    rw [←cubeBlockMap_compose,←cubeBlockMap_identity S n j]
    exact cubeBlockMap_congr_ae S n j hav
  have hM (z : P.Space) : standardBlockMultiplier S n j (fun y => (b (v y))⁻¹) z =
      (standardBlockMultiplier S n j b (V z))⁻¹ := by
    unfold standardBlockMultiplier
    simp only [V,block_vertex_after_map]
    exact map_inv (alternatingCubeHom n) _
  have he : L =ᵐ[P.measure] (fun z => (K (V z))⁻¹) := by
    filter_upwards [inv] with z hz
    change B (V z) = z at hz
    change F.atRank hs (V z)/F.atRank hs z/standardBlockMultiplier S n j _ z =
      (F.atRank hs (B (V z))/F.atRank hs (V z)/standardBlockMultiplier S n j b (V z))⁻¹
    rw [hz,hM]
    simp [div_eq_mul_inv,mul_comm]
  have hI := hN.measurable_target P.diagonal K (F.blockDefect_measurable n j hs ha hb) hK
  exact ((P.diagonal.preserves 1).quasiMeasurePreserving.ae_eq_comp he).trans ((hI.fun_comp Inv.inv).trans he.symm)

/-- One stationary defect on a positive face forces the exact phase equation
on the next parallel face with the same multiplier and the same transfer. -/
theorem CriticalCubeTransfer.exact_parallel_block (n j : ℕ) (hs : n+(j+1) = d+1)
    (a v : Y → Y) (b : Y → A.Fiber) (ha : Measurable a) (hv : Measurable v) (hb : Measurable b)
    (hav : a ∘ v =ᵐ[η] id) (hva : v ∘ a =ᵐ[η] id)
    (hN : let Q := (fullCubeCoordinates (n+(j+1)) S).cube
      ∀ w ∈ ({a,v} : Set (Y → Y)), MeasurePreserving (cubeBlockMap S n w (j+1)) Q.measure Q.measure ∧
        PullsBackInvariants Q.diagonal (cubeBlockMap S n w (j+1)))
    (hK : let Q := (fullCubeCoordinates (n+(j+1)) S).cube
      let K := F.blockDefect n (j+1) hs a b
      K ∘ Q.diagonal.shift 1 =ᵐ[Q.measure] K) :
    let h : n+1+j = d+1 := by omega
    let Q := (fullCubeCoordinates (n+1+j) S).cube
    ∀ᵐ z ∂Q.measure, F.atRank h (cubeBlockMap S (n+1) a j z) =
      standardBlockMultiplier S (n+1) j b z*F.atRank h z := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let c (x : Y) := (b (v x))⁻¹
  let u := fiberPhaseMotion A a b
  let w := fiberPhaseMotion A v c
  have hc := (hb.comp hv).inv
  have hm {l : Y → Y} {r : Y → A.Fiber} (hl : Measurable l) (hr : Measurable r) :
      Measurable (fiberPhaseMotion A l r) := (hl.comp measurable_fst).prodMk ((hr.comp measurable_fst).mul measurable_snd)
  have hfst := measurePreserving_fst (μ := η) (ν := compactHaarProbability A.Fiber)
  have huw : u ∘ w =ᵐ[η.prod (compactHaarProbability A.Fiber)] id := by
    filter_upwards [hfst.quasiMeasurePreserving.ae hav] with z hz
    exact Prod.ext hz (by simp [u,w,c,fiberPhaseMotion])
  have hwu : w ∘ u =ᵐ[η.prod (compactHaarProbability A.Fiber)] id := by
    filter_upwards [hfst.quasiMeasurePreserving.ae hva] with z hz
    have he : v (a z.1) = z.1 := hz
    exact Prod.ext hz (by simp [u,w,c,fiberPhaseMotion,he])
  have h₁ := hN a (Set.mem_insert _ _)
  have h₂ := hN v (Set.mem_insert_of_mem _ rfl)
  have hinv := F.inverse_block_stationary n (j+1) hs a v b ha hb hav h₂.2 hK
  have hl := (cubeBlock_normalizer_iff_parallel_fix E n j (hm ha hb) (hm hv hc) huw hwu).mp
    ⟨F.normalizes_of_stationary_block n (j+1) hs a b hb h₁.1 h₁.2 hK,
     F.normalizes_of_stationary_block n (j+1) hs v c hc h₂.1 h₂.2 hinv⟩
  have hbase := ((cubeBlock_normalizer_iff_parallel_fix S n j ha hv hav hva).mp ⟨h₁,h₂⟩).1.1
  have h : n+1+j = d+1 := by omega
  exact ((A.standardBlock_fix (n+1) j h (F.atRank h) (F.atRank_measurable h) (F.atRank_signed h) a b hb hbase).mp hl.1).mono fun _ hz => hz.2

end

end OddLogChowla

end
