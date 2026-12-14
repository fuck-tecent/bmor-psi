import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAbelianCornerCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRebasedCornerProjections
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCubeEdgeTranslation
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofParrySkewErgodicity
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareTypeRootInduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantKernelOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Mathlib.Topology.ContinuousMap.Compact

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

universe u

variable {Y G V : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MeasurableSpace G]
  [MeasurableSpace V] [StandardBorelSpace V] [MulAction G V] [MeasurableSMul₂ G V]
  {η : Measure Y} [IsProbabilityMeasure η] {S : StationaryIntAction Y η} {C : StrictFactorCocycle S mY G}
  {ν : Measure (Y × V)} [IsProbabilityMeasure ν]

/-- Rebase an actual Haar cover over its own lower factor. The upper coordinate
system is then covered by a pure compact abelian extension of that lower factor. -/
theorem HaarCoordinateCover.abelian_corner_cover (A : HaarCoordinateCover.{u} S C ν) (d : ℕ)
    (hS : cornerFactor (d+1) S = mY) (hW : cornerFactor (d+2) A.coordinateAction = (inferInstance : MeasurableSpace (Y × V))) :
    let γ := η.prod (compactHaarProbability A.Fiber)
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let p := E.factorCode (cornerFactor (d+1) E)
    let R := E.codedBase (cornerFactor_le (d+1) E) (cornerFactor_invariant (d+1) E)
    let hp : Measurable p := (E.measurable_factorCode (cornerFactor_invariant (d+1) E)).mono (cornerFactor_le _ E) le_rfl
    letI : IsProbabilityMeasure (γ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
    Nonempty (AbelianCornerCover.{u} d R A.coordinateAction) := by
  let γ := η.prod (compactHaarProbability A.Fiber)
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let p := E.factorCode (cornerFactor (d+1) E)
  let R := E.codedBase (cornerFactor_le (d+1) E) (cornerFactor_invariant (d+1) E)
  have hp : Measurable p := (E.measurable_factorCode (cornerFactor_invariant (d+1) E)).mono (cornerFactor_le _ E) le_rfl
  let : IsProbabilityMeasure (γ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  obtain ⟨K,hK,D,q,r,hq,hr,_,hir,hpq,hF,ht⟩ := A.model_over_own_corner d hS
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let F := D.groupLift (compactHaarProbability K)
  have hqt (k : ℤ) : q ∘ F.shift k =ᵐ[(γ.map p).prod (compactHaarProbability K)] E.shift k ∘ q := ht k
  have hlow := projections_in_rebased_model E F (d+1) hq hr hir hqt hpq
  let b (z : Y × A.Fiber) := (z.1,A.observe z)
  have hb (k : ℤ) : b ∘ E.shift k =ᵐ[γ] A.coordinateAction.shift k ∘ b := (A.time k).mono fun _ hx => Prod.ext rfl hx
  exact rebased_abelian_corner_cover d R A.coordinateAction D hF hlow (coded_cornerFactor_eq E d) hW
    (A.projects.comp hq) (fun k => ((hqt k).fun_comp b).trans (hq.quasiMeasurePreserving.ae (hb k)))

local instance jointAbelianMatrixMetric (n : ℕ) : MetricSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (MetricSpace (Fin n → Fin n → ℂ))
local instance jointAbelianMatrixBorel (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
local instance jointAbelianUnitaryCompact (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := finiteUnitary_compact n
local instance jointAbelianBallCompact (n : ℕ) : CompactSpace (CoordinateBall n) := coordinateBall_compact n
local instance jointAbelianBallNonempty (n : ℕ) : Nonempty (CoordinateBall n) := ⟨coordinateBallZero n⟩
local instance jointAbelianBallAction (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) :=
  coordinateBallAction n
local instance jointAbelianBallContinuousAction (n : ℕ) : ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) :=
  continuous_coordinateBallAction n

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem joint_conditioned_cuts_abelian_cover_at (d : ℕ) (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    {n : ℕ} (v : Fin n → UnitObservation (fullCubeCoordinates (d+1) T).cube.Space)
    (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
    let p := T.factorCode (cornerFactor (d+1) T)
    let S := T.codedBase (cornerFactor_le (d+1) T) (cornerFactor_invariant (d+1) T)
    let hp := (T.measurable_factorCode (cornerFactor_invariant (d+1) T)).mono (cornerFactor_le _ T) le_rfl
    letI : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
    let a := jointCutCodeAt d T v t ht
    letI : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff (measurable_jointCutCodeAt d T v t ht).aemeasurable).mpr inferInstance
    ∃ (C : StrictFactorCocycle S (inferInstance : MeasurableSpace LawSignal) (CutTupleGroup t))
      (A : HaarCoordinateCover.{0} S C (μ.map a)),
      (∀ k, a ∘ T.shift k =ᵐ[μ] A.coordinateAction.shift k ∘ a) ∧
      let γ := (μ.map p).prod (compactHaarProbability A.Fiber)
      let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
      let p' := E.factorCode (cornerFactor (d+1) E)
      let R := E.codedBase (cornerFactor_le (d+1) E) (cornerFactor_invariant (d+1) E)
      let hp' := (E.measurable_factorCode (cornerFactor_invariant (d+1) E)).mono (cornerFactor_le _ E) le_rfl
      letI : IsProbabilityMeasure (γ.map p') := (Measure.isProbabilityMeasure_map_iff hp'.aemeasurable).mpr inferInstance
      Nonempty (AbelianCornerCover.{0} d R A.coordinateAction) := by
  dsimp only
  let p := T.factorCode (cornerFactor (d+1) T)
  have hp : Measurable p := (T.measurable_factorCode (cornerFactor_invariant (d+1) T)).mono (cornerFactor_le _ T) le_rfl
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let a := jointCutCodeAt d T v t ht
  let : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff (measurable_jointCutCodeAt d T v t ht).aemeasurable).mpr inferInstance
  obtain ⟨C,A,hpure,htime⟩ := joint_conditioned_cut_factor_at d T v t ht hE
  exact ⟨C,A,htime,A.abelian_corner_cover d (coded_cornerFactor_eq T d) hpure⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

local instance restoredJointAbelianMatrixMetric :
    (n : ℕ) → MetricSpace (Matrix (Fin n) (Fin n) ℂ) := @jointAbelianMatrixMetric
local instance restoredJointAbelianMatrixBorel :
    ∀ (n : ℕ), BorelSpace (Matrix (Fin n) (Fin n) ℂ) := @jointAbelianMatrixBorel
local instance restoredJointAbelianUnitaryCompact :
    ∀ (n : ℕ), CompactSpace ↥(Matrix.unitaryGroup (Fin n) ℂ) := @jointAbelianUnitaryCompact
local instance restoredJointAbelianBallCompact :
    ∀ (n : ℕ), CompactSpace (CoordinateBall n) := @jointAbelianBallCompact
local instance restoredJointAbelianBallNonempty :
    ∀ (n : ℕ), Nonempty (CoordinateBall n) := @jointAbelianBallNonempty
local instance restoredJointAbelianBallAction :
    (n : ℕ) → MulAction (↥(Matrix.unitaryGroup (Fin n) ℂ)) (CoordinateBall n) := @jointAbelianBallAction
local instance restoredJointAbelianBallContinuousAction :
    ∀ (n : ℕ), ContinuousSMul (↥(Matrix.unitaryGroup (Fin n) ℂ)) (CoordinateBall n) := @jointAbelianBallContinuousAction

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Every ergodic pure system of positive order is a measured factor of
an ergodic compact abelian extension of an order-lower base. The joint
law uses countably many cut frames evaluated at one original point. -/
theorem exists_full_abelian_corner_cover (d : ℕ) (T : StationaryIntAction X μ)
    (hE : Ergodic (T.shift 1) μ) (ho : cornerFactor (d+2) T = mX) :
    ∃ (η : Measure LawSignal) (_ : IsProbabilityMeasure η) (R : StationaryIntAction LawSignal η),
      Nonempty (AbelianCornerCover.{0} d R T) := by
  classical
  obtain ⟨n,v,t,ht,r,hr,hrinv⟩ := exists_generating_joint_cut_code d T ho
  let P := fullCubeCoordinates (d+1) T
  let p := T.factorCode (cornerFactor (d+1) T)
  let S := T.codedBase (cornerFactor_le (d+1) T) (cornerFactor_invariant (d+1) T)
  have hp : Measurable p := (T.measurable_factorCode (cornerFactor_invariant (d+1) T)).mono (cornerFactor_le _ T) le_rfl
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let G := (i : ℕ × ℕ) → CutTupleGroup (t i)
  let V := (i : ℕ × ℕ) → CutTuple (t i)
  let : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  let : MetricSpace V := TopologicalSpace.metrizableSpaceMetric V
  let : MulAction G V := Pi.mulAction'
  let : ContinuousSMul G V := ⟨continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)⟩
  let u (x : X) : V := fun i => (jointCutCodeAt d T (v i) (t i) (ht i) x).2
  have hu : Measurable u := Measurable.of_eval fun i => measurable_snd.comp
    (measurable_jointCutCodeAt d T (v i) (t i) (ht i))
  have hex (i : ℕ × ℕ) (j : Fin (n i)) :
      ∃ C : StrictFactorCocycle S (inferInstance : MeasurableSpace LawSignal)
        (Matrix.unitaryGroup (Fin ⌊(t i j)⁻¹⌋₊) ℂ),
        ∀ k, ∀ᵐ x ∂μ, u (T.shift k x) i j = C.val k (p x) • u x i j := by
    let J := (v i j).conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
    obtain ⟨_,C,hC,_⟩ := cube_cut_ergodic_haar_cover T hE d J
      (fun k => ae_of_all _ ((v i j).conditioned_invariant P.cube.diagonal k)) (ht i j)
    exact ⟨C,hC⟩
  choose Cs hCs using hex
  let C : StrictFactorCocycle S (inferInstance : MeasurableSpace LawSignal) G := {
    val k y i j := (Cs i j).val k y
    measurable k := Measurable.of_eval (fun i => Measurable.of_eval (fun j => (Cs i j).measurable k))
    add k l y := funext fun i => funext fun j => (Cs i j).add k l y }
  have he (k : ℤ) : ∀ᵐ x ∂μ, u (T.shift k x) = fun i j => (Cs i j).val k (p x) • u x i j :=
    (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hCs i j k).mono
      fun _ hx => funext fun i => funext (hx i)
  let a := countableJointCutCode d T v t ht
  have hmp : MeasurePreserving a μ (μ.map a) := ⟨measurable_countableJointCutCode d T v t ht,rfl⟩
  let : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff hmp.measurable.aemeasurable).mpr inferInstance
  obtain ⟨A⟩ := exists_ergodic_haar_coordinate_cover (G := G) (V := V) T S hE (show MeasurePreserving p μ (μ.map p) from ⟨hp,rfl⟩)
    T.factorCode_shift hu C he
  have hat (k : ℤ) : a ∘ T.shift k =ᵐ[μ] A.coordinateAction.shift k ∘ a :=
    (he k).mono fun x hx => Prod.ext (T.factorCode_shift k x) hx
  have hW := cornerFactor_eq_of_measurable_ae_factor T A.coordinateAction (d+1) hmp hat (ho.symm ▸ hmp.measurable)
  obtain ⟨B⟩ := A.abelian_corner_cover d (coded_cornerFactor_eq T d) hW
  have hrp := measurePreserving_ae_inverse hmp hr hrinv
  have hrt (k : ℤ) := inverse_ae_intertwines hmp hr hrinv (T.preserves k) (A.coordinateAction.preserves k).measurable (hat k)
  refine ⟨_,_,_,⟨{ B with
    observe := r ∘ B.observe
    projects := hrp.comp B.projects
    time := fun k => ((B.time k).fun_comp r).trans (B.projects.quasiMeasurePreserving.ae (hrt k)) }⟩⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {S : StationaryIntAction Y η}

set_option maxHeartbeats 700000 in
/-- If the base is pure of order d and the multiplier has no nontrivial
character of type d, the whole coded order-d factor of the skew product
is read from its base. The intermediate compact quotient must be trivial. -/
theorem lower_skew_factor_code_on_base (C : StrictFactorCocycle S mY G) (hS : Ergodic (S.shift 1) η)
    (d : ℕ) (hs : cornerFactor (d+1) S = mY)
    (hobs : ∀ χ : G →* Circle, Continuous χ → HasCubePhase S d (fun y => χ (C.val 1 y)) → χ = 1) :
    let E := C.groupLift (compactHaarProbability G)
    ∃ l : Y → LawSignal, Measurable l ∧ E.factorCode (cornerFactor (d+1) E) =ᵐ[η.prod (compactHaarProbability G)] l ∘ Prod.fst := by
  let H := compactHaarProbability G
  let γ := η.prod H
  let E := C.groupLift H
  have hE := ergodic_abelian_lift_of_character_obstruction C hS d hobs
  let ω := E.factorCode (cornerFactor (d+1) E)
  let R := E.codedBase (cornerFactor_le (d+1) E) (cornerFactor_invariant (d+1) E)
  have hω : MeasurePreserving ω γ (γ.map ω) :=
    ⟨(E.measurable_factorCode (cornerFactor_invariant _ E)).mono (cornerFactor_le _ E) le_rfl,rfl⟩
  let : IsProbabilityMeasure (γ.map ω) := (Measure.isProbabilityMeasure_map_iff hω.measurable.aemeasurable).mpr inferInstance
  have hωt (n : ℤ) : ω ∘ E.shift n =ᵐ[γ] R.shift n ∘ ω := ae_of_all _ (E.factorCode_shift n)
  have hπ : MeasurePreserving Prod.fst γ η := measurePreserving_fst
  have hπt (n : ℤ) : Prod.fst ∘ E.shift n =ᵐ[γ] S.shift n ∘ Prod.fst := .rfl
  have hπC : Measurable[cornerFactor (d+1) E] (Prod.fst : Y × G → Y) := by
    have hh := measurable_cornerFactor_map_ae (T := E) (S := S) hπ hπt (d+1)
    rwa [hs] at hh
  let : Nonempty Y := nonempty_of_isProbabilityMeasure η
  obtain ⟨p,hp,hpω⟩ := E.exists_factorCode_version (cornerFactor_le _ E) hπC
  obtain ⟨_,hpt⟩ := descend_factor_through E R S hω hωt hπ hπt hp hpω
  obtain ⟨K,hK,v,b,hu,hb,_,hbu,_,hut,huω⟩ := abelian_intermediate_is_quotient S R C hE hω hωt hp hpt hpω.symm
  let : IsClosed (K : Set G) := hK
  let : MetricSpace (G ⧸ K) := TopologicalSpace.metrizableSpaceMetric _
  let π := QuotientGroup.mk' K
  let D := C.mapHom π QuotientGroup.measurable_coe
  let Q := D.groupLift (compactHaarProbability (G ⧸ K))
  have hQ : cornerFactor (d+1) Q = (inferInstance : MeasurableSpace (Y × (G ⧸ K))) := by
    apply cornerFactor_eq_of_measurable_ae_factor R Q d hu hut
    rw [coded_cornerFactor_eq E d]
    exact hu.measurable
  have hπ0 (g : G) : π g = 1 := by
    by_contra hg
    obtain ⟨χ,hχ⟩ := compact_character_separates hg
    obtain ⟨B,hB,hBt⟩ := pure_extension_character_type D hS d hQ χ.toMonoidHom χ.continuous
    have ho := hobs (χ.toMonoidHom.comp π) (χ.continuous.comp QuotientGroup.continuous_mk)
      ⟨B,hB,hBt.mono fun _ hx => hx 1⟩
    exact hχ (congrArg (fun a : G →* Circle => a g) ho)
  let l (y : Y) := b (y,1)
  refine ⟨l,hb.measurable.comp (measurable_id.prodMk measurable_const),?_⟩
  filter_upwards [huω,hω.quasiMeasurePreserving.ae hbu] with z hz hzb
  change (p (ω z),v (ω z)) = (z.1,π z.2) at hz
  change b (p (ω z),v (ω z)) = ω z at hzb
  change ω z = b (z.1,1)
  rw [hz,hπ0] at hzb
  exact hzb.symm

/-- A readout of the full lower code gives base readouts of every lower
corner projection, including all smaller orders. -/
theorem lower_projections_of_skew_code (C : StrictFactorCocycle S mY G) (d : ℕ)
    (l : Y → LawSignal) (hl : Measurable l)
    (he : let E := C.groupLift (compactHaarProbability G)
      E.factorCode (cornerFactor (d+1) E) =ᵐ[η.prod (compactHaarProbability G)] l ∘ Prod.fst) :
    let E := C.groupLift (compactHaarProbability G)
    ∀ j < d+1, ∀ a : UnitObservation (Y × G), ∃ b : UnitObservation Y,
      (cornerProjection (j+1) E a).val =ᵐ[η.prod (compactHaarProbability G)] b.val ∘ Prod.fst := by
  intro E j hj a
  let L := cornerProjection (j+1) E a
  have hm : Measurable[cornerFactor (j+1) E] L.val := a.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  have hle : cornerFactor (j+1) E ≤ cornerFactor (d+1) E := (monotone_nat_of_le_succ fun k => cornerFactor_le_succ k E) hj
  obtain ⟨b,hb⟩ := E.bounded_factorCode_version (cornerFactor_le _ E) L (hm.mono hle le_rfl)
  exact ⟨b.pullback l hl,hb.trans (he.fun_comp b.val)⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

universe u

variable {X Y W : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W}
  {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}

/-- Pulling an adjacent abelian layer back to an ergodic cover of the
same lower order preserves both ergodicity and the canonical lower base.
The new layer maps over p to the original skew product at all times. -/
def AbelianCornerCover.pureBaseChange {d : ℕ} (A : AbelianCornerCover.{u} d S R)
    (B : StationaryIntAction X μ) (hB : Ergodic (B.shift 1) μ) (horder : cornerFactor (d+1) B = mX)
    (p : X → Y) (hp : MeasurePreserving p μ η) (ht : ∀ n, p ∘ B.shift n =ᵐ[μ] S.shift n ∘ p)
    (D : StrictFactorCocycle B mX A.Fiber) (hD : ∀ k, D.val k =ᵐ[μ] A.cocycle.val k ∘ p) :
    AbelianCornerCover d B (A.cocycle.groupLift (compactHaarProbability A.Fiber)) := by
  let H := compactHaarProbability A.Fiber
  let E := D.groupLift H
  let E₀ := A.cocycle.groupLift H
  let P := Prod.map p (id : A.Fiber → A.Fiber)
  have hP : MeasurePreserving P (μ.prod H) (η.prod H) := hp.prod (MeasurePreserving.id H)
  have hπ : MeasurePreserving Prod.fst (μ.prod H) μ := measurePreserving_fst
  have hπt (n : ℤ) : Prod.fst ∘ E.shift n =ᵐ[μ.prod H] B.shift n ∘ Prod.fst := .rfl
  have hPt (n : ℤ) : P ∘ E.shift n =ᵐ[μ.prod H] E₀.shift n ∘ P := by
    filter_upwards [hπ.quasiMeasurePreserving.ae (ht n),hπ.quasiMeasurePreserving.ae (hD n)] with z hz hρ
    exact Prod.ext hz (congrArg (· * z.2) hρ)
  have hS := ergodic_ae_factor hp hB (S.preserves 1).measurable (ht 1)
  have hobs (χ : A.Fiber →* Circle) (hχ : Continuous χ)
      (hh : HasCubePhase B d (fun x => χ (D.val 1 x))) : χ = 1 := by
    let q (y : Y) := χ (A.cocycle.val 1 y)
    have he : (fun x => χ (D.val 1 x)) =ᵐ[μ] q ∘ p := (hD 1).fun_comp χ
    apply A.character_trivial_of_lower_type χ hχ
    exact hasCubePhase_of_pure_pullback B S d hp ht hS horder q (hχ.measurable.comp (A.cocycle.measurable 1))
      ((hasCubePhase_congr B d he).mp hh)
  have hE := ergodic_abelian_lift_of_character_obstruction D hB d hobs
  have low := lower_skew_factor_code_on_base D hB d horder hobs
  have ho : cornerFactor (d+2) E = (inferInstance : MeasurableSpace (X × A.Fiber)) := by
    have h₁ := measurable_cornerFactor_map_ae (T := E) (S := B) hπ hπt (d+1)
    rw [horder] at h₁
    have h₂ := measurable_cornerFactor_map_ae (T := E) (S := E₀) hP hPt (d+2)
    rw [A.order] at h₂
    have hv := (measurable_snd (α := Y) (β := A.Fiber)).comp h₂
    have hid : Measurable[cornerFactor (d+2) E] (id : X × A.Fiber → X × A.Fiber) :=
      (h₁.mono (cornerFactor_le_succ (d+1) E) le_rfl).prodMk hv
    exact le_antisymm (cornerFactor_le _ E) hid
  exact { Fiber := A.Fiber, cocycle := D, base_order := horder, order := ho,
          lower_projects := by
            obtain ⟨l,hl,hl₀⟩ := low
            exact lower_projections_of_skew_code D d l hl hl₀
          ergodic := hE,
          observe := P, projects := hP, time := hPt }

/-- An a.e. time-equivariant base map suffices: a simultaneous signed-time
pullback of the cocycle can be represented by an everywhere strict one. -/
theorem AbelianCornerCover.exists_pure_base_change {d : ℕ} (A : AbelianCornerCover.{u} d S R)
    (B : StationaryIntAction X μ) (hB : Ergodic (B.shift 1) μ) (horder : cornerFactor (d+1) B = mX)
    (p : X → Y) (hp : MeasurePreserving p μ η) (ht : ∀ n, p ∘ B.shift n =ᵐ[μ] S.shift n ∘ p) :
    Nonempty (AbelianCornerCover.{u} d B (A.cocycle.groupLift (compactHaarProbability A.Fiber))) := by
  obtain ⟨D,hD⟩ := StrictFactorCocycle.exists_ae_pullback S B A.cocycle hp.measurable ht
  exact ⟨A.pureBaseChange B hB horder p hp ht D hD⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

/-- A small standard probability system used to index the successive
actual spaces of a tower. Observed factors can live in any universe. -/
structure BorelStationarySystem where
  Space : Type
  [measurable : MeasurableSpace Space]
  [standard : StandardBorelSpace Space]
  law : Measure Space
  [probability : IsProbabilityMeasure law]
  action : StationaryIntAction Space law

instance BorelStationarySystem.measurableInstance :
    (self : BorelStationarySystem) → MeasurableSpace self.Space := @BorelStationarySystem.measurable
instance BorelStationarySystem.standardInstance :
    ∀ (self : BorelStationarySystem), StandardBorelSpace self.Space := @BorelStationarySystem.standard
instance BorelStationarySystem.probabilityInstance :
    ∀ (self : BorelStationarySystem), MeasureTheory.IsProbabilityMeasure self.law := @BorelStationarySystem.probability

def BorelStationarySystem.ofAction {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (T : StationaryIntAction X μ) : BorelStationarySystem :=
  { Space := X, law := μ, action := T }

/-- The bottom of the tower is a genuine rotation. Every subsequent
layer is an actual compact abelian Haar skew product with canonical
lower factor and the correct upper order. -/
inductive CanonicalHaarTower : ℕ → BorelStationarySystem → Prop where
  | rotation {G : Type} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [MeasurableSpace G] [BorelSpace G] (t : G) :
      CanonicalHaarTower 1 (.ofAction (haarRotation t))
  | extend {d : ℕ} {B R : BorelStationarySystem} (hB : CanonicalHaarTower d B)
      (A : AbelianCornerCover.{0} d B.action R.action) :
      CanonicalHaarTower (d+1) (.ofAction (A.cocycle.groupLift (compactHaarProbability A.Fiber)))

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A single tower maps onto the given system at every signed time. -/
def HasCanonicalTowerCover (d : ℕ) (T : StationaryIntAction X μ) : Prop :=
  ∃ B : BorelStationarySystem, CanonicalHaarTower d B ∧ Ergodic (B.action.shift 1) B.law ∧
    cornerFactor (d+1) B.action = B.measurable ∧ ∃ p : B.Space → X, MeasurePreserving p B.law μ ∧
      ∀ n, p ∘ B.action.shift n =ᵐ[B.law] T.shift n ∘ p

private theorem rotation_tower_cover (T : StationaryIntAction X μ) (he : Ergodic (T.shift 1) μ)
    (ho : cornerFactor 2 T = mX) : HasCanonicalTowerCover 1 T := by
  obtain ⟨M⟩ := kronecker_rotation_model T he ho
  let B := haarRotation M.generator
  have hbt (k : ℤ) : M.code ∘ T.shift k =ᵐ[μ] B.shift k ∘ M.code := M.time.mono fun _ h => h k
  have hB := ergodic_ae_factor M.projects he (B.preserves 1).measurable (hbt 1)
  have hbo := cornerFactor_eq_of_measurable_ae_factor T B 1 M.projects hbt (ho.symm ▸ M.projects.measurable)
  exact ⟨.ofAction B,.rotation _,hB,hbo,M.readout,M.lifts,fun k =>
    inverse_ae_intertwines M.projects M.lifts.measurable M.decode (T.preserves k) (B.preserves k).measurable (hbt k)⟩

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
private theorem extend_tower_cover {d : ℕ} (T : StationaryIntAction X μ)
    {η : Measure LawSignal} [IsProbabilityMeasure η] (S : StationaryIntAction LawSignal η)
    (A : AbelianCornerCover.{0} d S T) (h : HasCanonicalTowerCover d S) : HasCanonicalTowerCover (d+1) T := by
  obtain ⟨B,hB,he,ho,p,hp,ht⟩ := h
  obtain ⟨D,hD⟩ := StrictFactorCocycle.exists_ae_pullback S B.action A.cocycle hp.measurable ht
  let L := A.pureBaseChange B.action he ho p hp ht D hD
  let R := BorelStationarySystem.ofAction (A.cocycle.groupLift (compactHaarProbability A.Fiber))
  refine ⟨.ofAction (L.cocycle.groupLift (compactHaarProbability L.Fiber)),
    .extend (R := R) hB L,L.ergodic,L.order,A.observe ∘ L.observe,A.projects.comp L.projects,?_⟩
  intro k
  exact ((L.time k).fun_comp A.observe).trans (L.projects.quasiMeasurePreserving.ae (A.time k))

private theorem canonical_tower_cover_small (d : ℕ) : ∀ {Y : Type} [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η] (T : StationaryIntAction Y η),
    Ergodic (T.shift 1) η → cornerFactor (d+2) T = mY → HasCanonicalTowerCover (d+1) T := by
  induction d with
  | zero => exact fun T he ho => rotation_tower_cover T he ho
  | succ k ih =>
    intro Y mY _ η _ T he ho
    obtain ⟨ν,hν,S,⟨A⟩⟩ := exists_full_abelian_corner_cover (k+1) T he ho
    have hp : MeasurePreserving Prod.fst (ν.prod (compactHaarProbability A.Fiber)) ν := measurePreserving_fst
    have hS := ergodic_ae_factor hp A.ergodic (S.preserves 1).measurable (ae_of_all _ fun _ => rfl)
    exact extend_tower_cover T S A (ih S hS A.base_order)

/-- Every ergodic system of positive finite order is a factor of one
fixed tower of canonical compact abelian Haar layers over a rotation. -/
theorem exists_canonical_haar_tower (d : ℕ) (T : StationaryIntAction X μ)
    (he : Ergodic (T.shift 1) μ) (ho : cornerFactor (d+2) T = mX) : HasCanonicalTowerCover (d+1) T := by
  cases d with
  | zero => exact rotation_tower_cover T he ho
  | succ k =>
    obtain ⟨ν,hν,S,⟨A⟩⟩ := exists_full_abelian_corner_cover (k+1) T he ho
    have hp : MeasurePreserving Prod.fst (ν.prod (compactHaarProbability A.Fiber)) ν := measurePreserving_fst
    have hS := ergodic_ae_factor hp A.ergodic (S.preserves 1).measurable (ae_of_all _ fun _ => rfl)
    exact extend_tower_cover T S A (canonical_tower_cover_small k S hS A.base_order)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory MeasurableSpace Function Set Filter

noncomputable section

variable {X Y W V : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mW : MeasurableSpace W]
  {μ : Measure X}

abbrev aeReadoutField (μ : Measure X) (p : X → Y) : MeasurableSpace X where
  MeasurableSet' s := ∃ t : Set Y, MeasurableSet t ∧ p ⁻¹' t =ᵐ[μ] s
  measurableSet_empty := ⟨∅,MeasurableSet.empty,.rfl⟩
  measurableSet_compl := by
    rintro s ⟨t,ht,he⟩
    exact ⟨tᶜ,ht.compl,he.compl⟩
  measurableSet_iUnion := by
    intro s hs
    choose t ht he using hs
    exact ⟨⋃ n, t n,MeasurableSet.iUnion ht,by rw [preimage_iUnion]; exact EventuallyEqSet.countable_iUnion he⟩

variable [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]

/-- A standard Borel observation whose events have readouts has one
simultaneous Borel readout. Countably many Boolean coordinates suffice. -/
theorem aeReadoutField_version (p : X → Y) (f : X → V) (hf : Measurable[aeReadoutField μ p] f) :
    ∃ r : Y → V, Measurable r ∧ f =ᵐ[μ] r ∘ p := by
  classical
  let e := mapNatBool V
  have he := (measurable_mapNatBool V).measurableEmbedding (injective_mapNatBool V)
  obtain ⟨d,hd,hd₁⟩ := he.exists_measurable_extend (measurable_id : Measurable (id : V → V)) (fun _ => inferInstance)
  have hs (n : ℕ) : ∃ t : Set Y, MeasurableSet t ∧ p ⁻¹' t =ᵐ[μ] {x | e (f x) n = true} :=
    hf (((measurable_mapNatBool V).eval (a := n)) (measurableSet_singleton true))
  choose t ht ht' using hs
  let b (y : Y) (n : ℕ) := decide (y ∈ t n)
  have hb : Measurable b := Measurable.of_eval fun n => measurable_to_bool (by simpa [b,preimage] using ht n)
  refine ⟨d ∘ b,hd.comp hb,?_⟩
  filter_upwards [ae_all_iff.mpr ht'] with x hx
  have hbx : b (p x) = e (f x) := by
    funext n
    have hn : p x ∈ t n ↔ e (f x) n = true := hx n
    apply Bool.eq_iff_iff.mpr
    simpa [b] using hn
  change f x = d (b (p x))
  rw [hbx]
  exact (congrFun hd₁ (f x)).symm

/-- Coding an invariant field retains its join with any other observation
modulo null sets, even when the two coordinates are dependent. -/
theorem joined_factorCode_version [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (T : StationaryIntAction X μ) (hm : m ≤ mX)
    (p : X → W) (f : X → V) (hf : Measurable[mW.comap p ⊔ m] f) :
    ∃ r : W × LawSignal → V, Measurable r ∧ f =ᵐ[μ] fun x => r (p x,T.factorCode m x) := by
  let z (x : X) := (p x,T.factorCode m x)
  have hl : mW.comap p ⊔ m ≤ aeReadoutField μ z := by
    apply sup_le
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨Prod.fst ⁻¹' s,measurable_fst hs,.rfl⟩
    · intro s hs
      classical
      let g (x : X) := decide (x ∈ s)
      have hg : Measurable[m] g := measurable_to_bool (by simpa [g,preimage] using hs)
      obtain ⟨b,hb,he⟩ := T.exists_factorCode_version hm hg
      refine ⟨(b ∘ Prod.snd) ⁻¹' {true},(hb.comp measurable_snd) (measurableSet_singleton true),?_⟩
      filter_upwards [he] with x hx
      change b (T.factorCode m x) = true ↔ x ∈ s
      change g x = b (T.factorCode m x) at hx
      rw [←hx]
      simp [g]
  exact aeReadoutField_version z f (hf.mono hl le_rfl)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory MeasurableSpace Function Filter Set

noncomputable section

variable {X Y Z V : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace V] {μ : Measure X}

/-- The pullback factor with its ambient Borel null modifications. This
field remains invariant when the time intertwining holds almost surely. -/
abbrev completedFactorField (μ : Measure X) (p : X → Y) : MeasurableSpace X :=
  mX ⊓ aeReadoutField μ p

theorem measurable_completedFactor_of_version (p : X → Y) (f : X → V) (hf : Measurable f)
    (r : Y → V) (hr : Measurable r) (he : f =ᵐ[μ] r ∘ p) : Measurable[completedFactorField μ p] f := by
  intro s hs
  exact ⟨hf hs,r ⁻¹' s,hr hs,(he.symm.preimage s)⟩

theorem completedFactor_observation (p : X → Y) (hp : Measurable p) : Measurable[completedFactorField μ p] p :=
  measurable_completedFactor_of_version p p hp id measurable_id .rfl

theorem completedFactor_version [StandardBorelSpace V] [Nonempty V] (p : X → Y)
    (f : X → V) (hf : Measurable[completedFactorField μ p] f) :
    ∃ r : Y → V, Measurable r ∧ f =ᵐ[μ] r ∘ p :=
  aeReadoutField_version p f (hf.mono inf_le_right le_rfl)

theorem completedFactor_mono {p : X → Y} {q : X → Z} (r : Z → Y) (hr : Measurable r)
    (he : p =ᵐ[μ] r ∘ q) : completedFactorField μ p ≤ completedFactorField μ q := by
  rintro s ⟨hs,t,ht,het⟩
  exact ⟨hs,r ⁻¹' t,hr ht,(he.symm.preimage t).trans het⟩

theorem completedFactor_invariant {p : X → Y} {U : X → X} {S : Y → Y}
    (hU : MeasurePreserving U μ μ) (hS : Measurable S) (he : p ∘ U =ᵐ[μ] S ∘ p) :
    @Measurable X X (completedFactorField μ p) (completedFactorField μ p) U := by
  rintro s ⟨hs,t,ht,het⟩
  exact ⟨hU.measurable hs,S ⁻¹' t,hS ht,(he.symm.preimage t).trans (hU.quasiMeasurePreserving.preimage_ae_eq het)⟩

/-- A field containing a completed factor contains every ambient Borel
version of each of its events. This also applies to a supremum of stages. -/
theorem measurableSet_of_completed_nulls (p : X → Y)
    (hm : completedFactorField μ p ≤ m) (hmX : m ≤ mX) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet[m] t) (he : s =ᵐ[μ] t) : MeasurableSet[m] s := by
  have htX := hmX _ ht
  have hz {z : Set X} (h : MeasurableSet z) (he' : z =ᵐ[μ] ∅) : MeasurableSet[m] z :=
    hm _ ⟨h,∅,MeasurableSet.empty,he'.symm⟩
  have hst : MeasurableSet[m] (s \ t) := hz (hs.diff htX) (by
    filter_upwards [he] with x hx; simp [hx])
  have hts : MeasurableSet[m] (t \ s) := hz (htX.diff hs) (by
    filter_upwards [he] with x hx; simp [hx])
  have eq : s = (t \ (t \ s)) ∪ (s \ t) := by ext x; simp only [mem_union,Set.mem_sdiff]; tauto
  rw [eq]
  exact (ht.diff hts).union hst

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Evaluation in a finite tuple of continuous circle characters. -/
def finiteCharacterMap (F : Finset (ContinuousMonoidHom G Circle)) : G →* (↥F → Circle) where
  toFun x χ := χ.val x
  map_one' := funext fun χ => map_one χ.val
  map_mul' x y := funext fun χ => map_mul χ.val x y

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem finiteCharacterMap_continuous (F : Finset (ContinuousMonoidHom G Circle)) : Continuous (finiteCharacterMap F) :=
  continuous_pi fun χ => χ.val.continuous

/-- The image has the closed subgroup topology it inherits from a finite torus. -/
abbrev FiniteCharacterImage (F : Finset (ContinuousMonoidHom G Circle)) := ↥(finiteCharacterMap F).range

omit [IsTopologicalGroup G] in
theorem finiteCharacterImage_closed (F : Finset (ContinuousMonoidHom G Circle)) :
    IsClosed ((finiteCharacterMap F).range : Set (↥F → Circle)) :=
  (isCompact_range (finiteCharacterMap_continuous F)).isClosed

instance finiteCharacterImage_compact (F : Finset (ContinuousMonoidHom G Circle)) :
    CompactSpace (FiniteCharacterImage F) := isCompact_iff_compactSpace.mp (isCompact_range (finiteCharacterMap_continuous F))

instance finiteCharacterImage_standardBorel (F : Finset (ContinuousMonoidHom G Circle)) :
    StandardBorelSpace (FiniteCharacterImage F) := by
  let : PolishSpace (FiniteCharacterImage F) := (finiteCharacterImage_closed F).polishSpace
  infer_instance

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem finiteCharacterImage_connected [ConnectedSpace G] (F : Finset (ContinuousMonoidHom G Circle)) :
    ConnectedSpace (FiniteCharacterImage F) :=
  isConnected_iff_connectedSpace.mp (isConnected_range (finiteCharacterMap_continuous F))

abbrev finiteCharacterProjection (F : Finset (ContinuousMonoidHom G Circle)) : G →* FiniteCharacterImage F :=
  (finiteCharacterMap F).rangeRestrict

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem finiteCharacterProjection_continuous (F : Finset (ContinuousMonoidHom G Circle)) :
    Continuous (finiteCharacterProjection F) := (finiteCharacterMap_continuous F).subtype_mk _

theorem finiteCharacterProjection_haar [MeasurableSpace G] [BorelSpace G] (F : Finset (ContinuousMonoidHom G Circle)) :
    MeasurePreserving (finiteCharacterProjection F) (compactHaarProbability G) (compactHaarProbability (FiniteCharacterImage F)) := by
  let π := finiteCharacterProjection F
  let ν := compactHaarProbability G
  have h := finiteCharacterProjection_continuous F
  have hs : Surjective π := (finiteCharacterMap F).rangeRestrict_surjective
  let : (ν.map π).IsHaarMeasure := Measure.isHaarMeasure_map_of_isFiniteMeasure ν π h hs
  let : IsProbabilityMeasure (ν.map π) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  exact ⟨h.measurable,Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem finiteCharacterMap_ker (F : Finset (ContinuousMonoidHom G Circle)) {x : G} :
    x ∈ (finiteCharacterMap F).ker ↔ ∀ χ ∈ F, χ x = 1 := by
  change (finiteCharacterMap F) x = 1 ↔ _
  exact ⟨fun h χ hχ => congrFun h ⟨χ,hχ⟩,fun h => funext fun χ => h χ.val χ.property⟩

/-- A common finite set of characters makes all the given observations nearly
invariant under its kernel, uniformly over all points of the compact space. -/
theorem finite_kernel_uniform_orbits {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type*} [Finite ι] (f : ι → C(X,ℂ)) (τ : G → X → X)
    (hc : Continuous (uncurry τ)) (h1 : ∀ x, τ 1 x = x) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (ContinuousMonoidHom G Circle), ∀ u ∈ (finiteCharacterMap F).ker,
      ∀ i x, ‖f i (τ u x) - f i x‖ < ε := by
  let A (i : ι) : C(G,C(X,ℂ)) := (⟨(f i) ∘ uncurry τ,(f i).continuous.comp hc⟩ : C(G × X,ℂ)).curry
  let V (i : ι) : Set G := {u | dist (A i u) (A i 1) < ε}
  have hn (i : ι) : V i ∈ 𝓝 1 := (isOpen_lt ((A i).continuous.dist continuous_const) continuous_const).mem_nhds
    (by simpa [V] using hε : 1 ∈ V i)
  obtain ⟨F,hF⟩ := finite_character_kernel_mem_nhds (iInter_mem.mpr hn)
  refine ⟨F,fun u hu i x => ?_⟩
  have hh := mem_iInter.mp (hF u ((finiteCharacterMap_ker F).mp hu)) i
  have hp := (ContinuousMap.dist_apply_le_dist (f := A i u) (g := A i 1) x).trans_lt hh
  change dist (f i (τ u x)) (f i (τ 1 x)) < ε at hp
  simpa only [h1,dist_eq_norm] using hp

end

end OddLogChowla

end
