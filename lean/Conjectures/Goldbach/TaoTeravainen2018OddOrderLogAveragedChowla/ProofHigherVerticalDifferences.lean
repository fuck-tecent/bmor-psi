import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAbelianCornerCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticAbelianExtension
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTwistedProductCoboundary
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Mathlib.Topology.Metrizable.Uniformity
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticCommutators

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

/-- A measurable map on the target of a measure-preserving factor preserves
the target law if its lift preserves the source law. -/
theorem preserves_of_cover_semiconj {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {η : Measure Y}
    {p : X → Y} (hp : MeasurePreserving p μ η) {V : X → X} (hV : MeasurePreserving V μ μ)
    {U : Y → Y} (hU : Measurable U) (he : p ∘ V = U ∘ p) : MeasurePreserving U η η := by
  refine ⟨hU,?_⟩
  calc
    η.map U = (μ.map p).map U := by rw [hp.map_eq]
    _ = μ.map (p ∘ V) := (Measure.map_map hU hp.measurable).trans (congrArg (Measure.map · μ) he.symm)
    _ = η := (hp.comp hV).map_eq

/-- Moving just one half of an invariant relative square preserves both
its marginal and every diagonal-invariant observable of that marginal.
This works directly for complex L² representatives. -/
theorem fixed_of_preserving_half {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (T : StationaryIntAction X μ) {U : X → X} (hU : Measurable U)
    (hhalf : MeasurePreserving (Prod.map U (id : X → X)) (relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)))
      (relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)))) :
    MeasurePreserving U μ μ ∧ ∀ (f : X → ℂ), Measurable f → f ∘ T.shift 1 =ᵐ[μ] f → f ∘ U =ᵐ[μ] f := by
  let ρ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
  have hfst : MeasurePreserving Prod.fst ρ μ := ⟨measurable_fst,relativeSquare_map_fst μ _⟩
  refine ⟨preserves_of_cover_semiconj hfst hhalf hU rfl,?_⟩
  intro f hf ht
  have hagree := relativeSquare_shared_invariant T hf ht
  apply ae_eq_of_comp_cover hfst (hf.comp hU) hf
  filter_upwards [hhalf.quasiMeasurePreserving.ae hagree,hagree] with z h₁ h₂
  exact h₁.trans h₂.symm

variable {Y G A : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group A] [MetricSpace A] [IsTopologicalGroup A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Three vertical edges forming a spanning tree of the first half of the
true third cube, with the second half fixed. -/
def HasThreePhaseEdges (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ] : Prop :=
  let ρ := thirdCubeLaw (D.groupLift ξ)
  ∀ g : G, let L := fiberLeft (Y := Y) g
    MeasurePreserving (Prod.map (firstColumn L) id) ρ ρ ∧
    MeasurePreserving (Prod.map (firstRow L) id) ρ ρ ∧
    MeasurePreserving (Prod.map (secondColumn L) id) ρ ρ

theorem group_has_three_phase_edges (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hE : Ergodic ((D.groupLift ξ).shift 1) (η.prod ξ)) (hc : HasProductSquareComponents S D ξ) :
    HasThreePhaseEdges S D ξ := fun g => ⟨thirdCube_column_preserves S D ξ hc g,
      thirdCube_row_preserves S D ξ hE hc g,thirdCube_secondColumn_preserves S D ξ hc g⟩

/-- The three exact edge symmetries descend along a surjective fiber
homomorphism. Only an individual lift for each translation is needed. -/
theorem three_phase_edges_mapHom (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ] (φ : G →* A)
    (hs : Surjective φ) (hφ : MeasurePreserving φ ξ (compactHaarProbability A)) (hc : HasThreePhaseEdges S D ξ) :
    HasThreePhaseEdges S (D.mapHom φ hφ.measurable) (compactHaarProbability A) := by
  let E := D.groupLift ξ
  let Q := (D.mapHom φ hφ.measurable).groupLift (compactHaarProbability A)
  let p := Prod.map (id : Y → Y) φ
  have hp : MeasurePreserving p (η.prod ξ) (η.prod (compactHaarProbability A)) := (MeasurePreserving.id η).prod hφ
  have ht (k : ℤ) (z : Y × G) : p (E.shift k z) = Q.shift k (p z) := Prod.ext rfl (map_mul φ _ _)
  let p₁ := Prod.map p p
  have ht₁ (k : ℤ) (z : (Y × G) × Y × G) : p₁ (E.diagonal.shift k z) = Q.diagonal.shift k (p₁ z) := Prod.ext (ht _ _) (ht _ _)
  have h₂ := relativeSquare_map_factor E.diagonal Q.diagonal p₁ (hp.prod hp) (fun k => ht₁ k)
  let p₂ := Prod.map p₁ p₁
  have ht₂ (k : ℤ) (z : ((Y × G) × Y × G) × (Y × G) × Y × G) :
      p₂ (E.diagonal.cubeStep.shift k z) = Q.diagonal.cubeStep.shift k (p₂ z) := Prod.ext (ht₁ _ _) (ht₁ _ _)
  have h₃ := relativeSquare_map_factor E.diagonal.cubeStep Q.diagonal.cubeStep p₂ h₂ (fun k => ht₂ k)
  intro a
  obtain ⟨g,rfl⟩ := hs a
  have hL : Measurable (fiberLeft (Y := Y) (φ g)) := measurable_fst.prodMk (measurable_const.mul measurable_snd)
  have hLp (z : Y × G) : p (fiberLeft g z) = fiberLeft (φ g) (p z) := Prod.ext rfl (map_mul φ _ _)
  obtain ⟨h₁,hrow,hcol⟩ := hc g
  refine ⟨preserves_of_cover_semiconj h₃ h₁ (((hL.prodMap measurable_id).prodMap (hL.prodMap measurable_id)).prodMap measurable_id) ?_,
    preserves_of_cover_semiconj h₃ hrow (((hL.prodMap hL).prodMap measurable_id).prodMap measurable_id) ?_,
    preserves_of_cover_semiconj h₃ hcol (((measurable_id.prodMap hL).prodMap (measurable_id.prodMap hL)).prodMap measurable_id) ?_⟩
  · funext z
    exact Prod.ext (Prod.ext (Prod.ext (hLp _) rfl) (Prod.ext (hLp _) rfl)) rfl
  · funext z
    exact Prod.ext (Prod.ext (Prod.ext (hLp _) (hLp _)) rfl) rfl
  · funext z
    exact Prod.ext (Prod.ext (Prod.ext rfl (hLp _)) (Prod.ext rfl (hLp _))) rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

universe u

/-- A concrete compact abelian extension of a specified order-one base,
itself of order two, mapping onto the observed probability system. -/
structure AbelianQuadraticCover {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
    {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W}
    (S : StationaryIntAction Y η) (R : StationaryIntAction W ζ) where
  Fiber : Type u
  [commFiber : CommGroup Fiber]
  [metricFiber : MetricSpace Fiber]
  [topologicalGroupFiber : IsTopologicalGroup Fiber]
  [compactFiber : CompactSpace Fiber]
  [measurableFiber : MeasurableSpace Fiber]
  [borelFiber : BorelSpace Fiber]
  cocycle : StrictFactorCocycle S mY Fiber
  base_order : cornerFactor 2 S = mY
  order : cornerFactor 3 (cocycle.groupLift (compactHaarProbability Fiber)) = (inferInstance : MeasurableSpace (Y × Fiber))
  edges : HasThreePhaseEdges S cocycle (compactHaarProbability Fiber)
  ergodic : Ergodic ((cocycle.groupLift (compactHaarProbability Fiber)).shift 1) (η.prod (compactHaarProbability Fiber))
  observe : Y × Fiber → W
  projects : MeasurePreserving observe (η.prod (compactHaarProbability Fiber)) ζ
  time : ∀ k, observe ∘ (cocycle.groupLift (compactHaarProbability Fiber)).shift k =ᵐ[η.prod (compactHaarProbability Fiber)] R.shift k ∘ observe

instance AbelianQuadraticCover.commFiberInstance.{proofLevel2, proofLevel3} :
    {Y : Type proofLevel2} → {W : Type proofLevel3} → [_mY : MeasurableSpace Y] → [_inst : StandardBorelSpace Y] → [_inst_1 : MeasurableSpace W] → {η : MeasureTheory.Measure Y} → [_inst_2 : MeasureTheory.IsProbabilityMeasure η] → {ζ : MeasureTheory.Measure W} → {S : StationaryIntAction Y η} → {R : StationaryIntAction W ζ} → (self : AbelianQuadraticCover S R) → CommGroup self.Fiber := @AbelianQuadraticCover.commFiber
instance AbelianQuadraticCover.metricFiberInstance.{proofLevel2, proofLevel3} :
    {Y : Type proofLevel2} → {W : Type proofLevel3} → [_mY : MeasurableSpace Y] → [_inst : StandardBorelSpace Y] → [_inst_1 : MeasurableSpace W] → {η : MeasureTheory.Measure Y} → [_inst_2 : MeasureTheory.IsProbabilityMeasure η] → {ζ : MeasureTheory.Measure W} → {S : StationaryIntAction Y η} → {R : StationaryIntAction W ζ} → (self : AbelianQuadraticCover S R) → MetricSpace self.Fiber := @AbelianQuadraticCover.metricFiber
instance AbelianQuadraticCover.topologicalGroupFiberInstance.{proofLevel2, proofLevel3} :
    ∀ {Y : Type proofLevel2} {W : Type proofLevel3} [_mY : MeasurableSpace Y] [_inst : StandardBorelSpace Y] [_inst_1 : MeasurableSpace W] {η : MeasureTheory.Measure Y} [_inst_2 : MeasureTheory.IsProbabilityMeasure η] {ζ : MeasureTheory.Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ} (self : AbelianQuadraticCover S R), IsTopologicalGroup self.Fiber := @AbelianQuadraticCover.topologicalGroupFiber
instance AbelianQuadraticCover.compactFiberInstance.{proofLevel2, proofLevel3} :
    ∀ {Y : Type proofLevel2} {W : Type proofLevel3} [_mY : MeasurableSpace Y] [_inst : StandardBorelSpace Y] [_inst_1 : MeasurableSpace W] {η : MeasureTheory.Measure Y} [_inst_2 : MeasureTheory.IsProbabilityMeasure η] {ζ : MeasureTheory.Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ} (self : AbelianQuadraticCover S R), CompactSpace self.Fiber := @AbelianQuadraticCover.compactFiber
instance AbelianQuadraticCover.measurableFiberInstance.{proofLevel2, proofLevel3} :
    {Y : Type proofLevel2} → {W : Type proofLevel3} → [_mY : MeasurableSpace Y] → [_inst : StandardBorelSpace Y] → [_inst_1 : MeasurableSpace W] → {η : MeasureTheory.Measure Y} → [_inst_2 : MeasureTheory.IsProbabilityMeasure η] → {ζ : MeasureTheory.Measure W} → {S : StationaryIntAction Y η} → {R : StationaryIntAction W ζ} → (self : AbelianQuadraticCover S R) → MeasurableSpace self.Fiber := @AbelianQuadraticCover.measurableFiber
instance AbelianQuadraticCover.borelFiberInstance.{proofLevel2, proofLevel3} :
    ∀ {Y : Type proofLevel2} {W : Type proofLevel3} [_mY : MeasurableSpace Y] [_inst : StandardBorelSpace Y] [_inst_1 : MeasurableSpace W] {η : MeasureTheory.Measure Y} [_inst_2 : MeasureTheory.IsProbabilityMeasure η] {ζ : MeasureTheory.Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ} (self : AbelianQuadraticCover S R), BorelSpace self.Fiber := @AbelianQuadraticCover.borelFiber

variable {Y W : Type*} {G : Type u} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [mW : MeasurableSpace W]
  [StandardBorelSpace W] [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} [IsProbabilityMeasure ζ]

/-- A pure quadratic observation of the grouped model lifts without loss
of its joint law to a pure quadratic abelian skew product. -/
theorem order_two_group_cover (S : StationaryIntAction Y η) (R : StationaryIntAction W ζ) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hE : Ergodic ((D.groupLift ξ).shift 1) (η.prod ξ)) (hc : HasProductSquareComponents S D ξ)
    (hY : cornerFactor 2 S = mY) (hW : cornerFactor 3 R = mW)
    {f : Y × G → W} (hf : MeasurePreserving f (η.prod ξ) ζ)
    (htf : ∀ k, f ∘ (D.groupLift ξ).shift k =ᵐ[η.prod ξ] R.shift k ∘ f) :
    Nonempty (AbelianQuadraticCover.{u} S R) := by
  let N := (commutator G).topologicalClosure
  let : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
  let : MetricSpace (TopologicalAbelianization G) := TopologicalSpace.metrizableSpaceMetric _
  let E := D.groupLift ξ
  let γ := η.prod ξ
  let p := E.factorCode (cornerFactor 3 E)
  let F := E.codedBase (cornerFactor_le 3 E) (cornerFactor_invariant 3 E)
  have hp : Measurable p := (E.measurable_factorCode (cornerFactor_invariant 3 E)).mono (cornerFactor_le 3 E) le_rfl
  let : IsProbabilityMeasure (γ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  obtain ⟨K,hK,u,b,hu,hb,_,_,hbt,hut,_⟩ := quadratic_is_abelian_extension S D ξ hE hc hY
  let : IsClosed (K : Set (TopologicalAbelianization G)) := hK
  let A := (TopologicalAbelianization G) ⧸ K
  let : MetricSpace A := TopologicalSpace.metrizableSpaceMetric _
  let C := (D.mapHom (QuotientGroup.mk' N) QuotientGroup.measurable_coe).mapHom (QuotientGroup.mk' K) QuotientGroup.measurable_coe
  let Q := C.groupLift (compactHaarProbability A)
  obtain ⟨a,ha,hat,_⟩ := factor_through_coded_corner E R 3 hf htf hW
  have hp' : MeasurePreserving p γ (γ.map p) := ⟨hp,rfl⟩
  have hF : Ergodic (F.shift 1) (γ.map p) := ergodic_ae_factor hp' hE (F.preserves 1).measurable
    (ae_of_all _ fun z => E.factorCode_shift 1 z)
  have hF' : cornerFactor 3 F = (inferInstance : MeasurableSpace LawSignal) := coded_cornerFactor_eq E 2
  have hord : cornerFactor 3 Q = (inferInstance : MeasurableSpace (Y × A)) := by
    apply cornerFactor_eq_of_measurable_ae_factor F Q 2 hu hut
    rw [hF']
    exact hu.measurable
  have hedges := three_phase_edges_mapHom S D ξ (QuotientGroup.mk' N) QuotientGroup.mk_surjective
    (quotient_preserves_haar N ξ) (group_has_three_phase_edges S D ξ hE hc)
  have hedges' := three_phase_edges_mapHom S _ _ (QuotientGroup.mk' K) QuotientGroup.mk_surjective
    (quotient_preserves_haar K (compactHaarProbability (TopologicalAbelianization G))) hedges
  refine ⟨{ Fiber := A, cocycle := C, base_order := hY, order := hord, edges := hedges',
            ergodic := ergodic_ae_factor hu hF (Q.preserves 1).measurable (hut 1),
            observe := a ∘ b, projects := ha.comp hb, time := ?_ }⟩
  intro k
  exact ((hbt k).fun_comp a).trans (hb.quasiMeasurePreserving.ae (hat k))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function Matrix

noncomputable section

universe u

variable {Y G V : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MeasurableSpace G]
  [MeasurableSpace V] [StandardBorelSpace V] [MulAction G V] [MeasurableSMul₂ G V] {η : Measure Y}
  [IsProbabilityMeasure η] {S : StationaryIntAction Y η} {C : StrictFactorCocycle S mY G}
  {ν : Measure (Y × V)} [IsProbabilityMeasure ν]

/-- Start with a genuine Haar group cover of a pure order-two coordinate
system. Rebase at the covering system's own Kronecker factor and produce
a pure, ergodic abelian quadratic extension mapping to the same coordinates. -/
theorem HaarCoordinateCover.quadratic_cover (A : HaarCoordinateCover.{u} S C ν)
    (hS : cornerFactor 2 S = mY) (hW : cornerFactor 3 A.coordinateAction = (inferInstance : MeasurableSpace (Y × V))) :
    let γ := η.prod (compactHaarProbability A.Fiber)
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let p := E.factorCode (cornerFactor 2 E)
    let R := E.codedBase (cornerFactor_le 2 E) (cornerFactor_invariant 2 E)
    let hp : Measurable p := (E.measurable_factorCode (cornerFactor_invariant 2 E)).mono (cornerFactor_le 2 E) le_rfl
    letI : IsProbabilityMeasure (γ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
    Nonempty (AbelianQuadraticCover.{u} R A.coordinateAction) := by
  let γ := η.prod (compactHaarProbability A.Fiber)
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let p := E.factorCode (cornerFactor 2 E)
  let R := E.codedBase (cornerFactor_le 2 E) (cornerFactor_invariant 2 E)
  have hp : Measurable p := (E.measurable_factorCode (cornerFactor_invariant 2 E)).mono (cornerFactor_le 2 E) le_rfl
  let : IsProbabilityMeasure (γ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  obtain ⟨K,hK,D,q,r,hq,hr,_,hir,_,ht,hc⟩ := group_cover_kronecker_square_components S A.cocycle A.ergodic hS
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let F := D.groupLift (closedSubgroupHaar K hK)
  have ht' (k : ℤ) : q ∘ F.shift k =ᵐ[(γ.map p).prod (closedSubgroupHaar K hK)] E.shift k ∘ q := ht k
  have hF := ergodic_ae_factor hr A.ergodic (F.preserves 1).measurable
    (inverse_ae_intertwines hq hr.measurable hir (F.preserves 1) (E.preserves 1).measurable (ht' 1))
  let b (z : Y × A.Fiber) := (z.1,A.observe z)
  have hb (k : ℤ) : b ∘ E.shift k =ᵐ[γ] A.coordinateAction.shift k ∘ b := (A.time k).mono fun _ hx => Prod.ext rfl hx
  exact order_two_group_cover R A.coordinateAction D (closedSubgroupHaar K hK) hF hc
    (coded_cornerFactor_eq E 1) hW (A.projects.comp hq)
    (fun k => ((ht' k).fun_comp b).trans (hq.quasiMeasurePreserving.ae (hb k)))

local instance (n : ℕ) : CompactSpace (CoordinateBall n) := coordinateBall_compact n
local instance (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := coordinateBallAction n
local instance (n : ℕ) : MeasurableSMul₂ (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := by
  let : ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (CoordinateBall n) := continuous_coordinateBallAction n
  infer_instance

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Every positive spectral cut used for the triple-correlation quadratic
factor has an order-two compact abelian cover. Its factor map preserves
the original distribution of lower code and all frame coordinates. -/
theorem conditioned_cut_has_abelian_quadratic_cover (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (v : UnitObservation (fullCubeCoordinates 2 T).cube.Space) {t : ℝ} (ht : 0 < t) :
    let P := fullCubeCoordinates 2 T
    let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
    let B := P.cutFrame J ht
    let p := T.factorCode (cornerFactor 2 T)
    let S := T.codedBase (cornerFactor_le 2 T) (cornerFactor_invariant 2 T)
    let hp : Measurable p := (T.measurable_factorCode (cornerFactor_invariant 2 T)).mono (cornerFactor_le _ T) le_rfl
    letI : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
    ∃ (C : StrictFactorCocycle S (inferInstance : MeasurableSpace LawSignal) (Matrix.unitaryGroup (Fin ⌊t⁻¹⌋₊) ℂ))
      (A : HaarCoordinateCover.{0} S C (μ.map (fun x => (p x,B.compactCoordinates x)))),
      (∀ k, ∀ᵐ x ∂μ, B.compactCoordinates (T.shift k x) = C.val k (p x) • B.compactCoordinates x) ∧
      let γ := (μ.map p).prod (compactHaarProbability A.Fiber)
      let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
      let a := E.factorCode (cornerFactor 2 E)
      let R := E.codedBase (cornerFactor_le 2 E) (cornerFactor_invariant 2 E)
      let ha : Measurable a := (E.measurable_factorCode (cornerFactor_invariant 2 E)).mono (cornerFactor_le 2 E) le_rfl
      letI : IsProbabilityMeasure (γ.map a) := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
      Nonempty (AbelianQuadraticCover.{0} R A.coordinateAction) := by
  let p := T.factorCode (cornerFactor 2 T)
  have hp : Measurable p := (T.measurable_factorCode (cornerFactor_invariant 2 T)).mono (cornerFactor_le 2 T) le_rfl
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let P := fullCubeCoordinates 2 T
  let J := v.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
  let B := P.cutFrame J ht
  let f (x : X) := (p x,B.compactCoordinates x)
  have hf : Measurable f := hp.prodMk B.measurable_compactCoordinates
  let : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  obtain ⟨C,A,hW,ht'⟩ := conditioned_cut_coordinate_factor T 1 v ht hE
  exact ⟨C,A,ht',A.quadratic_cover (coded_cornerFactor_eq T 1) hW⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped MeasureTheory

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Express a real cube moment as a pairing of the half-cube tensor with
its own bounded diagonal-invariant conditional expectation. -/
theorem half_cube_witness_pairing (T : StationaryIntAction X μ) (d : ℕ) (f : UnitObservation X) :
    let P := fullCubeCoordinates d T
    let H := P.whole f
    let J := H.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
    cubeMoment (d+1) T f = ∫ z, H z * J z ∂P.cube.measure := by
  let P := fullCubeCoordinates d T
  let γ := P.cube.measure
  let hm := MeasurableSpace.invariants_le (P.cube.diagonal.shift 1)
  let H := P.whole f
  let J := H.conditioned γ hm
  have hJ : StronglyMeasurable[MeasurableSpace.invariants (P.cube.diagonal.shift 1)] J.val :=
    H.measurable.stronglyMeasurable.integral_condExpKernel
  have hcond := condExp_ae_eq_integral_condExpKernel (μ := γ) hm H.integrable
  have hpair : (∫ z, H z*J z ∂γ) = ∫ z, J z*J z ∂γ := by
    change (∫ z, (H.val*J.val) z ∂γ) = _
    rw [←integral_condExp hm (μ := γ) (f := H.val*J.val)]
    apply integral_congr_ae
    have h := condExp_mul_of_stronglyMeasurable_right hJ (show Integrable (H.val*J.val) γ from (H.mul J).integrable) H.integrable
    filter_upwards [h,hcond] with z hz hv
    exact hz.trans (congrArg (· * J z) hv)
  rw [cubeMoment_eq_full_coordinates]
  change (∫ w, H w.1*H w.2 ∂relativeSquare γ hm) = ∫ z, H z*J z ∂γ
  rw [hpair,integral_relativeSquare_mul γ hm H.integrable H.integrable (H.tensor H).integrable]
  exact integral_congr_ae (hcond.mul hcond)

/-- Real order-two purity supplies a bounded invariant witness on the
actual parallelogram for each nonzero real observable. -/
theorem exists_real_square_witness (T : StationaryIntAction X μ) (hord : cornerFactor 3 T = mX)
    (f : UnitObservation X) (hn : ¬ f.val =ᵐ[μ] 0) :
    let P := fullCubeCoordinates 2 T
    ∃ J : UnitObservation P.cube.Space,
      (∀ k z, J (P.cube.diagonal.shift k z) = J z) ∧ (∫ z, P.whole f z * J z ∂P.cube.measure) ≠ 0 := by
  let P := fullCubeCoordinates 2 T
  let H := P.whole f
  let J := H.conditioned P.cube.measure (MeasurableSpace.invariants_le (P.cube.diagonal.shift 1))
  refine ⟨J,H.conditioned_invariant P.cube.diagonal,?_⟩
  intro hz
  have hzero := (cubeMoment_zero_iff_cornerProjection 2 T f).mp ((half_cube_witness_pairing T 2 f).trans hz)
  have hmf : Measurable[cornerFactor 3 T] f.val := by rw [hord]; exact f.measurable
  have he := condExp_ae_eq_integral_condExpKernel (μ := μ) (cornerFactor_le 3 T) f.integrable
  rw [condExp_of_stronglyMeasurable (cornerFactor_le 3 T) hmf.stronglyMeasurable f.integrable] at he
  exact hn (he.trans hzero)

variable {Y A : Type*} [MeasurableSpace Y] [Group A] [MetricSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [MeasurableSpace A] [BorelSpace A] {η : Measure Y} [IsProbabilityMeasure η]

def realFiberCharacter (χ : A →* Circle) (hc : Continuous χ) : UnitObservation (Y × A) where
  val z := (χ z.2 : ℂ).re
  measurable := Complex.continuous_re.measurable.comp (measurable_subtype_coe.comp (hc.measurable.comp measurable_snd))
  unit _ := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)

/-- Continuity at the identity and full support of Haar make the real
part nonzero in L², for finite-order characters as well. -/
theorem realFiberCharacter_nonzero (χ : A →* Circle) (hc : Continuous χ) :
    ¬ (realFiberCharacter (Y := Y) χ hc).val =ᵐ[η.prod (compactHaarProbability A)] 0 := by
  intro h
  let g (a : A) := (χ a : ℂ).re
  have hg : Continuous g := Complex.continuous_re.comp (continuous_subtype_val.comp hc)
  have he : g =ᵐ[compactHaarProbability A] (fun _ => 0) :=
    ae_eq_of_comp_cover (measurePreserving_snd (μ := η) (ν := compactHaarProbability A)) hg.measurable measurable_const h
  have h₁ := congrFun (Measure.eq_of_ae_eq he hg continuous_const) 1
  simp [g] at h₁

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function ProbabilityTheory
open scoped ComplexConjugate MeasureTheory

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X]

def UnitObservation.toComplex (u : UnitObservation X) : ComplexUnitObservation X where
  val x := u x
  measurable := Complex.continuous_ofReal.measurable.comp u.measurable
  bound x := by simpa only [Complex.norm_real,Real.norm_eq_abs] using u.unit x

def circleObservation (f : X → Circle) (hf : Measurable f) : ComplexUnitObservation X where
  val x := f x
  measurable := measurable_subtype_coe.comp hf
  bound x := (Circle.norm_coe (f x)).le

def realPartObservation (f : ComplexUnitObservation X) : UnitObservation X where
  val x := (f x).re
  measurable := Complex.continuous_re.measurable.comp f.measurable
  unit x := (Complex.abs_re_le_norm _).trans (f.bound x)

def complexAtOrigin (f : ComplexUnitObservation X) : (d : ℕ) → CubeAddress d → ComplexUnitObservation X
  | 0, _ => f
  | d+1, (false,v) => complexAtOrigin f d v
  | _+1, (true,_) => (realPartObservation f).toComplex

theorem complexAtOrigin_root (f : ComplexUnitObservation X) (d : ℕ) : complexAtOrigin f d (originCubeAddress d) = f := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem realTensor_complexCubeRead (T : StationaryIntAction X μ) (d : ℕ) (f : UnitObservation X)
    (z : (fullCubeCoordinates d T).cube.Space) :
    complexCubeRead T d (fun _ => f.toComplex) z = ((fullCubeCoordinates d T).whole f z : ℂ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change complexCubeRead T d (fun _ => f.toComplex) z.1 * complexCubeRead T d (fun _ => f.toComplex) z.2 =
      (((fullCubeCoordinates d T).whole f z.1 * (fullCubeCoordinates d T).whole f z.2 : ℝ) : ℂ)
    rw [ih,ih,Complex.ofReal_mul]

theorem complexAtOrigin_realPart (T : StationaryIntAction X μ) (d : ℕ) (f : ComplexUnitObservation X)
    (z : (fullCubeCoordinates d T).cube.Space) :
    (complexCubeRead T d (complexAtOrigin f d) z).re = (fullCubeCoordinates d T).whole (realPartObservation f) z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let r := realPartObservation f
    change (complexCubeRead T d (complexAtOrigin f d) z.1 * complexCubeRead T d (fun _ => r.toComplex) z.2).re =
      (fullCubeCoordinates d T).whole r z.1 * (fullCubeCoordinates d T).whole r z.2
    rw [realTensor_complexCubeRead,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,ih,r]

/-- Purity forces nonzero projection in the specified alternating complex mode.
Only the real part at the origin is needed to pass from real to complex tests. -/
theorem pure_complex_cube_nonzero (T : StationaryIntAction X μ) (d : ℕ) (ho : cornerFactor (d+1) T = mX)
    (f : ComplexUnitObservation X) (hn : ¬ (realPartObservation f).val =ᵐ[μ] 0) :
    (∫ z, complexAlternatingRead T (d+1) f z ∂(fullCubeCoordinates (d+1) T).cube.measure) ≠ 0 := by
  let r := realPartObservation f
  let P := fullCubeCoordinates (d+1) T
  let F := complexAtOrigin f (d+1)
  have hr : cubeMoment (d+1) T r ≠ 0 := by
    intro h
    have hz := (cubeMoment_zero_iff_cornerProjection d T r).mp h
    have hmeas : Measurable[cornerFactor (d+1) T] r.val := by rw [ho]; exact r.measurable
    have he := condExp_ae_eq_integral_condExpKernel (μ := μ) (cornerFactor_le (d+1) T) r.integrable
    rw [condExp_of_stronglyMeasurable (cornerFactor_le (d+1) T) hmeas.stronglyMeasurable r.integrable] at he
    exact hn (he.trans hz)
  have hm : (∫ z, complexCubeRead T (d+1) F z ∂P.cube.measure) ≠ 0 := by
    intro h
    apply hr
    rw [cubeMoment_eq_full_coordinates]
    have he := integral_re ((complexCubeRead T (d+1) F).integrable (μ := P.cube.measure))
    change (∫ z, (complexCubeRead T (d+1) F z).re ∂P.cube.measure) = (∫ z, complexCubeRead T (d+1) F z ∂P.cube.measure).re at he
    rw [h] at he
    simpa only [F,complexAtOrigin_realPart,Complex.zero_re] using he
  simpa only [F,complexAtOrigin_root] using complexAlternatingRead_nonzero (d+1) T F hm

def circleCubeMode (T : StationaryIntAction X μ) (d : ℕ) (f : X → Circle) (z : (fullCubeCoordinates d T).cube.Space) : Circle :=
  alternatingCubeHom d (fun v => f (cubeVertex T d v z))

theorem circleCubeMode_complex (T : StationaryIntAction X μ) (d : ℕ) (f : X → Circle) (hf : Measurable f)
    (z : (fullCubeCoordinates d T).cube.Space) : complexAlternatingRead T d (circleObservation f hf) z = (circleCubeMode T d f z : ℂ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change complexAlternatingRead T d (circleObservation f hf) z.1 * conj (complexAlternatingRead T d (circleObservation f hf) z.2) =
      ((circleCubeMode T d f z.1 / circleCubeMode T d f z.2 : Circle) : ℂ)
    rw [ih,ih,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]

/-- An explicit bounded invariant multiplier has nonzero pairing with the
alternating vertical phase on the actual cube. -/
theorem pure_circleCubeMode_witness (T : StationaryIntAction X μ) (d : ℕ) (ho : cornerFactor (d+1) T = mX)
    (f : X → Circle) (hf : Measurable f) (hn : ¬ (realPartObservation (circleObservation f hf)).val =ᵐ[μ] 0) :
    let P := fullCubeCoordinates d T
    ∃ J : ComplexUnitObservation P.cube.Space, (∀ k z, J (P.cube.diagonal.shift k z) = J z) ∧
      (∫ z, (circleCubeMode T d f z : ℂ) * J z ∂P.cube.measure) ≠ 0 := by
  let P := fullCubeCoordinates d T
  let H := complexAlternatingRead T d (circleObservation f hf)
  let hm := MeasurableSpace.invariants_le (P.cube.diagonal.shift 1)
  let J := H.conjugate.conditioned P.cube.measure hm
  refine ⟨J,H.conjugate.conditioned_invariant P.cube.diagonal,?_⟩
  have h := pure_complex_cube_nonzero T d ho (circleObservation f hf) hn
  change (∫ z, (H.tensor H.conjugate) z ∂relativeSquare P.cube.measure hm) ≠ 0 at h
  rw [ComplexUnitObservation.integral_tensor_conditioned_right] at h
  simpa only [H,circleCubeMode_complex] using h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}

theorem fullCubeFactorMap_signed (T : StationaryIntAction Y η) {V : Type*} [MeasurableSpace V] [StandardBorelSpace V]
    {ν : Measure V} [IsProbabilityMeasure ν] (D : StationaryIntAction V ν) (p : Y → V)
    (ht : ∀ k z, p (T.shift k z) = D.shift k (p z)) (s : ℕ) (k : ℤ) (z : (fullCubeCoordinates s T).cube.Space) :
    fullCubeFactorMap T D p s ((fullCubeCoordinates s T).cube.diagonal.shift k z) =
      (fullCubeCoordinates s D).cube.diagonal.shift k (fullCubeFactorMap T D p s z) := by
  apply cubeVertex_ext D s
  intro v
  simp only [cubeVertex_shift,fullCubeFactorMap_vertex,ht]

/-- Purity of a compact abelian skew product gives a type certificate for
each vertical character at the corresponding order, over an ergodic base. -/
theorem pure_extension_character_type {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (D : StrictFactorCocycle S mY G)
    (hbase : Ergodic (S.shift 1) η) (s : ℕ)
    (horder : cornerFactor (s+1) (D.groupLift (compactHaarProbability G)) = (inferInstance : MeasurableSpace (Y × G)))
    (χ : G →* Circle) (hc : Continuous χ) :
    let Q := fullCubeCoordinates s S
    let C := D.mapHom χ hc.measurable
    ∃ g : Q.cube.Space → Circle, Measurable g ∧ ∀ᵐ z ∂Q.cube.measure, ∀ k : ℤ,
      g (Q.cube.diagonal.shift k z) = (C.cubeDerivative s).val k z * g z := by
  let ξ := compactHaarProbability G
  let E := D.groupLift ξ
  let P := fullCubeCoordinates s E
  let Q := fullCubeCoordinates s S
  let π := fullCubeFactorMap E S Prod.fst s
  let C := D.mapHom χ hc.measurable
  let f (x : Y × G) := χ x.2
  let Ψ := circleCubeMode E s f
  have hf : Measurable f := hc.measurable.comp measurable_snd
  have hΨ : Measurable Ψ := (measurable_alternatingCubeHom s).comp (Measurable.of_eval fun v => hf.comp (cubeVertex_preserves E s v).measurable)
  have hp : MeasurePreserving Prod.fst (η.prod ξ) η := measurePreserving_fst
  have hπ := fullCubeFactorMap_preserves E S Prod.fst hp (fun _ _ => rfl) s
  have htπ (k : ℤ) := fullCubeFactorMap_signed E S Prod.fst (fun _ _ => rfl) s k
  have hphase (k : ℤ) (z : P.cube.Space) : Ψ (P.cube.diagonal.shift k z) = (C.cubeDerivative s).val k (π z) * Ψ z := by
    let F (v : CubeAddress s) := f (cubeVertex E s v z)
    let B (v : CubeAddress s) := χ (D.val k (cubeVertex E s v z).1)
    have he : (fun v => f (cubeVertex E s v (P.cube.diagonal.shift k z))) = B*F := funext fun v => by
      rw [cubeVertex_shift]
      exact map_mul χ _ _
    change alternatingCubeHom s _ = alternatingCubeHom s (fun v => C.val k (cubeVertex S s v (fullCubeFactorMap E S Prod.fst s z))) * _
    simp only [fullCubeFactorMap_vertex]
    exact (congrArg (alternatingCubeHom s) he).trans (map_mul _ _ _)
  obtain ⟨J,hJ,hn⟩ := pure_circleCubeMode_witness E s horder f hf (realFiberCharacter_nonzero χ hc)
  let H := (circleObservation Ψ hΨ).mul J
  have hcov (k : ℤ) : ∀ᵐ z ∂P.cube.measure, H (P.cube.diagonal.shift k z) = (((C.cubeDerivative s).val k (π z) : Circle) : ℂ) * H z := by
    apply ae_of_all
    intro z
    change (Ψ (P.cube.diagonal.shift k z) : ℂ) * J (P.cube.diagonal.shift k z) = _ * ((Ψ z : ℂ) * J z)
    rw [hphase,Circle.coe_mul,hJ,mul_assoc]
  obtain ⟨b,hb,hbn,hbt⟩ := conditional_phase_transfer P.cube.diagonal Q.cube.diagonal hπ htπ
    (C.cubeDerivative s).val (C.cubeDerivative s).measurable H.val H.measurable H.integrable hn hcov
  obtain ⟨u,g,hu,hpos,hstable,hg,hlocal⟩ := local_circle_of_complex_transfer ((C.cubeDerivative s).val 1) b hb hbn (hbt 1)
  exact cubeDerivative_transfer_of_local S hbase C s hu hpos hstable g hg hlocal

/-- On each true positive adjacent corner extension every vertical character
has the prescribed type. The transfer is measurable and works for every
integer time on one conull set of the lower system's cube. -/
theorem AbelianCornerCover.character_type {d : ℕ} (A : AbelianCornerCover d S R)
    (χ : A.Fiber →* Circle) (hc : Continuous χ) :
    let s := d+1
    let Q := fullCubeCoordinates s S
    let C := A.cocycle.mapHom χ hc.measurable
    ∃ g : Q.cube.Space → Circle, Measurable g ∧ ∀ᵐ z ∂Q.cube.measure, ∀ k : ℤ,
      g (Q.cube.diagonal.shift k z) = (C.cubeDerivative s).val k z * g z := by
  have hp : MeasurePreserving Prod.fst (η.prod (compactHaarProbability A.Fiber)) η := measurePreserving_fst
  exact pure_extension_character_type A.cocycle
    (ergodic_ae_factor hp A.ergodic (S.preserves 1).measurable (ae_of_all _ fun _ => rfl)) (d+1) A.order χ hc

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter
open scoped Topology

noncomputable section

/-- Countably many continuous circle characters separate the points of a
compact metrizable abelian group. Shrinking identity neighborhoods gives
one finite family of characters per radius. -/
theorem countable_separating_characters {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    ∃ D : Set (ContinuousMonoidHom G Circle), D.Countable ∧
      ∀ x : G, (∀ χ ∈ D, χ x = 1) → x = 1 := by
  classical
  choose F hF using fun n : ℕ => finite_character_kernel_mem_nhds (G := G)
    (Metric.ball_mem_nhds (1 : G) (show 0 < 1/((n:ℝ)+1) by positivity))
  let D := ⋃ n, (F n : Set (ContinuousMonoidHom G Circle))
  refine ⟨D,countable_iUnion fun n => (F n).countable_toSet,fun x hx => ?_⟩
  apply dist_eq_zero.mp
  by_contra! hn
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (dist_nonneg (x := x) (y := 1)) (Ne.symm hn))
  have hu := hF n x (fun χ hχ => hx χ (mem_iUnion.mpr ⟨n,hχ⟩))
  exact (not_lt_of_ge hn'.le) (show dist x 1 < 1/((n:ℝ)+1) from hu)

/-- A Borel map to a closed embedded compact subgroup, equivariant
under translations by that subgroup. It is built from two Borel sections. -/
theorem equivariant_fiber_retraction {G H : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [CommGroup H] [MetricSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (e : G →* H) (hc : Continuous e) (hi : Injective e) :
    ∃ r : H → G, Measurable r ∧ ∀ g h, r (e g*h) = g*r h := by
  let N := e.range
  let : IsClosed (N : Set H) := (isCompact_range hc).isClosed
  let q := QuotientGroup.mk' N
  borelize (H ⧸ N)
  obtain ⟨a,ha,hqa⟩ := exists_borel_section_of_compact (p := q) QuotientGroup.continuous_mk QuotientGroup.mk_surjective
  obtain ⟨b,hb,heb⟩ := exists_borel_section_of_compact (p := e.rangeRestrict) (hc.subtype_mk _) e.rangeRestrict_surjective
  let L (h : H) := h / a (q h)
  have hL (h : H) : L h ∈ N := (QuotientGroup.eq_one_iff _).mp (by
    change q (h/a (q h)) = 1
    rw [map_div,hqa,div_self'])
  let t (h : H) : N := ⟨L h,hL h⟩
  have ht : Measurable t := (measurable_id.div (ha.comp QuotientGroup.continuous_mk.measurable)).subtype_mk
  have he (h : H) : e (b (t h)) = L h := congrArg Subtype.val (heb (t h))
  refine ⟨b ∘ t,hb.comp ht,fun g h => hi ?_⟩
  change e (b (t (e g*h))) = e (g*b (t h))
  have hq : q (e g) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨g,rfl⟩
  rw [map_mul,he,he]
  change (e g*h)/a (q (e g*h)) = e g*(h/a (q h))
  rw [map_mul,hq,one_mul,mul_div_assoc]

theorem alternatingCubeHom_natural {A B : Type*} [CommGroup A] [CommGroup B] (p : A →* B)
    (d : ℕ) (f : CubeAddress d → A) :
    p (alternatingCubeHom d f) = alternatingCubeHom d (fun v => p (f v)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change p (alternatingCubeHom d (fun v => f (false,v))/alternatingCubeHom d (fun v => f (true,v))) = _
    rw [map_div,ih,ih]
    rfl

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}

/-- All character transfers assemble into a single transfer taking values
in the actual compact abelian structure group. The quotient correction
works on every invariant component of the true cube simultaneously. -/
theorem AbelianCornerCover.cocycle_type {d : ℕ} (A : AbelianCornerCover d S R) :
    let s := d+1
    let Q := fullCubeCoordinates s S
    ∃ g : Q.cube.Space → A.Fiber, Measurable g ∧ ∀ᵐ z ∂Q.cube.measure, ∀ k : ℤ,
      g (Q.cube.diagonal.shift k z) = (A.cocycle.cubeDerivative s).val k z * g z := by
  classical
  let s := d+1
  let Q := fullCubeCoordinates s S
  obtain ⟨D,hD,hsep⟩ := countable_separating_characters (G := A.Fiber)
  let : Countable D := hD.to_subtype
  let H := D → Circle
  let : MetricSpace H := TopologicalSpace.metrizableSpaceMetric H
  let e : A.Fiber →* H :=
    { toFun := fun a χ => χ.val a
      map_one' := funext fun χ => map_one χ.val
      map_mul' := fun a b => funext fun χ => map_mul χ.val a b }
  have hc : Continuous e := continuous_pi fun χ => χ.val.continuous
  have hi : Injective e := by
    intro a b he
    apply div_eq_one.mp
    apply hsep
    intro χ hχ
    exact (map_div χ a b).trans (div_eq_one.mpr (congrFun he ⟨χ,hχ⟩))
  obtain ⟨r,hr,he⟩ := equivariant_fiber_retraction e hc hi
  choose f hf htime using fun χ : D => A.character_type χ.val.toMonoidHom χ.val.continuous
  let U (z : Q.cube.Space) (χ : D) := f χ z
  have hU : Measurable U := Measurable.of_eval hf
  refine ⟨r ∘ U,hr.comp hU,?_⟩
  filter_upwards [ae_all_iff.mpr htime] with z hz
  intro k
  have ht : U (Q.cube.diagonal.shift k z) = e ((A.cocycle.cubeDerivative s).val k z) * U z := by
    funext χ
    apply (hz χ k).trans
    exact congrArg (· * U z χ) (alternatingCubeHom_natural χ.val.toMonoidHom s _).symm
  exact (congrArg r ht).trans (he _ _)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A circle coboundary pulled back along any number of first-coordinate
faces descends to its distinguished vertex on the original system. -/
theorem cube_origin_phase_descends (T : StationaryIntAction X μ) (d : ℕ) (q : X → Circle) (hq : Measurable q)
    (h : HasInvariantPhase ((fullCubeCoordinates d T).cube.diagonal.shift 1)
      (q ∘ (fullCubeCoordinates d T).cube.origin) (fullCubeCoordinates d T).cube.measure) :
    HasInvariantPhase (T.shift 1) q μ := by
  induction d with
  | zero => exact h
  | succ d ih =>
    let P := fullCubeCoordinates d T
    obtain ⟨b,hb,ht⟩ := h
    apply ih
    exact relativeSquare_phase_fst P.cube.diagonal (q ∘ P.cube.origin) (hq.comp P.cube.preserves.measurable) b hb ht

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem phase_ratio_under_symmetry {D L : X → X} (hL : MeasurePreserving L μ μ) (hc : ∀ x, L (D x) = D (L x))
    {q : X → Circle} (h : HasInvariantPhase D q μ) :
    HasInvariantPhase D (fun x => q (L x) / q x) μ := by
  obtain ⟨b,hb,ht⟩ := h
  refine ⟨fun x => b (L x)/b x,(hb.comp hL.measurable).div hb,?_⟩
  filter_upwards [hL.quasiMeasurePreserving.ae ht,ht] with x h₁ h₂
  rw [hc,h₁,h₂,mul_div_mul_comm]

theorem circleCubeMode_singleRoot_ratio (T : StationaryIntAction X μ) (d : ℕ) (q : X → Circle) (L : X → X)
    (z : (fullCubeCoordinates d T).cube.Space) :
    circleCubeMode T d q (singleCubeRoot T L d z) / circleCubeMode T d q z =
      q (L ((fullCubeCoordinates d T).cube.origin z))/q ((fullCubeCoordinates d T).cube.origin z) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (circleCubeMode T d q (singleCubeRoot T L d z.1)/circleCubeMode T d q z.2) /
      (circleCubeMode T d q z.1/circleCubeMode T d q z.2) = _
    rw [div_div_div_cancel_right]
    exact ih z.1

theorem cubePairColumns_origin_pair (T : StationaryIntAction X μ) (d : ℕ) (z : (fullCubeCoordinates d T.cubeStep).cube.Space) :
    ((fullCubeCoordinates d T).cube.origin (cubePairColumns T d z).1,
      (fullCubeCoordinates d T).cube.origin (cubePairColumns T d z).2) = (fullCubeCoordinates d T.cubeStep).cube.origin z := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih z.1

variable (T : StationaryIntAction X μ) (s : ℕ) (L : X → X)
  (hL : Measurable L) (hc : ∀ k : ℕ, ∀ x, L (T.shift k x) = T.shift k (L x))
  (hroot : MeasurePreserving (singleCubeRoot T L s) (fullCubeCoordinates s T).cube.measure (fullCubeCoordinates s T).cube.measure)

include hL hc hroot

theorem vertical_difference_coboundary (q : X → Circle) (hq : Measurable q)
    (h : HasInvariantPhase ((fullCubeCoordinates s T).cube.diagonal.shift 1) (circleCubeMode T s q) (fullCubeCoordinates s T).cube.measure) :
    HasInvariantPhase (T.shift 1) (fun x => q (L x)/q x) μ := by
  apply cube_origin_phase_descends T s _ ((hq.comp hL).div hq)
  have hv := phase_ratio_under_symmetry hroot (singleCubeRoot_shift T L hc s 1) h
  simpa only [circleCubeMode_singleRoot_ratio,comp_def,Pi.div_apply,Nat.cast_one] using hv

/-- One level higher the same motion occupies a genuine edge. Regrouping
its two endpoints and descending from the remaining cube leaves a
coboundary for the first derivative, on the true first cube. -/
theorem vertical_difference_type_one (q : X → Circle) (hq : Measurable q)
    (h : HasInvariantPhase ((fullCubeCoordinates (s+1) T).cube.diagonal.shift 1) (circleCubeMode T (s+1) q)
      (fullCubeCoordinates (s+1) T).cube.measure) :
    let a (x : X) := q (L x)/q x
    HasInvariantPhase (T.cubeStep.shift 1) (fun z => a z.1/a z.2) (fullCubeCoordinates 1 T).cube.measure := by
  let P := fullCubeCoordinates s T
  let Q := fullCubeCoordinates (s+1) T
  let R := singleCubeRoot T L s
  let H := Prod.map R R
  let a (x : X) := q (L x)/q x
  let m (z : X × X) := a z.1/a z.2
  have hm : Measurable m := (((hq.comp hL).div hq).comp measurable_fst).div (((hq.comp hL).div hq).comp measurable_snd)
  have hp := relativeSquare_map_factor P.cube.diagonal P.cube.diagonal R hroot (fun k => singleCubeRoot_shift T L hc s k)
  have ht (z : Q.cube.Space) : H (Q.cube.diagonal.shift 1 z) = Q.cube.diagonal.shift 1 (H z) :=
    Prod.ext (singleCubeRoot_shift T L hc s 1 z.1) (singleCubeRoot_shift T L hc s 1 z.2)
  obtain ⟨b,hb,hbt⟩ := phase_ratio_under_symmetry hp ht h
  have hmul (z : Q.cube.Space) : circleCubeMode T (s+1) q (H z)/circleCubeMode T (s+1) q z =
      m (P.cube.origin z.1,P.cube.origin z.2) := by
    change (circleCubeMode T s q (R z.1)/circleCubeMode T s q (R z.2))/(circleCubeMode T s q z.1/circleCubeMode T s q z.2) = _
    rw [div_div_div_comm]
    exact congrArg₂ (·/·) (circleCubeMode_singleRoot_ratio T s q L z.1) (circleCubeMode_singleRoot_ratio T s q L z.2)
  apply cube_origin_phase_descends T.cubeStep s m hm
  let p := cubePairColumns T s
  have hπ := cubePairColumns_preserves T s
  refine ⟨b ∘ p,hb.comp hπ.measurable,?_⟩
  filter_upwards [hπ.quasiMeasurePreserving.ae hbt] with z hz
  change b (cubePairColumns T s ((fullCubeCoordinates s T.cubeStep).cube.diagonal.shift 1 z)) =
    m ((fullCubeCoordinates s T.cubeStep).cube.origin z) * b (p z)
  rw [cubePairColumns_shift]
  change b (Q.cube.diagonal.shift 1 (p z)) = circleCubeMode T (s+1) q (H (p z))/circleCubeMode T (s+1) q (p z)*b (p z) at hz
  rw [hz,hmul,cubePairColumns_origin_pair]

theorem vertical_difference_quasi_coboundary (hE : Ergodic (T.shift 1) μ) (q : X → Circle) (hq : Measurable q)
    (h : HasInvariantPhase ((fullCubeCoordinates (s+1) T).cube.diagonal.shift 1) (circleCubeMode T (s+1) q)
      (fullCubeCoordinates (s+1) T).cube.measure) :
    ∃ (a : Circle) (b : X → Circle), Measurable b ∧ ∀ᵐ x ∂μ, q (L x)/q x = a*(b (T.shift 1 x)/b x) := by
  let p (x : X) := q (L x)/q x
  obtain ⟨W,hW,ht⟩ := vertical_difference_type_one T s L hL hc hroot q hq h
  apply scalar_coboundary_of_circle_kernel T hE p ((hq.comp hL).div hq) (fun z => (W z)⁻¹) hW.inv
  change ∀ᵐ z ∂relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)), W (T.shift 1 z.1,T.shift 1 z.2) = p z.1 / p z.2 * W z at ht
  rw [ergodic_relativeSquare_eq_prod T hE] at ht
  filter_upwards [ht] with z hz
  rw [hz,mul_inv_rev,inv_div,mul_comm]

end

end OddLogChowla

end
