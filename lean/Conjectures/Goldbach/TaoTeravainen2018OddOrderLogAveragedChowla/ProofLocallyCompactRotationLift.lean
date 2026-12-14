import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCoordinateWeakOrbitCodes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSpatialHaarHomogeneousModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantFiberPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofStrictFactorCocycles
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCircleMotionOperator
import Mathlib.Topology.Algebra.Group.Pointwise

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology

noncomputable section

variable {H X : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [TopologicalSpace H] in
/-- Taking a real linear component of a circle-valued observation commutes
with the real Koopman pullback, even for an action defined only in measure. -/
theorem MeasuredGroupRepresentatives.realKoopman_phase_component (A : MeasuredGroupRepresentatives H X μ)
    (L : ℂ →L[ℝ] ℝ) (f : X →ₘ[μ] Circle) (g : H) :
    A.realKoopman g (L.compLp (circlePhaseVector μ f)) = L.compLp (circlePhaseVector μ (A.phaseTranslate g f)) := by
  apply Lp.ext
  have hbase := (L.coeFn_compLp' (circlePhaseVector μ f)).trans
    ((circlePhaseVector_apply μ f).fun_comp L)
  filter_upwards [Lp.coeFn_compMeasurePreserving (L.compLp (circlePhaseVector μ f)) (A.preserves g⁻¹),
    (A.preserves g⁻¹).quasiMeasurePreserving.ae_eq_comp hbase,
    L.coeFn_compLp (circlePhaseVector μ (A.phaseTranslate g f)),circlePhaseVector_apply μ (A.phaseTranslate g f),
    AEEqFun.coeFn_compMeasurePreserving f (A.preserves g⁻¹)] with x h₁ h₂ h₃ h₄ h₅
  exact h₁.trans (h₂.trans ((congrArg L ((congrArg (fun z : Circle => (z:ℂ)) h₅).symm.trans h₄.symm)).trans h₃.symm))

/-- Continuity of the measured phase orbit implies continuity in real
Hilbert norm of each of its real and imaginary components. -/
theorem MeasuredGroupRepresentatives.continuous_realKoopman_phase_component (A : MeasuredGroupRepresentatives H X μ)
    (L : ℂ →L[ℝ] ℝ) (f : X →ₘ[μ] Circle) (h : Continuous (fun g => A.phaseTranslate g f)) :
    Continuous (fun g => A.realKoopman g (L.compLp (circlePhaseVector μ f))) := by
  simp_rw [A.realKoopman_phase_component]
  exact (L.compLpL 2 μ).continuous.comp ((circlePhaseVector_isometry μ).continuous.comp h)

variable {Y V : Type*} [MeasurableSpace Y] [MeasurableSpace V] {η : Measure Y} [IsProbabilityMeasure η]
  {ν : Measure (Y × V)} [IsProbabilityMeasure ν]

/-- For a genuine gauge translation, strong continuity for a vertical
character only requires continuity of its measured base multiplier. -/
theorem continuous_phase_orbit_of_multiplier (A : MeasuredGroupRepresentatives H (Y × V) ν)
    (hp : MeasurePreserving Prod.fst ν η) (f : (Y × V) →ₘ[ν] Circle) (d : H → (Y →ₘ[η] Circle))
    (hd : Continuous d) (ha : ∀ h, ∀ᵐ z ∂ν, f (A.act h⁻¹ z) = d h z.1 * f z) :
    Continuous (fun h => A.phaseTranslate h f) := by
  have he (h : H) : A.phaseTranslate h f = phasePullAlong hp (d h)*f := by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_compMeasurePreserving f (A.preserves h⁻¹),ha h,
      AEEqFun.coeFn_mul (phasePullAlong hp (d h)) f,AEEqFun.coeFn_compMeasurePreserving (d h) hp] with z h₁ h₂ h₃ h₄
    exact h₁.trans (h₂.trans ((congrArg (fun s : Circle => s * f z) h₄.symm).trans h₃.symm))
  simp_rw [he]
  exact ((continuous_phasePullAlong hp).comp hd).mul continuous_const

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Topology TopologicalSpace

noncomputable section

variable {H Y ι : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction H Y] [ContinuousSMul H Y] [Fintype ι] {η : Measure Y} [IsProbabilityMeasure η] [η.IsOpenPosMeasure]
  {ν : Measure (Y × (ι → Circle))} [IsProbabilityMeasure ν]

/-- A finite torus extension given by measured gauge translations has
a strict compact model over its base. Only the measured multipliers of
the finitely many coordinate characters need to vary continuously. -/
theorem finite_torus_gauge_compact_model
    (m : Measure H) [m.IsHaarMeasure] [SFinite m] [m.InnerRegularCompactLTTop]
    (A : MeasuredGroupRepresentatives H (Y × (ι → Circle)) ν)
    (hp : MeasurePreserving Prod.fst ν η) (hg : ∀ g, ∀ᵐ z ∂ν, (A.act g z).1 = g • z.1)
    (d : ι → H → (Y →ₘ[η] Circle)) (hd : ∀ i, Continuous (d i))
    (ha : ∀ i g, ∀ᵐ z ∂ν, (A.act g⁻¹ z).2 i = d i g z.1 * z.2 i) :
    Nonempty (RelativeCompactOrbitModel A Prod.fst η) := by
  let t (i : ι) (z : Y × (ι → Circle)) := z.2 i
  have ht (i : ι) : Measurable (t i) := (measurable_pi_apply i).comp measurable_snd
  let f (i : ι) : (Y × (ι → Circle)) →ₘ[ν] Circle := AEEqFun.mk (t i) (ht i).aestronglyMeasurable
  have hf (i : ι) : ⇑(f i) =ᵐ[ν] t i := AEEqFun.coeFn_mk _ _
  have hc (i : ι) : Continuous (fun g => A.phaseTranslate g (f i)) := by
    apply continuous_phase_orbit_of_multiplier A hp (f i) (d i) (hd i)
    intro g
    filter_upwards [(A.preserves g⁻¹).quasiMeasurePreserving.ae_eq_comp (hf i), ha i g,hf i] with z h₁ h₂ h₃
    exact h₁.trans (h₂.trans (congrArg (fun w : Circle => d i g z.1 * w) h₃.symm))
  let L : Bool → (ℂ →L[ℝ] ℝ) := fun b => if b then Complex.imCLM else Complex.reCLM
  let e (u : ι → Circle) (k : ι × Bool) := L k.2 (u k.1 : ℂ)
  have he : Continuous e := continuous_pi (fun k => (L k.2).continuous.comp (continuous_subtype_val.comp (continuous_apply k.1)))
  have hinj : Injective e := by
    intro u w heq
    funext i
    apply Subtype.ext
    apply Complex.ext
    · exact congrFun heq (i,false)
    · exact congrFun heq (i,true)
  let v (k : ι × Bool) := (L k.2).compLp (circlePhaseVector ν (f k.1))
  have hv (k : ι × Bool) : ∀ᵐ z ∂ν, v k z = e z.2 k := by
    filter_upwards [(L k.2).coeFn_compLp (circlePhaseVector ν (f k.1)),circlePhaseVector_apply ν (f k.1),hf k.1] with z h₁ h₂ h₃
    exact h₁.trans (congrArg (L k.2) (h₂.trans (congrArg (fun w : Circle => (w : ℂ)) h₃)))
  apply relative_model_of_fiber_coordinates m A hp hg e (he.isClosedEmbedding hinj).measurableEmbedding v hv
  · intro k
    filter_upwards [hv k] with z hz
    rw [hz]
    obtain ⟨i,b⟩ := k
    cases b
    · exact (Complex.abs_re_le_norm _).trans (Circle.norm_coe (z.2 i)).le
    · exact (Complex.abs_im_le_norm _).trans (Circle.norm_coe (z.2 i)).le
  · exact fun k => A.continuous_realKoopman_phase_component (L k.2) (f k.1) (hc k.1)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology TopologicalSpace

noncomputable section

section Compact

variable {H G Y ι : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] [MetrizableSpace Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction H Y] [ContinuousSMul H Y]
  [Fintype ι] {η : Measure Y} [IsProbabilityMeasure η] [η.IsOpenPosMeasure]
  (A : MeasuredGroupRepresentatives G Y η) (p : H →* G) (L : ι → H →* A.PhaseMotion)
  (hp : ∀ i g, (L i g).right = p g)

include hp in
/-- Compact spatialization of the synchronized measured lifts themselves,
with the original full product Haar law and the specified base action. -/
theorem compact_synchronized_phase_model (m : Measure H) [m.IsHaarMeasure] [SFinite m] [m.InnerRegularCompactLTTop]
    (hA : Continuous (fun z : G × Y => A.act z.1 z.2)) (hL : ∀ i, Continuous (L i))
    (hb : ∀ g, ∀ᵐ y ∂η, A.act (p g) y = g • y) :
    Nonempty (RelativeCompactOrbitModel (measuredPhaseGaugeAction A p L hp) Prod.fst η) := by
  let ν := η.prod (compactHaarProbability (ι → Circle))
  have hf : MeasurePreserving Prod.fst ν η := measurePreserving_fst
  apply finite_torus_gauge_compact_model m _ hf (fun g => hf.quasiMeasurePreserving.ae (hb g))
    (fun i g => A.sourcePhase (L i g⁻¹))
  · intro i
    exact (A.continuous_sourcePhase hA).comp ((hL i).comp continuous_inv)
  · exact fun _ _ => ae_of_all _ (fun _ => rfl)

end Compact

variable {H G Y ι : Type} [Group H] [Group G] [MeasurableSpace Y] [Fintype ι]
  {η : Measure Y} [IsProbabilityMeasure η] (A : MeasuredGroupRepresentatives G Y η)
  (p : H →* G) (L : ι → H →* A.PhaseMotion) (hp : ∀ i g, (L i g).right = p g)

/-- Central constant gauges realize the original vertical translations
modulo the product measure for every fixed torus element. -/
theorem measuredPhaseGaugeAction_vertical (j : (ι → Circle) →* H) (hj : ∀ u, p (j u) = 1)
    (hc : ∀ i u, (L i (j u)).left = AEEqFun.const Y (u i)) (u : ι → Circle) :
    (measuredPhaseGaugeAction A p L hp).act (j u) =ᵐ[η.prod (compactHaarProbability (ι → Circle))] fiberRight u := by
  have hf : MeasurePreserving Prod.fst (η.prod (compactHaarProbability (ι → Circle))) η := measurePreserving_fst
  filter_upwards [hf.quasiMeasurePreserving.ae A.one_ae] with z hz
  apply Prod.ext
  · change A.act (p (j u)) z.1 = z.1
    rw [hj]
    exact hz
  · funext i
    change A.sourcePhase (L i (j u)) z.1 * z.2 i = z.2 i * u i
    rw [MeasuredGroupRepresentatives.sourcePhase,hc i u,A.phaseTranslate_const,AEEqFun.coeFn_const_eq,mul_comm]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter MeasureTheory Topology

noncomputable section

variable {X Z V G ι : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : StationaryIntAction X μ} [MeasurableSpace Z] [StandardBorelSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
  {W : StationaryIntAction Z ν} [MeasurableSpace V] {ζ : Measure V} {R : StationaryIntAction V ζ}
  {d : ℕ} {A : AbelianCornerCover.{0} d T R} [Group G]
  {M : MeasuredGroupRepresentatives G X μ} {B : MeasuredGroupRepresentatives G Z ν}
  [Fintype ι] (D : TorusDiagonalLiftPresentation (W := W) A M B ι)

namespace TorusDiagonalLiftPresentation

abbrev toSpatial := Prod.map D.chart.code D.fiber
abbrev fromSpatial := Prod.map D.chart.readout D.fiber.symm
abbrev spatialMotion := measuredPhaseGaugeAction B D.base D.coord D.right
abbrev originalMotion (h : D.lifts) := fiberPhaseMotion A (M.act (D.base h)) (D.phase h)

omit [StandardBorelSpace Z] [IsProbabilityMeasure ν] in
theorem toSpatial_preserves : MeasurePreserving D.toSpatial (μ.prod (compactHaarProbability A.Fiber))
    (ν.prod (compactHaarProbability (ι → Circle))) := by
  let ξ := compactHaarProbability A.Fiber
  let _ : (ξ.map D.fiber).IsHaarMeasure := Measure.isHaarMeasure_map_of_isFiniteMeasure ξ D.fiber.toMonoidHom D.continuous D.fiber.surjective
  let _ : IsProbabilityMeasure (ξ.map D.fiber) := (Measure.isProbabilityMeasure_map_iff D.continuous.measurable.aemeasurable).mpr inferInstance
  exact D.chart.projects.prod ⟨D.continuous.measurable,Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

omit [StandardBorelSpace Z] [IsProbabilityMeasure ν] in
theorem decode_spatial : D.fromSpatial ∘ D.toSpatial =ᵐ[μ.prod (compactHaarProbability A.Fiber)] id := by
  have hπ : MeasurePreserving Prod.fst (μ.prod (compactHaarProbability A.Fiber)) μ := measurePreserving_fst
  exact (hπ.quasiMeasurePreserving.ae D.chart.decode).mono fun x hx => Prod.ext hx (D.fiber.symm_apply_apply x.2)

theorem originalMotion_preserves (h : D.lifts) : MeasurePreserving (D.originalMotion h)
    (μ.prod (compactHaarProbability A.Fiber)) (μ.prod (compactHaarProbability A.Fiber)) :=
  (M.preserves (D.base h)).skew_product (((D.phase_measurable h).comp measurable_fst).mul measurable_snd)
    (ae_of_all _ fun x => (measurePreserving_mul_left (compactHaarProbability A.Fiber) (D.phase h x)).map_eq)

theorem toSpatial_motion (h : D.lifts) : D.toSpatial ∘ D.originalMotion h =ᵐ[μ.prod (compactHaarProbability A.Fiber)]
    D.spatialMotion.act h ∘ D.toSpatial := by
  have hπ : MeasurePreserving Prod.fst (μ.prod (compactHaarProbability A.Fiber)) μ := measurePreserving_fst
  filter_upwards [hπ.quasiMeasurePreserving.ae (D.chart.motion (D.base h))] with x hx
  apply Prod.ext hx
  change D.fiber (D.phase h x.1*x.2) = _*D.fiber x.2
  rw [map_mul,phase,D.fiber.apply_symm_apply]
  rfl

theorem time_originalMotion (a : G) (ha : M.act a =ᵐ[μ] T.shift 1) :
    D.originalMotion (D.timeLift a ha) =ᵐ[μ.prod (compactHaarProbability A.Fiber)]
      (A.cocycle.groupLift (compactHaarProbability A.Fiber)).shift 1 := by
  have hπ : MeasurePreserving Prod.fst (μ.prod (compactHaarProbability A.Fiber)) μ := measurePreserving_fst
  filter_upwards [hπ.quasiMeasurePreserving.ae ha,hπ.quasiMeasurePreserving.ae (D.timeLift_phase a ha)] with x hx hy
  exact Prod.ext hx (congrArg (·*x.2) hy)

/-- The synchronized measured action stays faithful, including when the
finite torus has no coordinates. -/
theorem originalMotion_faithful (hf : ∀ g : G, M.act g =ᵐ[μ] id → g = 1) (h : D.lifts)
    (ht : D.originalMotion h =ᵐ[μ.prod (compactHaarProbability A.Fiber)] id) : h = 1 := by
  have hπ : MeasurePreserving Prod.fst (μ.prod (compactHaarProbability A.Fiber)) μ := measurePreserving_fst
  have hg : D.base h = 1 := hf _ (ae_eq_of_comp_cover hπ (M.preserves _).measurable measurable_id (ht.fun_comp Prod.fst))
  have hb : D.phase h =ᵐ[μ] (fun _ => 1) := by
    apply ae_eq_of_comp_cover hπ (D.phase_measurable h) measurable_const
    filter_upwards [ht] with z hz
    exact mul_right_cancel ((congrArg Prod.snd hz).trans (one_mul z.2).symm)
  apply Subtype.ext
  refine Prod.ext hg (funext fun i => SemidirectProduct.ext ?_ ((D.right i h).trans hg))
  let m := D.coord i h
  have hr : m.right = 1 := (D.right i h).trans hg
  have he : B.sourcePhase m = m.left := by unfold MeasuredGroupRepresentatives.sourcePhase; rw [hr,inv_one,B.phaseTranslate_one]
  change m.left = 1
  apply AEEqFun.ext
  apply ae_eq_of_comp_cover D.chart.projects m.left.measurable (1 : Z →ₘ[ν] Circle).measurable
  filter_upwards [hb] with x hx
  change m.left (D.chart.code x) = (1 : Z →ₘ[ν] Circle) (D.chart.code x)
  rw [AEEqFun.coeFn_one_eq,←he]
  have hh : D.fiber (D.phase h x) = 1 := (congrArg D.fiber hx).trans (map_one D.fiber)
  exact congrFun ((D.fiber.apply_symm_apply (fun k => B.sourcePhase (D.coord k h) (D.chart.code x))).symm.trans hh) i

end TorusDiagonalLiftPresentation

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter MeasureTheory Topology MulAction

noncomputable section

variable {X Z V G ι : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : StationaryIntAction X μ} [MeasurableSpace Z] [StandardBorelSpace Z] [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
  {ν : Measure Z} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] {W : StationaryIntAction Z ν} [MeasurableSpace V] {ζ : Measure V}
  {R : StationaryIntAction V ζ} {d : ℕ} {A : AbelianCornerCover.{0} d T R} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [LocallyConnectedSpace G] [MulAction G Z] [ContinuousSMul G Z]
  {M : MeasuredGroupRepresentatives G X μ} {B : MeasuredGroupRepresentatives G Z ν}
  [Fintype ι] (D : TorusDiagonalLiftPresentation (W := W) A M B ι)

namespace TorusDiagonalLiftPresentation

abbrev CompactModel := letI : MulAction D.lifts Z := MulAction.compHom Z D.base
  RelativeCompactOrbitModel D.spatialMotion Prod.fst ν

/-- Compact realization of the genuine lift group with exact, free central
torsor fibers at every point and discrete point stabilizers. -/
theorem compact_model_with_fibers (hB : ∀ (g : G) z, B.act g z = g • z)
    (hE : Ergodic (T.shift 1) μ) (hs : Surjective D.base) (ht : ∀ x y : Z, ∃ g : G, g • x = y)
    (hdisc : ∀ x : Z, DiscreteTopology (stabilizer G x)) :
    letI : MulAction D.lifts Z := MulAction.compHom Z D.base
    ∃ E : D.CompactModel,
      (∀ k l : E.Space, E.project k = E.project l ↔ ∃ u : ι → Circle, D.vertical u • k = l) ∧
      (∀ k l : E.Space, ∃ h : D.lifts, h • k = l) ∧
      (∀ (u : ι → Circle) (k : E.Space), D.vertical u • k = k → u = 1) ∧
      ∀ k : E.Space, DiscreteTopology (stabilizer D.lifts k) := by
  let H : Type := D.lifts
  have hA : Continuous (fun z : G × Z => B.act z.1 z.2) := by simp only [hB]; exact continuous_smul
  let _ := B.phaseMotion_topologicalGroup hA
  let _ : PolishSpace H := D.polish_lifts hA
  obtain ⟨ho,hl,_⟩ := D.local_topology hA hE hs
  let _ : LocallyCompactSpace H := hl
  borelize H
  let _ : MulAction H Z := MulAction.compHom Z D.base
  have hp := B.continuous_faceLiftBase D.scalar
  let _ : ContinuousSMul H Z := ⟨(hp.comp continuous_fst).smul continuous_snd⟩
  let _ : IsPretransitive H Z := ⟨fun x y => by
    obtain ⟨g,hg⟩ := ht x y
    obtain ⟨k,rfl⟩ := hs g
    exact ⟨k,hg⟩⟩
  have hab (g : H) (y : Z) : B.act (D.base g) y = g • y := hB _ _
  have hy (g : H) : MeasurePreserving (fun y : Z => g • y) ν ν := (funext (hab g)) ▸ B.preserves (D.base g)
  obtain ⟨E⟩ := compact_synchronized_phase_model B D.base D.coord D.right (Measure.haar : Measure H)
    hA (B.continuous_faceLiftCoord D.scalar) (fun g => ae_of_all _ (hab g))
  let y₀ := Classical.choice (nonempty_of_isProbabilityMeasure ν)
  have hquot : IsQuotientMap (fun g : H => g • y₀) :=
    (isOpenMap_smul_of_sigmaCompact y₀).isQuotientMap (continuous_id.smul continuous_const) (fun y => exists_smul_eq H y₀ y)
  have hvert (u : ι → Circle) (y : Z) : D.vertical u • y = y := by change (1:G) • y = y; exact one_smul _ _
  obtain ⟨hf,ht',hfree⟩ := E.homogeneous_haar_fibers Measure.haar y₀ hquot hy D.spatialMotion D.vertical D.continuous_vertical
    D.vertical_commute hvert (measuredPhaseGaugeAction_vertical B D.base D.coord D.right D.vertical D.base_vertical
      (fun i u => D.vertical_left u i))
  refine ⟨E,hf,ht',hfree,fun k => ?_⟩
  let Λ := stabilizer G (E.project k)
  let _ : DiscreteTopology Λ := hdisc _
  apply discrete_lift_stabilizer D.base hp Λ (stabilizer H k) _ (D.vertical.range.subgroupOf D.base.ker) (D.open_vertical_kernel hE)
  · rintro ⟨g,hg⟩ ⟨u,hu⟩ hstab
    have hv : D.vertical u • k = k := hu ▸ hstab
    exact Subtype.ext (hu.symm.trans ((congrArg D.vertical (hfree u k hv)).trans (map_one _)))
  · intro g hg
    exact (E.project_equivariant g k).symm.trans (congrArg E.project (show g • k = k from hg))

end TorusDiagonalLiftPresentation

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped Topology

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (a : G) (f : HaarPhase G Circle)
  (hE : Ergodic (fun x => a*x) (compactHaarProbability G))

abbrev scalarLiftKernel := (liftBase a f).ker

include hE in
private theorem kernel_phase_continuous_version (k : scalarLiftKernel a f) :
    ∃ w : C(G,Circle), (w : G → Circle) =ᵐ[compactHaarProbability G] k.val.val.1.left := by
  obtain ⟨⟨⟨⟨b,s⟩,t⟩,hm⟩,hp⟩ := k
  change s = 1 at hp
  subst s
  have he := (rotationLiftGroup_mem_iff a 1 f b t).mp hm
  simp only [map_one,MulAut.one_apply] at he
  let d : HaarPhase G Circle := AEEqFun.const G t
  have hb : haarPhaseAction G Circle a b = d⁻¹*b := by
    calc
      _ = (d*f)⁻¹*(d*(f*haarPhaseAction G Circle a b)) := by group
      _ = _ := by
        rw [←he,mul_inv_rev]
        calc
          _ = (f⁻¹*f)*(d⁻¹*b) := by ac_rfl
          _ = _ := by simp
  have ht : ∀ᵐ x ∂compactHaarProbability G, b (a*x) = t⁻¹*b x := by
    filter_upwards [haarPhaseAction_ae G Circle a b,AEEqFun.coeFn_mul d⁻¹ b,AEEqFun.coeFn_inv d] with x hu hm' hi
    calc
      b (a*x) = (haarPhaseAction G Circle a b) x := hu.symm
      _ = (d⁻¹*b) x := congrArg (fun q : HaarPhase G Circle => q x) hb
      _ = t⁻¹*b x := by simp only [hm',Pi.mul_apply,hi,Pi.inv_apply,d,AEEqFun.coeFn_const_eq]
  obtain ⟨z,χ,_,h⟩ := rotation_eigenphase_affine a hE b b.measurable t⁻¹ ht
  exact ⟨⟨fun x => z*χ x,continuous_const.mul χ.continuous⟩,h.mono (fun _ hx => hx.symm)⟩

/-- The kernel has a canonical continuous representative, so evaluation
uses a continuous function and is independent of null-set choices. -/
def kernelContinuousPhase (k : scalarLiftKernel a f) : C(G,Circle) := (kernel_phase_continuous_version a f hE k).choose

theorem kernelContinuousPhase_ae (k : scalarLiftKernel a f) :
    (kernelContinuousPhase a f hE k : G → Circle) =ᵐ[compactHaarProbability G] k.val.val.1.left :=
  (kernel_phase_continuous_version a f hE k).choose_spec

private theorem kernelContinuousPhase_unique (k : scalarLiftKernel a f) (w : C(G,Circle))
    (hw : (w : G → Circle) =ᵐ[compactHaarProbability G] k.val.val.1.left) : kernelContinuousPhase a f hE k = w :=
  DFunLike.ext' (Measure.eq_of_ae_eq ((kernelContinuousPhase_ae a f hE k).trans hw.symm) (ContinuousMap.continuous _) w.continuous)

def kernelEvaluation (x : G) : scalarLiftKernel a f →* Circle where
  toFun k := kernelContinuousPhase a f hE k x
  map_one' := by
    have h := kernelContinuousPhase_unique a f hE 1 1 (by exact (AEEqFun.coeFn_one (μ := compactHaarProbability G) (β := Circle)).symm)
    exact congrArg (fun w : C(G,Circle) => w x) h
  map_mul' k l := by
    have he : (k*l).val.val.1.left = k.val.val.1.left*l.val.val.1.left := by
      change _ * haarPhaseAction G Circle k.val.val.1.right _ = _
      have hp : k.val.val.1.right = 1 := k.property
      rw [hp,map_one,MulAut.one_apply]
    have h := kernelContinuousPhase_unique a f hE (k*l) (kernelContinuousPhase a f hE k * kernelContinuousPhase a f hE l) (by
      rw [he]
      exact ((kernelContinuousPhase_ae a f hE k).mul (kernelContinuousPhase_ae a f hE l)).trans (AEEqFun.coeFn_mul _ _).symm)
    exact congrArg (fun w : C(G,Circle) => w x) h

def kernelVertical : Circle →* scalarLiftKernel a f :=
  (liftVertical a f).codRestrict _ (fun _ => rfl)

@[simp] theorem kernelEvaluation_vertical (x : G) (z : Circle) :
    kernelEvaluation a f hE x (kernelVertical a f z) = z := by
  have h := kernelContinuousPhase_unique a f hE (kernelVertical a f z) (ContinuousMap.const G z)
    (AEEqFun.coeFn_const G z).symm
  exact congrArg (fun w : C(G,Circle) => w x) h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped Topology

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (a : G) (f : HaarPhase G Circle)
  (hE : Ergodic (fun x => a*x) (compactHaarProbability G))

include hE in
private theorem kernel_eq_vertical_near_one :
    ∀ᶠ k : scalarLiftKernel a f in 𝓝 1, k = kernelVertical a f (meanDirection (liftMean a f k.val)) := by
  have h : Continuous fun k : scalarLiftKernel a f => liftMean a f k.val :=
    (continuous_liftMean a f).comp continuous_subtype_val
  have h1 : liftMean a f (1 : scalarLiftKernel a f).val ≠ 0 := by rw [Subgroup.coe_one,liftMean_one]; exact one_ne_zero
  filter_upwards [h.continuousAt.eventually_ne h1] with k hk
  exact Subtype.ext (lift_kernel_scalar a f hE k.val k.property hk)

/-- Evaluation of the canonical affine kernel phases is jointly
continuous in the kernel element and the base point. Near the identity,
all kernel elements are constant vertical translations. -/
theorem continuous_kernelEvaluation : Continuous (fun z : scalarLiftKernel a f × G => kernelEvaluation a f hE z.2 z.1) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let δ (w : scalarLiftKernel a f × G) := z.1⁻¹*w.1
  have hδ : Continuous δ := continuous_const.mul continuous_fst
  have he : δ z = 1 := inv_mul_cancel _
  have hnear := (show Tendsto δ (𝓝 z) (𝓝 1) from he ▸ hδ.continuousAt.tendsto).eventually (kernel_eq_vertical_near_one a f hE)
  let m (w : scalarLiftKernel a f × G) := liftMean a f (δ w).val
  have hm : Continuous m := (continuous_liftMean a f).comp (continuous_subtype_val.comp hδ)
  have hm1 : m z = 1 := by change liftMean a f (δ z).val = 1; rw [he,Subgroup.coe_one,liftMean_one]
  have hm' := (continuousAt_meanDirection (show m z ∈ Complex.slitPlane by rw [hm1]; exact Complex.one_mem_slitPlane)).comp hm.continuousAt
  let F (w : scalarLiftKernel a f × G) := kernelContinuousPhase a f hE z.1 w.2 * meanDirection (m w)
  have hF : ContinuousAt F z := ((kernelContinuousPhase a f hE z.1).continuous.comp continuous_snd).continuousAt.mul hm'
  apply hF.congr_of_eventuallyEq
  filter_upwards [hnear] with w hw
  have hw' : z.1 * δ w = w.1 := mul_inv_cancel_left _ _
  calc
    kernelEvaluation a f hE w.2 w.1 = kernelEvaluation a f hE w.2 (z.1*δ w) := by rw [hw']
    _ = _ := by rw [map_mul,hw,kernelEvaluation_vertical]; rfl

abbrev scalarKernelLattice (x : G) := (kernelEvaluation a f hE x).ker

theorem scalarKernelLattice_closed (x : G) : IsClosed (scalarKernelLattice a f hE x : Set (scalarLiftKernel a f)) :=
  isClosed_singleton.preimage ((continuous_kernelEvaluation a f hE).comp (continuous_id.prodMk (continuous_const (y := x))))

theorem scalarKernelLattice_discrete (x : G) : DiscreteTopology (scalarKernelLattice a f hE x) := by
  apply discreteTopology_of_isOpen_singleton_one
  apply isOpen_iff_mem_nhds.mpr
  rintro k (rfl : k = 1)
  have h := (show Tendsto (fun k : scalarKernelLattice a f hE x => k.val) (𝓝 1) (𝓝 1) from
    continuous_subtype_val.continuousAt.tendsto).eventually (kernel_eq_vertical_near_one a f hE)
  filter_upwards [h] with k hk
  have hz := congrArg (kernelEvaluation a f hE x) hk
  rw [kernelEvaluation_vertical,k.property] at hz
  apply Subtype.ext
  simpa only [←hz,map_one,Subgroup.coe_one] using hk

/-- The kernel splits into its constant circle and the lattice, for every
choice of origin. -/
theorem scalarKernelLattice_factor (x : G) (k : scalarLiftKernel a f) :
    ∃ l : scalarKernelLattice a f hE x, l.val * kernelVertical a f (kernelEvaluation a f hE x k) = k := by
  let z := kernelEvaluation a f hE x k
  let l := k*(kernelVertical a f z)⁻¹
  have hl : kernelEvaluation a f hE x l = 1 := by simp only [l,map_mul,map_inv,kernelEvaluation_vertical,z,mul_inv_cancel]
  exact ⟨⟨l,hl⟩,inv_mul_cancel_right _ _⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped Topology

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A compact neighborhood of the identity is obtained from the local
lift of a compact base neighborhood and the entire constant circle. -/
theorem scalar_lift_locally_compact (a : G) (f : HaarPhase G Circle)
    (hE : Ergodic (fun x => a*x) (compactHaarProbability G)) (hs : Surjective (liftBase a f)) :
    LocallyCompactSpace (rotationLiftGroup a f) := by
  obtain ⟨θ,V,hV,h1,hθ1,hθ⟩ := exists_continuous_local_lift a f hE hs
  obtain ⟨K,hK,h1K,hKV⟩ := exists_compact_subset hV h1
  let H : Type _ := rotationLiftGroup a f
  let p := liftBase a f
  let w (z : G × Circle) := liftVertical a f z.2 * θ z.1
  let D : Set (G × Circle) := K ×ˢ univ
  have hD : IsCompact D := hK.prod isCompact_univ
  have hw : ContinuousOn w D := fun z hz => (((continuous_liftVertical a f).comp continuous_snd).continuousAt.mul
    ((hθ _ (hKV hz.1)).1.comp continuous_fst.continuousAt)).continuousWithinAt
  apply (hD.image_of_continuousOn hw).locallyCompactSpace_of_mem_nhds_of_group (x := (1:H))
  let δ (g : H) := g*(θ (p g))⁻¹
  have hp1 : p 1 = 1 := map_one p
  have hδ : ContinuousAt δ 1 := continuousAt_id.mul (((hp1.symm ▸ (hθ 1 h1).1).comp
    (continuous_liftBase a f).continuousAt).inv)
  have hδ1 : δ 1 = 1 := by simp only [δ,hp1,hθ1,inv_one,mul_one]
  have hne : liftMean a f (δ 1) ≠ 0 := by rw [hδ1,liftMean_one]; exact one_ne_zero
  have hn := ((continuous_liftMean a f).continuousAt.comp hδ).eventually_ne hne
  have hk : ∀ᶠ g : H in 𝓝 1, p g ∈ K := (continuous_liftBase a f).continuousAt.preimage_mem_nhds
    (hp1.symm ▸ mem_interior_iff_mem_nhds.mp h1K)
  filter_upwards [hk,hn] with g hg hm
  have hproj : p (δ g) = 1 := by change p (g*(θ (p g))⁻¹) = 1; rw [map_mul,map_inv,(hθ _ (hKV hg)).2,mul_inv_cancel]
  obtain ⟨z,hz⟩ := lift_eq_vertical_of_nonzero_mean a f hE (δ g) hproj hm
  refine ⟨(p g,z),⟨hg,mem_univ _⟩,?_⟩
  change liftVertical a f z * θ (p g) = g
  rw [←hz]
  exact inv_mul_cancel_right _ _

end

end OddLogChowla

end
