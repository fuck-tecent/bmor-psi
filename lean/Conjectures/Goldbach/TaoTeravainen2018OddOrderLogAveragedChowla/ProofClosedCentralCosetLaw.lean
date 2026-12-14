import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactFiberUniqueErgodicity
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofStrictFactorCocycles
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasuredPhaseMotionTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofParrySkewErgodicity
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTwistedProductCoboundary

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
  [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup U] [MetricSpace U] [IsTopologicalGroup U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MulAction U X] [MeasurableSMul₂ U X]

/-- Exact Borel Haar coordinates on the fibers of a compact abelian
principal action. The same chart identifies every vertical motion at
every point, and carries the given law to the actual product law. -/
theorem compact_principal_haar_coordinates (p : X → Y) (hp : MeasurePreserving p μ η)
    (s : Y → X) (hs : Measurable s) (hr : RightInverse s p)
    (hbase : ∀ u : U, ∀ x, p (u • x) = p x)
    (htrans : ∀ x y : X, p x = p y → ∃ u : U, u • x = y)
    (hfree : ∀ x : X, Injective (fun u : U => u • x))
    (hv : ∀ u : U, MeasurePreserving (fun x : X => u • x) μ μ) :
    ∃ e : X ≃ᵐ (Y × U), MeasurePreserving e μ (η.prod (compactHaarProbability U)) ∧
      (∀ x, (e x).1 = p x) ∧ (∀ u : U, ∀ x : X, e (u • x) = (p x,u*(e x).2)) := by
  let J (z : Y × U) := z.2 • s z.1
  have hJ : Measurable J := measurable_snd.smul (hs.comp measurable_fst)
  have hfst (z : Y × U) : p (J z) = z.1 := (hbase z.2 _).trans (hr z.1)
  have hi : Injective J := by
    rintro ⟨y,u⟩ ⟨z,v⟩ he
    have h : y = z := (hfst (y,u)).symm.trans ((congrArg p he).trans (hfst (z,v)))
    subst z
    exact Prod.ext rfl (hfree (s y) he)
  have hsur : Surjective J := by
    intro x
    obtain ⟨u,hu⟩ := htrans (s (p x)) x (hr (p x))
    exact ⟨(p x,u),hu⟩
  have hj := hJ.measurableEmbedding hi
  let : Nonempty Y := nonempty_of_isProbabilityMeasure η
  let E : (Y × U) ≃ᵐ X := ⟨⟨J,hj.invFun,hj.leftInverse_invFun,hj.leftInverse_invFun.rightInverse_of_surjective hsur⟩,
    hJ,hj.measurable_invFun⟩
  let e := E.symm
  have hbase' (x : X) : (e x).1 = p x := by
    have h : J (e x) = x := E.apply_symm_apply x
    exact (hfst (e x)).symm.trans (congrArg p h)
  have hact (u : U) (x : X) : e (u • x) = (p x,u*(e x).2) := by
    apply E.injective
    rw [show E (e (u • x)) = u • x from E.apply_symm_apply _]
    change u • x = (u*(e x).2) • s (p x)
    rw [mul_smul,←hbase']
    exact congrArg (fun t => u • t) (E.apply_symm_apply x).symm
  refine ⟨e,?_,hbase',hact⟩
  have h := joint_law_of_vertical_right_shifts (compactHaarProbability U) p hp (fun x => (e x).2)
    (measurable_snd.comp e.measurable) (fun u => ⟨fun x : X => u • x,hv u,fun x =>
      ⟨hbase u x,(congrArg Prod.snd (hact u x)).trans (mul_comm _ _)⟩⟩)
  exact (show (fun x => (p x,(e x).2)) = e from funext fun x => Prod.ext (hbase' x).symm rfl) ▸ h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {X Y U : Type*} [MeasurableSpace X] [mY : MeasurableSpace Y] {μ : Measure X} {η : Measure Y}
  [CommGroup U] [MeasurableSpace U] [MulAction U X]

/-- Conjugation of the actual time action in a principal Borel chart is
a strict measurable group cocycle at all integer times and all points.
Its value is read on the identity section only. -/
theorem principal_time_cocycle (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    (p : X → Y) (e : X ≃ᵐ (Y × U)) (he : ∀ x, (e x).1 = p x)
    (hv : ∀ u : U, ∀ x : X, e (u • x) = (p x,u*(e x).2))
    (hcomm : ∀ k, Semiconj p (T.shift k) (S.shift k))
    (htv : ∀ k, ∀ u : U, Function.Commute (T.shift k) (fun x : X => u • x)) :
    ∃ C : StrictFactorCocycle S mY U, ∀ k x, e (T.shift k x) = (S.shift k (p x),C.val k (p x)*(e x).2) := by
  let j (y : Y) := e.symm (y,1)
  have hj (y : Y) : e (j y) = (y,1) := e.apply_symm_apply _
  have hp (y : Y) : p (j y) = y := (he _).symm.trans (congrArg Prod.fst (hj y))
  let c (k : ℤ) (y : Y) := (e (T.shift k (j y))).2
  have hc (k : ℤ) : Measurable (c k) :=
    measurable_snd.comp (e.measurable.comp ((T.preserves k).measurable.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))))
  have hrep (x : X) : (e x).2 • j (p x) = x := by
    apply e.injective
    rw [hv,hp,hj,mul_one,←he]
  have htime (k : ℤ) (x : X) : e (T.shift k x) = (S.shift k (p x),c k (p x)*(e x).2) := by
    have h := congrArg (fun w => e (T.shift k w)) (hrep x)
    change e (T.shift k ((e x).2 • j (p x))) = e (T.shift k x) at h
    rw [htv k (e x).2 (j (p x)),hv,hcomm k (j (p x)),hp] at h
    exact h.symm.trans (Prod.ext rfl (mul_comm _ _))
  refine ⟨⟨c,hc,?_⟩,htime⟩
  intro k l y
  change (e (T.shift (k+l) (j y))).2 = _
  rw [add_comm k l,T.shift_add,htime l,hcomm k,hp]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G X Z : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Z} (A : MeasuredGroupRepresentatives G X μ)
  (e : X ≃ᵐ Z) (he : MeasurePreserving e μ ν)

namespace MeasuredGroupRepresentatives

/-- Move representatives of an almost-everywhere group action through a
Borel measure isomorphism, without choosing new exceptional sets. -/
def inCoordinates : MeasuredGroupRepresentatives G Z ν where
  act g := e ∘ A.act g ∘ e.symm
  preserves g := he.comp ((A.preserves g).comp (he.symm e))
  one_ae := by
    filter_upwards [(he.symm e).quasiMeasurePreserving.ae_eq_comp A.one_ae] with x hx
    exact (congrArg e hx).trans (e.apply_symm_apply x)
  mul_ae g h := by
    filter_upwards [(he.symm e).quasiMeasurePreserving.ae_eq_comp (A.mul_ae g h)] with x hx
    simp only [comp_apply] at hx ⊢
    rw [e.symm_apply_apply,hx]

/-- Pullback through a Borel isomorphism preserves the strong
continuity of the orbit of every phase, even when the chart itself is
discontinuous. -/
theorem continuous_phaseTranslate_inCoordinates [TopologicalSpace G] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : ∀ w, Continuous fun g : G => A.phaseTranslate g w) (v : Z →ₘ[ν] Circle) :
    Continuous fun g : G => (A.inCoordinates e he).phaseTranslate g v := by
  let hi := he.symm e
  have eq (g : G) : (A.inCoordinates e he).phaseTranslate g v =
      phasePullAlong hi (A.phaseTranslate g (phasePullAlong he v)) := by
    change v.compMeasurePreserving (e ∘ A.act g⁻¹ ∘ e.symm) (he.comp ((A.preserves g⁻¹).comp hi)) =
      ((v.compMeasurePreserving e he).compMeasurePreserving (A.act g⁻¹) (A.preserves g⁻¹)).compMeasurePreserving e.symm hi
    rw [AEEqFun.compMeasurePreserving_comp v he ((A.preserves g⁻¹).comp hi),
      AEEqFun.compMeasurePreserving_comp _ (A.preserves g⁻¹) hi]
  simp_rw [eq]
  exact (continuous_phasePullAlong hi).comp (hc _)

end MeasuredGroupRepresentatives

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology

noncomputable section

variable {G X Y U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup U] [MetricSpace U] [IsTopologicalGroup U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MulAction U X] [MeasurableSMul₂ U X]

/-- Ergodicity ascends from the quotient by the last central group of
a nilpotent action acting through a compact principal group. This
constructs the measurable Haar chart and its time cocycle. The input
does not include ergodicity upstairs or a preassigned cocycle. -/
theorem ergodic_principal_lowerCentral_extension_of_dense
    (T : StationaryIntAction X μ) (S : StationaryIntAction Y η) (p : X → Y) (hp : MeasurePreserving p μ η)
    (s : Y → X) (hs : Measurable s) (hr : RightInverse s p)
    (hbase : ∀ u : U, ∀ x : X, p (u • x) = p x)
    (htrans : ∀ x y : X, p x = p y → ∃ u : U, u • x = y) (hfree : ∀ x : X, Injective (fun u : U => u • x))
    (hvert : ∀ u : U, MeasurePreserving (fun x : X => u • x) μ μ)
    (hcomm : ∀ k, Semiconj p (T.shift k) (S.shift k))
    (htv : ∀ k, ∀ u : U, Function.Commute (T.shift k) (fun x : X => u • x))
    (A : MeasuredGroupRepresentatives G X μ) (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+2) = ⊥)
    (θ : (⊤ : Subgroup G).lowerCentralSeries (n+1) →* U) (hθ : DenseRange θ)
    (hc : ∀ w, Continuous fun g : G => A.phaseTranslate g w)
    (ht : A.act a⁻¹ =ᵐ[μ] T.shift 1)
    (hv : ∀ d : (⊤ : Subgroup G).lowerCentralSeries (n+1), A.act d.val⁻¹ =ᵐ[μ] fun x => θ d • x)
    (hS : Ergodic (S.shift 1) η) : Ergodic (T.shift 1) μ := by
  obtain ⟨e,hE,hp',hu⟩ := compact_principal_haar_coordinates p hp s hs hr hbase htrans hfree hvert
  obtain ⟨C,hC⟩ := principal_time_cocycle T S p e hp' hu hcomm htv
  let H := compactHaarProbability U
  let V := C.groupLift H
  let B := A.inCoordinates e hE
  have ht' (x : X) : e (T.shift 1 x) = V.shift 1 (e x) := by
    simpa only [V,StrictFactorCocycle.groupLift,hp'] using hC 1 x
  have htB : B.act a⁻¹ =ᵐ[η.prod H] V.shift 1 := by
    filter_upwards [(hE.symm e).quasiMeasurePreserving.ae_eq_comp ht] with z hz
    change e (A.act a⁻¹ (e.symm z)) = V.shift 1 z
    change A.act a⁻¹ (e.symm z) = T.shift 1 (e.symm z) at hz
    rw [hz,ht',e.apply_symm_apply]
  have hvB (d : (⊤ : Subgroup G).lowerCentralSeries (n+1)) :
      B.act d.val⁻¹ =ᵐ[η.prod H] fiberLeft (θ d) := by
    filter_upwards [(hE.symm e).quasiMeasurePreserving.ae_eq_comp (hv d)] with z hz
    change e (A.act d.val⁻¹ (e.symm z)) = fiberLeft (θ d) z
    change A.act d.val⁻¹ (e.symm z) = θ d • e.symm z at hz
    rw [hz,hu,←hp',e.apply_symm_apply]
    rfl
  have hV := ergodic_of_terminal_vertical_action_of_dense C B a hg n hn θ hθ (A.continuous_phaseTranslate_inCoordinates e hE hc) htB hvB hS
  apply ergodic_ae_factor (hE.symm e) hV (T.preserves 1).measurable
  apply ae_of_all
  intro z
  change e.symm (V.shift 1 z) = T.shift 1 (e.symm z)
  rw [←show e (T.shift 1 (e.symm z)) = V.shift 1 z by rw [ht',e.apply_symm_apply],e.symm_apply_apply]

/-- The principal-extension criterion for a surjective terminal action. -/
theorem ergodic_principal_lowerCentral_extension
    (T : StationaryIntAction X μ) (S : StationaryIntAction Y η) (p : X → Y) (hp : MeasurePreserving p μ η)
    (s : Y → X) (hs : Measurable s) (hr : RightInverse s p)
    (hbase : ∀ u : U, ∀ x : X, p (u • x) = p x)
    (htrans : ∀ x y : X, p x = p y → ∃ u : U, u • x = y) (hfree : ∀ x : X, Injective (fun u : U => u • x))
    (hvert : ∀ u : U, MeasurePreserving (fun x : X => u • x) μ μ)
    (hcomm : ∀ k, Semiconj p (T.shift k) (S.shift k))
    (htv : ∀ k, ∀ u : U, Function.Commute (T.shift k) (fun x : X => u • x))
    (A : MeasuredGroupRepresentatives G X μ) (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+2) = ⊥)
    (θ : (⊤ : Subgroup G).lowerCentralSeries (n+1) →* U) (hθ : Surjective θ)
    (hc : ∀ w, Continuous fun g : G => A.phaseTranslate g w)
    (ht : A.act a⁻¹ =ᵐ[μ] T.shift 1)
    (hv : ∀ d : (⊤ : Subgroup G).lowerCentralSeries (n+1), A.act d.val⁻¹ =ᵐ[μ] fun x => θ d • x)
    (hS : Ergodic (S.shift 1) η) : Ergodic (T.shift 1) μ :=
  ergodic_principal_lowerCentral_extension_of_dense T S p hp s hs hr hbase htrans hfree hvert hcomm htv
    A a hg n hn θ hθ.denseRange hc ht hv hS

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Topology TopologicalSpace

noncomputable section

variable {G : Type*} [Group G]

/-- The stationary integer time of a translation of an invariant law. -/
def integerTranslation {X : Type*} [MeasurableSpace X] [MulAction G X] {μ : Measure X}
    (t : G) (h : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) : StationaryIntAction X μ where
  shift k x := t^k • x
  shift_zero x := by rw [zpow_zero,one_smul]
  shift_add k l x := by rw [zpow_add,mul_smul]
  preserves k := h (t^k)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- One step of the Parry ergodicity criterion, on the original coset
space of a possibly disconnected group and an arbitrary lattice. The
compactness hypothesis is precisely on the terminal central group
modulo its intersection with that lattice. -/
theorem ergodic_coset_of_terminal_quotient (Λ C : Subgroup G) (n : ℕ)
    (hterm : (⊤ : Subgroup G).lowerCentralSeries (n+1) = C)
    (hn : (⊤ : Subgroup G).lowerCentralSeries (n+2) = ⊥)
    [MetrizableSpace (G ⧸ Λ)] [CompactSpace (G ⧸ Λ)] [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)]
    [T2Space (G ⧸ (C ⊔ Λ))] [MeasurableSpace (G ⧸ (C ⊔ Λ))] [BorelSpace (G ⧸ (C ⊔ Λ))]
    [StandardBorelSpace (G ⧸ (C ⊔ Λ))]
    [MetrizableSpace (C ⧸ Λ.subgroupOf C)] [CompactSpace (C ⧸ Λ.subgroupOf C)]
    (μ : Measure (G ⧸ Λ)) [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
    (hμ : ∀ g : G, MeasurePreserving (fun x : G ⧸ Λ => g • x) μ μ)
    (a : G) (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (hE : Ergodic (fun y : G ⧸ (C ⊔ Λ) => a⁻¹ • y) (μ.map (centralCosetProjection Λ C))) :
    Ergodic (fun x : G ⧸ Λ => a⁻¹ • x) μ := by
  subst C
  let D := (⊤ : Subgroup G).lowerCentralSeries (n+1)
  have hD : D ≤ Subgroup.center G := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn
  let _ : CommGroup D := { (inferInstance : Group D) with
    mul_comm := fun g h => Subtype.ext (Subgroup.mem_center_iff.mp (hD h.property) g.val) }
  let U := D ⧸ Λ.subgroupOf D
  let _ : MetricSpace (G ⧸ Λ) := TopologicalSpace.metrizableSpaceMetric _
  let _ : MetricSpace U := TopologicalSpace.metrizableSpaceMetric _
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let X := G ⧸ Λ
  let Y := G ⧸ (D ⊔ Λ)
  let _ : MulAction U X := centralLatticeFiberAction Λ D hD
  let _ : ContinuousSMul U X := continuous_centralLatticeFiberAction Λ D hD
  let p := centralCosetProjection Λ D
  let η := μ.map p
  have hp : Continuous p := continuous_centralCosetProjection Λ D
  have hpm : MeasurePreserving p μ η := ⟨hp.measurable,rfl⟩
  let : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
  have hy (g : G) : MeasurePreserving (fun z : Y => g • z) η η :=
    hpm.of_semiconj (hμ g) (centralCosetProjection_equivariant Λ D g) (continuous_const_smul g).measurable
  let T := integerTranslation a⁻¹ hμ
  let S := integerTranslation a⁻¹ hy
  let A : MeasuredGroupRepresentatives G X μ := {
    act := fun g x => g • x, preserves := hμ, one_ae := ae_of_all _ (fun x => one_smul G x),
    mul_ae := fun g h => ae_of_all _ (fun x => mul_smul g h x) }
  let π := QuotientGroup.mk' (Λ.subgroupOf D)
  let θ := (invMonoidHom : U →* U).comp π
  obtain ⟨s,hs,hr⟩ := exists_borel_section_of_compact hp (centralCosetProjection_surjective Λ D)
  have h := ergodic_principal_lowerCentral_extension (U := U) T S p hpm s hs hr
    (fun u x => by
      obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective u
      exact ((centralCosetProjection_fiber Λ D hD x (d.val • x)).mpr ⟨d,rfl⟩).symm)
    (fun x y hx => by
      obtain ⟨d,hd⟩ := (centralCosetProjection_fiber Λ D hD x y).mp hx
      exact ⟨π d,hd⟩)
    (centralLatticeFiberAction_free Λ D hD)
    (fun u => by obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective u; exact hμ d.val)
    (fun k => centralCosetProjection_equivariant Λ D (a⁻¹^k))
    (fun k u x => by
      obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective u
      change a⁻¹^k • (d.val • x) = d.val • (a⁻¹^k • x)
      rw [←mul_smul,←mul_smul,Subgroup.mem_center_iff.mp (hD d.property)])
    A a hg n hn θ (inv_surjective.comp (QuotientGroup.mk'_surjective _))
    (fun w => (A.continuous_phaseTranslate (show Continuous (fun z : G × X => z.1 • z.2) from continuous_smul)).comp
      (continuous_id.prodMk (continuous_const (y := w))))
    (ae_of_all _ (fun x => by change a⁻¹ • x = a⁻¹^(1:ℤ) • x; rw [zpow_one]))
    (fun d => ae_of_all _ (fun x => by
      change d.val⁻¹ • x = (π d)⁻¹ • x
      rw [←map_inv]
      rfl))
    (by simpa only [S,integerTranslation,zpow_one] using hE)
  simpa only [T,integerTranslation,zpow_one] using h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Topology

noncomputable section

/-- A homogeneous invariant probability which is ergodic for the designated time
and is the only stationary probability for that time. -/
structure HomogeneousTimeLaw {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (t : G) (μ : Measure X) : Prop where
  probability : IsProbabilityMeasure μ
  invariant : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ
  ergodic : Ergodic (fun x : X => t • x) μ
  unique : ∀ ν : Measure X, IsProbabilityMeasure ν → MeasurePreserving (fun x : X => t • x) ν ν → ν = μ

variable {G Q X Y U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [MulAction G X] [MulAction Q Y] [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y] [ContinuousConstSMul Q Y]
  [CommGroup U] [MetricSpace U] [IsTopologicalGroup U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MulAction U X] [ContinuousSMul U X]

/-- Construct a uniquely ergodic homogeneous law upstairs from the law on its
quotient when the algebraic terminal commutators act densely on the true compact fiber. -/
theorem exists_principal_nilpotent_time_law (q : G →* Q) (p : X → Y) (hp : Continuous p) (hsur : Surjective p)
    (a : G) (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+2) = ⊥)
    (θ : (⊤ : Subgroup G).lowerCentralSeries (n+1) →* U) (hd : DenseRange θ)
    (hf : ∀ x y : X, p x = p y ↔ ∃ u : U, u • x = y) (hfree : ∀ x : X, Injective (fun u : U => u • x))
    (hpg : ∀ g : G, Semiconj p (fun x : X => g • x) (fun y : Y => q g • y))
    (hgu : ∀ g : G, ∀ u : U, Function.Commute (fun x : X => g • x) (fun x => u • x))
    (hdu : ∀ d : (⊤ : Subgroup G).lowerCentralSeries (n+1), ∀ x : X, d.val⁻¹ • x = θ d • x)
    (η : Measure Y) (hη : HomogeneousTimeLaw (q a⁻¹) η) : ∃ μ : Measure X, HomogeneousTimeLaw a⁻¹ μ := by
  let : IsProbabilityMeasure η := hη.probability
  obtain ⟨s,hs,hr⟩ := exists_borel_section_of_compact hp hsur
  have hb (u : U) (x : X) : p (u • x) = p x := ((hf x _).mpr ⟨u,rfl⟩).symm
  obtain ⟨μ,hprob,hpμ,hu,hG⟩ := exists_invariant_fiber_haar_lift (compactHaarProbability U) η
    p hp.measurable s hs hr hb (fun x y => (hf x y).mp)
  let : IsProbabilityMeasure μ := hprob
  have hm (g : G) := hG (fun x : X => g • x) (fun y : Y => q g • y) (continuous_const_smul g).measurable
    (hη.invariant (q g)) (hpg g) (hgu g)
  let T := integerTranslation a⁻¹ hm
  let B := integerTranslation (q a⁻¹) hη.invariant
  let A : MeasuredGroupRepresentatives G X μ := {
    act := fun g x => g • x, preserves := hm, one_ae := ae_of_all _ (one_smul G),
    mul_ae := fun g h => ae_of_all _ (mul_smul g h) }
  have hE : Ergodic (T.shift 1) μ := ergodic_principal_lowerCentral_extension_of_dense
    T B p hpμ s hs hr hb (fun x y => (hf x y).mp) hfree hu
    (fun k => by simpa only [T,B,integerTranslation,map_zpow] using hpg (a⁻¹^k))
    (fun k => hgu (a⁻¹^k)) A a hg n hn θ hd
    (fun w => (A.continuous_phaseTranslate (show Continuous (fun z : G × X => z.1 • z.2) from continuous_smul)).comp
      (continuous_id.prodMk (continuous_const (y := w))))
    (ae_of_all _ (fun x => by change a⁻¹ • x = a⁻¹^(1:ℤ) • x; rw [zpow_one]))
    (fun d => ae_of_all _ (hdu d)) (by simpa only [B,integerTranslation,zpow_one] using hη.ergodic)
  have he : Ergodic (fun x : X => a⁻¹ • x) μ := by simpa only [T,integerTranslation,zpow_one] using hE
  refine ⟨μ,⟨hprob,hm,he,?_⟩⟩
  intro ν hν ht
  let : IsProbabilityMeasure ν := hν
  apply unique_ergodic_compact_extension (compactHaarProbability U) p hp hsur (fun x y => (hf x y).mp)
    (continuous_const_smul (q a⁻¹)).measurable (hpg a⁻¹) _ he ht (hgu a⁻¹) hu
  intro τ hτ hB
  exact (hη.unique τ hτ hB).trans hpμ.map_eq.symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology

variable {G Q : Type*} [Group G] [Group Q] (p : G →* Q) (K : Subgroup G) (L : Subgroup Q)

def inducedCosetMap (h : K ≤ L.comap p) : (G ⧸ K) → (Q ⧸ L) :=
  Quotient.map' p fun _ _ ht => QuotientGroup.leftRel_apply.mpr (by
    rw [←map_inv,←map_mul]
    exact h (QuotientGroup.leftRel_apply.mp ht))

theorem inducedCosetMap_mk (h : K ≤ L.comap p) (x : G) :
    inducedCosetMap p K L h (QuotientGroup.mk x) = QuotientGroup.mk (p x) := rfl

theorem inducedCosetMap_smul (h : K ≤ L.comap p) (g : G) (x : G ⧸ K) :
    inducedCosetMap p K L h (g • x) = p g • inducedCosetMap p K L h x := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective x
  exact congrArg (QuotientGroup.mk (s := L)) (map_mul p g v)

theorem inducedCosetMap_bijective (hs : Surjective p) (h : K = L.comap p) :
    Bijective (inducedCosetMap p K L h.le) := by
  constructor
  · intro x y he
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨w,rfl⟩ := QuotientGroup.mk_surjective y
    apply QuotientGroup.eq.mpr
    rw [h]
    change p (v⁻¹*w) ∈ L
    simpa only [map_mul,map_inv] using (QuotientGroup.eq.mp (show (QuotientGroup.mk (p v) : Q ⧸ L) = QuotientGroup.mk (p w) from he))
  · intro y
    obtain ⟨w,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x,rfl⟩ := hs w
    exact ⟨QuotientGroup.mk x,rfl⟩

variable [TopologicalSpace G] [TopologicalSpace Q]

theorem continuous_inducedCosetMap (hp : Continuous p) (h : K ≤ L.comap p) :
    Continuous (inducedCosetMap p K L h) :=
  (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr (QuotientGroup.continuous_mk.comp hp)

/-- Quotienting the ambient group by a normal subgroup in the lattice
saturation gives a homeomorphism of the genuine (possibly non-normal)
coset spaces, with the prescribed map on every point. -/
noncomputable def homogeneousCosetHomeomorph (hp : IsQuotientMap p) (h : K = L.comap p) : (G ⧸ K) ≃ₜ (Q ⧸ L) :=
  let e := Equiv.ofBijective _ (inducedCosetMap_bijective p K L hp.surjective h)
  { toEquiv := e
    continuous_toFun := continuous_inducedCosetMap p K L hp.continuous h.le
    continuous_invFun := by
      apply ((QuotientGroup.isQuotientMap_mk L).comp hp).continuous_iff.mpr
      have he : e.symm ∘ (QuotientGroup.mk ∘ p) = (QuotientGroup.mk : G → G ⧸ K) := by
        funext g
        exact e.symm_apply_apply (QuotientGroup.mk g)
      change Continuous (e.symm ∘ (QuotientGroup.mk ∘ p))
      rw [he]
      exact QuotientGroup.continuous_mk }

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Topology TopologicalSpace

noncomputable section

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [LocallyCompactSpace Q] [SecondCountableTopology Q]

/-- Build the actual law on a compact coset space from the quotient by its
closed central fiber. The algebraic lower central group itself need not be closed. -/
theorem closed_central_coset_time_law (q : G →* Q) (hq : IsQuotientMap q) (Λ : Subgroup G) (Γ : Subgroup Q)
    [IsClosed (Λ : Set G)] [CompactSpace (G ⧸ Λ)] [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)]
    [IsClosed (Γ : Set Q)] [CompactSpace (Q ⧸ Γ)] [MeasurableSpace (Q ⧸ Γ)] [BorelSpace (Q ⧸ Γ)]
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+2) = ⊥)
    (he : closedCentralOvergroup Λ ((⊤ : Subgroup G).lowerCentralSeries (n+1)) = Γ.comap q)
    (a : G) (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (η : Measure (Q ⧸ Γ)) (hη : HomogeneousTimeLaw (q a⁻¹) η) :
    ∃ μ : Measure (G ⧸ Λ), HomogeneousTimeLaw a⁻¹ μ := by
  let D := (⊤ : Subgroup G).lowerCentralSeries (n+1)
  have hD : D ≤ Subgroup.center G := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn
  let S := closedCentralOvergroup Λ D
  have hΛ : Λ ≤ S := le_sup_right.trans (D ⊔ Λ).le_topologicalClosure
  let : (Λ.subgroupOf S).Normal := stabilizer_normal_in_closedCentralOvergroup Λ D inferInstance hD
  have hS := (Subgroup.normal_subgroupOf_iff_le_normalizer hΛ).mp (inferInstance : (Λ.subgroupOf S).Normal)
  let U := S ⧸ Λ.subgroupOf S
  let _ : CommGroup U := closedCentralFiberCommGroup Λ D inferInstance hD
  let _ : CompactSpace U := compact_closedCentralFiber Λ D
  let _ : IsClosed (S : Set G) := (D ⊔ Λ).isClosed_topologicalClosure
  let _ : LocallyCompactSpace S := (show IsClosed (S : Set G) from inferInstance).locallyCompactSpace
  let _ : IsClosed ((Λ.subgroupOf S) : Set S) := (show IsClosed (Λ : Set G) from inferInstance).preimage continuous_subtype_val
  let _ : SecondCountableTopology S := Subtype.secondCountableTopology (S : Set G)
  let _ : SecondCountableTopology U := QuotientGroup.instSecondCountableTopology _
  let _ : T2Space U := QuotientGroup.instT2Space
  let _ : MetricSpace U := TopologicalSpace.metrizableSpaceMetric _
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let _ : MetricSpace (G ⧸ Λ) := TopologicalSpace.metrizableSpaceMetric _
  let _ : MetricSpace (Q ⧸ Γ) := TopologicalSpace.metrizableSpaceMetric _
  let _ : MulAction U (G ⧸ Λ) := normalizerCosetFiberAction Λ S hS
  let _ : ContinuousSMul U (G ⧸ Λ) := continuous_normalizerCosetFiberAction Λ S hS
  let p := inducedCosetMap q Λ Γ (hΛ.trans he.le)
  let v := inducedCosetMap q S Γ he.le
  let b := Subgroup.quotientMapOfLE hΛ
  have hv := inducedCosetMap_bijective q S Γ hq.surjective he
  have hvb (x : G ⧸ Λ) : v (b x) = p x := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  have hsur : Surjective p := by
    intro y
    obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g,rfl⟩ := hq.surjective z
    exact ⟨QuotientGroup.mk g,rfl⟩
  apply exists_principal_nilpotent_time_law q p (continuous_inducedCosetMap q Λ Γ hq.continuous _) hsur
    a hg n hn (closedCentralFiberHom Λ D) (denseRange_closedCentralFiberHom Λ D hD) _
    (normalizerCosetFiberAction_free Λ S hS) (inducedCosetMap_smul q Λ Γ _)
    (normalizerCosetFiberAction_commute Λ S hS) _ η hη
  · intro x y
    rw [←hvb x,←hvb y,hv.injective.eq_iff]
    exact normalizerCosetFiberAction_fiber Λ S hS hΛ x y
  · intro d x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    change (QuotientGroup.mk (d.val⁻¹*g) : G ⧸ Λ) = QuotientGroup.mk (g*d.val⁻¹)
    exact congrArg QuotientGroup.mk (Subgroup.mem_center_iff.mp (hD (D.inv_mem d.property)) g).symm

end

end OddLogChowla

end
