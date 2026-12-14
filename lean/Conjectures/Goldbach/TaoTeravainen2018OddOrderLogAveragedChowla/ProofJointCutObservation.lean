import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Mathlib.GroupTheory.Nilpotent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSynchronizedCommutators
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftSmallKernel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactOrbitTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHorizontalReductionInheritance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofOpenOrbitReduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofLocallyCompactRotationLift
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCommonParallelBlockLift
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentTypeInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDyadicEntropy
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesOperations
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRebasedCornerProjections

section

namespace OddLogChowla

open MeasureTheory Function Filter TopologicalSpace

noncomputable section

variable {G B : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]

/-- A lift that fixes the base and has unit commutation constant is a
constant vertical translation, by ergodicity of the base. -/
theorem rotationLiftParameters_ker_central (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (f : HaarPhase G B) : (rotationLiftParameters a f).ker ≤ Subgroup.center (rotationLiftGroup a f) := by
  rintro ⟨⟨⟨b,s⟩,c⟩,hm⟩ hk
  change (s,c) = (1,1) at hk
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
  have h := (rotationLiftGroup_mem_iff a 1 f b 1).mp hm
  have h' : b*f = f*haarPhaseAction G B a b := by
    change b * haarPhaseAction G B 1 f = 1 * (f * haarPhaseAction G B a b) at h
    simpa using h
  have he : haarPhaseAction G B a b = b := mul_left_cancel (h'.symm.trans (mul_comm b f))
  have hi := (haarPhaseAction_ae G B a b).symm
  rw [he] at hi
  obtain ⟨d,hd⟩ := hE.ae_eq_const_of_ae_eq_comp₀ b.stronglyMeasurable.measurable.nullMeasurable hi
  have hb : b = AEEqFun.const G d := AEEqFun.ext (hd.trans (AEEqFun.coeFn_const G d).symm)
  subst b
  rw [Subgroup.mem_center_iff]
  rintro ⟨⟨q,e⟩,hq⟩
  apply Subtype.ext
  apply Prod.ext
  · exact (verticalPhase_commute G B d q).symm.eq
  · exact mul_comm _ _

/-- The full measurable CL solution group of an ergodic abelian rotation is
nilpotent of class at most two, for any supplied multiplier. -/
theorem rotationLiftGroup_two_step (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (f : HaarPhase G B) :
    Group.IsNilpotent (rotationLiftGroup a f) ∧ Group.nilpotencyClass (rotationLiftGroup a f) ≤ 2 := by
  have hk := rotationLiftParameters_ker_central a hE f
  exact ⟨Subgroup.isNilpotent_of_ker_le_center _ hk,
    (Group.nilpotencyClass_le_of_ker_le_center _ hk).trans (Nat.add_le_add_right (CommGroup.nilpotencyClass_le_one (G := G × B)) 1)⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}
  {A : AbelianQuadraticCover T S} {M : KroneckerRotationModel T} (L : QuadraticTorusModel A M)

theorem QuadraticTorusModel.base_ergodic : Ergodic (fun y => finiteCharacterProjection L.base M.generator*y)
    (compactHaarProbability (FiniteCharacterImage L.base)) := by
  have hp := measurePreserving_fst (μ := compactHaarProbability (FiniteCharacterImage L.base))
    (ν := compactHaarProbability (Fin L.dim → Circle))
  apply ergodic_ae_factor hp L.ergodic (measurable_const_mul _)
  exact ae_of_all _ (fun z => by change (finiteCharacterProjection L.base M.generator)^(1:ℤ)*z.1 = _; rw [zpow_one]; rfl)

theorem QuadraticTorusModel.lift_two_step :
    let H := rotationLiftGroup (finiteCharacterProjection L.base M.generator)
      (AEEqFun.mk (L.cocycle.val 1) (L.cocycle.measurable 1).stronglyMeasurable.aestronglyMeasurable)
    Group.IsNilpotent H ∧ Group.nilpotencyClass H ≤ 2 :=
  rotationLiftGroup_two_step _ L.base_ergodic _

/-- No nontrivial character of this actual torus fiber becomes a scalar
coboundary. Pulling a hypothetical transfer through the same gauge would
give a vertical eigenphase on the original cover. -/
theorem QuadraticTorusModel.character_quasi_trivial (ψ : ContinuousMonoidHom (Fin L.dim → Circle) Circle)
    (c : Circle) (b : FiniteCharacterImage L.base → Circle) (hb : Measurable b)
    (ht : ∀ᵐ y ∂compactHaarProbability (FiniteCharacterImage L.base),
      ψ (L.cocycle.val 1 y) = c*(b (finiteCharacterProjection L.base M.generator*y)/b y)) : ψ = 1 := by
  let π := finiteCharacterProjection L.base
  let a := M.generator
  let q := tupleCharacterMap L.coordinates
  let χ := ψ.toMonoidHom.comp q.toMonoidHom
  let p := π ∘ M.code
  have hp := (finiteCharacterProjection_haar L.base).comp M.projects
  let e (x : X) := ψ (L.gauge (M.code x))
  have he : Measurable e := ψ.continuous.measurable.comp (L.measurable_gauge.comp M.projects.measurable)
  have H : χ = 1 := by
    apply A.character_quasi_trivial χ (ψ.continuous.comp q.continuous) c
      (fun x => b (p x)/e x) ((hb.comp hp.measurable).div he)
    filter_upwards [M.projects.quasiMeasurePreserving.ae L.equation,M.time,M.decode,hp.quasiMeasurePreserving.ae ht] with x hg htime hdec hs
    change M.readout (M.code x) = x at hdec
    have ha : M.code (T.shift 1 x) = a*M.code x := by simpa only [zpow_one] using htime 1
    have hp' : p (T.shift 1 x) = π a * p x := by change π (M.code (T.shift 1 x)) = _; rw [ha,map_mul]; rfl
    have hvec : L.cocycle.val 1 (p x) = q (A.cocycle.val 1 x)*L.gauge (M.code (T.shift 1 x))/L.gauge (M.code x) := by
      apply funext
      intro i
      change L.cocycle.val 1 (p x) i = L.coordinates i (A.cocycle.val 1 x)*L.gauge (M.code (T.shift 1 x)) i/L.gauge (M.code x) i
      rw [ha]
      simpa only [p,comp_apply,hdec,zpow_one] using hg 1 i
    have hrel := congrArg ψ hvec
    rw [map_div,map_mul] at hrel
    change ψ (L.cocycle.val 1 (p x)) = χ (A.cocycle.val 1 x)*e (T.shift 1 x)/e x at hrel
    change ψ (L.cocycle.val 1 (p x)) = c*(b (π a*p x)/b (p x)) at hs
    rw [←hp'] at hs
    rw [div_div_div_comm (b _) (e _) (b _) (e _),←mul_div_assoc,←hs,hrel,mul_div_assoc,mul_div_cancel_right]
  apply ContinuousMonoidHom.ext
  intro z
  obtain ⟨v,rfl⟩ := L.onto z
  exact DFunLike.congr_fun H v

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology

noncomputable section

variable {B ι : Type*} [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B]
  [mB : MeasurableSpace B] [BorelSpace B] [Fintype ι] {a : B}

abbrev timeComponentGroup {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (g : H) :=
  Subgroup.connectedComponentOfOne H ⊔ Subgroup.zpowers g

omit [Fintype ι] in
theorem synchronized_vertical_disjoint_lattice (f : ι → HaarPhase B Circle)
    (hE : Ergodic (fun x => a*x) (compactHaarProbability B)) (x₀ : B) :
    Disjoint (synchronizedVertical a f).range (synchronizedLattice a f hE x₀) := by
  apply Subgroup.disjoint_def.mpr
  rintro k ⟨v,rfl⟩ ⟨l,hl,he⟩
  have h : l = synchronizedKernelVertical a f v := Subtype.ext he
  change synchronizedEvaluation a f hE x₀ l = 1 at hl
  rw [h,synchronizedEvaluation_vertical a f hE x₀ v] at hl
  rw [hl,map_one]

/-- For the subgroup generated by the identity component and time, the
closed commutator is exactly the full vertical torus. All three inputs
are properties of the actual compact skew system. -/
theorem strict_reduced_derived (D : StrictFactorCocycle (haarRotation a) mB (ι → Circle))
    (hE : Ergodic (fun x => a*x) (compactHaarProbability B))
    (hCL : ∀ i s, HasScalarDifference a (fun y => D.val 1 y i) s)
    (hT : Ergodic ((D.groupLift (compactHaarProbability (ι → Circle))).shift 1)
      ((compactHaarProbability B).prod (compactHaarProbability (ι → Circle))))
    (hb : ∀ O : Set B, O ∈ 𝓝 1 → ∃ C : Set B, C ∈ 𝓝 1 ∧ IsPreconnected C ∧ C ⊆ O)
    (hrig : ∀ (ψ : ContinuousMonoidHom (ι → Circle) Circle) (c : Circle) (b : B → Circle), Measurable b →
      (∀ᵐ y ∂compactHaarProbability B, ψ (D.val 1 y) = c*(b (a*y)/b y)) → ψ = 1) :
    let f := strictCoordinatePhase D
    let K := timeComponentGroup (synchronizedTime a f)⁻¹
    IsOpen (K : Set (synchronizedLifts a f)) ∧
      (commutator K).topologicalClosure = (synchronizedVertical a f).range.subgroupOf K := by
  let f := strictCoordinatePhase D
  let H : Type _ := synchronizedLifts a f
  let τ := (synchronizedTime a f)⁻¹
  let K := timeComponentGroup τ
  let z : ContinuousMonoidHom (ι → Circle) H := ⟨synchronizedVertical a f,continuous_synchronizedVertical a f⟩
  have hs (i : ι) : Surjective (liftBase a (f i)) := by
    intro s
    obtain ⟨c,b,hb,he⟩ := hCL i s
    exact ⟨⟨(_,c),rotationLiftGroup_mem_of_ae a s _ b ((measurable_pi_apply i).comp (D.measurable 1)) hb c he⟩,rfl⟩
  have ho := synchronized_component_open a f hE hs hb
  have hK : IsOpen (K : Set H) := K.isOpen_of_mem_nhds (g := (1:H)) (mem_of_superset
    (ho.mem_nhds (Subgroup.connectedComponentOfOne H).one_mem) (show Subgroup.connectedComponentOfOne H ≤ K from le_sup_left))
  have hVK : z.toMonoidHom.range ≤ K := (synchronizedVertical_in_component a f).trans le_sup_left
  let t : K := ⟨τ,(show Subgroup.zpowers τ ≤ K from le_sup_right) (Subgroup.mem_zpowers τ)⟩
  obtain ⟨_,x₀,hΓ,_,hc,E,law,hμ,hη,hinv,ht,hv⟩ := strict_toral_homogeneous_presentation D hE hCL
  let Γ := synchronizedLattice a f hE x₀
  let Q := H ⧸ Γ
  let : CompactSpace Q := hc
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let : IsProbabilityMeasure law := hμ
  have ht1 := ht.mono (fun y h => (show E ((D.groupLift _).shift 1 y) = τ • E y from (zpow_one τ) ▸ h 1))
  have he : Ergodic (fun q : Q => τ • q) law :=
    ergodic_ae_factor hη hT (hinv τ).measurable ht1
  exact ⟨hK,open_reduced_derived_eq_vertical D Γ K hΓ hK z (synchronized_commutator_vertical a hE f)
    (synchronized_vertical_disjoint_lattice f hE x₀) hVK E E.measurable t law hinv he ht1 hv hrig⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter MeasureTheory Topology MulAction

noncomputable section

variable {H K : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The subgroup used in the next round of the construction is open as
soon as the lifting group is locally connected. -/
theorem isOpen_timeComponentGroup [LocallyConnectedSpace H] (a : H) : IsOpen (timeComponentGroup a : Set H) :=
  (timeComponentGroup a).isOpen_of_mem_nhds (g := (1:H)) (mem_of_superset
    (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := (1:H))))
    (show Subgroup.connectedComponentOfOne H ≤ timeComponentGroup a from le_sup_left))

variable [SigmaCompactSpace H] [TopologicalSpace K] [T2Space K] [BaireSpace K] [MeasurableSpace K] [BorelSpace K]
  [MulAction H K] [ContinuousSMul H K] {η : Measure K} [η.IsOpenPosMeasure]

/-- Every orbit of an open subgroup containing the ergodic time is the
whole spatial realization, pointwise. -/
theorem spatial_open_subgroup_transitive (ht : ∀ x y : K, ∃ h : H, h • x = y) (P : Subgroup H)
    (hP : IsOpen (P : Set H)) (a : P) (hE : Ergodic (fun k : K => a.val • k) η) :
    ∀ x y : K, ∃ h : P, h • x = y := by
  let _ : IsPretransitive H K := ⟨ht⟩
  intro x y
  have hO := isClopen_open_subgroup_orbit P hP x
  have he : (fun k : K => a.val • k) ⁻¹' orbit P x = orbit P x := by
    ext k
    change (a • k ∈ orbit P x) ↔ _
    rw [←orbit_eq_iff,orbit_smul,orbit_eq_iff]
  have hneg := (hE.measure_self_or_compl_eq_zero hO.isOpen.measurableSet.nullMeasurableSet (by rw [he])).resolve_left
    (hO.isOpen.measure_ne_zero η ⟨x,mem_orbit_self _⟩)
  by_contra hn
  exact hO.compl.isOpen.measure_ne_zero η (show (orbit P x)ᶜ |>.Nonempty from ⟨y,hn⟩) hneg

omit [IsTopologicalGroup H] [SigmaCompactSpace H] [TopologicalSpace K] [T2Space K] [BaireSpace K]
  [MeasurableSpace K] [BorelSpace K] [ContinuousSMul H K] in
theorem discrete_subgroup_stabilizer (P : Subgroup H) (x : K) [DiscreteTopology (stabilizer H x)] :
    DiscreteTopology (stabilizer P x) := by
  let f (g : stabilizer P x) : stabilizer H x := ⟨g.val.val,g.property⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  · exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : stabilizer H x => (z:H)) h))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter MeasureTheory Topology MulAction

noncomputable section

variable {d : ℕ} {V R : BorelStationarySystem} (N : FiniteHomogeneousCubeModel d V) (A : AbelianCornerCover.{0} d V.action R.action)
  {ι : Type} [Fintype ι] (e : A.Fiber ≃* (ι → Circle)) (he : Continuous e) (hi : Continuous e.symm)

include N he hi in
/-- Spatial realization of a genuine finite toral extension, preserving all
data needed by the following stage and the simultaneous arithmetic estimates. -/
theorem FiniteHomogeneousCubeModel.extend_torus :
    Nonempty (FiniteHomogeneousCubeModel (d+1) (.ofAction (A.cocycle.groupLift (compactHaarProbability A.Fiber)))) := by
  classical
  let S := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let ξ := V.law.prod (compactHaarProbability A.Fiber)
  have hE : Ergodic (V.action.shift 1) V.law := ergodic_ae_factor
    (measurePreserving_fst (μ := V.law) (ν := compactHaarProbability A.Fiber)) A.ergodic (V.action.preserves 1).measurable .rfl
  let D : TorusDiagonalLiftPresentation (W := integerTranslation N.time N.invariant) A N.reps N.spatialAction ι := {
    chart := N.liftChart, transfer := Classical.choice (criticalCubeTransfer_nonempty A)
    fiber := e, continuous := he, continuous_inv := hi, diagonal := N.diagonals }
  let H : Type := D.lifts
  have hB : Continuous (fun z : N.GroupType × N.Space => N.spatialAction.act z.1 z.2) := continuous_smul
  have hs : Surjective D.base := D.chart.diagonal_lift_surjective hB D.transfer e he hi N.jointlyMeasurable N.closedFaces
    N.time N.representsTime hE N.generated N.class_bound (fun g => (N.diagonals _ g).1)
  let _ := N.spatialAction.phaseMotion_topologicalGroup hB
  let _ : PolishSpace H := D.polish_lifts hB
  obtain ⟨_,hl,hc⟩ := D.local_topology hB hE hs
  let _ : LocallyCompactSpace H := hl
  let _ : LocallyConnectedSpace H := hc
  borelize H
  let _ : MulAction H N.Space := MulAction.compHom N.Space D.base
  obtain ⟨E,hfib,hall,hfree,hdisc⟩ := D.compact_model_with_fibers (fun _ _ => rfl) hE hs N.transitive N.discrete
  let _ : MetricSpace E.Space := TopologicalSpace.metrizableSpaceMetric _
  let aH : H := D.timeLift N.time N.representsTime
  let P := timeComponentGroup aH
  let a : P := ⟨aH,(show Subgroup.zpowers aH ≤ P from le_sup_right) (Subgroup.mem_zpowers _)⟩
  have hP := isOpen_timeComponentGroup aH
  let _ : PolishSpace P := (P.isClosed_of_isOpen hP).polishSpace
  let _ : LocallyCompactSpace P := (P.isClosed_of_isOpen hP).locallyCompactSpace
  let _ : LocallyConnectedSpace P := hP.locallyConnectedSpace
  let k := E.code ∘ D.toSpatial
  let r := D.fromSpatial ∘ E.readout
  have hk : MeasurePreserving k ξ E.law := E.preserves.comp D.toSpatial_preserves
  have hr : Measurable r := (D.chart.readout_measurable.prodMap D.continuous_inv.measurable).comp E.readout_measurable
  have hdec : r ∘ k =ᵐ[ξ] id := ((D.toSpatial_preserves.quasiMeasurePreserving.ae_eq_comp E.decode).fun_comp D.fromSpatial).trans D.decode_spatial
  have hmove (h : H) : ∀ᵐ x ∂ξ, k (D.originalMotion h x) = h • k x :=
    ((D.toSpatial_motion h).fun_comp E.code).trans (D.toSpatial_preserves.quasiMeasurePreserving.ae (E.equivariant h))
  have htime : D.originalMotion aH =ᵐ[ξ] S.shift 1 := D.time_originalMotion N.time N.representsTime
  have hkt : ∀ᵐ x ∂ξ, k (S.shift 1 x) = aH • k x := (htime.symm.fun_comp k).trans (hmove aH)
  have herg : Ergodic (fun x : E.Space => aH • x) E.law := ergodic_ae_factor hk A.ergodic (E.invariant aH).measurable hkt
  have htrans := spatial_open_subgroup_transitive hall P hP a herg
  have hact (p : P) : MeasurePreserving (fun z : E.Space => p • z) E.law E.law := E.invariant p.val
  let L := codedSpatialRepresentatives k r hk hr hdec hact
  have hrep (p : P) : L.act p =ᵐ[ξ] D.originalMotion p.val := by
    filter_upwards [hmove p.val,(D.originalMotion_preserves p.val).quasiMeasurePreserving.ae hdec] with x hx hy
    exact (congrArg r hx.symm).trans hy
  have hfaith (p : P) (hp : L.act p =ᵐ[ξ] id) : p = 1 :=
    Subtype.ext (D.originalMotion_faithful N.faithful p.val ((hrep p).symm.trans hp))
  have hdiag : HasDiagonalCubeAction S L := D.transfer.diagonal_action_of_exact_lifts L D.diagonal (fun p =>
    ⟨D.base p.val,D.phase p.val,D.phase_measurable p.val,hrep p,D.exact_phase p.val⟩)
  have hclass := lowerCentral_eq_bot_of_diagonal_action (d+1) A.order hfaith hdiag
  let U := ι → Circle
  let _ : MulAction U E.Space := MulAction.compHom E.Space D.vertical
  let _ : ContinuousSMul U E.Space := ⟨(D.continuous_vertical.comp continuous_fst).smul continuous_snd⟩
  let _ : SMulCommClass P U E.Space := ⟨fun p u x => by
    change p.val • (D.vertical u • x) = D.vertical u • (p.val • x)
    rw [←mul_smul,←mul_smul,(D.vertical_commute p.val u).eq]⟩
  have hI (x : E.Space) : Injective (fun u : U => u • x) := by
    intro u v huv
    change u • x = v • x at huv
    exact inv_mul_eq_one.mp (hfree (u⁻¹*v) x (show (u⁻¹*v) • x = x by rw [mul_smul,←huv,inv_smul_smul]))
  have hgeom : FinitePowerOrbitGeometry P E.Space := FinitePowerOrbitGeometry.extend (D.base.comp P.subtype)
    E.project E.project.continuous (fun p x => E.project_equivariant p.val x) (MonoidHom.id U) continuous_id injective_id hfib hI N.geometry
  have hdisc' (x : E.Space) : DiscreteTopology (stabilizer P x) := by
    let _ := hdisc x
    exact discrete_subgroup_stabilizer P x
  let W := integerTranslation a hact
  have ht (s : ℤ) : ∀ᵐ x ∂ξ, k (S.shift s x) = a^s • k x := by
    have h₁ : ∀ᵐ x ∂ξ, k (S.shift 1 x) = W.shift 1 (k x) := by
      change ∀ᵐ x ∂ξ, k (S.shift 1 x) = a^(1 : ℤ) • k x
      rw [zpow_one]
      exact hkt
    exact (S.intertwines_all_of_one W k h₁).mono fun _ h => h s
  exact ⟨{ GroupType := P, Space := E.Space, metric := (inferInstance : MetricSpace E.Space)
           groupMeasurable := (inferInstance : MeasurableSpace P), groupBorel := (inferInstance : BorelSpace P)
           measurable := (inferInstance : MeasurableSpace E.Space), borel := (inferInstance : BorelSpace E.Space)
           step := d, nilpotent := hclass, transitive := htrans, discrete := hdisc', geometry := hgeom
           time := a, code := k, code_measurable := hk.measurable, readout := r, readout_measurable := hr, decode := hdec, signedTime := ht
           law := E.law, probability := E.probability, fullSupport := E.fullSupport, projects := hk, invariant := hact
           reps := L, jointlyMeasurable := hr.comp (measurable_fst.smul (hk.measurable.comp measurable_snd))
           action_code := codedSpatialRepresentatives_equivariance k r hk hr hdec hact
           faithful := hfaith, diagonals := hdiag, representsTime := (hrep a).trans htime
           generated := component_time_inherits_generation aH, class_bound := hclass }⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function MeasureTheory

/-- Every ergodic finite toral tower admits a single homogeneous model
realizing all its measurable observations and the signed integer action. -/
theorem finite_toral_homogeneous_cube_model {d : ℕ} {V : BorelStationarySystem}
    (h : FiniteToralTower d V) : Ergodic (V.action.shift 1) V.law → Nonempty (FiniteHomogeneousCubeModel d V) := by
  induction h with
  | rotation F t => exact fun hE => ⟨finite_rotation_cube_model F t hE⟩
  | @extend d B R hB A n e he hi ih =>
    intro _
    have hE : Ergodic (B.action.shift 1) B.law := ergodic_ae_factor
      (measurePreserving_fst (μ := B.law) (ν := compactHaarProbability A.Fiber)) A.ergodic
      (B.action.preserves 1).measurable .rfl
    obtain ⟨N⟩ := ih hE
    exact N.extend_torus A e he hi

/-- Simultaneous cancellation on the finite toral models used in every
odd-order arithmetic correlation. -/
theorem finite_toral_orbit_cancellation {d : ℕ} (a : Fin (d+2) → ℤ) : HasToralOrbitCancellation d a :=
  hasToralOrbitCancellation_of_homogeneous_models (fun _ h hE =>
    (finite_toral_homogeneous_cube_model h hE).map FiniteHomogeneousCubeModel.toFiniteHomogeneousObservationModel) a

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Tao2016Chowla AnalyticNumberTheory.DirichletSeries
open scoped ArithmeticFunction.zeta

private theorem divisor_floor_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, f d) =
      ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * f d := by
  classical
  calc
    _ = ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ m then f d else 0 := by
      refine sum_congr rfl fun m hm => ?_
      rw [← sum_filter]
      have hset : m.divisors = (Icc 1 N).filter (· ∣ m) := by
        ext d
        obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
        constructor
        · intro hd
          have hdvd := Nat.dvd_of_mem_divisors hd
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
            (Nat.le_of_dvd hm₁ hdvd).trans hm₂⟩, hdvd⟩
        · intro hd
          exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, Nat.ne_of_gt hm₁⟩
      rw [hset]
    _ = _ := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hset : (Icc 1 N).filter (d ∣ ·) =
          (range N.succ).filter (fun m => m ≠ 0 ∧ d ∣ m) := by
        ext m
        simp only [mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
        omega
      rw [hset, Nat.card_multiples']

private theorem abs_sum_divisors (m : ℕ) : |∑ d ∈ m.divisors, liou d| ≤ 1 := by
  classical
  have h := DFunLike.congr_fun zeta_mul_liouville_eq_sqIndicator m
  rw [ArithmeticFunction.coe_zeta_mul_apply, sqIndicatorAF_apply] at h
  have hcast : (∑ d ∈ m.divisors, liou d) =
      ((∑ d ∈ m.divisors, ArithmeticFunction.liouville d : ℤ) : ℝ) := by
    simp [liou]
  rw [hcast, h]
  split <;> norm_num

theorem abs_harmonic_le_two {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, liou n / (n : ℝ)| ≤ 2 := by
  classical
  let rem (d : ℕ) : ℝ := (N : ℝ) / d - ((N / d : ℕ) : ℝ)
  have floorBound : |∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * liou d| ≤ (N : ℝ) := by
    rw [← divisor_floor_sum]
    calc
      _ ≤ ∑ m ∈ Icc 1 N, |∑ d ∈ m.divisors, liou d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun m _ => abs_sum_divisors m
      _ = _ := by simp
  have remBound {d : ℕ} (hd : 1 ≤ d) : |rem d| ≤ 1 := by
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
    have hlt : N < (N / d + 1) * d :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    have hlt' : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * d := by exact_mod_cast hlt
    have hrs := (div_lt_iff₀ hdpos).mpr hlt'
    unfold rem
    rw [abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le)]
    linarith
  have errBound : |∑ d ∈ Icc 1 N, rem d * liou d| ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ d ∈ Icc 1 N, |rem d * liou d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Icc 1 N, (1 : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        rw [abs_mul]
        calc
          _ ≤ 1 * |liou d| := mul_le_mul_of_nonneg_right (remBound (mem_Icc.mp hd).1) (abs_nonneg _)
          _ ≤ 1 := by simpa only [one_mul] using abs_liou d
      _ = _ := by simp
  have eqn : (N : ℝ) * (∑ d ∈ Icc 1 N, liou d / (d : ℝ)) =
      (∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * liou d) +
        ∑ d ∈ Icc 1 N, rem d * liou d := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    dsimp only [rem]
    ring
  have h := (abs_add_le _ _).trans (add_le_add floorBound errBound)
  rw [← eqn, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)] at h
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  nlinarith

private theorem sum_logW_eq (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, logW N n * f n) =
      (∑ n ∈ Icc 1 N, f n / (n : ℝ)) / logH N := by
  rw [sum_div]
  refine sum_congr rfl fun n _ => ?_
  unfold logW
  ring

theorem abs_harmonic_shift_le {N : ℕ} (hN : 1 ≤ N) (h : ℕ) :
    |∑ n ∈ Icc 1 N, liou (n + h) / (n : ℝ)| ≤ 2 + 3 * (h : ℝ) := by
  have hdiff := log_shift_diff (r := h) hN liou abs_liou
  rw [sum_logW_eq N (fun n => liou (n+h)), sum_logW_eq N liou, ← sub_div,
    abs_div, abs_of_pos (logH_pos hN)] at hdiff
  have hs := (div_le_div_iff_of_pos_right (logH_pos hN)).mp hdiff
  have hbase := abs_harmonic_le_two hN
  rw [abs_le] at hs hbase ⊢
  constructor <;> linarith [hs.1, hs.2, hbase.1, hbase.2]

theorem one_point (h : Fin 1 → ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (∏ j : Fin 1, (-1 : ℝ) ^ (n + h j).primeFactorsList.length) /
        (n : ℝ)| ≤ ε * Real.log x := by
  refine ⟨max 3 (Real.exp ((2 + 3 * (h 0 : ℝ)) / ε)), le_max_left _ _, ?_⟩
  intro x hx
  have hx₃ := (le_max_left _ _).trans hx
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by linarith : (1 : ℝ) ≤ x)
  have hlog := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
  rw [Real.log_exp] at hlog
  have hbound := (div_le_iff₀ hε).mp hlog
  have hsum : (∑ n ∈ Icc 1 ⌊x⌋₊, (∏ j : Fin 1, (-1 : ℝ) ^ (n + h j).primeFactorsList.length) /
      (n : ℝ)) = ∑ n ∈ Icc 1 ⌊x⌋₊, liou (n + h 0) / (n : ℝ) := by
    refine sum_congr rfl fun n hn => ?_
    have hn' := (mem_Icc.mp hn).1
    rw [Fin.prod_univ_one, liou_eq (by omega : n + h 0 ≠ 0)]
  rw [hsum]
  exact (abs_harmonic_shift_le hN (h 0)).trans (by linarith)

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem integral_norm_le_twoNorm (w : Lp ℂ 2 μ) : (∫ x, ‖w x‖ ∂μ) ≤ ‖w‖ := by
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable w),←eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable w),Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top w).ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

variable [StandardBorelSpace X] (d : ℕ) (T : StationaryIntAction X μ)

/-- Every real unit observation of the upper cube factor in every positive step admits an L¹
approximation by a real unit observation on a finite joint cut code. -/
theorem exists_joint_cut_observation_at (f : UnitObservation X) (hf : Measurable[cornerFactor (d+2) T] f.val)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (v : Fin n → UnitObservation (fullCubeCoordinates (d+1) T).cube.Space)
      (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (q : UnitObservation (LawSignal × CutTuple t)),
      (∫ x, |f x-q (jointCutCodeAt d T v t ht x)| ∂μ) ≤ δ := by
  classical
  have hmem : f.toComplexL2 μ ∈ lpMeas ℂ ℂ (cornerFactor (d+2) T) 2 μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((Complex.measurable_ofReal.comp hf).stronglyMeasurable.aestronglyMeasurable.congr (f.coe_toComplexL2 μ).symm)
  obtain ⟨n,v,t,w,ht,hw,hsmall⟩ := exists_finite_conditioned_cuts_approx (d+1) T (f.toComplexL2 μ) hmem (half_pos hδ)
  obtain ⟨g,hg,he⟩ := joint_cut_sum_recovery_at d T v t ht w hw
  let a := jointCutCodeAt d T v t ht
  let q : UnitObservation (LawSignal × CutTuple t) := {
    val y := (unitDiskClip (g y)).re
    measurable := Complex.continuous_re.measurable.comp (continuous_unitDiskClip.measurable.comp hg)
    unit y := (Complex.abs_re_le_norm _).trans (unitDiskClip_norm _) }
  let e := f.toComplexL2 μ-∑ i, w i
  have hi : Integrable (fun x => ‖e x‖) μ := ((Lp.memLp e).integrable (by norm_num : (1 : ENNReal) ≤ 2)).norm
  have hpoint : ∀ᵐ x ∂μ, |f x-q (a x)| ≤ 2*‖e x‖ := by
    filter_upwards [Lp.coeFn_sub (f.toComplexL2 μ) (∑ i, w i),f.coe_toComplexL2 μ,he] with x hs hf' hg'
    change e x = f.toComplexL2 μ x-(∑ i, w i : Lp ℂ 2 μ) x at hs
    change (∑ i, w i : Lp ℂ 2 μ) x = g (a x) at hg'
    rw [hs,hf',hg']
    exact (Complex.abs_re_le_norm ((f x:ℂ)-unitDiskClip (g (a x)))).trans
      (unitDiskClip_error _ _ (by simpa only [Complex.norm_real,Real.norm_eq_abs] using f.unit x))
  have hmeas := measurable_jointCutCodeAt d T v t ht
  refine ⟨n,v,t,ht,q,?_⟩
  calc
    _ ≤ ∫ x, 2*‖e x‖ ∂μ := integral_mono_ae
      ((f.integrable (μ := μ)).sub ((q.pullback a hmeas).integrable (μ := μ))).abs (hi.const_mul 2) hpoint
    _ = 2*(∫ x, ‖e x‖ ∂μ) := integral_const_mul _ _
    _ ≤ 2*‖e‖ := mul_le_mul_of_nonneg_left (integral_norm_le_twoNorm e) (by norm_num)
    _ ≤ δ := by change ‖e‖ < δ/2 at hsmall; linarith

theorem exists_joint_cut_observation (f : UnitObservation X) (hf : Measurable[cornerFactor 3 T] f.val)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (v : Fin n → UnitObservation (fullCubeCoordinates 2 T).cube.Space)
      (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (q : UnitObservation (LawSignal × CutTuple t)),
      (∫ x, |f x-q (jointCutCode T v t ht x)| ∂μ) ≤ δ :=
  exists_joint_cut_observation_at 1 T f hf hδ

end

end OddLogChowla

end
