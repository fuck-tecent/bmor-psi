import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRectangleTests
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofClosedCentralCosetLaw
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps
import Mathlib.Topology.Algebra.Group.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactOrbitTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofOpenOrbitReduction
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Subgroup.Centralizer
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactFiberUniqueErgodicity
import Mathlib.Topology.Connected.Clopen

section

namespace OddLogChowla

open MeasureTheory Function Filter Finset
open scoped Topology BoundedContinuousFunction

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- At a positive cutoff N these are exactly the N observations at
times 1 through N. At zero use the first observation. -/
def integerOrbitProbability (T : X → X) (x : X) (N : ℕ) : ProbabilityMeasure X :=
  ⟨empiricalMeasure T (T x) (N-1),inferInstance⟩

omit [CompactSpace X] in
theorem integral_integerOrbitProbability (T : X → X) (x : X) {N : ℕ} (hN : 0 < N) (f : X → ℝ) :
    ∫ y, f y ∂(integerOrbitProbability T x N : Measure X) = integerMean N (fun n => f (T^[n] x)) := by
  change ∫ y, f y ∂empiricalMeasure T (T x) (N-1) = _
  rw [integral_empiricalMeasure_eq_birkhoffaverage,birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ)]
  have h : N-1+1 = N := by omega
  rw [h]
  change (N:ℝ)⁻¹ * (∑ n ∈ range N, f (T^[n] (T x))) = (∑ n ∈ Icc 1 N, f (T^[n] x))/(N:ℝ)
  rw [←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel,div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [Nat.add_comm 1 n,Function.iterate_succ_apply]

theorem invariant_integerOrbitLimit (T : X → X) (hT : Continuous T) (x : X) {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) (ν : ProbabilityMeasure X)
    (hν : Tendsto (fun j => integerOrbitProbability T x (u j)) atTop (𝓝 ν)) :
    MeasurePreserving T (ν : Measure X) ν := by
  refine ⟨hT.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  apply ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hT hν.mapClusterPt
  exact (tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder T (T x) f
    (f.isBounded_range.subset (Set.range_comp_subset_range ..))).comp ((tendsto_sub_atTop_nat 1).comp hu)

/-- A single strictly increasing subsequence works for every continuous
test, even when the original unbounded cutoff sequence is not monotone. -/
theorem integer_orbit_subsequence (T : X → X) (hT : Continuous T) (x : X) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) :
    ∃ (v : ℕ → ℕ) (ν : ProbabilityMeasure X), StrictMono v ∧ MeasurePreserving T (ν : Measure X) ν ∧
      Tendsto (fun j => integerOrbitProbability T x (u (v j))) atTop (𝓝 ν) ∧
      ∀ f : C(X,ℝ), Tendsto (fun j => integerMean (u (v j)) (fun n => f (T^[n] x))) atTop (𝓝 (∫ y, f y ∂(ν : Measure X))) := by
  let : TopologicalSpace.MetrizableSpace X := inferInstance
  obtain ⟨ν,v,hv,hν⟩ := CompactSpace.tendsto_subseq (fun j => integerOrbitProbability T x (u j))
  refine ⟨v,ν,hv,invariant_integerOrbitLimit T hT x (hu.comp hv.tendsto_atTop) ν hν,hν,fun f => ?_⟩
  let b := BoundedContinuousFunction.mkOfCompact f
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν b).congr'
  filter_upwards [(hu.comp hv.tendsto_atTop).eventually (eventually_gt_atTop 0)] with j hj
  exact integral_integerOrbitProbability T x hj f

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set TopologicalSpace
open scoped Topology BoundedContinuousFunction

noncomputable section

variable {B : Type*} [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

/-- An ergodic compact group rotation admits exactly one invariant
probability. In particular its orbit laws at every point are Haar. -/
theorem invariant_rotation_eq_haar (a : B) (ha : Ergodic (fun x => a*x) (compactHaarProbability B))
    (ν : ProbabilityMeasure B) (hν : MeasurePreserving (fun x => a*x) (ν : Measure B) ν) :
    (ν : Measure B) = compactHaarProbability B := by
  let : MulAction B (ProbabilityMeasure B) := probabilityPushAction
  let : ContinuousSMul B (ProbabilityMeasure B) := continuous_probabilityPushAction
  let S := MulAction.stabilizer B ν
  have hS : IsClosed (S : Set B) := isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have ham : a ∈ S := ProbabilityMeasure.toMeasure_injective hν.map_eq
  have hall (b : B) : b ∈ S := (closure_minimal (range_subset_iff.mpr (fun n : ℤ => S.zpow_mem ham n)) hS)
    ((DenseRange.zpow_of_ergodic_mul_left ha) b)
  have h := eq_haar_orbit_of_invariant (G := B) (ν : Measure B) (1:B)
    (ae_of_all _ fun x => ⟨x,mul_one x⟩) (fun b => congrArg ProbabilityMeasure.toMeasure (hall b))
  rw [show (fun g : B => g • (1:B)) = id from funext mul_one,Measure.map_id] at h
  exact h

theorem rotation_integer_mean_haar (a : B) (ha : Ergodic (fun x => a*x) (compactHaarProbability B)) (x : B)
    (f : C(B,ℝ)) :
    Tendsto (fun N => integerMean N (fun n => f ((fun y => a*y)^[n] x))) atTop (𝓝 (∫ y, f y ∂compactHaarProbability B)) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨v,ν,_,hν,_,ht⟩ := integer_orbit_subsequence (fun y : B => a*y) (continuous_const.mul continuous_id) x u hu
  exact ⟨v,(invariant_rotation_eq_haar a ha ν hν) ▸ ht f⟩

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PseudoMetrizableSpace Y]

/-- If the horizontal observations arise continuously from one rotating
base point, each weak orbit limit has exactly the corresponding Haar
marginal. The horizontal image need not be the entire product base. -/
theorem orbit_factor_haar_marginal (a : B) (ha : Ergodic (fun x => a*x) (compactHaarProbability B))
    (b : B) (β : C(B,Y)) (π : C(X,Y)) (z : ℕ → X) (hz : ∀ n, π (z n) = β ((fun y => a*y)^[n] b))
    (ν : ProbabilityMeasure X) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (ht : ∀ f : C(X,ℝ), Tendsto (fun j => integerMean (u j) (fun n => f (z n))) atTop (𝓝 (∫ x, f x ∂(ν : Measure X)))) :
    MeasurePreserving π (ν : Measure X) ((compactHaarProbability B).map β) := by
  refine ⟨π.continuous.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map π.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map β.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have h₁ := ht (f.toContinuousMap.comp π)
  have h₂ := (rotation_integer_mean_haar a ha b (f.toContinuousMap.comp β)).comp hu
  apply tendsto_nhds_unique h₁
  change Tendsto (fun j => integerMean (u j) (fun n => f (π (z n)))) atTop (𝓝 (∫ y, f (β y) ∂compactHaarProbability B))
  simp_rw [hz]
  exact h₂

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Topology

variable {G Q : Type*} [Group G] [Group Q] [TopologicalSpace G] [TopologicalSpace Q]
  [IsTopologicalGroup G] [IsTopologicalGroup Q] (p : G →* Q)

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
theorem time_generates_quotient_component_group (a : G) (hp : Continuous p) (hs : Surjective p)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) :
    Subgroup.closure (insert (p a) (connectedComponent (1:Q))) = ⊤ := by
  apply top_unique
  rw [←MonoidHom.range_eq_top.mpr hs,←Subgroup.map_top,←hg,MonoidHom.map_closure]
  apply Subgroup.closure_mono
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with rfl | hx
  · exact mem_insert _ _
  · right
    simpa only [map_one] using hp.mapsTo_connectedComponent (1:G) hx

variable (K : Subgroup G) (L : Subgroup Q) [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
  [MeasurableSpace (Q ⧸ L)] [BorelSpace (Q ⧸ L)]

omit [IsTopologicalGroup G] in
/-- Ergodicity of a fixed group translation pushes forward along the
natural map on homogeneous spaces. -/
theorem ergodic_push_coset (hp : Continuous p) (h : K ≤ L.comap p) (t : G) (μ : Measure (G ⧸ K))
    (hE : Ergodic (fun x : G ⧸ K => t • x) μ) :
    Ergodic (fun y : Q ⧸ L => p t • y) (μ.map (inducedCosetMap p K L h)) :=
  ergodic_ae_factor ⟨(continuous_inducedCosetMap p K L hp h).measurable,rfl⟩ hE
    (continuous_const_smul (p t)).measurable (ae_of_all _ (inducedCosetMap_smul p K L h t))

omit [IsTopologicalGroup Q] in
/-- Ergodicity reflects along the actual coset homeomorphism, for the
image of precisely the given law. -/
theorem ergodic_reflect_coset (hp : IsQuotientMap p) (h : K = L.comap p) (t : G) (μ : Measure (G ⧸ K))
    (hE : Ergodic (fun y : Q ⧸ L => p t • y) (μ.map (inducedCosetMap p K L h.le))) :
    Ergodic (fun x : G ⧸ K => t • x) μ := by
  let e := (homogeneousCosetHomeomorph p K L hp h).toMeasurableEquiv
  have hm : MeasurePreserving e μ (μ.map (inducedCosetMap p K L h.le)) := ⟨e.measurable,rfl⟩
  apply ergodic_ae_factor (hm.symm e) hE (continuous_const_smul t).measurable
  apply ae_of_all
  intro y
  apply e.injective
  change e (e.symm (p t • y)) = e (t • e.symm y)
  rw [e.apply_symm_apply]
  exact (congrArg (fun z => p t • z) (e.apply_symm_apply y).symm).trans (inducedCosetMap_smul p K L h.le t (e.symm y)).symm

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Topology TopologicalSpace Filter

noncomputable section

variable {G Q : Type*} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]

/-- Every closed subgroup containing both the time and the point stabilizer fills the group. -/
def TimeStabilizerGenerates (Λ : Subgroup G) (a : G) : Prop :=
  ∀ P : Subgroup G, IsClosed (P : Set G) → Λ ≤ P → a ∈ P → P = ⊤

theorem TimeStabilizerGenerates.map {Λ : Subgroup G} {a : G} (h : TimeStabilizerGenerates Λ a)
    (q : G →* Q) (hq : Continuous q) (hs : Surjective q) {Γ : Subgroup Q} (hΛ : Λ ≤ Γ.comap q) :
    TimeStabilizerGenerates Γ (q a) := by
  intro W hW hΓ ha
  have hpre := h (W.comap q) (hW.preimage hq) (hΛ.trans (Subgroup.comap_mono hΓ)) ha
  apply top_unique
  intro y _
  obtain ⟨g,rfl⟩ := hs y
  exact (show g ∈ W.comap q from hpre ▸ Subgroup.mem_top g)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]

omit [LocallyCompactSpace G] in
private theorem abelian_coset_time_law (Λ : Subgroup G)
    [IsClosed (Λ : Set G)] [CompactSpace (G ⧸ Λ)] [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)]
    (hn : (⊤ : Subgroup G).lowerCentralSeries 1 = ⊥) (a : G) (ht : TimeStabilizerGenerates Λ a) :
    ∃ μ : Measure (G ⧸ Λ), HomogeneousTimeLaw a⁻¹ μ := by
  have hc : (⊤ : Subgroup G) ≤ Subgroup.center G := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn
  let _ : CommGroup G := { (inferInstance : Group G) with
    mul_comm := fun g h => Subgroup.mem_center_iff.mp (hc (Subgroup.mem_top h)) g }
  let B := G ⧸ Λ
  let _ : MetricSpace B := TopologicalSpace.metrizableSpaceMetric _
  let q := QuotientGroup.mk' Λ
  let R := (Subgroup.zpowers (q a⁻¹)).topologicalClosure
  have ham : q a⁻¹ ∈ R := (Subgroup.zpowers _).le_topologicalClosure (Subgroup.mem_zpowers _)
  have hfull := ht (R.comap q) ((Subgroup.zpowers _).isClosed_topologicalClosure.preimage QuotientGroup.continuous_mk)
    (fun l hl => by change q l ∈ R; rw [show q l = 1 from (QuotientGroup.eq_one_iff l).mpr hl]; exact R.one_mem)
    (by change q a ∈ R; simpa only [map_inv,inv_inv] using R.inv_mem ham)
  have hR : R = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective Λ z
    exact (show g ∈ R.comap q from hfull ▸ Subgroup.mem_top g)
  have hd : DenseRange (fun k : ℤ => (q a⁻¹)^k) := by
    rw [DenseRange,dense_iff_closure_eq]
    change (R : Set B) = univ
    rw [hR,Subgroup.coe_top]
  have hact (g : G) : (fun x : B => g • x) = (fun x : B => q g*x) := by
    funext x
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  let μ := compactHaarProbability B
  have hE := ergodic_mul_left_of_denseRange_zpow hd μ
  refine ⟨μ,⟨inferInstance,fun g => ?_,?_,?_⟩⟩
  · rw [hact]
    exact measurePreserving_mul_left μ _
  · rwa [hact]
  · intro ν hν hT
    rw [hact] at hT
    exact invariant_rotation_eq_haar (q a⁻¹) hE ⟨ν,hν⟩ hT

/-- For a compact coset space of a nilpotent group, joint topological generation
by the time and stabilizer gives an actual uniquely ergodic homogeneous law.
The stabilizer is closed and cocompact and may be nondiscrete. -/
theorem nilpotent_time_law_of_dense_time_stabilizer (n : ℕ) (Λ : Subgroup G)
    [IsClosed (Λ : Set G)] [CompactSpace (G ⧸ Λ)] [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)]
    (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥) (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) (ht : TimeStabilizerGenerates Λ a) :
    ∃ μ : Measure (G ⧸ Λ), HomogeneousTimeLaw a⁻¹ μ := by
  induction n generalizing G with
  | zero => exact abelian_coset_time_law Λ hn a ht
  | succ n ih =>
    let D := (⊤ : Subgroup G).lowerCentralSeries (n+1)
    let C := D.topologicalClosure
    let : C.Normal := Subgroup.is_normal_topologicalClosure D
    let : IsClosed (C : Set G) := D.isClosed_topologicalClosure
    let Q := G ⧸ C
    let q := QuotientGroup.mk' C
    let S := closedCentralOvergroup Λ D
    let Γ := S.map q
    have hq : IsQuotientMap q := QuotientGroup.isQuotientMap_mk C
    have hC : C ≤ S := Subgroup.topologicalClosure_mono le_sup_left
    have he : S = Γ.comap q := by
      change S = (S.map q).comap q
      rw [Subgroup.comap_map_eq,QuotientGroup.ker_mk',sup_eq_left.mpr hC]
    have hΛ : Λ ≤ Γ.comap q := (le_sup_right.trans (D ⊔ Λ).le_topologicalClosure).trans he.le
    let : IsClosed (Γ : Set Q) := hq.isClosed_preimage.mp (show IsClosed ((Γ.comap q) : Set G) from
      he ▸ (D ⊔ Λ).isClosed_topologicalClosure)
    have hsur : Surjective (inducedCosetMap q Λ Γ hΛ) := by
      intro y
      obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨g,rfl⟩ := hq.surjective v
      exact ⟨QuotientGroup.mk g,rfl⟩
    let : CompactSpace (Q ⧸ Γ) := hsur.compactSpace (continuous_inducedCosetMap q Λ Γ hq.continuous hΛ)
    let : MeasurableSpace (Q ⧸ Γ) := borel _
    let : BorelSpace (Q ⧸ Γ) := ⟨rfl⟩
    have hl : (⊤ : Subgroup Q).lowerCentralSeries (n+1) = ⊥ := by
      have hmap : D.map q = (⊤ : Subgroup Q).lowerCentralSeries (n+1) := by
        change ((⊤ : Subgroup G).lowerCentralSeries (n+1)).map q = _
        rw [Subgroup.map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr hq.surjective]
      rw [←hmap,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
      exact D.le_topologicalClosure
    obtain ⟨η,hη⟩ := ih Γ hl (q a) (time_generates_quotient_component_group q a hq.continuous hq.surjective hg)
      (ht.map q hq.continuous hq.surjective hΛ)
    exact closed_central_coset_time_law q hq Λ Γ n hn he a hg η (by simpa only [map_inv] using hη)

section

variable {H X : Type*} [Group H] [MulAction H X] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul H X]

/-- All forward prefixes at each specified point converge to the actual homogeneous law. -/
theorem HomogeneousTimeLaw.prefixMean {t : H} {μ : Measure X} (h : HomogeneousTimeLaw t μ)
    (x : X) (f : C(X,ℝ)) :
    Tendsto (fun N => integerMean N (fun n => f ((fun y : X => t • y)^[n] x))) atTop (𝓝 (∫ y, f y ∂μ)) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨v,ν,_,ht,_,hf⟩ := integer_orbit_subsequence (fun y : X => t • y) (continuous_const_smul t) x u hu
  exact ⟨v,(h.unique (ν : Measure X) inferInstance ht) ▸ hf f⟩

end

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Topology MulAction TopologicalSpace

noncomputable section

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- No closed time-containing subgroup through this point has a strictly smaller compact orbit inside this orbit. -/
def MinimalCompactTimeOrbit (J : Subgroup G) (a : G) (x : X) : Prop :=
  ∀ K : Subgroup G, IsClosed (K : Set G) → a ∈ K → IsCompact (orbit K x) →
    orbit K x ⊆ orbit J x → orbit J x ⊆ orbit K x

theorem exists_minimal_compact_time_orbit (a : G) (x : X) (R : HomogeneousOrbitRelations G x)
    (h : ∃ J : Subgroup G, IsClosed (J : Set G) ∧ a ∈ J ∧ IsCompact (orbit J x)) :
    ∃ J : Subgroup G, IsClosed (J : Set G) ∧ a ∈ J ∧ IsCompact (orbit J x) ∧ MinimalCompactTimeOrbit J a x := by
  let A := {J : Subgroup G // IsCompact (orbit J x)}
  let C : Set A := {J | IsClosed (J.val : Set G) ∧ a ∈ J.val}
  obtain ⟨L,hL,ha,hc⟩ := h
  obtain ⟨J,hJ,hmin⟩ := R.wellFounded.has_min C ⟨⟨L,hc⟩,hL,ha⟩
  refine ⟨J.val,hJ.1,hJ.2,J.property,?_⟩
  intro K hK hak hk hle
  by_contra hback
  exact hmin ⟨K,hk⟩ ⟨hK,hak⟩ (lt_of_le_not_ge hle hback)

omit [TopologicalSpace G] [TopologicalSpace X] in
theorem nested_subgroup_orbit_image (J : Subgroup G) (K : Subgroup J) (x : X) :
    Subtype.val '' orbit K (⟨x,mem_orbit_self x⟩ : orbit J x) = orbit (K.map J.subtype) x := by
  ext z
  constructor
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨⟨k.val.val,⟨k.val,k.property,rfl⟩⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨k,hk,he⟩ := g.property
    refine ⟨(⟨k,hk⟩ : K) • (⟨x,mem_orbit_self x⟩ : orbit J x),⟨⟨k,hk⟩,rfl⟩,?_⟩
    exact congrArg (fun t : G => t • x) he

omit [TopologicalSpace G] [TopologicalSpace X] in
theorem nested_subgroup_orbit_subset (J : Subgroup G) (K : Subgroup J) (x : X) :
    orbit (K.map J.subtype) x ⊆ orbit J x := by
  rw [←nested_subgroup_orbit_image]
  exact fun _ ⟨z,_,he⟩ => he ▸ z.property

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space X] [ContinuousSMul G X]

/-- In a minimal compact orbit the stabilizer and the specified time jointly generate
the entire acting subgroup topologically. -/
theorem timeStabilizerGenerates_of_minimal_orbit (J : Subgroup G) (hJ : IsClosed (J : Set G))
    (a : G) (ha : a ∈ J) (x : X) (hc : IsCompact (orbit J x)) (hm : MinimalCompactTimeOrbit J a x) :
    TimeStabilizerGenerates (stabilizer J x) (⟨a,ha⟩ : J) := by
  let _ : LocallyCompactSpace J := hJ.locallyCompactSpace
  let _ : SecondCountableTopology J := Subtype.secondCountableTopology (J : Set G)
  let O := orbit J x
  let : CompactSpace O := isCompact_iff_compactSpace.mp hc
  let _ : ContinuousSMul J O := ⟨((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let y : O := ⟨x,mem_orbit_self x⟩
  intro K hK hs hat
  have hcK := isClosed_subgroup_orbit_of_stabilizer_le K hK y (fun g hg =>
    hs (show g • x = x from congrArg Subtype.val (show g • y = y from hg)))
  let I := K.map J.subtype
  have hi : IsClosed (I : Set G) := hJ.isClosedEmbedding_subtypeVal.isClosedMap _ hK
  have hci : IsCompact (orbit I x) := nested_subgroup_orbit_image J K x ▸ hcK.isCompact.image continuous_subtype_val
  have he := hm I hi ⟨⟨a,ha⟩,hat,rfl⟩ hci (nested_subgroup_orbit_subset J K x)
  apply top_unique
  intro g _
  obtain ⟨i,hi'⟩ := he (show g.val • x ∈ orbit J x from ⟨g,rfl⟩)
  obtain ⟨k,hk,hki⟩ := i.property
  have h : k • x = g • x := (congrArg (fun t : G => t • x) hki).trans hi'
  have hl : k⁻¹*g ∈ stabilizer J x := by
    change (k⁻¹*g) • x = x
    rw [mul_smul,←h,inv_smul_smul]
  exact (mul_inv_cancel_left k g) ▸ K.mul_mem hk (hs hl)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Topology MulAction
open scoped Pointwise

noncomputable section

/-- The local topology of every actual compact homogeneous subspace
through the specified point of a finite central tower. -/
def HasLocallyConnectedCompactOrbits (G : Type) [Group G] {X : Type} [TopologicalSpace X] [MulAction G X] (x : X) : Prop :=
  ∀ J : Subgroup G, IsCompact (orbit J x) → LocallyConnectedSpace (orbit J x)

variable {G X Y U d : Type} [Group G] [TopologicalSpace X] [MulAction G X]

theorem locallyConnected_compact_orbits_point [Subsingleton X] (x : X) : HasLocallyConnectedCompactOrbits G x :=
  fun _ _ => inferInstance

variable [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [T2Space X] [FirstCountableTopology X]
  [CommGroup U] [MetricSpace U] [CompactSpace U] [IsTopologicalGroup U] [MulAction U X] [ContinuousSMul U X]
  [SMulCommClass G U X] [Fintype d]

/-- Restrict a central torus layer to an arbitrary compact homogeneous
suborbit. Its fiber group is the closed subgroup returning to that
suborbit, identified before one takes any identity components. -/
theorem locallyConnected_compact_orbits_extend (i : U →* (d → Circle)) (hi : Continuous i) (hinj : Injective i)
    (p : X → Y) (hp : Continuous p) (hpg : ∀ (g : G) (z : X), p (g • z) = g • p z)
    (hf : ∀ z w : X, p z = p w ↔ ∃ u : U, u • z = w) (hfree : ∀ z : X, Injective (fun u : U => u • z))
    (x : X) (hb : HasLocallyConnectedCompactOrbits G (p x)) : HasLocallyConnectedCompactOrbits G x := by
  intro J hJ
  let D := orbit J x
  let V := orbit J (p x)
  have hproj : p '' D = V := by
    ext y
    constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨g,(hpg g.val x).symm⟩
    · rintro ⟨g,rfl⟩
      exact ⟨g • x,⟨g,rfl⟩,hpg g.val x⟩
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hJ
  have hV : IsCompact V := hproj ▸ (show IsCompact (p '' D) from hJ.image hp)
  let _ : LocallyConnectedSpace V := hb J hV
  let S := stabilizer U D
  have hS : IsClosed (S : Set U) := by
    have he : (S : Set U) = (fun u : U => u • x) ⁻¹' D := Set.ext (fun z => mem_vertical_orbit_stabilizer z x)
    exact he ▸ hJ.isClosed.preimage (continuous_id.smul continuous_const)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let _ : MeasurableSpace S := borel _
  let _ : BorelSpace S := ⟨rfl⟩
  let _ : MulAction S D := {
    smul u z := ⟨u.val • z.val,(mem_stabilizer_iff.mp u.property).subset (smul_mem_smul_set z.property)⟩
    one_smul z := Subtype.ext (one_smul U z.val)
    mul_smul u v z := Subtype.ext (mul_smul u.val v.val z.val) }
  let _ : ContinuousSMul S D := ⟨((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let q (z : D) : V := ⟨p z.val,hproj ▸ mem_image_of_mem p z.property⟩
  have hq : Continuous q := (hp.comp continuous_subtype_val).subtype_mk _
  have hsur : Surjective q := by
    intro y
    obtain ⟨z,hz,he⟩ := (show y.val ∈ p '' D from hproj.symm ▸ y.property)
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  apply locallyConnected_principal_torus_extension (i.comp S.subtype) (hi.comp continuous_subtype_val)
    (hinj.comp Subtype.val_injective) q hq hsur
  · intro z w
    constructor
    · intro he
      obtain ⟨u,hu⟩ := (hf z.val w.val).mp (congrArg Subtype.val he)
      have hh : u • z.val ∈ D := hu.symm ▸ w.property
      have h : u ∈ S := mem_stabilizer_iff.mpr (homogeneous_vertical_translate_eq_of_inter (J := J) u x
        (smul_mem_smul_set z.property) hh)
      exact ⟨⟨u,h⟩,Subtype.ext hu⟩
    · rintro ⟨u,hu⟩
      exact Subtype.ext ((hf _ _).mpr ⟨u.val,congrArg Subtype.val hu⟩)
  · intro z u v he
    exact Subtype.ext (hfree z.val (congrArg Subtype.val he))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- A normal subgroup containing the pairwise commutators of an
algebraic generating set contains the entire derived group. -/
theorem commutator_le_of_generators (E : Set G) (hE : Subgroup.closure E = ⊤)
    (N : Subgroup G) [N.Normal] (hN : ∀ x ∈ E, ∀ y ∈ E, ⁅x,y⁆ ∈ N) : commutator G ≤ N := by
  let π := QuotientGroup.mk' N
  let L := Subgroup.closure (π '' E)
  have him (x : G) : π x ∈ L := by
    have hle : Subgroup.closure E ≤ L.comap π := (Subgroup.closure_le _).mpr
      (fun a ha => Subgroup.subset_closure (mem_image_of_mem π ha))
    exact hle (hE ▸ Subgroup.mem_top x)
  have hcomm : (π '' E).Pairwise Commute := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _
    rw [←commutatorElement_eq_one_iff_commute,←map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hN x hx y hy)
  let : IsMulCommutative L := Subgroup.isMulCommutative_closure hcomm
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply (QuotientGroup.eq_one_iff _).mp
  change π ⁅x,y⁆ = 1
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact congrArg Subtype.val (mul_comm' (⟨π x,him x⟩ : L) (⟨π y,him y⟩ : L))

/-- The identity component together with time gives a generating set
for the corresponding subgroup, considered as a group in its own right. -/
theorem component_time_generators (C : Subgroup G) (τ : G) :
    let K := C ⊔ Subgroup.zpowers τ
    let t : K := ⟨τ,(show Subgroup.zpowers τ ≤ K from le_sup_right) (Subgroup.mem_zpowers τ)⟩
    let i : C →* K := Subgroup.inclusion (show C ≤ K from le_sup_left)
    Subgroup.closure (range i ∪ {t}) = ⊤ := by
  intro K t i
  let L := Subgroup.closure (range i ∪ {t})
  have hL : K ≤ L.map K.subtype := by
    apply sup_le
    · intro x hx
      exact ⟨i ⟨x,hx⟩,Subgroup.subset_closure (Or.inl (mem_range_self _)),rfl⟩
    · apply (Subgroup.zpowers_le).mpr
      exact ⟨t,Subgroup.subset_closure (Or.inr rfl),rfl⟩
  apply top_unique
  intro x _
  obtain ⟨k,hk,he⟩ := hL x.property
  exact (show k = x from Subtype.ext he) ▸ hk

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Working inside the reduced group preserves generation by its own
identity component and the same single time element. -/
theorem component_time_inherits_generation (a : G) :
    let C := Subgroup.connectedComponentOfOne G
    let M := C ⊔ Subgroup.zpowers a
    let t : M := ⟨a,(show Subgroup.zpowers a ≤ M from le_sup_right) (Subgroup.mem_zpowers _)⟩
    Subgroup.closure (insert t (connectedComponent (1:M))) = ⊤ := by
  intro C M t
  let i := Subgroup.inclusion (show C ≤ M from le_sup_left)
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let _ : ConnectedSpace C := isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := (1:G)))
  have hmem (x : C) : i x ∈ connectedComponent (1:M) :=
    (isPreconnected_range hi).subset_connectedComponent ⟨1,map_one i⟩ (mem_range_self x)
  apply top_unique
  rw [←component_time_generators C a]
  apply Subgroup.closure_mono
  rintro _ (⟨x,rfl⟩|rfl)
  · exact mem_insert_of_mem _ (hmem x)
  · exact mem_insert _ _

/-- In a group generated by its component and the given time, a proper
subgroup containing time cannot be open. -/
theorem not_open_of_proper_time_subgroup (a : G) (hgen : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (P : Subgroup G) (ha : a ∈ P) (hproper : P ≠ ⊤) : ¬IsOpen (P : Set G) := by
  intro h
  have hC : connectedComponent (1:G) ⊆ P := (show IsClopen (P : Set G) from
    ⟨P.isClosed_of_isOpen h,h⟩).connectedComponent_subset P.one_mem
  apply hproper
  apply top_unique
  rw [←hgen]
  exact (Subgroup.closure_le P).mpr (insert_subset ha hC)

variable {B : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]

/-- A proper closed cyclic horizontal orbit forces an actual non-open
inverse image in the current group. -/
theorem proper_horizontal_reduction_not_open (p : G →* B) (hs : Surjective p) (a : G)
    (hgen : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (hr : (Subgroup.zpowers (p a)).topologicalClosure ≠ ⊤) : ¬IsOpen (horizontalOrbitGroup p a : Set G) := by
  apply not_open_of_proper_time_subgroup a hgen _ (time_mem_horizontalOrbitGroup p a)
  intro h
  apply hr
  apply top_unique
  intro b _
  obtain ⟨x,rfl⟩ := hs b
  exact (show x ∈ horizontalOrbitGroup p a from h ▸ Subgroup.mem_top x)

end

end OddLogChowla

end
