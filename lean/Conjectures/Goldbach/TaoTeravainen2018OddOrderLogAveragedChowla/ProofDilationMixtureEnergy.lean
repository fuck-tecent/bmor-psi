import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactLatticeProjection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofOpenOrbitReduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofJointL2Representative
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRestrictedPairCosetOrbits
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeanApproximation
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTripleModels
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

section

namespace OddLogChowla

open MeasureTheory Set Function Topology
open scoped IsMulCommutative

noncomputable section

variable {G U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [CommGroup U] [MetricSpace U] [CompactSpace U] [IsTopologicalGroup U]
  [PreconnectedSpace U]

/-- Passage to the genuine horizontal rotation in a closed coset space
discharges the horizontal-image and ergodicity hypotheses for every mode. -/
theorem coset_terminal_nontrivial_mode (Λ : Subgroup G) [IsClosed (Λ : Set G)] [CompactSpace (G ⧸ Λ)]
    [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)] [MulAction U (G ⧸ Λ)] [ContinuousSMul U (G ⧸ Λ)]
    (a : G) (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) (ht : TimeStabilizerGenerates Λ a)
    (hpair : HasHomogeneousPoweredLaws a (QuotientGroup.mk (1:G) : G ⧸ Λ))
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (θ : (⊤ : Subgroup G).lowerCentralSeries n →* U) (hθ : Continuous θ) (hd : DenseRange θ)
    (hΛ : ∀ d : (⊤ : Subgroup G).lowerCentralSeries n, d.val ∈ Λ → θ d = 1)
    (hasm : ∀ (d : (⊤ : Subgroup G).lowerCentralSeries n) (y : G ⧸ Λ), θ d • y = d.val⁻¹ • y)
    (F : C(G ⧸ Λ,ℂ)) (χ : ContinuousMonoidHom U Circle) (hχ : χ ≠ 1)
    (hF : ∀ u y, F (u • y) = (χ u : ℂ)*F y) :
    IntegerDilationCancellation (fun k : ℕ => (F (a^k • (QuotientGroup.mk (1:G) : G ⧸ Λ))).re) := by
  let P := horizontalStabilizerClosure Λ
  have hP : commutator G ≤ P := le_sup_left.trans (commutator G ⊔ Λ).le_topologicalClosure
  have hL : Λ ≤ P := le_sup_right.trans (commutator G ⊔ Λ).le_topologicalClosure
  let : P.Normal := Subgroup.Normal.of_commutator_le G hP
  let : IsClosed (P : Set G) := (commutator G ⊔ Λ).isClosed_topologicalClosure
  let : IsMulCommutative (G ⧸ P) := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hP
  let : CommGroup (G ⧸ P) := inferInstance
  let : CompactSpace (G ⧸ P) := compact_cosets_of_larger_subgroup hL
  let : MetricSpace (G ⧸ P) := TopologicalSpace.metrizableSpaceMetric _
  let : MeasurableSpace (G ⧸ P) := borel _
  let : BorelSpace (G ⧸ P) := ⟨rfl⟩
  let b := QuotientGroup.mk' P
  let π : C(G ⧸ Λ,G ⧸ P) := ⟨Subgroup.quotientMapOfLE hL,(QuotientGroup.isQuotientMap_mk Λ).continuous_iff.mpr
    (QuotientGroup.continuous_mk : Continuous b)⟩
  have hker : b.ker = P := QuotientGroup.ker_mk' P
  apply hpair.nontrivial_mode Λ b QuotientGroup.continuous_mk hker π _
    (ht.ergodic_horizontal b QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective P) (hL.trans hker.ge))
    hg n hn θ hθ hd hΛ hasm F χ hχ hF
  intro g
  change b (g*1) = b g*b 1
  exact map_mul b _ _

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Topology TopologicalSpace

noncomputable section

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- Descend frequency zero through the genuine closed terminal fiber and
cancel every other character using the weighted pair laws at this start. -/
theorem closed_central_coset_cancellation (q : G →* Q) (hq : IsQuotientMap q) (Λ : Subgroup G) (Γ : Subgroup Q)
    [IsClosed (Λ : Set G)] [CompactSpace (G ⧸ Λ)] [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)]
    [IsClosed (Γ : Set Q)] [CompactSpace (Q ⧸ Γ)]
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+2) = ⊥)
    (he : closedCentralOvergroup Λ ((⊤ : Subgroup G).lowerCentralSeries (n+1)) = Γ.comap q)
    (a : G) (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) (ht : TimeStabilizerGenerates Λ a)
    (hpairs : HasHomogeneousPoweredLaws a (QuotientGroup.mk (1:G) : G ⧸ Λ))
    (hbase : ∀ H : C(Q ⧸ Γ,ℂ), IntegerDilationCancellation
      (fun k : ℕ => (H ((q a)^k • (QuotientGroup.mk (1:Q) : Q ⧸ Γ))).re))
    (F : C(G ⧸ Λ,ℂ)) : IntegerDilationCancellation
      (fun k : ℕ => (F (a^k • (QuotientGroup.mk (1:G) : G ⧸ Λ))).re) := by
  let D := (⊤ : Subgroup G).lowerCentralSeries (n+1)
  have hD : D ≤ Subgroup.center G := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn
  let S := closedCentralOvergroup Λ D
  have hΛ : Λ ≤ S := le_sup_right.trans (D ⊔ Λ).le_topologicalClosure
  let : (Λ.subgroupOf S).Normal := stabilizer_normal_in_closedCentralOvergroup Λ D inferInstance hD
  have hS := (Subgroup.normal_subgroupOf_iff_le_normalizer hΛ).mp (inferInstance : (Λ.subgroupOf S).Normal)
  let U := S ⧸ Λ.subgroupOf S
  let _ : CommGroup U := closedCentralFiberCommGroup Λ D inferInstance hD
  let _ : CompactSpace U := compact_closedCentralFiber Λ D
  let _ : IsClosed ((Λ.subgroupOf S) : Set S) := (show IsClosed (Λ : Set G) from inferInstance).preimage continuous_subtype_val
  let _ : SecondCountableTopology S := Subtype.secondCountableTopology (S : Set G)
  let _ : SecondCountableTopology U := QuotientGroup.instSecondCountableTopology _
  let _ : T2Space U := QuotientGroup.instT2Space
  let _ : MetricSpace U := TopologicalSpace.metrizableSpaceMetric _
  let _ : MetricSpace (G ⧸ Λ) := TopologicalSpace.metrizableSpaceMetric _
  let _ : MulAction U (G ⧸ Λ) := normalizerCosetFiberAction Λ S hS
  let _ : ContinuousSMul U (G ⧸ Λ) := continuous_normalizerCosetFiberAction Λ S hS
  let θ := closedCentralFiberHom Λ D
  have hθ : Continuous θ := QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _)
  have hd := denseRange_closedCentralFiberHom Λ D hD
  let : ConnectedSpace D := connected_lowerCentral_of_component_and_time a hg n
  let : PreconnectedSpace U := hd.preconnectedSpace hθ
  let p : C(G ⧸ Λ,Q ⧸ Γ) := ⟨inducedCosetMap q Λ Γ (hΛ.trans he.le),
    continuous_inducedCosetMap q Λ Γ hq.continuous _⟩
  have hsur : Surjective p := by
    intro z
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨g,rfl⟩ := hq.surjective v
    exact ⟨QuotientGroup.mk g,rfl⟩
  let x := (QuotientGroup.mk (1:G) : G ⧸ Λ)
  apply integer_cancellation_of_compact_action_modes U _ (fun k : ℕ => a^k • x) _ F
  rintro B ⟨χ,hχ⟩
  by_cases hh : χ = 1
  · subst χ
    let v := inducedCosetMap q S Γ he.le
    let b := Subgroup.quotientMapOfLE hΛ
    have hb (y : G ⧸ Λ) : v (b y) = p y := by
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
      rfl
    have hc : FactorsThrough B p := by
      intro y z hy
      have hs : b y = b z := (inducedCosetMap_bijective q S Γ hq.surjective he).injective
        ((hb y).trans (hy.trans (hb z).symm))
      obtain ⟨u,rfl⟩ := (normalizerCosetFiberAction_fiber Λ S hS hΛ y z).mp hs
      have hBy := hχ u y
      change B (u • y) = (1:ℂ)*B y at hBy
      simpa only [one_mul] using hBy.symm
    have hquot : IsQuotientMap p := .of_surjective_continuous hsur p.continuous
    let H := hquot.lift B hc
    have hH (y) : H (p y) = B y := ContinuousMap.congr_fun (hquot.lift_comp B hc) y
    have hx : p x = (QuotientGroup.mk (1:Q) : Q ⧸ Γ) := congrArg QuotientGroup.mk q.map_one
    have ht' (k : ℕ) : p (a^k • x) = (q a)^k • (QuotientGroup.mk (1:Q) : Q ⧸ Γ) := by
      rw [show p (a^k • x) = q (a^k) • p x from inducedCosetMap_smul q Λ Γ (hΛ.trans he.le) (a^k) x,map_pow,hx]
    simpa only [←ht',hH] using hbase H
  · apply coset_terminal_nontrivial_mode Λ a hg ht hpairs (n+1) hn θ hθ hd _ _ B χ hh hχ
    · intro d hd'
      exact (QuotientGroup.eq_one_iff _).mpr hd'
    · intro d y
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
      change (QuotientGroup.mk (g*d.val⁻¹) : G ⧸ Λ) = QuotientGroup.mk (d.val⁻¹*g)
      exact congrArg QuotientGroup.mk (Subgroup.mem_center_iff.mp (hD (D.inv_mem d.property)) g)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Finset Submodule

noncomputable section

variable {B : Type*} [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B]

/-- Uniform character approximation along an orbit with its actual
initial point and multiplier. -/
theorem rotation_circle_approximation (b a : B) (F : C(B,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (ContinuousMonoidHom B Circle)) (c : ContinuousMonoidHom B Circle → ℂ),
      ∀ n : ℕ, |(F (b*a^n)).re - (∑ χ ∈ I, circlePhase (χ a) (c χ)) n| ≤ ε := by
  classical
  let A := span ℂ (range (complexCharacter (G := B)))
  have hF : F ∈ closure (A : Set C(B,ℂ)) := by
    change F ∈ (span ℂ (range (complexCharacter (G := B)))).topologicalClosure
    rw [continuous_character_span_dense]
    exact Submodule.mem_top
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hF ε hε
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  let c (χ : ContinuousMonoidHom B Circle) := w χ*(χ b : ℂ)
  let f (χ : ContinuousMonoidHom B Circle) := circlePhase (χ a) (c χ)
  refine ⟨w.support,c,?_⟩
  have hval (n : ℕ) : (∑ χ ∈ w.support, f χ) n = (g (b*a^n)).re := by
    rw [←hw]
    simp only [Finset.sum_apply,Finsupp.sum,ContinuousMap.sum_apply,
      ContinuousMap.smul_apply,smul_eq_mul,Complex.re_sum]
    apply sum_congr rfl
    intro χ _
    change ((w χ*(χ b : ℂ))*(χ a : ℂ)^n).re = (w χ*(χ (b*a^n) : ℂ)).re
    rw [map_mul,map_pow,Circle.coe_mul,Circle.coe_pow,mul_assoc]
  intro n
  change |(F (b*a^n)).re - (∑ χ ∈ w.support, f χ) n| ≤ ε
  rw [hval,←Complex.sub_re]
  rw [dist_eq_norm] at hd
  exact (Complex.abs_re_le_norm _).trans (((F-g).norm_coe_le_norm (b*a^n)).trans hd.le)

/-- Continuous observations of compact abelian rotations have integer
dilation cancellation at every point, including torsion rotations. -/
theorem rotation_integer_cancellation (b a : B) (F : C(B,ℂ)) :
    IntegerDilationCancellation (fun n : ℕ => (F (b*a^n)).re) := by
  apply integer_cancellation_of_uniform_approx
  intro ε hε
  obtain ⟨I,c,h⟩ := rotation_circle_approximation b a F hε
  exact ⟨_,finite_sum_integer_cancellation I _ (fun χ _ => circlePhase_integer_cancellation (χ a) (c χ)),h⟩

/-- Every point on a compact abelian rotation admits an ordinary mean
for each continuous observation, including along a fixed dilation. -/
theorem rotation_has_integer_mean (b a : B) (F : C(B,ℂ)) :
    HasIntegerMean (fun n : ℕ => (F (b*a^n)).re) := by
  apply hasIntegerMean_of_uniform_approx
  intro ε hε
  obtain ⟨I,c,h⟩ := rotation_circle_approximation b a F hε
  exact ⟨_,hasIntegerMean_sum I _ (fun χ _ => exists_circlePhase_mean (χ a) (c χ)),h⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Filter Set Function MeasureTheory Topology

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

/-- All-order dilation cancellation on a compact nilpotent coset orbit from
the actual homogeneous laws of its powered pairs. No discreteness of the
point stabilizer is required during descent. -/
theorem nilpotent_coset_dilation_cancellation (n : ℕ) (Λ : Subgroup G) [IsClosed (Λ : Set G)]
    [CompactSpace (G ⧸ Λ)] [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)]
    (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥) (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) (ht : TimeStabilizerGenerates Λ a)
    (hl : HasHomogeneousPoweredLaws a (QuotientGroup.mk (1:G) : G ⧸ Λ))
    (F : C(G ⧸ Λ,ℂ)) : IntegerDilationCancellation
      (fun k : ℕ => (F (a^k • (QuotientGroup.mk (1:G) : G ⧸ Λ))).re) := by
  induction n generalizing G with
  | zero =>
    have hc : (⊤ : Subgroup G) ≤ Subgroup.center G := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn
    let _ : CommGroup G := { (inferInstance : Group G) with
      mul_comm := fun g h => Subgroup.mem_center_iff.mp (hc (Subgroup.mem_top h)) g }
    let _ : MetricSpace (G ⧸ Λ) := TopologicalSpace.metrizableSpaceMetric _
    let q := QuotientGroup.mk' Λ
    have he (k : ℕ) : a^k • (QuotientGroup.mk (1:G) : G ⧸ Λ) = 1*(q a)^k := by
      change q (a^k*1) = 1*(q a)^k
      rw [mul_one,map_pow,one_mul]
    simpa only [he] using rotation_integer_cancellation (1:G ⧸ Λ) (q a) F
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
    let π : C(G ⧸ Λ,Q ⧸ Γ) := ⟨inducedCosetMap q Λ Γ hΛ,continuous_inducedCosetMap q Λ Γ hq.continuous hΛ⟩
    have hsur : Surjective π := by
      intro y
      obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨g,rfl⟩ := hq.surjective v
      exact ⟨QuotientGroup.mk g,rfl⟩
    let : CompactSpace (Q ⧸ Γ) := hsur.compactSpace π.continuous
    let : MeasurableSpace (Q ⧸ Γ) := borel _
    let : BorelSpace (Q ⧸ Γ) := ⟨rfl⟩
    have hnil : (⊤ : Subgroup Q).lowerCentralSeries (n+1) = ⊥ := by
      have hmap : D.map q = (⊤ : Subgroup Q).lowerCentralSeries (n+1) := by
        change ((⊤ : Subgroup G).lowerCentralSeries (n+1)).map q = _
        rw [Subgroup.map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr hq.surjective]
      rw [←hmap,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
      exact D.le_topologicalClosure
    have hx : π (QuotientGroup.mk (1:G)) = (QuotientGroup.mk (1:Q) : Q ⧸ Γ) := congrArg QuotientGroup.mk q.map_one
    have hpair := hl.factor q hq.continuous π (inducedCosetMap_smul q Λ Γ hΛ)
    rw [hx] at hpair
    exact closed_central_coset_cancellation q hq Λ Γ n hn he a hg ht hl
      (ih Γ hnil (q a) (time_generates_quotient_component_group q a hq.continuous hq.surjective hg)
        (ht.map q hq.continuous hq.surjective hΛ) hpair) F

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter MeasureTheory Topology MulAction TopologicalSpace

noncomputable section

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

local instance : MulAction (G × G) (X × X) := independentPairAction G X

/-- Every continuous observation cancels along all dilations at the prescribed
point of a finite central tower's compact homogeneous orbit, even if time
on the ambient homogeneous space fails to be ergodic. -/
theorem homogeneous_orbit_dilation_cancellation (a : G) (x : X) [DiscreteTopology (stabilizer G x)]
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (R : HomogeneousOrbitRelations G x) (hO : HasLocallyConnectedCompactOrbits G x)
    (R₂ : HomogeneousOrbitRelations (G × G) (x,x)) (hO₂ : HasLocallyConnectedCompactOrbits (G × G) (x,x))
    (hc : ∃ J : Subgroup G, IsClosed (J : Set G) ∧ a ∈ J ∧ IsCompact (orbit J x))
    (F : C(X,ℂ)) : IntegerDilationCancellation (fun k : ℕ => (F (a^k • x)).re) := by
  obtain ⟨J,ha,hJ,hcx,hgen,hT⟩ := exists_generated_minimal_time_orbit a x R hO hc
  let t : J := ⟨a,ha⟩
  let Λ := stabilizer J x
  let Z := J ⧸ Λ
  let _ : LocallyCompactSpace J := hJ.locallyCompactSpace
  let _ : SecondCountableTopology J := Subtype.secondCountableTopology (J : Set G)
  let _ : IsClosed (Λ : Set J) := isClosed_eq (continuous_subtype_val.smul continuous_const) continuous_const
  let _ : CompactSpace (orbit J x) := isCompact_iff_compactSpace.mp hcx
  let e := compactOrbitCosetHomeomorph (G := J) x hcx
  let _ : CompactSpace Z := e.symm.compactSpace
  let _ : MeasurableSpace Z := borel _
  let _ : BorelSpace Z := ⟨rfl⟩
  have hjn : (⊤ : Subgroup J).lowerCentralSeries (n+1) = ⊥ := by
    apply le_bot_iff.mp
    intro g hg
    apply Subtype.ext
    change g.val = (1:G)
    have hmem : g.val ∈ J.lowerCentralSeries (n+1) := by
      rw [←J.top_subtype_lowerCentralSeries]
      exact ⟨g,hg,rfl⟩
    have hh := (Subgroup.lowerCentralSeries_mono (n+1) (le_top : J ≤ ⊤)) hmem
    simpa only [hn,Subgroup.mem_bot] using hh
  have hl := powered_laws_on_restricted_cosets J hJ x hcx n hjn t R₂ hO₂
  let z := (QuotientGroup.mk (1:J) : Z)
  let f : C(Z,X) := ⟨fun v => (e v).val,continuous_subtype_val.comp e.continuous⟩
  have he (g : J) : f (g • z) = g.val • x := (ofQuotientStabilizer_smul J x g z).trans
    (congrArg (fun y : X => g.val • y) (one_smul J x))
  have hp (k : ℕ) : f (t^k • z) = a^k • x := (he (t^k)).trans (by rw [Subgroup.coe_pow])
  have hh := nilpotent_coset_dilation_cancellation n Λ hjn t hgen hT hl (F.comp f)
  change IntegerDilationCancellation (fun k : ℕ => (F (f (t^k • z))).re) at hh
  simpa only [hp] using hh

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Topology MulAction

noncomputable section

/-- The coordinatewise action of independent group elements in a finite product. -/
abbrev independentPowerAction (ι G X : Type*) [Group G] [MulAction G X] :
    MulAction (ι → G) (ι → X) where
  smul g x i := g i • x i
  one_smul x := funext fun i => one_smul G (x i)
  mul_smul g h x := funext fun i => mul_smul (g i) (h i) (x i)

theorem continuous_independentPowerAction (ι G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] :
    letI := independentPowerAction ι G X
    ContinuousSMul (ι → G) (ι → X) := by
  let _ := independentPowerAction ι G X
  exact ⟨continuous_pi fun i => ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)⟩

variable (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]

/-- The compact suborbit geometry of all finite Cartesian powers. -/
structure FinitePowerOrbitGeometry where
  relations (ι : Type) [Fintype ι] (x : ι → X) :
    letI := independentPowerAction ι G X
    HomogeneousOrbitRelations (ι → G) x
  locallyConnected (ι : Type) [Fintype ι] (x : ι → X) :
    letI := independentPowerAction ι G X
    HasLocallyConnectedCompactOrbits (ι → G) x

/-- All finite powers of a point have trivial compact suborbit geometry. -/
def FinitePowerOrbitGeometry.point [Subsingleton X] : FinitePowerOrbitGeometry G X where
  relations ι _ x := by let _ := independentPowerAction ι G X; exact HomogeneousOrbitRelations.point x
  locallyConnected ι _ x := by let _ := independentPowerAction ι G X; exact locallyConnected_compact_orbits_point x

variable {G X} {H Y U d : Type} [Group H] [TopologicalSpace Y] [T2Space Y] [MulAction H Y]
  [T2Space X] [FirstCountableTopology X] [CommGroup U] [MetricSpace U] [CompactSpace U]
  [IsTopologicalGroup U] [MulAction U X] [ContinuousSMul U X] [SMulCommClass G U X] [Fintype d]

/-- Adjoining a free central compact group embedded in a finite torus
retains the geometry simultaneously on each finite Cartesian power. -/
def FinitePowerOrbitGeometry.extend (r : G →* H) (p : X → Y) (hp : Continuous p)
    (he : ∀ g x, p (g • x) = r g • p x) (i : U →* (d → Circle)) (hi : Continuous i) (hinj : Injective i)
    (hf : ∀ x y, p x = p y ↔ ∃ u : U, u • x = y) (hfree : ∀ x : X, Injective (fun u : U => u • x))
    (B : FinitePowerOrbitGeometry H Y) : FinitePowerOrbitGeometry G X := by
  classical
  have hboth (ι : Type) [Fintype ι] (x : ι → X) :
      letI := independentPowerAction ι G X
      Nonempty (HomogeneousOrbitRelations (ι → G) x) ∧ HasLocallyConnectedCompactOrbits (ι → G) x := by
    let _ := independentPowerAction ι G X
    let _ := independentPowerAction ι H Y
    let _ := independentPowerAction ι U X
    let _ := continuous_independentPowerAction ι U X
    let _ : SMulCommClass (ι → G) (ι → U) (ι → X) := ⟨fun g u x => funext fun j => smul_comm (g j) (u j) (x j)⟩
    let R : (ι → G) →* (ι → H) := MonoidHom.pi (fun j => r.comp (Pi.evalMonoidHom _ j))
    let _ : MulAction (ι → G) (ι → Y) := MulAction.compHom _ R
    let P (z : ι → X) (j : ι) := p (z j)
    have hP : Continuous P := continuous_pi fun j => hp.comp (continuous_apply j)
    have hE (g : ι → G) (z : ι → X) : P (g • z) = g • P z := funext fun j => he (g j) (z j)
    have hF (z w : ι → X) : P z = P w ↔ ∃ u : ι → U, u • z = w := by
      constructor
      · intro h
        choose u hu using fun j => (hf (z j) (w j)).mp (congrFun h j)
        exact ⟨u,funext hu⟩
      · rintro ⟨u,rfl⟩
        exact funext fun j => (hf _ _).mpr ⟨u j,rfl⟩
    have hI (z : ι → X) : Injective (fun u : ι → U => u • z) :=
      fun u v h => funext fun j => hfree (z j) (congrFun h j)
    let I : (ι → U) →* ((ι × d) → Circle) := MonoidHom.pi (fun a =>
      (Pi.evalMonoidHom _ a.2).comp (i.comp (Pi.evalMonoidHom _ a.1)))
    have hIc : Continuous I := continuous_pi fun a => (continuous_apply a.2).comp (hi.comp (continuous_apply a.1))
    have hIi : Injective I := fun u v h => funext fun j => hinj (funext fun k => congrFun h (j,k))
    let base := HomogeneousOrbitRelations.restrictThrough R id continuous_id injective_id (fun _ _ => rfl) (P x)
      (B.relations ι (P x))
    have hloc := HasLocallyConnectedCompactOrbits.restrictThrough R id continuous_id injective_id (fun _ _ => rfl) (P x)
      (B.locallyConnected ι (P x))
    exact ⟨⟨base.extend x P hP hE (fun z w => (hF z w).mp) I hIc hIi⟩,
      locallyConnected_compact_orbits_extend I hIc hIi P hP hE hF hI x hloc⟩
  exact ⟨fun ι _ x => Classical.choice (hboth ι x).1,fun ι _ x => (hboth ι x).2⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function MulAction Topology

noncomputable section

variable {G X ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [Fintype ι]

/-- Dilation cancellation for one continuous observable on a finite power
with independent time directions and an arbitrary prescribed starting tuple. -/
theorem finite_power_orbit_dilation_cancellation (O : FinitePowerOrbitGeometry G X)
    (htr : ∀ x y : X, ∃ g : G, g • x = y) (hd : ∀ x : X, DiscreteTopology (stabilizer G x))
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥) (a : ι → G) (x : ι → X) (F : C(ι → X,ℂ)) :
    IntegerDilationCancellation (fun k : ℕ => (F (fun j => (a j)^k • x j)).re) := by
  let _ := independentPowerAction ι G X
  let _ := continuous_independentPowerAction ι G X
  let _ := independentPairAction (ι → G) (ι → X)
  let _ := independentPowerAction (ι ⊕ ι) G X
  let _ : ∀ i, DiscreteTopology (stabilizer G (x i)) := fun i => hd _
  let i (g : stabilizer (ι → G) x) (j : ι) : stabilizer G (x j) := ⟨g.val j,congrFun g.property j⟩
  have hi : Continuous i := continuous_pi fun j => ((continuous_apply j).comp continuous_subtype_val).subtype_mk _
  let : DiscreteTopology (stabilizer (ι → G) x) := DiscreteTopology.of_continuous_injective hi (fun u v h =>
    Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j)))
  have hnil : (⊤ : Subgroup (ι → G)).lowerCentralSeries (n+1) = ⊥ := by
    apply le_bot_iff.mp
    intro g hg
    change g = 1
    funext j
    let r := Pi.evalMonoidHom (fun _ : ι => G) j
    have hm := Subgroup.mem_map_of_mem r hg
    rw [Subgroup.map_lowerCentralSeries] at hm
    have hv := (Subgroup.lowerCentralSeries_mono (n+1) (le_top : (⊤ : Subgroup (ι → G)).map r ≤ ⊤)) hm
    change r g = (1:G)
    simpa only [hn,Subgroup.mem_bot] using hv
  let f : (ι → X) × (ι → X) → (ι ⊕ ι → X) := fun z => Sum.elim z.1 z.2
  let r : ((ι → G) × (ι → G)) →* (ι ⊕ ι → G) := {
    toFun g := Sum.elim g.1 g.2
    map_one' := funext fun j => by cases j <;> rfl
    map_mul' u v := funext fun j => by cases j <;> rfl }
  have hf : Continuous f := continuous_pi fun j => by
    cases j with
    | inl j => exact (continuous_apply j).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd
  have hfI : Injective f := fun u v h => Prod.ext (funext fun j => congrFun h (.inl j)) (funext fun j => congrFun h (.inr j))
  have he (g) (z) : f (g • z) = r g • f z := funext fun j => by cases j <;> rfl
  let R₂ := HomogeneousOrbitRelations.restrictThrough r f hf hfI he (x,x) (O.relations (ι ⊕ ι) (f (x,x)))
  have hO₂ := HasLocallyConnectedCompactOrbits.restrictThrough r f hf hfI he (x,x) (O.locallyConnected (ι ⊕ ι) (f (x,x)))
  have hc : orbit (⊤ : Subgroup (ι → G)) x = univ := by
    apply eq_univ_of_forall
    intro y
    choose g hg using fun j => htr (x j) (y j)
    exact ⟨⟨g,Subgroup.mem_top _⟩,funext hg⟩
  exact homogeneous_orbit_dilation_cancellation a x n hnil (O.relations ι x) (O.locallyConnected ι x)
    R₂ hO₂ ⟨⊤,isClosed_univ,Subgroup.mem_top _,hc ▸ isCompact_univ⟩ F

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {u : X → ℕ → ℝ} {B : ℝ}

theorem measurable_dilation_row (hu : ∀ n, Measurable (fun x => u x n)) (p : Nat.Primes) (Q : Finset Nat.Primes) (n : ℕ) :
    Measurable (fun x => dilationDifference (u x) p Q n) :=
  (Finset.measurable_sum Q (fun q _ => (hu (q.val*n)).sub (hu ((p.val*q.val)*n)))).div_const _

theorem measurable_dilation_energy (hu : ∀ n, Measurable (fun x => u x n)) (p : Nat.Primes) (Q : Finset Nat.Primes) (L : ℕ) :
    Measurable (fun x => integerSquareMean (dilationDifference (u x) p Q) L) :=
  (Finset.measurable_sum _ (fun n _ => (measurable_dilation_row hu p Q n).pow_const 2)).div_const _

omit [MeasurableSpace X] in
theorem dilation_energy_bound (p : Nat.Primes) (Q : Finset Nat.Primes) (hQ : 0 < Q.card)
    (hb : ∀ x n, |u x n| ≤ B) (x : X) (L : ℕ) : integerSquareMean (dilationDifference (u x) p Q) L ≤ (2*B)^2 := by
  change integerMean L (fun n => (dilationDifference (u x) p Q n)^2) ≤ (2*B)^2
  apply (le_abs_self _).trans
  apply abs_integerMean_le (sq_nonneg _)
  intro n
  rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (dilationDifference_abs_le _ (hb x) p Q hQ n) 2

/-- Jensen for the square of the averaged prime discrepancy. All finite
sums and dilations are inside the same probability mixture. -/
theorem dilation_energy_fiberIntegral_le (hu : ∀ n, Measurable (fun x => u x n))
    (hb : ∀ x n, |u x n| ≤ B) (p : Nat.Primes) (Q : Finset Nat.Primes) (hQ : 0 < Q.card) (L : ℕ) :
    integerSquareMean (dilationDifference (fiberIntegral μ u) p Q) L ≤
      ∫ x, integerSquareMean (dilationDifference (u x) p Q) L ∂μ := by
  let D (n : ℕ) (x : X) := dilationDifference (u x) p Q n
  have hi (n : ℕ) : Integrable (fun x => u x n) μ :=
    (integrable_const B).mono' (hu n).aestronglyMeasurable (ae_of_all _ (fun x => (Real.norm_eq_abs _).trans_le (hb x n)))
  have hd (n : ℕ) : Measurable (D n) := measurable_dilation_row hu p Q n
  have bound (n : ℕ) (x : X) : |D n x| ≤ 2*B := dilationDifference_abs_le _ (hb x) p Q hQ n
  have hiD (n : ℕ) : Integrable (D n) μ := (integrable_const (2*B)).mono' (hd n).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (bound n x))
  have hisq (n : ℕ) : Integrable (fun x => (D n x)^2) μ := (integrable_const ((2*B)^2)).mono'
    ((hd n).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (D n x)),←sq_abs (D n x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (bound n x) 2)
  have he (n : ℕ) : dilationDifference (fiberIntegral μ u) p Q n = ∫ x, D n x ∂μ := by
    dsimp only [D,dilationDifference,fiberIntegral]
    rw [integral_div,integral_finsetSum _ (fun q _ => (hi (q.val*n)).sub (hi ((p.val*q.val)*n)))]
    simp_rw [integral_sub (hi _) (hi _)]
  have hj (n : ℕ) : (∫ x, D n x ∂μ)^2 ≤ ∫ x, (D n x)^2 ∂μ :=
    even_two.convexOn_pow.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) (hiD n) (hisq n)
  unfold integerSquareMean
  rw [integral_div,integral_finsetSum _ (fun n _ => hisq n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
  exact sum_le_sum fun n _ => (congrArg (fun z : ℝ => z^2) (he n)).le.trans (hj n)

end

end OddLogChowla

end
