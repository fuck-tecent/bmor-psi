import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactLatticeProjection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDilationMixtureEnergy
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHorizontalReductionInheritance
import Mathlib.Topology.Algebra.Group.Subgroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTorusMonomialLocalSection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofStationaryPairPowers
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRestrictedVerticalPairLimits

section

namespace OddLogChowla

open MeasureTheory Filter UnitAddTorus Set Finset
open scoped Topology

noncomputable section

variable {ι X : Type*} [Fintype ι] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- On a product orbit, apply Fourier approximation on the original
torus while testing resonance only on the connected directions
preserving the pair laws. Modes in its annihilator use the supplied
abelian-orbit statistics. -/
theorem restricted_fourier_orbit_statistics (z : ℕ → X) (A : UnitAddTorus ι → X → X)
    (hA : Continuous (Function.uncurry A)) (hA₀ : ∀ x, A 0 x = x) (hadd : ∀ s t x, A (s+t) x = A s (A t x))
    {W : Set (UnitAddTorus ι)} (hW : IsPreconnected W) (h0 : 0 ∈ W) {k : ℕ} (hk : k ≠ 0)
    (hl : HasWeightedPairLimitsOn W z A k)
    (hbase : ∀ (m : ι → ℤ) (G : C(X,ℂ)), (∀ t ∈ W, mFourier m t = 1) → HasVerticalFrequency A G m →
      IntegerDilationCancellation (fun n => (G (z n)).re) ∧
        ∀ d : ℕ, 0 < d → HasIntegerMean (fun n => (G (z (d*n))).re))
    (F : C(X,ℂ)) :
    IntegerDilationCancellation (fun n => (F (z n)).re) ∧ ∀ d : ℕ, 0 < d →
      HasIntegerMean (fun n => (F (z (d*n))).re) := by
  classical
  have happ (ε : ℝ) (hε : 0 < ε) : ∃ f : ℕ → ℝ, IntegerDilationCancellation f ∧
      (∀ d : ℕ, 0 < d → HasIntegerMean (fun n => f (d*n))) ∧ ∀ n, |(F (z n)).re-f n| ≤ ε := by
    obtain ⟨I,G,hG,he⟩ := continuous_vertical_approximation A hA hA₀ hadd F hε
    let f (m : ι → ℤ) (n : ℕ) := (G m (z n)).re
    have hs (m : ι → ℤ) : IntegerDilationCancellation (f m) ∧ ∀ d : ℕ, 0 < d →
        HasIntegerMean (fun n => f m (d*n)) := by
      by_cases hm : DetectsVerticalFrequency W m
      · obtain ⟨ho,hmean⟩ := restricted_mode_statistics z A hW h0 hk hl (G m) hm (hG m)
        exact ⟨ho.integer_cancellation ‖G m‖ (fun n => (Complex.abs_re_le_norm _).trans ((G m).norm_coe_le_norm _)),
          fun d hd => ⟨0,hmean d hd⟩⟩
      · exact hbase m (G m) (fun t ht => not_ne_iff.mp (fun hn => hm ⟨t,ht,hn⟩)) (hG m)
    refine ⟨∑ m ∈ I, f m,finite_sum_integer_cancellation I f (fun m _ => (hs m).1),?_,?_⟩
    · intro d hd
      have H := hasIntegerMean_sum I (fun m n => f m (d*n)) (fun m _ => (hs m).2 d hd)
      convert H using 1
      funext n
      simp only [Finset.sum_apply]
    · intro n
      have hb := (Complex.abs_re_le_norm ((F-∑ m ∈ I, G m) (z n))).trans
        (((F-∑ m ∈ I, G m).norm_coe_le_norm (z n)).trans he.le)
      simpa only [ContinuousMap.sub_apply,ContinuousMap.sum_apply,Complex.sub_re,Complex.re_sum,Finset.sum_apply,f] using hb
  constructor
  · apply integer_cancellation_of_uniform_approx
    intro ε hε
    obtain ⟨f,hf,_,hb⟩ := happ ε hε
    exact ⟨f,hf,hb⟩
  · intro d hd
    apply hasIntegerMean_of_uniform_approx
    intro ε hε
    obtain ⟨f,_,hf,hb⟩ := happ ε hε
    exact ⟨fun n => f (d*n),hf d hd,fun n => hb (d*n)⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function
open scoped commutatorElement IsMulCommutative

noncomputable section

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Right translations fixing the entire observation on the group. -/
def rightObservationPeriods (f : G → ℂ) : Subgroup G where
  carrier := {u | ∀ g, f (g*u) = f g}
  one_mem' := by simp
  mul_mem' {u v} hu hv g := by rw [←mul_assoc,hv,hu]
  inv_mem' {u} hu g := (by simpa only [inv_mul_cancel_right] using (hu (g*u⁻¹)).symm)

theorem rightObservationPeriods_closed {f : G → ℂ} (hf : Continuous f) :
    IsClosed (rightObservationPeriods f : Set G) := by
  change IsClosed {u | ∀ g, f (g*u) = f g}
  rw [show {u | ∀ g, f (g*u) = f g} = ⋂ g, {u | f (g*u) = f g} from by ext u; simp]
  exact isClosed_iInter fun g => isClosed_eq (hf.comp (continuous_const.mul continuous_id)) continuous_const

variable [SecondCountableTopology G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A continuous observation invariant under the derived group along
a compactly represented orbit factors through a compact abelian
rotation. The period subgroup is defined from the observation, which
also works when the point stabilizer itself is non-normal. -/
theorem derived_invariant_orbit_statistics (x : X) (τ : G) (F : C(X,ℂ))
    (hc : ∃ L : Set G, IsCompact L ∧ ∀ g : G, ∃ k ∈ L, k • x = g • x)
    (hi : ∀ d ∈ commutator G, ∀ y : X, F (d • y) = F y) :
    IntegerDilationCancellation (fun n : ℕ => (F (τ^n • x)).re) ∧
      ∀ d : ℕ, HasIntegerMean (fun n : ℕ => (F (τ^(d*n) • x)).re) := by
  let f (g : G) := F (g • x)
  let N := rightObservationPeriods f
  have hf : Continuous f := F.continuous.comp (continuous_id.smul continuous_const)
  let : IsClosed (N : Set G) := rightObservationPeriods_closed hf
  have hD : commutator G ≤ N := by
    intro d hd g
    change F ((g*d) • x) = F (g • x)
    have hm := (inferInstance : (commutator G).Normal).conj_mem d hd g
    have he := hi _ hm (g • x)
    simpa only [←mul_smul,inv_mul_cancel_right] using he
  let : N.Normal := ⟨by
    intro n hn g
    have hh := N.mul_mem (hD (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top n))) hn
    simpa only [commutatorElement_def,inv_mul_cancel_right] using hh⟩
  let : IsMulCommutative (G ⧸ N) := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hD
  let : CommGroup (G ⧸ N) := inferInstance
  obtain ⟨L,hL,hcover⟩ := hc
  let π := QuotientGroup.mk' N
  let : CompactSpace (G ⧸ N) := isCompact_univ_iff.mp (by
    apply (hL.image (QuotientGroup.continuous_mk : Continuous π)).of_isClosed_subset isClosed_univ
    intro y _
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨k,hk,hx⟩ := hcover g
    refine ⟨k,hk,QuotientGroup.eq.mpr ?_⟩
    intro h
    change F ((h*(k⁻¹*g)) • x) = F (h • x)
    rw [mul_smul,mul_smul,←hx,inv_smul_smul])
  let : MetricSpace (G ⧸ N) := TopologicalSpace.metrizableSpaceMetric _
  let u (y : G ⧸ N) : ℂ := Quotient.liftOn' y f (by
    intro g h hgh
    have hN : g⁻¹*h ∈ N := QuotientGroup.leftRel_apply.mp hgh
    simpa only [mul_inv_cancel_left] using (hN g).symm)
  let U : C(G ⧸ N,ℂ) := ⟨u,(QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr hf⟩
  have ht (g : G) (n : ℕ) : U (1*(π g)^n) = F (g^n • x) := by rw [one_mul,←map_pow]; rfl
  refine ⟨?_,fun d => ?_⟩
  · simpa only [ht] using rotation_integer_cancellation 1 (π τ) U
  · simpa only [ht,←pow_mul] using rotation_has_integer_mean 1 (π (τ^d)) U

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function
open scoped commutatorElement

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Adding a single time generator to a connected subgroup gives a
group with connected closed derived subgroup. Neither local
connectedness nor nilpotency is needed for this assertion. -/
theorem component_time_derived_preconnected (C : Subgroup H) [PreconnectedSpace C] (τ : H) :
    let K := C ⊔ Subgroup.zpowers τ
    PreconnectedSpace (commutator K).topologicalClosure := by
  intro K
  let D := (commutator K).topologicalClosure
  let hnorm : D.Normal := Subgroup.is_normal_topologicalClosure _
  let J := Subgroup.connectedComponentOfOne D
  let N := J.map D.subtype
  let : N.Normal := ⟨by
    intro x hx g
    obtain ⟨d,hd,rfl⟩ := hx
    let F (q : D) : D := ⟨g*q.val*g⁻¹,hnorm.conj_mem _ q.property g⟩
    have hF : Continuous F := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    have h1 : F 1 = 1 := Subtype.ext (by simp [F])
    refine ⟨F d,?_,rfl⟩
    change F d ∈ connectedComponent (1 : D)
    rw [←h1]
    exact hF.image_connectedComponent_subset 1 ⟨d,hd,rfl⟩⟩
  have hN : IsClosed (N : Set K) :=
    (Subgroup.isClosed_topologicalClosure (commutator K)).isClosedMap_subtype_val _ isClosed_connectedComponent
  let i : C →* K := Subgroup.inclusion (show C ≤ K from le_sup_left)
  let t : K := ⟨τ,(show Subgroup.zpowers τ ≤ K from le_sup_right) (Subgroup.mem_zpowers τ)⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hcc (v : K) (u : C) : ⁅i u,v⁆ ∈ N := by
    let F (x : C) : D := ⟨⁅i x,v⁆,(commutator K).le_topologicalClosure
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))⟩
    have hF : Continuous F := (((hi.mul continuous_const).mul hi.inv).mul continuous_const).subtype_mk _
    have h1 : F 1 = 1 := Subtype.ext (by simp [F])
    refine ⟨F u,?_,rfl⟩
    exact (isPreconnected_range hF).subset_connectedComponent ⟨1,h1⟩ (mem_range_self u)
  have hle : D ≤ N := by
    apply Subgroup.topologicalClosure_minimal _ _ hN
    apply commutator_le_of_generators (range i ∪ {t}) (component_time_generators C τ)
    rintro x (⟨u,rfl⟩|rfl) y (⟨v,rfl⟩|rfl)
    · exact hcc _ _
    · exact hcc _ _
    · rw [←commutatorElement_inv]
      exact N.inv_mem (hcc _ _)
    · rw [commutatorElement_self]
      exact N.one_mem
  apply preconnectedSpace_iff_univ.mpr
  have hall : connectedComponent (1 : D) = univ := eq_univ_of_forall fun d => by
    obtain ⟨v,hv,hvd⟩ := hle d.property
    exact (Subtype.ext hvd : v = d) ▸ hv
  rw [←hall]
  exact isPreconnected_connectedComponent

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Topology

noncomputable section

variable {H B : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

def relativeIdentityComponent (p : H →* B) (R : Subgroup B) : Subgroup H :=
  (Subgroup.connectedComponentOfOne (R.comap p)).map (R.comap p).subtype

omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem relativeIdentityComponent_le (p : H →* B) (R : Subgroup B) :
    relativeIdentityComponent p R ≤ R.comap p := by
  rintro _ ⟨u,_,rfl⟩
  exact u.property

omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem relativeIdentityComponent_preconnected (p : H →* B) (R : Subgroup B) :
    PreconnectedSpace (relativeIdentityComponent p R) :=
  isPreconnected_iff_preconnectedSpace.mp (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn)

omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem connected_kernel_lifts_in_component {V : Type*} [Group V] [TopologicalSpace V] [PreconnectedSpace V]
    (p : H →* B) (R : Subgroup B) (z : V →* p.ker) (hz : Continuous z) (v : V) :
    (z v).val ∈ relativeIdentityComponent p R := by
  let E := R.comap p
  let f (w : V) : E := ⟨(z w).val,show p (z w).val ∈ R from (z w).property ▸ R.one_mem⟩
  have hf : Continuous f := (continuous_subtype_val.comp hz).subtype_mk _
  have h1 : f 1 = 1 := Subtype.ext (congrArg (fun n : p.ker => n.val) (map_one z))
  exact ⟨f v,(isPreconnected_range hf).subset_connectedComponent ⟨1,h1⟩ (mem_range_self v),rfl⟩

def componentProjection (p : H →* B) (R : Subgroup B) (C : Subgroup H) (hC : C ≤ R.comap p)
    (τ : H) (hτ : p τ ∈ R) : ↥(C ⊔ Subgroup.zpowers τ) →* R :=
  (p.comp (C ⊔ Subgroup.zpowers τ).subtype).codRestrict R
    (fun k => (show C ⊔ Subgroup.zpowers τ ≤ R.comap p from sup_le hC (Subgroup.zpowers_le.mpr hτ)) k.property)

omit [IsTopologicalGroup B] in
/-- A local section on the ambient group restricts to the identity
component above a locally connected horizontal orbit. The resulting
section takes values inside the group generated by that component and
time. -/
theorem restricted_component_has_local_section (p : H →* B) (hs : HasLocalGroupSection p)
    (R : Subgroup B) (hR : ∀ O : Set R, O ∈ 𝓝 1 → ∃ W : Set R, W ∈ 𝓝 1 ∧ IsPreconnected W ∧ W ⊆ O)
    (τ : H) (hτ : p τ ∈ R) :
    HasLocalGroupSection (componentProjection p R _ (relativeIdentityComponent_le p R) τ hτ) := by
  obtain ⟨U,hU,s,hs,hs1,hr⟩ := hs
  let E := R.comap p
  let C := relativeIdentityComponent p R
  let K := C ⊔ Subgroup.zpowers τ
  have hO : Subtype.val ⁻¹' U ∈ 𝓝 (1 : R) := continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨W,hW,hconn,hWU⟩ := hR _ hO
  let b (w : W) : U := ⟨w.val.val,hWU w.property⟩
  let f (w : W) : E := ⟨s (b w),show p (s (b w)) ∈ R from (hr (b w)) ▸ w.val.property⟩
  have hb : Continuous b := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hf : Continuous f := (hs.comp hb).subtype_mk _
  let w₁ : W := ⟨1,mem_of_mem_nhds hW⟩
  have h1 : f w₁ = 1 := Subtype.ext hs1
  let : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hconn
  have hc (w : W) : (f w).val ∈ C :=
    ⟨f w,(isPreconnected_range hf).subset_connectedComponent ⟨w₁,h1⟩ (mem_range_self w),rfl⟩
  let t (w : W) : K := ⟨(f w).val,(show C ≤ K from le_sup_left) (hc w)⟩
  exact ⟨W,hW,t,(hs.comp hb).subtype_mk _,Subtype.ext hs1,fun w => Subtype.ext (hr (b w))⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter Topology

noncomputable section

variable {H B V : Type*} [Group H] [CommGroup B] [CommGroup V] (p : H →* B) (e : p.ker →* V) (z : V →* p.ker)
  (hz : LeftInverse e z) (hzC : ∀ v, (z v).val ∈ Subgroup.center H) (j : B → H) (hr : RightInverse j p)

include hz hzC hr

/-- Central translations act transitively on every horizontal fiber,
including fibers of exceptional initial points. -/
theorem coset_vertical_transitive (x y : H ⧸ liftOriginLattice p e) (h : cosetHorizontal p e x = cosetHorizontal p e y) :
    ∃ v : V, (z v).val⁻¹ • x = y := by
  obtain ⟨⟨b,u⟩,rfl⟩ := (liftCosetCoordinates_bijective p e z hz j hr).surjective x
  obtain ⟨⟨c,v⟩,rfl⟩ := (liftCosetCoordinates_bijective p e z hz j hr).surjective y
  rw [cosetHorizontal_coordinates p e z j hr,cosetHorizontal_coordinates p e z j hr] at h
  change b = c at h
  subst c
  let w := u⁻¹*v
  refine ⟨w,?_⟩
  rw [liftCosetCoordinates_translation p e z hz j hr (z w).val b u,
    show p (z w).val = 1 from (z w).property,mul_one,lift_increment_central p j hr _ (hzC w),hz]
  simp [w]

variable [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace V] [CompactSpace V]

/-- A compact set of horizontal lifts and the compact vertical fiber
give compact representatives for the entire restricted orbit at each
initial point. No choice of a typical point enters. -/
theorem coset_compact_orbit_representatives (hzc : Continuous z) (K : Subgroup H)
    (hzK : ∀ v, (z v).val ∈ K) (hL : ∃ L : Set K, IsCompact L ∧ ∀ g : K, ∃ l ∈ L, p l.val = p g.val)
    (x : H ⧸ liftOriginLattice p e) : ∃ L : Set K, IsCompact L ∧ ∀ g : K, ∃ k ∈ L, k • x = g • x := by
  obtain ⟨L,hL,hl⟩ := hL
  let zv (v : V) : K := ⟨(z v).val,hzK v⟩
  have hc : Continuous zv := (continuous_subtype_val.comp hzc).subtype_mk _
  let F (t : V × K) : K := (zv t.1)⁻¹*t.2
  have hF : Continuous F := (hc.comp continuous_fst).inv.mul continuous_snd
  refine ⟨F '' (univ ×ˢ L),(isCompact_univ.prod hL).image hF,?_⟩
  intro g
  obtain ⟨l,hlL,he⟩ := hl g
  have horiz (k : K) : cosetHorizontal p e (k • x) = cosetHorizontal p e x*(p k.val)⁻¹ := by
    change cosetHorizontal p e (k.val • x) = _
    simpa only [inv_inv,map_inv] using cosetHorizontal_translation p e k.val⁻¹ x
  obtain ⟨v,hv⟩ := coset_vertical_transitive p e z hz hzC j hr (l • x) (g • x) (by rw [horiz,horiz,he])
  refine ⟨F (v,l),⟨(v,l),⟨mem_univ _,hlL⟩,rfl⟩,?_⟩
  change ((zv v)⁻¹*l) • x = _
  rw [mul_smul]
  exact hv

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function

noncomputable section

variable {ι : Type*}

def torusAngles (v : ι → Circle) : UnitAddTorus ι := fun i =>
  (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm (v i)

theorem continuous_torusAngles : Continuous (torusAngles (ι := ι)) :=
  continuous_pi fun i => (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm.continuous.comp (continuous_apply i)

theorem circleTorusValues_torusAngles (v : ι → Circle) : circleTorusValues (torusAngles v) = v :=
  funext fun i => (AddCircle.homeomorphCircle_apply one_ne_zero _).symm.trans
    ((AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).apply_symm_apply (v i))

theorem torusAngles_one : torusAngles (1 : ι → Circle) = 0 := by
  funext i
  apply (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).injective
  exact ((AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).apply_symm_apply (1:Circle)).trans
    (by rw [AddCircle.homeomorphCircle_apply]; exact AddCircle.toCircle_zero.symm)

variable {H B : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [Group B]
  (p : H →* B) (e : p.ker →* (ι → Circle)) (z : (ι → Circle) →* p.ker)

/-- Identify the directions of the actual closed commutator as a
connected subset of the ambient additive torus without choosing a
basis. Both inclusions use strict identities in the acting group. -/
theorem exists_derived_vertical_directions (hz : LeftInverse e z) (he : Continuous e) (hzc : Continuous z)
    (hcom : commutator H ≤ (p.ker.subtype.comp z).range) (C : Subgroup H) [PreconnectedSpace C] (τ : H) :
    let K := C ⊔ Subgroup.zpowers τ
    let D := (commutator K).topologicalClosure
    ∃ W : Set (UnitAddTorus ι), IsPreconnected W ∧ 0 ∈ W ∧
      (∀ t ∈ W, ∃ k : K, k.val = (z (circleTorusValues t)).val ∧ k ∈ D) ∧
      ∀ k : K, k ∈ D → ∃ t ∈ W, k.val = (z (circleTorusValues t)).val := by
  intro K D
  let V := (p.ker.subtype.comp z).range
  have hV : IsClosed (V : Set H) := (isCompact_range (continuous_subtype_val.comp hzc)).isClosed
  have hD : D ≤ V.subgroupOf K := by
    apply Subgroup.topologicalClosure_minimal _ _ (hV.preimage continuous_subtype_val)
    intro k hk
    have h : k.val ∈ (commutator K).map K.subtype := ⟨k,hk,rfl⟩
    rw [map_commutator_eq] at h
    exact hcom (Subgroup.commutator_mono le_top le_top h)
  have hk (k : D) : p k.val.val = 1 := by
    obtain ⟨v,hv⟩ := hD k.property
    exact (congrArg p hv.symm).trans (z v).property
  let n (k : D) : p.ker := ⟨k.val.val,hk k⟩
  have hn : Continuous n := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let t (k : D) := torusAngles (e (n k))
  have ht : Continuous t := continuous_torusAngles.comp (he.comp hn)
  let : PreconnectedSpace D := component_time_derived_preconnected C τ
  have h1 : t 1 = 0 := by change torusAngles (e 1) = 0; rw [map_one,torusAngles_one]
  have hid (k : D) : k.val.val = (z (circleTorusValues (t k))).val := by
    obtain ⟨v,hv⟩ := hD k.property
    have h : n k = z v := Subtype.ext hv.symm
    change _ = (z (circleTorusValues (torusAngles (e (n k))))).val
    rw [circleTorusValues_torusAngles,h,hz]
    exact hv.symm
  refine ⟨range t,isPreconnected_range ht,⟨1,h1⟩,?_,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨k.val,hid k,k.property⟩
  · intro k hk'
    exact ⟨t ⟨k,hk'⟩,mem_range_self _,hid ⟨k,hk'⟩⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MeasureTheory UnitAddTorus
open scoped Topology

noncomputable section

variable {ι H B : Type*} [Fintype ι] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B]
  (p : H →* B) (e : p.ker →* (ι → Circle)) (z : (ι → Circle) →* p.ker)

omit [Fintype ι] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] in
theorem cosetVerticalAction_continuous (hzc : Continuous z) : Continuous (uncurry (cosetVerticalAction p e z)) := by
  have ht : Continuous (circleTorusValues (ι := ι)) := continuous_pi (fun i => AddCircle.continuous_toCircle.comp (continuous_apply i))
  exact (((continuous_subtype_val.comp (hzc.comp ht)).comp continuous_fst).inv).smul continuous_snd

omit [Fintype ι] [TopologicalSpace H] [IsTopologicalGroup H] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] in
theorem cosetVerticalAction_zero (x : H ⧸ liftOriginLattice p e) : cosetVerticalAction p e z 0 x = x := by
  have h : circleTorusValues (0 : UnitAddTorus ι) = 1 := funext fun i => AddCircle.toCircle_zero
  simp [cosetVerticalAction,h]

omit [Fintype ι] [TopologicalSpace H] [IsTopologicalGroup H] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] in
theorem cosetVerticalAction_add (t u : UnitAddTorus ι) (x : H ⧸ liftOriginLattice p e) :
    cosetVerticalAction p e z (t+u) x = cosetVerticalAction p e z t (cosetVerticalAction p e z u x) := by
  have h : circleTorusValues (t+u) = circleTorusValues u * circleTorusValues t := by
    funext i
    change AddCircle.toCircle (t i+u i) = AddCircle.toCircle (u i)*AddCircle.toCircle (t i)
    rw [add_comm,AddCircle.toCircle_add]
  simp only [cosetVerticalAction,h,map_mul,Subgroup.coe_mul,mul_inv_rev,mul_smul]

variable [CompactSpace (H ⧸ liftOriginLattice p e)]

omit [IsTopologicalGroup H] [CompactSpace B] in
/-- A continuous function of vertical frequency zero descends to a
continuous function on the horizontal base, even when the chosen
global section is only Borel. -/
theorem coset_zero_frequency_descends (hp : Continuous p) (hz : LeftInverse e z)
    (hC : ∀ v, (z v).val ∈ Subgroup.center H) (j : B → H) (hr : RightInverse j p)
    (F : C(H ⧸ liftOriginLattice p e,ℂ)) (hf : HasVerticalFrequency (cosetVerticalAction p e z) F 0) :
    ∃ f : C(B,ℂ), ∀ x, f (cosetHorizontal p e x) = F x := by
  let Φ := liftCosetCoordinates p e z j
  let f (b : B) := F (Φ (b,1))
  have hF (x : H ⧸ liftOriginLattice p e) : f (cosetHorizontal p e x) = F x := by
    obtain ⟨⟨y,v⟩,rfl⟩ := (liftCosetCoordinates_bijective p e z hz j hr).surjective x
    rw [cosetHorizontal_coordinates p e z j hr]
    obtain ⟨t,ht⟩ := circleTorusValues_surjective v
    have hv := liftCosetCoordinates_translation p e z hz j hr (z v).val y 1
    rw [show p (z v).val = 1 from (z v).property,mul_one,lift_increment_central p j hr _ (hC v),hz,one_mul] at hv
    have he := hf t (Φ (y,1))
    change F ((z (circleTorusValues t)).val⁻¹ • Φ (y,1)) = mFourier (0 : ι → ℤ) t*F (Φ (y,1)) at he
    rw [ht,hv,mFourier_zero,ContinuousMap.one_apply,one_mul] at he
    exact he.symm
  have hs : Surjective (cosetHorizontal p e) := fun y => ⟨Φ (y,1),cosetHorizontal_coordinates p e z j hr _⟩
  have hc : Continuous f := (Topology.IsQuotientMap.of_surjective_continuous hs (continuous_cosetHorizontal p e hp)).continuous_iff.mpr
    ((show f ∘ cosetHorizontal p e = F from funext hF) ▸ F.continuous)
  exact ⟨⟨f,hc⟩,hF⟩

variable [T2Space (H ⧸ liftOriginLattice p e)] [SecondCountableTopology (H ⧸ liftOriginLattice p e)]
  [MeasurableSpace (H ⧸ liftOriginLattice p e)] [BorelSpace (H ⧸ liftOriginLattice p e)]

/-- The proved pair limits supply integer dilation cancellation for
every continuous observable of the coset orbit, at each starting point. -/
theorem coset_continuous_orbit_cancellation (hp : Continuous p) (hz : LeftInverse e z) (hzc : Continuous z)
    (hC : ∀ v, (z v).val ∈ Subgroup.center H) (j : B → H) (hr : RightInverse j p) (τ : H)
    (x : H ⧸ liftOriginLattice p e)
    (hl : HasWeightedPairLimits (fun n : ℕ => (τ^n)⁻¹ • x) (cosetVerticalAction p e z) 2)
    (F : C(H ⧸ liftOriginLattice p e,ℂ)) : IntegerDilationCancellation (fun n : ℕ => (F ((τ^n)⁻¹ • x)).re) := by
  apply integer_cancellation_of_vertical_pair_limits _ _ (cosetVerticalAction_continuous p e z hzc)
    (cosetVerticalAction_zero p e z) (cosetVerticalAction_add p e z) (by decide : (2:ℕ) ≠ 0) hl _ F
  intro G hG
  obtain ⟨f,hf⟩ := coset_zero_frequency_descends p e z hp hz hC j hr G hG
  have h (n : ℕ) : G ((τ^n)⁻¹ • x) = f (cosetHorizontal p e x * p τ^n) := by
    rw [←hf,cosetHorizontal_translation,map_pow]
  simpa only [h] using rotation_integer_cancellation (cosetHorizontal p e x) (p τ) f

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Filter MeasureTheory UnitAddTorus Topology

noncomputable section

variable {ι H B : Type*} [Fintype ι]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (p : H →* B) (e : p.ker →* (ι → Circle)) (z : (ι → Circle) →* p.ker)
  [CompactSpace (H ⧸ liftOriginLattice p e)] [T2Space (H ⧸ liftOriginLattice p e)]
  [MeasurableSpace (H ⧸ liftOriginLattice p e)] [BorelSpace (H ⧸ liftOriginLattice p e)]

set_option maxHeartbeats 1600000 in
/-- Every starting point and every time, even when its projection is
not ergodic on the whole base, give integer dilation cancellation and
ordinary means. Only the connected neighborhood basis in the actual
horizontal orbit closure is required. -/
theorem arbitrary_coset_orbit_statistics (hp : Continuous p) (hs : HasLocalGroupSection p) (he : Continuous e)
    (hz : LeftInverse e z) (hzc : Continuous z) (hzC : ∀ v, (z v).val ∈ Subgroup.center H)
    (j : B → H) (hj : Measurable j) (hr : RightInverse j p)
    (hcom : commutator H ≤ (p.ker.subtype.comp z).range) (τ : H)
    (hn : let R := (Subgroup.zpowers (p τ)).topologicalClosure
      ∀ O : Set R, O ∈ 𝓝 1 → ∃ W : Set R, W ∈ 𝓝 1 ∧ IsPreconnected W ∧ W ⊆ O)
    (x : H ⧸ liftOriginLattice p e) (F : C(H ⧸ liftOriginLattice p e,ℂ)) :
    IntegerDilationCancellation (fun n : ℕ => (F ((τ^n)⁻¹ • x)).re) ∧ ∀ d : ℕ, 0 < d →
      HasIntegerMean (fun n : ℕ => (F ((τ^(d*n))⁻¹ • x)).re) := by
  let R := (Subgroup.zpowers (p τ)).topologicalClosure
  let : CompactSpace R := isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
  have hτ : p τ ∈ R := (Subgroup.zpowers (p τ)).le_topologicalClosure (Subgroup.mem_zpowers _)
  let C := relativeIdentityComponent p R
  let K := C ⊔ Subgroup.zpowers τ
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set H)
  let t : K := ⟨τ,(show Subgroup.zpowers τ ≤ K from le_sup_right) (Subgroup.mem_zpowers _)⟩
  have hC : C ≤ R.comap p := relativeIdentityComponent_le p R
  let : PreconnectedSpace C := relativeIdentityComponent_preconnected p R
  let q := componentProjection p R C hC τ hτ
  have hd : DenseRange (fun n : ℤ => (q t)^n) := dense_closed_cyclic_generator (p τ)
  obtain ⟨L,hL,hl⟩ := compact_lifts_from_cyclic_section q t hd
    (restricted_component_has_local_section p hs R hn τ hτ)
  have hvK (v : ι → Circle) : (z v).val ∈ K := (show C ≤ K from le_sup_left)
    (connected_kernel_lifts_in_component p R z hzc v)
  have hcov : ∃ L : Set K, IsCompact L ∧ ∀ k : K, ∃ l ∈ L, p l.val = p k.val := by
    refine ⟨L,hL,fun k => ?_⟩
    obtain ⟨l,hlL,hq⟩ := hl (q k)
    exact ⟨l,hlL,congrArg Subtype.val hq⟩
  have hrep := coset_compact_orbit_representatives p e z hz hzC j hr hzc K hvK hcov x
  obtain ⟨W,hW,h0,hw,hder⟩ := exists_derived_vertical_directions p e z hz he hzc hcom C τ
  have h₂ : commutator H ≤ Subgroup.center H := by
    intro g hg
    obtain ⟨v,heq⟩ := hcom hg
    exact heq ▸ hzC v
  have hlim := coset_weighted_pair_limits_on p e z hp he hz hzc hzC j hj hr h₂ τ R hτ hd C hC W hw x
  apply restricted_fourier_orbit_statistics _ _ (cosetVerticalAction_continuous p e z hzc)
    (cosetVerticalAction_zero p e z) (cosetVerticalAction_add p e z) hW h0 (by decide : (2:ℕ) ≠ 0) hlim _ F
  intro m G hm hG
  have hinv (d : K) (hd' : d ∈ commutator K) (y : H ⧸ liftOriginLattice p e) : G (d • y) = G y := by
    obtain ⟨u,hu,hu'⟩ := hder d ((commutator K).le_topologicalClosure hd')
    have H := hG u (d.val • y)
    change G ((z (circleTorusValues u)).val⁻¹ • (d.val • y)) = mFourier m u*G (d.val • y) at H
    rw [←hu',inv_smul_smul,hm u hu,one_mul] at H
    exact H.symm
  obtain ⟨hcan,hmean⟩ := derived_invariant_orbit_statistics x t⁻¹ G hrep hinv
  have ht (n : ℕ) : (t⁻¹)^n • x = (τ^n)⁻¹ • x := by
    change ((t⁻¹)^n).val • x = _
    rw [inv_pow]
    rfl
  exact ⟨by simpa only [ht] using hcan,fun d _ => by simpa only [ht] using hmean d⟩

end

end OddLogChowla

end
