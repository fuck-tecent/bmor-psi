import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofOpenOrbitReduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCocompactMulticharacterRadical
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.Subgroup.Center
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofBirkhoffLp
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Group.Action
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance

section

namespace OddLogChowla

open Function Set MulAction Topology

noncomputable section

variable {H : Type*} [Group H] (K Γ : Subgroup H)

/-- Include the cosets of the restricted stabilizer into the original
homogeneous space. This construction does not require normality. -/
def subgroupCosetMap : (K ⧸ Γ.subgroupOf K) → H ⧸ Γ :=
  Quotient.map' Subtype.val (fun x y h => QuotientGroup.leftRel_apply.mpr
    (show (x⁻¹*y : K) ∈ Γ.subgroupOf K from QuotientGroup.leftRel_apply.mp h))

theorem subgroupCosetMap_injective : Injective (subgroupCosetMap K Γ) := by
  intro x y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective y
  intro h
  apply QuotientGroup.eq.mpr
  change x.val⁻¹*y.val ∈ Γ
  exact QuotientGroup.eq.mp (show (QuotientGroup.mk x.val : H ⧸ Γ) = QuotientGroup.mk y.val from h)

theorem subgroupCosetMap_smul (k : K) (q : K ⧸ Γ.subgroupOf K) :
    subgroupCosetMap K Γ (k • q) = k.val • subgroupCosetMap K Γ q := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  rfl

theorem subgroupCosetMap_onto [MulAction.IsPretransitive K (H ⧸ Γ)] : Surjective (subgroupCosetMap K Γ) := by
  intro q
  obtain ⟨k,h⟩ := exists_smul_eq K (QuotientGroup.mk (1:H) : H ⧸ Γ) q
  refine ⟨QuotientGroup.mk k,?_⟩
  change (QuotientGroup.mk (k.val*1) : H ⧸ Γ) = q at h
  change (QuotientGroup.mk k.val : H ⧸ Γ) = q
  simpa only [mul_one] using h

variable [TopologicalSpace H] [IsTopologicalGroup H]

omit [IsTopologicalGroup H] in
theorem continuous_subgroupCosetMap : Continuous (subgroupCosetMap K Γ) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (QuotientGroup.continuous_mk.comp continuous_subtype_val)

theorem open_subgroupCosetMap (hK : IsOpen (K : Set H)) : IsOpenMap (subgroupCosetMap K Γ) := by
  intro U hU
  have he : subgroupCosetMap K Γ '' U =
      (QuotientGroup.mk : H → H ⧸ Γ) '' (Subtype.val '' ((QuotientGroup.mk : K → K ⧸ Γ.subgroupOf K) ⁻¹' U)) := by
    ext q
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective r
      exact ⟨k.val,⟨k,hr,rfl⟩,rfl⟩
    · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩
      exact ⟨QuotientGroup.mk k,hk,rfl⟩
  rw [he]
  exact QuotientGroup.isOpenMap_coe _ (hK.isOpenMap_subtype_val _ (hU.preimage QuotientGroup.continuous_mk))

def reducedCosetHomeomorph (hK : IsOpen (K : Set H)) [MulAction.IsPretransitive K (H ⧸ Γ)] :
    (K ⧸ Γ.subgroupOf K) ≃ₜ (H ⧸ Γ) :=
  (Equiv.ofBijective _ ⟨subgroupCosetMap_injective K Γ,subgroupCosetMap_onto K Γ⟩).toHomeomorphOfContinuousOpen
    (continuous_subgroupCosetMap K Γ) (open_subgroupCosetMap K Γ hK)

theorem reducedCosetHomeomorph_symm_smul (hK : IsOpen (K : Set H)) [MulAction.IsPretransitive K (H ⧸ Γ)]
    (k : K) (q : H ⧸ Γ) :
    (reducedCosetHomeomorph K Γ hK).symm (k.val • q) = k • (reducedCosetHomeomorph K Γ hK).symm q := by
  apply (reducedCosetHomeomorph K Γ hK).injective
  rw [Homeomorph.apply_symm_apply]
  change k.val • q = subgroupCosetMap K Γ (k • (reducedCosetHomeomorph K Γ hK).symm q)
  rw [subgroupCosetMap_smul]
  exact congrArg (fun x => k.val • x) ((reducedCosetHomeomorph K Γ hK).apply_symm_apply q).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Filter Set Topology
open scoped Pointwise

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A closed subgroup containing the full lattice has compact coset
space. Restrict compact representatives along the saturated subgroup. -/
theorem compact_subgroup_cosets_of_lattice_le [WeaklyLocallyCompactSpace G] (Λ P : Subgroup G)
    [CompactSpace (G ⧸ Λ)] (hP : IsClosed (P : Set G)) (hΛ : Λ ≤ P) : CompactSpace (P ⧸ Λ.subgroupOf P) := by
  obtain ⟨K,hK,hcover⟩ := compact_lifts_of_open_surjection (QuotientGroup.mk : G → G ⧸ Λ)
    QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective
  apply compact_quotient_of_representatives (Λ.subgroupOf P) (Subtype.val ⁻¹' K)
    (hP.isClosedEmbedding_subtypeVal.isCompact_preimage hK)
  intro x
  obtain ⟨y,hy,he⟩ := hcover (QuotientGroup.mk x.val)
  have hl : y⁻¹*x.val ∈ Λ := QuotientGroup.eq.mp he
  have hpy : y ∈ P := by
    have h := P.mul_mem x.property (P.inv_mem (hΛ hl))
    simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using h
  exact ⟨⟨y,hpy⟩,hy,hl⟩

/-- With an open subgroup and a lattice covering the whole group, the
restricted coset inclusion is a homeomorphism, even for a nonnormal lattice. -/
def open_coset_homeomorph_of_lattice_cover (M Λ : Subgroup G) (hM : IsOpen (M : Set G))
    (hc : ∀ g : G, ∃ m : M, m.val⁻¹*g ∈ Λ) : (M ⧸ Λ.subgroupOf M) ≃ₜ (G ⧸ Λ) :=
  (Equiv.ofBijective _ ⟨subgroupCosetMap_injective M Λ,by
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨m,hm⟩ := hc g
    exact ⟨QuotientGroup.mk m,QuotientGroup.eq.mpr hm⟩⟩).toHomeomorphOfContinuousOpen
    (continuous_subgroupCosetMap M Λ) (open_subgroupCosetMap M Λ hM)

variable {B : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]

/-- The precise reduced coset model for the original time: the relative
time-component group modulo its actual lattice is homeomorphic to the
whole closed horizontal preimage modulo the original lattice. -/
def horizontalOrbitCosetHomeomorph (p : G →* B) (hp : IsOpenMap p) (Λ : Subgroup G)
    (hk : p.ker = commutator G ⊔ Λ) (a : G)
    (hgen : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (ho : IsOpen (Subgroup.connectedComponentOfOne (horizontalOrbitGroup p a) : Set (horizontalOrbitGroup p a))) :
    let P := horizontalOrbitGroup p a
    let M := horizontalTimeSubgroup p a
    (M ⧸ (Λ.subgroupOf P).subgroupOf M) ≃ₜ (P ⧸ Λ.subgroupOf P) := by
  intro P M
  apply open_coset_homeomorph_of_lattice_cover
  · exact Subgroup.isOpen_mono (show Subgroup.connectedComponentOfOne P ≤ M from le_sup_left) ho
  · intro x
    have hc := horizontal_reduction_eq_mul_lattice p hp Λ hk a hgen ho
    have hx : (x:G) ∈ ((M.map P.subtype : Subgroup G) : Set G) * (Λ : Set G) := by rw [←hc]; exact x.property
    obtain ⟨_,⟨m,hm,rfl⟩,l,hl,he⟩ := hx
    refine ⟨⟨m,hm⟩,?_⟩
    change m.val⁻¹*x.val ∈ Λ
    change m.val*l = x.val at he
    rwa [←he,inv_mul_cancel_left]

/-- The original time and compactness survive the exact horizontal
reduction. The canonical map of the reduced cosets into the ambient
space is a closed embedding, including on finite components. -/
theorem horizontal_closed_coset_embedding [WeaklyLocallyCompactSpace G] [T2Space G] (p : G →* B)
    (hp : IsOpenMap p) (hpc : Continuous p) (Λ : Subgroup G) [CompactSpace (G ⧸ Λ)] [DiscreteTopology Λ]
    (hk : p.ker = commutator G ⊔ Λ) (a : G)
    (hgen : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (ho : IsOpen (Subgroup.connectedComponentOfOne (horizontalOrbitGroup p a) : Set (horizontalOrbitGroup p a))) :
    let P := horizontalOrbitGroup p a
    let M := horizontalTimeSubgroup p a
    let e := horizontalOrbitCosetHomeomorph p hp Λ hk a hgen ho
    CompactSpace (M ⧸ (Λ.subgroupOf P).subgroupOf M) ∧
      IsClosedEmbedding (subgroupCosetMap P Λ ∘ e) ∧
      ∀ m : M, ∀ q, (subgroupCosetMap P Λ ∘ e) (m • q) = m.val.val • (subgroupCosetMap P Λ ∘ e) q := by
  intro P M e
  have hP : IsClosed (P : Set G) := (Subgroup.isClosed_topologicalClosure _).preimage hpc
  have hL : Λ ≤ P := by
    intro l hl
    change p l ∈ (Subgroup.zpowers (p a)).topologicalClosure
    rw [show p l = 1 from (show Λ ≤ p.ker from hk ▸ le_sup_right) hl]
    exact Subgroup.one_mem _
  let _ : CompactSpace (P ⧸ Λ.subgroupOf P) := compact_subgroup_cosets_of_lattice_le Λ P hP hL
  let _ : IsClosed (Λ : Set G) := Λ.isClosed_of_discreteTopology
  exact ⟨e.symm.compactSpace,((continuous_subgroupCosetMap P Λ).isClosedEmbedding (subgroupCosetMap_injective P Λ)).comp
    e.isClosedEmbedding,fun m q => (congrArg (subgroupCosetMap P Λ) (subgroupCosetMap_smul M (Λ.subgroupOf P) m q)).trans
      (subgroupCosetMap_smul P Λ m.val (e q))⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Topology

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Λ C : Subgroup G)

/-- Saturate the stabilizer by the central translations and then take its closure. -/
abbrev closedCentralOvergroup := (C ⊔ Λ).topologicalClosure

theorem stabilizer_normal_in_closedCentralOvergroup (hΛ : IsClosed (Λ : Set G)) (hc : C ≤ Subgroup.center G) :
    (Λ.subgroupOf (closedCentralOvergroup Λ C)).Normal where
  conj_mem l hl g := by
    have hnorm : C ⊔ Λ ≤ Subgroup.normalizer (Λ : Set G) :=
      sup_le (hc.trans (Subgroup.center_le_normalizer _)) Λ.le_normalizer
    change g.val*l.val*g.val⁻¹ ∈ Λ
    refine closure_minimal (t := {a : G | a*l.val*a⁻¹ ∈ Λ}) ?_
      (hΛ.preimage ((continuous_id.mul continuous_const).mul continuous_inv)) g.property
    intro a ha
    exact ((Subgroup.mem_normalizer_iff.mp (hnorm ha)) l.val).mp hl

variable [(Λ.subgroupOf (closedCentralOvergroup Λ C)).Normal]

/-- Map the algebraic central translations to the compact fiber of the closed coset projection. -/
def closedCentralFiberHom : C →* (closedCentralOvergroup Λ C ⧸ Λ.subgroupOf (closedCentralOvergroup Λ C)) :=
  (QuotientGroup.mk' _).comp (Subgroup.inclusion (le_sup_left.trans (C ⊔ Λ).le_topologicalClosure))

theorem denseRange_closedCentralFiberHom (hc : C ≤ Subgroup.center G) : DenseRange (closedCentralFiberHom Λ C) := by
  let P := C ⊔ Λ
  let S := closedCentralOvergroup Λ C
  let U := S ⧸ Λ.subgroupOf S
  let i := Subgroup.inclusion P.le_topologicalClosure
  let q := QuotientGroup.mk' (Λ.subgroupOf S)
  have hi : DenseRange i := (denseRange_inclusion_iff P.le_topologicalClosure).mpr fun _ h => h
  have hq : DenseRange (q ∘ i) := QuotientGroup.mk_surjective.denseRange.comp hi QuotientGroup.continuous_mk
  apply Dense.mono (s₁ := range (q ∘ i)) _ hq
  rintro u ⟨v,rfl⟩
  let : C.Normal := Subgroup.normal_of_le_center hc
  obtain ⟨d,hd,l,hl,he⟩ := Subgroup.mem_sup_of_normal_left.mp v.property
  refine ⟨⟨d,hd⟩,QuotientGroup.eq.mpr ?_⟩
  change d⁻¹*v.val ∈ Λ
  rwa [←he,inv_mul_cancel_left]

omit [(Λ.subgroupOf (closedCentralOvergroup Λ C)).Normal] in
theorem compact_closedCentralFiber [WeaklyLocallyCompactSpace G] [CompactSpace (G ⧸ Λ)] :
    CompactSpace (closedCentralOvergroup Λ C ⧸ Λ.subgroupOf (closedCentralOvergroup Λ C)) :=
  compact_subgroup_cosets_of_lattice_le Λ _ (C ⊔ Λ).isClosed_topologicalClosure
    (le_sup_right.trans (C ⊔ Λ).le_topologicalClosure)

/-- Commutativity of the compact fiber follows from its dense central translations. -/
abbrev closedCentralFiberCommGroup (hΛ : IsClosed (Λ : Set G)) (hc : C ≤ Subgroup.center G) :
    CommGroup (closedCentralOvergroup Λ C ⧸ Λ.subgroupOf (closedCentralOvergroup Λ C)) := by
  let S := closedCentralOvergroup Λ C
  let U := S ⧸ Λ.subgroupOf S
  letI : IsClosed ((Λ.subgroupOf S) : Set S) := hΛ.preimage continuous_subtype_val
  let θ := closedCentralFiberHom Λ C
  have hd := denseRange_closedCentralFiberHom Λ C hc
  refine { (inferInstance : Group U) with mul_comm := ?_ }
  intro a b
  apply hd.induction_on₂ (p := fun x y => x*y = y*x)
    (isClosed_eq (continuous_fst.mul continuous_snd) (continuous_snd.mul continuous_fst)) _ a b
  intro d e
  rw [←map_mul,←map_mul]
  exact congrArg θ (Subtype.ext (Subgroup.mem_center_iff.mp (hc e.property) d.val))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function Topology

variable {G : Type*} [Group G] (Λ C : Subgroup G) (hC : C ≤ Subgroup.center G)

include hC in
/-- All points of a coset space have the same stabilizer for a central
subgroup. Its intersection with the lattice may be taken at the origin. -/
theorem central_smul_eq_coset_iff (c d : C) (x : G ⧸ Λ) :
    c.val • x = d.val • x ↔ c.val⁻¹*d.val ∈ Λ := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk (c.val*g) : G ⧸ Λ) = QuotientGroup.mk (d.val*g) ↔ _
  rw [←Subgroup.mem_center_iff.mp (hC c.property) g,←Subgroup.mem_center_iff.mp (hC d.property) g,
    QuotientGroup.mk_mul_left_cancel_iff,QuotientGroup.eq]

/-- Projection that divides out the actual central subgroup of a
possibly disconnected group with a non-normal lattice. -/
abbrev centralCosetProjection : (G ⧸ Λ) → (G ⧸ (C ⊔ Λ)) :=
  Subgroup.quotientMapOfLE (show Λ ≤ C ⊔ Λ from le_sup_right)

theorem centralCosetProjection_surjective : Surjective (centralCosetProjection Λ C) := by
  intro z
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  exact ⟨QuotientGroup.mk g,rfl⟩

theorem centralCosetProjection_equivariant (g : G) (x : G ⧸ Λ) :
    centralCosetProjection Λ C (g • x) = g • centralCosetProjection Λ C x := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective x
  rfl

include hC in
theorem centralCosetProjection_fiber (x y : G ⧸ Λ) :
    centralCosetProjection Λ C x = centralCosetProjection Λ C y ↔ ∃ c : C, c.val • x = y := by
  let : C.Normal := Subgroup.normal_of_le_center hC
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  change (QuotientGroup.mk a : G ⧸ (C ⊔ Λ)) = QuotientGroup.mk b ↔ _
  rw [QuotientGroup.eq,Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨c,hc,l,hl,he⟩
    have h : (c*a)*l = b := by
      rw [←Subgroup.mem_center_iff.mp (hC hc) a,mul_assoc,he,mul_inv_cancel_left]
    refine ⟨⟨c,hc⟩,?_⟩
    change (QuotientGroup.mk (c*a) : G ⧸ Λ) = QuotientGroup.mk b
    rw [←h,QuotientGroup.mk_mul_of_mem _ hl]
  · rintro ⟨c,h⟩
    change (QuotientGroup.mk (c.val*a) : G ⧸ Λ) = QuotientGroup.mk b at h
    rw [←Subgroup.mem_center_iff.mp (hC c.property) a,QuotientGroup.eq,mul_inv_rev] at h
    refine ⟨c.val,c.property,c.val⁻¹*(a⁻¹*b),?_,mul_inv_cancel_left _ _⟩
    simpa only [mul_assoc] using h

variable [(Λ.subgroupOf C).Normal]

/-- Genuine action of the compact central quotient when the subgroup
meets the lattice in a uniform discrete subgroup. -/
abbrev centralLatticeFiberAction : MulAction (C ⧸ Λ.subgroupOf C) (G ⧸ Λ) :=
  let f := (MulAction.toPermHom G (G ⧸ Λ)).comp C.subtype
  MulAction.compHom (G ⧸ Λ) (QuotientGroup.lift (Λ.subgroupOf C) f (by
    intro c hc
    apply Equiv.ext
    intro x
    change c.val • x = x
    have he : c.val⁻¹*(1:C).val ∈ Λ := by
      change c.val ∈ Λ at hc
      simpa only [Subgroup.coe_one,mul_one] using Λ.inv_mem hc
    simpa only [Subgroup.coe_one,one_smul] using (central_smul_eq_coset_iff Λ C hC c 1 x).mpr he))

theorem centralLatticeFiberAction_mk (d : C) (x : G ⧸ Λ) :
    letI := centralLatticeFiberAction Λ C hC
    (QuotientGroup.mk d : C ⧸ Λ.subgroupOf C) • x = d.val • x := rfl

theorem centralLatticeFiberAction_free (x : G ⧸ Λ) :
    letI := centralLatticeFiberAction Λ C hC
    Injective (fun u : C ⧸ Λ.subgroupOf C => u • x) := by
  let _ := centralLatticeFiberAction Λ C hC
  intro u v he
  obtain ⟨c,rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective v
  exact QuotientGroup.eq.mpr ((central_smul_eq_coset_iff Λ C hC c d x).mp he)

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [(Λ.subgroupOf C).Normal] [IsTopologicalGroup G] in
theorem continuous_centralCosetProjection : Continuous (centralCosetProjection Λ C) :=
  (QuotientGroup.isQuotientMap_mk Λ).continuous_iff.mpr QuotientGroup.continuous_mk

theorem continuous_centralLatticeFiberAction :
    letI := centralLatticeFiberAction Λ C hC
    ContinuousSMul (C ⧸ Λ.subgroupOf C) (G ⧸ Λ) := by
  let _ := centralLatticeFiberAction Λ C hC
  constructor
  rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
  exact (continuous_subtype_val.comp continuous_fst).smul continuous_snd

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology

variable {G : Type*} [Group G] (Λ S : Subgroup G) (hS : S ≤ Subgroup.normalizer (Λ : Set G))

private def inverseRightHom : S →* (Subgroup.normalizer (Λ : Set G)).op where
  toFun s := ⟨MulOpposite.op s.val⁻¹,hS (S.inv_mem s.property)⟩
  map_one' := Subtype.ext (congrArg MulOpposite.op inv_one)
  map_mul' x y := Subtype.ext (congrArg MulOpposite.op (mul_inv_rev x.val y.val))

variable [(Λ.subgroupOf S).Normal]

/-- The right action of a subgroup of the normalizer on ambient left cosets,
factored by the stabilizer. The inverse makes this a left action. -/
abbrev normalizerCosetFiberAction : MulAction (S ⧸ Λ.subgroupOf S) (G ⧸ Λ) :=
  let f := (MulAction.toPermHom (Subgroup.normalizer (Λ : Set G)).op (G ⧸ Λ)).comp (inverseRightHom Λ S hS)
  MulAction.compHom (G ⧸ Λ) (QuotientGroup.lift (Λ.subgroupOf S) f (by
    intro s hs
    apply Equiv.ext
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    change (QuotientGroup.mk (g*s.val⁻¹) : G ⧸ Λ) = QuotientGroup.mk g
    exact QuotientGroup.mk_mul_of_mem g (Λ.inv_mem hs)))

theorem normalizerCosetFiberAction_mk (s : S) (g : G) :
    letI := normalizerCosetFiberAction Λ S hS
    (QuotientGroup.mk s : S ⧸ Λ.subgroupOf S) • (QuotientGroup.mk g : G ⧸ Λ) =
      QuotientGroup.mk (g*s.val⁻¹) := rfl

theorem normalizerCosetFiberAction_free (x : G ⧸ Λ) :
    letI := normalizerCosetFiberAction Λ S hS
    Injective (fun u : S ⧸ Λ.subgroupOf S => u • x) := by
  let _ := normalizerCosetFiberAction Λ S hS
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  intro u v h
  obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective v
  change (QuotientGroup.mk (g*s.val⁻¹) : G ⧸ Λ) = QuotientGroup.mk (g*t.val⁻¹) at h
  apply inv_injective
  change (QuotientGroup.mk s⁻¹ : S ⧸ Λ.subgroupOf S) = QuotientGroup.mk t⁻¹
  have he : (QuotientGroup.mk s.val⁻¹ : G ⧸ Λ) = QuotientGroup.mk t.val⁻¹ :=
    QuotientGroup.mk_mul_left_cancel_iff.mp h
  exact QuotientGroup.eq.mpr (show (s.val⁻¹)⁻¹*t.val⁻¹ ∈ Λ from QuotientGroup.eq.mp he)

theorem normalizerCosetFiberAction_commute (g : G) (u : S ⧸ Λ.subgroupOf S) :
    letI := normalizerCosetFiberAction Λ S hS
    Function.Commute (fun x : G ⧸ Λ => g • x) (fun x => u • x) := by
  let _ := normalizerCosetFiberAction Λ S hS
  obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective u
  intro x
  obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective x
  exact congrArg QuotientGroup.mk (mul_assoc g v s.val⁻¹).symm

theorem normalizerCosetFiberAction_fiber (hΛ : Λ ≤ S) (x y : G ⧸ Λ) :
    letI := normalizerCosetFiberAction Λ S hS
    Subgroup.quotientMapOfLE hΛ x = Subgroup.quotientMapOfLE hΛ y ↔
      ∃ u : S ⧸ Λ.subgroupOf S, u • x = y := by
  let _ := normalizerCosetFiberAction Λ S hS
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective y
  change (QuotientGroup.mk g : G ⧸ S) = QuotientGroup.mk v ↔ _
  rw [QuotientGroup.eq]
  constructor
  · intro h
    let s : S := ⟨g⁻¹*v,h⟩
    refine ⟨QuotientGroup.mk s⁻¹,?_⟩
    change (QuotientGroup.mk (g*(s.val⁻¹)⁻¹) : G ⧸ Λ) = QuotientGroup.mk v
    rw [inv_inv,mul_inv_cancel_left]
  · rintro ⟨u,hu⟩
    obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective u
    change (QuotientGroup.mk (g*s.val⁻¹) : G ⧸ Λ) = QuotientGroup.mk v at hu
    have he := congrArg (Subgroup.quotientMapOfLE hΛ) hu
    change (QuotientGroup.mk (g*s.val⁻¹) : G ⧸ S) = QuotientGroup.mk v at he
    exact QuotientGroup.eq.mp ((QuotientGroup.mk_mul_of_mem g (S.inv_mem s.property)).symm.trans he)

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_normalizerCosetFiberAction :
    letI := normalizerCosetFiberAction Λ S hS
    ContinuousSMul (S ⧸ Λ.subgroupOf S) (G ⧸ Λ) := by
  let _ := normalizerCosetFiberAction Λ S hS
  constructor
  rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  exact QuotientGroup.continuous_mk.comp (continuous_snd.mul (continuous_subtype_val.comp continuous_fst).inv)

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped ProbabilityTheory ENNReal

noncomputable section

variable {I X : Type*} [MeasurableSpace I] [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  {σ : Measure I} [IsProbabilityMeasure σ] {μ : Measure X} [IsProbabilityMeasure μ]

/-- An invariant family of probability laws whose mixture is ergodic
equals that same law for almost every parameter. No ergodicity or
continuity of the individual laws is needed. -/
theorem ae_invariant_family_of_ergodic_mixture (κ : Kernel I X) [IsMarkovKernel κ] {T : X → X}
    (hE : Ergodic T μ) (hT : ∀ᵐ i ∂σ, MeasurePreserving T (κ i) (κ i))
    (hm : κ ∘ₘ σ = μ) : ∀ᵐ i ∂σ, κ i = μ := by
  let (i : I) : IsProbabilityMeasure ((fun _ : I => μ) i) := inferInstanceAs (IsProbabilityMeasure μ)
  apply ae_eq_probability_laws (fun i => κ i) (fun _ => μ)
  intro s hs
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ.measurable_coe hs) measurable_const
  intro A _ _
  let ν := κ ∘ₘ (σ.restrict A)
  have ht : MeasurePreserving T ν ν := by
    refine ⟨hE.measurable,?_⟩
    ext B hB
    rw [Measure.map_apply hE.measurable hB]
    change (κ ∘ₘ σ.restrict A) (T ⁻¹' B) = (κ ∘ₘ σ.restrict A) B
    rw [Measure.bind_apply (hE.measurable hB) κ.aemeasurable,Measure.bind_apply hB κ.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hT.filter_mono (ae_mono Measure.restrict_le_self)] with i hi
    exact (Measure.map_apply hi.measurable hB).symm.trans (congrArg (fun ρ : Measure X => ρ B) hi.map_eq)
  have hac : ν ≪ μ := hm ▸ (Measure.absolutelyContinuous_restrict.comp_right κ)
  obtain ⟨c,hc⟩ := hE.eq_smul_of_absolutelyContinuous ht hac
  have hv : ν univ = σ A := by
    change (κ ∘ₘ σ.restrict A) univ = σ A
    rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
    simp
  have hmass : c = σ A := by
    rw [hc] at hv
    simpa only [smul_apply,measure_univ,smul_eq_mul,mul_one] using hv
  have hval : ν s = (σ A)*μ s := by rw [hc,smul_apply,smul_eq_mul,hmass]
  change (κ ∘ₘ σ.restrict A) s = _ at hval
  rw [Measure.bind_apply hs κ.aemeasurable] at hval
  simpa only [lintegral_const,Measure.restrict_apply_univ,mul_comm (μ s)] using hval

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped ProbabilityTheory

noncomputable section

variable {U X : Type*} [Group U] [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  [MulAction U X] [MeasurableSMul₂ U X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- Pushforwards of a law by vertical translations as a measurable kernel. -/
def translatedLawKernel : Kernel U X where
  toFun u := ν.map (fun x : X => u • x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hm (u : U) : Measurable (fun x : X => u • x) := measurable_const.smul measurable_id
    simp_rw [Measure.map_apply (hm _) hs]
    exact measurable_measure_prodMk_left ((measurable_fst.smul measurable_snd) hs)

instance : IsMarkovKernel (translatedLawKernel (U := U) ν) :=
  ⟨fun u => (Measure.isProbabilityMeasure_map_iff (show Measurable (fun x : X => u • x) from measurable_const.smul measurable_id).aemeasurable).mpr inferInstance⟩

omit [MeasurableSpace.CountablyGenerated X] in
theorem translatedLawKernel_mixture (σ : Measure U) [IsProbabilityMeasure σ] :
    translatedLawKernel (U := U) ν ∘ₘ σ = (σ.prod ν).map (fun z : U × X => z.1 • z.2) := by
  ext s hs
  have hm : Measurable (fun z : U × X => z.1 • z.2) := measurable_fst.smul measurable_snd
  rw [Measure.bind_apply hs (translatedLawKernel ν).aemeasurable,Measure.map_apply hm hs,Measure.prod_apply (hm hs)]
  apply lintegral_congr
  intro u
  exact Measure.map_apply (measurable_const.smul measurable_id) hs

/-- Vertical averaging of an invariant law to a vertical-invariant
ergodic law forces the two to coincide. The vertical action and the time
map need only be measurable and commute. -/
theorem stationary_law_eq_of_vertical_average {μ : Measure X} [IsProbabilityMeasure μ]
    (σ : Measure U) [IsProbabilityMeasure σ] {T : X → X} (hE : Ergodic T μ) (ht : MeasurePreserving T ν ν)
    (hc : ∀ u : U, Function.Commute T (fun x : X => u • x))
    (hv : ∀ u : U, MeasurePreserving (fun x : X => u • x) μ μ)
    (havg : (σ.prod ν).map (fun z : U × X => z.1 • z.2) = μ) : ν = μ := by
  let κ := translatedLawKernel (U := U) ν
  have hp (u : U) : MeasurePreserving (fun x : X => u • x) ν (κ u) := ⟨measurable_const.smul measurable_id,rfl⟩
  have hT (u : U) : MeasurePreserving T (κ u) (κ u) := (hp u).of_semiconj ht (hc u).symm ht.measurable
  obtain ⟨u,hu⟩ := (ae_invariant_family_of_ergodic_mixture κ hE (ae_of_all _ hT)
    ((translatedLawKernel_mixture ν σ).trans havg)).exists
  have h := (hv u⁻¹).comp (show MeasurePreserving (fun x : X => u • x) ν μ from hu ▸ hp u)
  have he : (fun x : X => u⁻¹ • x) ∘ (fun x : X => u • x) = id := funext fun x => inv_smul_smul u x
  simpa only [he,Measure.map_id] using h.map_eq

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {U X Y : Type*} [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableSpace X]
  [MeasurableSpace Y] [MulAction U X] [MeasurableSMul₂ U X]
  (m : Measure U) [IsProbabilityMeasure m] [m.IsMulRightInvariant]

/-- Right Haar translates of a whole transitive fiber have the same
law. Consequently the averaged measure of any law upstairs depends only
on its base marginal. -/
theorem fiber_average_eq_of_same_marginal (p : X → Y) (hp : Measurable p) (s : Y → X) (hs : Measurable s)
    (hr : RightInverse s p) (htrans : ∀ x y : X, p x = p y → ∃ u : U, u • x = y)
    (ν μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hbase : ν.map p = μ.map p) :
    (m.prod ν).map (fun z : U × X => z.1 • z.2) = (m.prod μ).map (fun z : U × X => z.1 • z.2) := by
  ext B hB
  let f (x : X) := m ((fun g : U => g • x) ⁻¹' B)
  have hm : Measurable f := measurable_measure_prodMk_right ((measurable_fst.smul measurable_snd) hB)
  have he (x : X) : f (s (p x)) = f x := by
    obtain ⟨u,hu⟩ := htrans x (s (p x)) (hr (p x)).symm
    rw [←hu]
    change m ((fun g : U => g • (u • x)) ⁻¹' B) = m ((fun g : U => g • x) ⁻¹' B)
    have hm' : MeasurableSet ((fun g : U => g • x) ⁻¹' B) := (measurable_id.smul measurable_const) hB
    have eq := (measurePreserving_mul_right m u).measure_preimage hm'.nullMeasurableSet
    simpa only [preimage_preimage,comp_def,mul_smul] using eq
  have ha : Measurable (fun z : U × X => z.1 • z.2) := measurable_fst.smul measurable_snd
  rw [Measure.map_apply ha hB,Measure.map_apply ha hB,Measure.prod_apply_symm (ha hB),Measure.prod_apply_symm (ha hB)]
  change ∫⁻ x, f x ∂ν = ∫⁻ x, f x ∂μ
  calc
    _ = ∫⁻ y, f (s y) ∂ν.map p := by
      rw [lintegral_map (show Measurable (fun y => f (s y)) from hm.comp hs) hp]
      simp only [he]
    _ = ∫⁻ y, f (s y) ∂μ.map p := by rw [hbase]
    _ = _ := by
      rw [lintegral_map (show Measurable (fun y => f (s y)) from hm.comp hs) hp]
      simp only [he]

include m in
/-- A time-invariant law above the same base as an ergodic,
vertical-invariant law coincides with it, for a transitive compact group
fiber with a measurable section. Applied over a uniquely ergodic base
this gives unique ergodicity of the extension. -/
theorem unique_invariant_lift_over_compact_fibers [MeasurableSpace.CountablyGenerated X]
    (p : X → Y) (hp : Measurable p) (s : Y → X) (hs : Measurable s) (hr : RightInverse s p)
    (htrans : ∀ x y : X, p x = p y → ∃ u : U, u • x = y) {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hbase : ν.map p = μ.map p)
    {T : X → X} (hE : Ergodic T μ) (ht : MeasurePreserving T ν ν) (hc : ∀ u : U, Function.Commute T (fun x : X => u • x))
    (hv : ∀ u : U, MeasurePreserving (fun x : X => u • x) μ μ) : ν = μ := by
  apply stationary_law_eq_of_vertical_average ν m hE ht hc hv
  rw [fiber_average_eq_of_same_marginal m p hp s hs hr htrans ν μ hbase,←translatedLawKernel_mixture]
  ext B hB
  rw [Measure.bind_apply hB (translatedLawKernel μ).aemeasurable]
  have h (u : U) : translatedLawKernel μ u B = μ B := congrArg (fun κ : Measure X => κ B) (hv u).map_eq
  simp only [h,lintegral_const,measure_univ,mul_one]

include m in
/-- Unique ergodicity lifts through a continuous compact metric extension
with transitive compact group fibers as soon as the given invariant law
upstairs is ergodic. The section and the marginal of each competing
invariant law are obtained from the hypotheses on the base. -/
theorem unique_ergodic_compact_extension [MetricSpace X] [CompactSpace X] [Nonempty X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [BorelSpace Y]
    (p : X → Y) (hp : Continuous p) (hsur : Surjective p)
    (htrans : ∀ x y : X, p x = p y → ∃ u : U, u • x = y) {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {T : X → X} {S : Y → Y}
    (hS : Measurable S) (hcomm : Semiconj p T S)
    (hbase : ∀ τ : Measure Y, IsProbabilityMeasure τ → MeasurePreserving S τ τ → τ = μ.map p)
    (hE : Ergodic T μ) (ht : MeasurePreserving T ν ν)
    (hc : ∀ u : U, Function.Commute T (fun x : X => u • x))
    (hv : ∀ u : U, MeasurePreserving (fun x : X => u • x) μ μ) : ν = μ := by
  obtain ⟨s,hs,hr⟩ := exists_borel_section_of_compact hp hsur
  have hpm : MeasurePreserving p ν (ν.map p) := ⟨hp.measurable,rfl⟩
  exact unique_invariant_lift_over_compact_fibers m p hp.measurable s hs hr htrans
    (hbase _ ((Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance)
      (hpm.of_semiconj ht hcomm hS)) hE ht hc hv

end

end OddLogChowla

end
