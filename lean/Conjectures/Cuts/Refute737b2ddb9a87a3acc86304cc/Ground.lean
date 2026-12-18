import Conjectures.Cuts.Refute737b2ddb9a87a3acc86304cc.RealCylinders
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.DiscreteSubset

-- SPDX-License-Identifier: Apache-2.0
-- Book 343, one-point filter construction. The input package is the
-- countably supported ideal with the coding property of Tsaban, section 4.
-- Its construction is separate; nothing about the D property is assumed.

open Set Topology Filter
open scoped Classical
noncomputable section
namespace B343

universe u

structure Recipe (I : Type u) [TopologicalSpace I] where
  supp : I → Set I
  inj : Function.Injective supp
  count : ∀ x, (supp x).Countable
  self : ∀ x, x ∉ supp x
  coord : ∀ i, IsClopen {x | i ∈ supp x}
  down : ∀ x s, s ⊆ supp x → ∃ y, supp y = s
  join : ∀ x y, ∃ z, supp x ∪ supp y ⊆ supp z
  absorb : ∀ D : Set I, IsClosed D → IsDiscrete D → ∃ y, D ⊆ supp y

variable {I : Type u} [TopologicalSpace I]

namespace Recipe

variable (M : Recipe I)

def Small (s : Set I) : Prop := ∃ x, s ⊆ M.supp x

lemma mono {s t : Set I} (hst : s ⊆ t) (ht : M.Small t) : M.Small s := by
  obtain ⟨x,hx⟩ := ht
  exact ⟨x,hst.trans hx⟩

lemma small_union {s t : Set I} (hs : M.Small s) (ht : M.Small t) : M.Small (s ∪ t) := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  obtain ⟨z,hz⟩ := M.join x y
  exact ⟨z,(union_subset_union hx hy).trans hz⟩

lemma small_empty : M.Small ∅ :=
  M.absorb ∅ isClosed_empty ⟨inferInstance⟩

inductive Ground (M : Recipe I) : Type u where
  | apex
  | pt (i : I)

open Ground

instance groundTopology : TopologicalSpace (Ground M) where
  IsOpen U := apex ∈ U → M.Small {i | pt i ∉ U}
  isOpen_univ := by
    intro _
    exact M.mono (fun i hi => (hi (mem_univ _)).elim) M.small_empty
  isOpen_inter := by
    intro U V hU hV h
    refine M.mono ?_ (M.small_union (hU h.1) (hV h.2))
    intro i hi
    by_cases hu : pt i ∈ U
    · exact Or.inr (fun hv => hi ⟨hu,hv⟩)
    · exact Or.inl hu
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨U,hu,hx⟩ := mem_sUnion.mp h
    refine M.mono ?_ (hS U hu hx)
    intro i hi
    show pt i ∉ U
    intro hU
    exact hi (mem_sUnion.mpr ⟨U,hu,hU⟩)

lemma ground_open (U : Set (Ground M)) :
    IsOpen U ↔ apex ∈ U → M.Small {i | pt i ∉ U} := Iff.rfl

variable [T1Space I]

instance groundT1 : T1Space (Ground M) where
  t1 := by
    intro x
    refine ⟨(M.ground_open _).mpr ?_⟩
    cases x with
    | apex => exact fun h => (h (mem_singleton _)).elim
    | pt i =>
      intro _
      have hs : M.Small {i} := M.absorb {i} isClosed_singleton (finite_singleton i).isDiscrete
      apply M.mono _ hs
      intro j hj
      simpa using hj

instance groundT35 : T35Space (Ground M) := by
  letI : ZeroDimensionalSpace (Ground M) := by
    rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun (W : Set (Ground M)) (hs : IsClopen W) => hs.2)
    intro x U hx ho
    cases x with
    | apex =>
      exact ⟨U,⟨⟨(M.ground_open _).mpr (fun h => (h hx).elim)⟩,ho⟩,hx,Subset.rfl⟩
    | pt i =>
      exact ⟨{pt i},⟨isClosed_singleton,(M.ground_open _).mpr (by simp)⟩,
        mem_singleton _,singleton_subset_iff.mpr hx⟩
  infer_instance

lemma cont_iff (f : Ground M → ℝ) : Continuous f ↔
    ∀ δ : ℝ, 0 < δ → M.Small {i | δ ≤ |f (pt i) - f apex|} := by
  constructor
  · intro hf δ hδ
    have ho : IsOpen (f ⁻¹' Metric.ball (f apex) δ) := Metric.isOpen_ball.preimage hf
    have hap : apex ∈ f ⁻¹' Metric.ball (f apex) δ := by
      exact (show f apex ∈ Metric.ball (f apex) δ from Metric.mem_ball_self hδ)
    have h := (M.ground_open _).mp ho hap
    refine M.mono ?_ h
    intro i hi hmem
    have hl : dist (f (pt i)) (f apex) < δ := Metric.mem_ball.mp hmem
    rw [Real.dist_eq] at hl
    exact hl.not_ge hi
  · intro h
    apply continuous_def.mpr
    intro U hU
    apply (M.ground_open _).mpr
    intro hu
    obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp hU (f apex) hu
    refine M.mono ?_ (h δ hδ)
    intro i hi
    change δ ≤ |f (pt i) - f apex|
    apply le_of_not_gt
    intro hlt
    exact hi (hb (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hlt)))

abbrev Cp := {f : Ground M → ℝ // Continuous f}

def checkSet (s : Set (Ground M)) : Prop := M.Small {i | pt i ∈ s}

lemma cap [LindelofSpace I] : Avoiding M.checkSet := by
  intro n T hw
  let V := fun t : T => {x : I | ∀ k, t.val k ∉ insert apex (pt '' M.supp x)}
  have hV : ∀ t, IsOpen (V t) := by
    intro t
    have ha : ∀ a : Ground M, IsOpen {x : I | a ∉ insert apex (pt '' M.supp x)} := by
      intro a
      cases a with
      | apex => simp
      | pt i =>
        have he : {x : I | (pt i : Ground M) ∉ insert apex (pt '' M.supp x)} =
            {x : I | i ∈ M.supp x}ᶜ := by ext; simp
        rw [he]
        exact (M.coord i).1.isOpen_compl
    have he : V t = ⋂ k, {x : I | t.val k ∉ insert apex (pt '' M.supp x)} := by
      ext; simp only [V, mem_setOf_eq, mem_iInter]
    rw [he]
    exact isOpen_iInter_of_finite fun k => ha _
  have hv : (univ : Set I) ⊆ ⋃ t, V t := by
    intro x _
    obtain ⟨t,ht,h⟩ := hw (insert apex (pt '' M.supp x)) (((M.count x).image _).insert _)
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,h⟩
  obtain ⟨B,hB,hs⟩ := isLindelof_univ.elim_countable_subcover V hV hv
  refine ⟨Subtype.val '' B,image_subset_iff.mpr (fun t _ => t.property),hB.image _,?_⟩
  rintro s ⟨x,hx⟩
  obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  refine ⟨_,mem_image_of_mem _ ht,fun k hk => h k ?_⟩
  cases htk : t.val k with
  | apex => exact mem_insert _ _
  | pt i =>
    rw [htk] at hk
    exact mem_insert_of_mem _ (mem_image_of_mem _ (hx hk))

def shift (x : Ground M → ℝ) : Ground M → ℝ
  | apex => x apex
  | pt i => x (pt i) + x apex

lemma shift_cont (x : RealPart M.checkSet) : Continuous (M.shift x.val) := by
  apply (M.cont_iff _).mpr
  intro δ hδ
  refine M.mono ?_ (x.property δ hδ)
  intro i hi
  change δ ≤ |x.val (pt i)|
  change δ ≤ |x.val (pt i) + x.val apex - x.val apex| at hi
  rwa [add_sub_cancel_right] at hi

theorem cp_lindelof [LindelofSpace I] : LindelofSpace M.Cp := by
  have hm : ∀ ⦃s t : Set (Ground M)⦄, s ⊆ t → M.checkSet t → M.checkSet s :=
    fun _ _ hs h => M.mono (fun _ hi => hs hi) h
  letI : LindelofSpace (RealPart M.checkSet) :=
    isLindelof_iff_lindelofSpace.mp (realPart_lindelof hm M.cap)
  let f : RealPart M.checkSet → M.Cp := fun x => ⟨M.shift x.val,M.shift_cont x⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    have hev (b : Ground M) : Continuous (fun x : RealPart M.checkSet => x.val b) :=
      (continuous_apply b).comp continuous_subtype_val
    cases a with
    | apex => exact hev apex
    | pt i => exact (hev (pt i)).add (hev apex)
  have hsur : Function.Surjective f := by
    intro g
    let x : Ground M → ℝ
      | apex => g.val apex
      | pt i => g.val (pt i) - g.val apex
    have hx : x ∈ RealPart M.checkSet := fun δ hδ => (M.cont_iff _).mp g.property δ hδ
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    funext a
    cases a with
    | apex => rfl
    | pt i => exact sub_add_cancel _ _
  apply isLindelof_univ_iff.mp
  rw [← hsur.range_eq, ← image_univ]
  exact isLindelof_univ.image hf

end Recipe
end B343
end

