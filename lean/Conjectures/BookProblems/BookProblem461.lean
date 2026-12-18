import Mathlib

/-!
Cofinal Kurepa families and locally metrizable ω-bounded spaces

The goal is the platform's version of Open Problems in Topology II, question 461.
For the forward construction see P. Nyikos, *Generalized Kurepa and MAD Families
and Topology*, Theorem 1.2 (a) ⇒ (b).  The reverse direction here does NOT assume
zero dimensionality: instead of compact clopen sets it uses a system of sets
sandwiched between compacta and arbitrary open neighborhoods.  A coherent
extension on a new chart only needs a compact exhaustion of its intersection
with the old open domain, not of the entire old domain.
-/


namespace NyikosForward461

open Cardinal TopologicalSpace Topology Set
noncomputable section

variable {Y : Type} {F : Set (Set Y)}

/-- Membership in a family of sets, recorded by its Boolean coordinates. -/
def evalF (F : Set (Set Y)) (y : Y) (i : F) : Bool := by
  classical
  exact decide (y ∈ i.val)

lemma eval_true (y : Y) (i : F) : evalF F y i = true ↔ y ∈ i.val := by
  classical
  exact decide_eq_true_iff

/-- The closure of the membership vectors, with the zero vector removed. -/
def carrier (F : Set (Set Y)) : Set (F → Bool) :=
  {x | x ∈ closure (range (evalF F)) ∧ ∃ i, x i = true}

abbrev Space (F : Set (Set Y)) := ↥(carrier F)

def patch (i : F) : Set (Space F) := {x | x.val i = true}

lemma continuous_coord (i : F) : Continuous (fun z : F → Bool => z i) := continuous_apply i

lemma patch_open (i : F) : IsOpen (patch i) :=
  (isOpen_discrete ({true} : Set Bool)).preimage ((continuous_coord i).comp continuous_subtype_val)

lemma patch_compact (i : F) : IsCompact (patch i) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have h : Subtype.val '' patch i =
      closure (range (evalF F)) ∩ {x : F → Bool | x i = true} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property.1, hy⟩
    · rintro ⟨hx, hi⟩
      exact ⟨⟨x, hx, i, hi⟩, hi, rfl⟩
  rw [h]
  exact (isClosed_closure.inter (isClosed_eq (continuous_coord i) continuous_const)).isCompact

lemma set_mono_of_patch_mono {i j : F} (h : patch i ⊆ patch j) : i.val ⊆ j.val := by
  intro y hy
  have hi := (eval_true y i).mpr hy
  let x : Space F := ⟨evalF F y, subset_closure (mem_range_self y), i, hi⟩
  exact (eval_true y j).mp (h (show x ∈ patch i from hi))

lemma patch_injective : Function.Injective (patch (F := F)) := by
  intro i j h
  exact Subtype.ext (Set.Subset.antisymm (set_mono_of_patch_mono h.le)
    (set_mono_of_patch_mono h.ge))

/-- On one compact patch, coordinates depend only on their traces on that patch. -/
lemma trace_eq (i j k : F) (he : i.val ∩ j.val = i.val ∩ k.val)
    (x : Space F) (hx : x ∈ patch i) : x.val j = x.val k := by
  let S : Set (F → Bool) := {z | z i ≠ true} ∪ {z | z j = z k}
  have hc : IsClosed S :=
    ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_coord i)).isClosed_compl.union
      (isClosed_eq (continuous_coord j) (continuous_coord k))
  have hs : range (evalF F) ⊆ S := by
    rintro _ ⟨y, rfl⟩
    by_cases hy : y ∈ i.val
    · right
      change evalF F y j = evalF F y k
      rw [Bool.eq_iff_iff, eval_true, eval_true]
      have hm := Set.ext_iff.mp he y
      simpa only [mem_inter_iff, hy, true_and] using hm
    · left
      exact mt (eval_true y i).mp hy
  exact (closure_minimal hs hc x.property.1).resolve_left (fun hn => hn hx)

lemma patch_mono {i j : F} (h : i.val ⊆ j.val) : patch i ⊆ patch j := by
  intro x hx
  have e : i.val ∩ i.val = i.val ∩ j.val := by
    rw [inter_self, inter_eq_self_of_subset_left h]
  exact (trace_eq i i j e x hx).symm.trans (show x.val i = true from hx)

lemma patch_metrizable (i : F) (ht : ((fun s => i.val ∩ s) '' F).Countable) :
    MetrizableSpace ↥(patch i) := by
  let T : Set (Set Y) := (fun s => i.val ∩ s) '' F
  let : Countable ↥T := ht.to_subtype
  have hrep : ∀ t : T, ∃ j : F, i.val ∩ j.val = t.val := by
    intro t
    obtain ⟨s, hs, e⟩ := t.property
    exact ⟨⟨s, hs⟩, e⟩
  choose r hr using hrep
  let g : ↥(patch i) → T → Bool := fun x t => x.val.val (r t)
  have hg : Continuous g := continuous_pi fun t =>
    (continuous_coord (r t)).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hinj : Function.Injective g := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    funext j
    let t : T := ⟨i.val ∩ j.val, j.val, j.property, rfl⟩
    have h : i.val ∩ (r t).val = i.val ∩ j.val := hr t
    exact (trace_eq i (r t) j h x.val x.property).symm.trans
      ((congrFun e t).trans (trace_eq i (r t) j h y.val y.property))
  let : CompactSpace ↥(patch i) := isCompact_iff_compactSpace.mp (patch_compact i)
  exact (hg.isClosedEmbedding hinj).isEmbedding.metrizableSpace

lemma closure_compact (hc : ∀ s ∈ F, s.Countable ∧ s.Infinite)
    (hcof : ∀ a : Set Y, a.Countable → ∃ s ∈ F, a ⊆ s)
    (s : Set (Space F)) (hs : s.Countable) : IsCompact (closure s) := by
  let : Countable ↥s := hs.to_subtype
  choose j hj using (fun x : s => x.val.property.2)
  let W := ⋃ x : s, (j x).val
  have hw : W.Countable := countable_iUnion fun x : s => (hc _ (j x).property).1
  obtain ⟨v, hv, hwv⟩ := hcof W hw
  let i : F := ⟨v, hv⟩
  have hsi : s ⊆ patch i := by
    intro x hx
    have h : (j ⟨x, hx⟩).val ⊆ i.val :=
      (subset_iUnion (fun z : s => (j z).val) ⟨x, hx⟩).trans hwv
    exact patch_mono (i := j ⟨x, hx⟩) (j := i) h (hj ⟨x, hx⟩)
  exact (patch_compact i).of_isClosed_subset isClosed_closure
    (closure_minimal hsi (patch_compact i).isClosed)

/-- Every compact open is determined by a finite family of basis elements. -/
lemma finite_union_of_compact_open {Z : Type} [TopologicalSpace Z] {B : Set (Set Z)}
    (hb : IsTopologicalBasis B) {s : Set Z} (ho : IsOpen s) (hc : IsCompact s) :
    ∃ t : Finset B, s = ⋃ b ∈ t, b.val := by
  classical
  let V : Set ↥B := {b | b.val ⊆ s}
  have hcover : s ⊆ ⋃ b ∈ V, b.val := by
    intro x hx
    obtain ⟨U, hU, hxU, hUs⟩ := hb.isOpen_iff.mp ho x hx
    exact mem_iUnion₂.mpr ⟨⟨U, hU⟩, hUs, hxU⟩
  obtain ⟨W, hWV, hw, hW⟩ := hc.elim_finite_subcover_image (b := V) (c := Subtype.val)
    (fun b _ => hb.isOpen b.property) hcover
  refine ⟨hw.toFinset, ?_⟩
  have he : s = ⋃ b ∈ W, b.val := Set.Subset.antisymm hW
    (iUnion₂_subset fun _ h => hWV h)
  simpa only [Set.Finite.mem_toFinset] using he

lemma patch_weight_lower [Infinite ↥F] {B : Set (Set (Space F))}
    (hb : IsTopologicalBasis B) : (Cardinal.mk F) ≤ (Cardinal.mk B) := by
  choose t ht using (fun i : F =>
    finite_union_of_compact_open hb (patch_open i) (patch_compact i))
  have hinj : Function.Injective t := by
    intro i j e
    apply patch_injective
    rw [ht i, ht j, e]
  have : Infinite ↥B := by
    apply not_finite_iff_infinite.mp
    intro hf
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite ↥F) (Finite.of_injective t hinj)
  rw [← mk_finset_of_infinite ↥B]
  exact mk_le_of_injective hinj

/-- A cylinder in the Boolean cube is coded by a finite set of coordinate conditions. -/
def cylinders (I : Type) : Set (Set (I → Bool)) :=
  {s | ∃ (U : I → Set Bool) (t : Finset I), (∀ i ∈ t, IsOpen (U i)) ∧
    s = (t : Set I).pi U}

lemma cylinders_basis (I : Type) : IsTopologicalBasis (cylinders I) :=
  isTopologicalBasis_pi (X := fun _ : I => Bool)
    (T := fun _ => {U | IsOpen U}) (fun _ => isTopologicalBasis_opens)

lemma cylinders_bound (I : Type) [Infinite I] : (Cardinal.mk (cylinders I)) ≤ (Cardinal.mk I) := by
  classical
  let box : Finset (I × Set Bool) → Set (I → Bool) :=
    fun l => {x | ∀ u ∈ l, x u.1 ∈ u.2}
  have hsub : cylinders I ⊆ range box := by
    rintro s ⟨U, t, _, rfl⟩
    refine ⟨t.image (fun i => (i, U i)), ?_⟩
    ext x
    simp [box, Set.mem_pi]
  refine (mk_le_mk_of_subset hsub).trans (mk_range_le.trans ?_)
  rw [mk_finset_of_infinite, mk_prod, lift_id, lift_id]
  exact (Cardinal.mul_eq_left (aleph0_le_mk I) (mk_le_aleph0.trans (aleph0_le_mk I))
    (mk_ne_zero_iff.mpr inferInstance)).le

lemma weight [Infinite ↥F] :
    IsLeast {c | ∃ B : Set (Set (Space F)), IsTopologicalBasis B ∧ (Cardinal.mk B) = c} (Cardinal.mk F) := by
  constructor
  · let B := (Set.preimage (Subtype.val : Space F → (F → Bool))) '' (cylinders ↥F)
    have hb : IsTopologicalBasis B :=
      isTopologicalBasis_subtype (cylinders_basis ↥F) (fun x => x ∈ carrier F)
    have hu : (Cardinal.mk B) ≤ (Cardinal.mk F) := mk_image_le.trans (cylinders_bound ↥F)
    exact ⟨B, hb, le_antisymm hu (patch_weight_lower hb)⟩
  · rintro _ ⟨B, hb, rfl⟩
    exact patch_weight_lower hb

lemma realize (κ : Cardinal.{0}) (hκ : Cardinal.aleph0 ≤ κ) :
    (∃ (Y : Type) (F : Set (Set Y)),
      ((∀ s ∈ F, s.Countable ∧ s.Infinite) ∧
        ∀ a : Set Y, a.Countable →
          (∃ s ∈ F, a ⊆ s) ∧ (Set.image (fun s ↦ a ∩ s) F).Countable) ∧
        (Cardinal.mk F) = κ) →
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧
      (∀ s : Set X, s.Countable → IsCompact (closure s)) ∧
      (∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ TopologicalSpace.MetrizableSpace U) ∧
      IsLeast {c | ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
        (Cardinal.mk B) = c} κ := by
  rintro ⟨Y, F, ⟨hc, htr⟩, rfl⟩
  have : Infinite ↥F := aleph0_le_mk_iff.mp hκ
  refine ⟨Space F, inferInstance, inferInstance,
    closure_compact hc (fun a ha => (htr a ha).1), ?_, weight⟩
  intro x
  obtain ⟨i, hi⟩ := x.property.2
  exact ⟨patch i, hi, patch_open i,
    patch_metrizable i (htr i.val (hc i.val i.property).1).2⟩

end
end NyikosForward461


open Set TopologicalSpace Topology
namespace Atlas461

variable {X : Type}

def fu (F : Set (Set X)) : Set (Set X) :=
  {a | ∃ t : Set (Set X), t.Finite ∧ t ⊆ F ∧ ⋃₀ t = a}

def cut (K : Set X) (F : Set (Set X)) : Set (Set X) :=
  (fun s => K ∩ s) '' F

lemma mem_fu {F : Set (Set X)} {a : Set X} (h : a ∈ F) : a ∈ fu F :=
  ⟨{a}, finite_singleton _, singleton_subset_iff.mpr h, sUnion_singleton _⟩

lemma fu_empty (F : Set (Set X)) : ∅ ∈ fu F :=
  ⟨∅, finite_empty, empty_subset _, sUnion_empty⟩

lemma fu_union {F : Set (Set X)} {a b : Set X} (ha : a ∈ fu F) (hb : b ∈ fu F) :
    a ∪ b ∈ fu F := by
  obtain ⟨s, hs, hsF, rfl⟩ := ha
  obtain ⟨t, ht, htF, rfl⟩ := hb
  exact ⟨s ∪ t, hs.union ht, union_subset hsF htF, sUnion_union _ _⟩

lemma fu_ind {F : Set (Set X)} (P : Set X → Prop) (hp : ∀ s ∈ F, P s)
    (he : P ∅) (hu : ∀ a b, P a → P b → P (a ∪ b)) {s} (hs : s ∈ fu F) : P s := by
  obtain ⟨t, ht, htF, rfl⟩ := hs
  induction t, ht using Set.Finite.induction_on with
  | empty => rwa [sUnion_empty]
  | @insert a t _ _ ih =>
    rw [sUnion_insert]
    exact hu a (⋃₀ t) (hp _ (htF (mem_insert _ _))) (ih ((subset_insert _ _).trans htF))

lemma fu_count {F : Set (Set X)} (hF : F.Countable) : (fu F).Countable := by
  refine ((countable_ofPred_finite_subset hF).image sUnion).mono ?_
  rintro s ⟨t, ht, h, rfl⟩
  exact ⟨t, ⟨ht, h⟩, rfl⟩

lemma cut_union {K : Set X} {F : Set (Set X)} (he : ∅ ∈ F)
    (hu : ∀ a ∈ F, ∀ b ∈ F, a ∪ b ∈ F) {G : Set (Set X)}
    (h : cut K G ⊆ cut K F) : cut K (fu G) ⊆ cut K F := by
  rintro _ ⟨s, hs, rfl⟩
  refine fu_ind (fun t => K ∩ t ∈ cut K F) (fun a ha => h ⟨a, ha, rfl⟩)
    ⟨_, he, rfl⟩ ?_ hs
  intro a b ha hb
  obtain ⟨a', ha', ea⟩ := ha
  obtain ⟨b', hb', eb⟩ := hb
  refine ⟨_, hu _ ha' _ hb', ?_⟩
  change K ∩ (a' ∪ b') = K ∩ (a ∪ b)
  change K ∩ a' = K ∩ a at ea
  change K ∩ b' = K ∩ b at eb
  rw [inter_union_distrib_left, inter_union_distrib_left, ea, eb]

lemma cut_fu_count {K : Set X} {F : Set (Set X)} (hc : (cut K F).Countable) :
    (cut K (fu F)).Countable := by
  apply (fu_count hc).mono
  rintro _ ⟨s, hs, rfl⟩
  refine fu_ind (fun t => K ∩ t ∈ fu (cut K F))
    (fun a ha => mem_fu ⟨a, ha, rfl⟩) ?_ ?_ hs
  · rw [inter_empty]
    exact fu_empty _
  · intro a b ha hb
    rw [inter_union_distrib_left]
    exact fu_union ha hb

variable [TopologicalSpace X]

structure Atlas (X : Type) [TopologicalSpace X] where
  U : Set X
  F : Set (Set X)
  op : IsOpen U
  zero : ∅ ∈ F
  add : ∀ a ∈ F, ∀ b ∈ F, a ∪ b ∈ F
  supp : ∀ a ∈ F, ∃ C, IsCompact C ∧ a ⊆ C ∧ C ⊆ U
  patch : ∀ (K W : Set X), IsCompact K → K ⊆ U → IsOpen W → K ⊆ W → ∃ a ∈ F, K ⊆ a ∧ a ⊆ W
  small : ∀ K, IsCompact K → K ⊆ U → (cut K F).Countable

namespace Atlas

instance : Preorder (Atlas X) where
  le A B := A.U ⊆ B.U ∧ A.F ⊆ B.F ∧
    ∀ K, IsCompact K → K ⊆ A.U → cut K B.F ⊆ cut K A.F
  le_refl _ := ⟨Subset.rfl, Subset.rfl, fun _ _ _ => Subset.rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.1.trans g.2.1, fun K hk hu =>
    (g.2.2 K hk (hu.trans h.1)).trans (h.2.2 K hk hu)⟩

lemma usub {A B : Atlas X} (h : A ≤ B) : A.U ⊆ B.U := h.1
lemma fsub {A B : Atlas X} (h : A ≤ B) : A.F ⊆ B.F := h.2.1
lemma csub {A B : Atlas X} (h : A ≤ B) {K} (hk : IsCompact K) (hu : K ⊆ A.U) :
    cut K B.F ⊆ cut K A.F := h.2.2 K hk hu

instance : Nonempty (Atlas X) := by
  refine ⟨⟨∅, {∅}, isOpen_empty, mem_singleton _, ?_, ?_, ?_, ?_⟩⟩
  · rintro a (rfl : a = ∅) b (rfl : b = ∅)
    simp
  · rintro a (rfl : a = ∅)
    exact ⟨∅, isCompact_empty, Subset.rfl, Subset.rfl⟩
  · exact fun _ _ _ hs _ _ => ⟨∅, mem_singleton _, hs, empty_subset _⟩
  · exact fun _ _ _ => (countable_singleton _).image _

lemma chain_upper (c : Set (Atlas X)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    BddAbove c := by
  classical
  have : Nonempty c := hne.coe_sort
  let U := ⋃ A : c, A.val.U
  let F := ⋃ A : c, A.val.F
  have monoU (A : c) : A.val.U ⊆ U := subset_iUnion (fun B : c => B.val.U) A
  have monoF (A : c) : A.val.F ⊆ F := subset_iUnion (fun B : c => B.val.F) A
  have either (A B : c) : A.val ≤ B.val ∨ B.val ≤ A.val := hc.total A.property B.property
  have bdd {K} (hk : IsCompact K) (h : K ⊆ U) : ∃ A : c, K ⊆ A.val.U := by
    refine hk.elim_directed_cover (fun A : c => A.val.U) (fun A => A.val.op) h ?_
    intro A B
    rcases either A B with e | e
    · exact ⟨B, usub e, Subset.rfl⟩
    · exact ⟨A, Subset.rfl, usub e⟩
  have stable (A : c) {K} (hk : IsCompact K) (hu : K ⊆ A.val.U) :
      cut K F ⊆ cut K A.val.F := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨B, hb⟩ := mem_iUnion.mp hs
    rcases either A B with e | e
    · exact csub e hk hu ⟨_, hb, rfl⟩
    · exact ⟨_, fsub e hb, rfl⟩
  have he : ∅ ∈ F := by
    let A : c := Classical.choice inferInstance
    exact monoF A A.val.zero
  have plus : ∀ a ∈ F, ∀ b ∈ F, a ∪ b ∈ F := by
    intro a ha b hb
    obtain ⟨A, hA⟩ := mem_iUnion.mp ha
    obtain ⟨B, hB⟩ := mem_iUnion.mp hb
    rcases either A B with e | e
    · exact monoF B (B.val.add _ (fsub e hA) _ hB)
    · exact monoF A (A.val.add _ hA _ (fsub e hB))
  have hsupp : ∀ a ∈ F, ∃ C, IsCompact C ∧ a ⊆ C ∧ C ⊆ U := by
    intro a ha
    obtain ⟨A, hA⟩ := mem_iUnion.mp ha
    obtain ⟨C, hC, h, i⟩ := A.val.supp _ hA
    exact ⟨C, hC, h, i.trans (monoU A)⟩
  have hp : ∀ (K W : Set X), IsCompact K → K ⊆ U → IsOpen W → K ⊆ W →
      ∃ a ∈ F, K ⊆ a ∧ a ⊆ W := by
    intro K W hk h hw hkw
    obtain ⟨A, ha⟩ := bdd hk h
    obtain ⟨a, af, r⟩ := A.val.patch _ _ hk ha hw hkw
    exact ⟨_, monoF A af, r⟩
  have hsmall : ∀ K, IsCompact K → K ⊆ U → (cut K F).Countable := by
    intro K hk hu
    obtain ⟨A, ha⟩ := bdd hk hu
    exact (A.val.small K hk ha).mono (stable A hk ha)
  let M : Atlas X := ⟨U, F, isOpen_iUnion fun A : c => A.val.op, he, plus, hsupp, hp, hsmall⟩
  refine ⟨M, fun A ha => ?_⟩
  let B : c := ⟨A, ha⟩
  exact ⟨monoU B, monoF B, fun _ hk hu => stable B hk hu⟩

end Atlas
end Atlas461


open Set TopologicalSpace Topology
namespace Atlas461

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

omit [T2Space X] in
lemma exhaust {S : Set X} (ho : IsOpen S) [SecondCountableTopology S] :
    ∃ E : ℕ → Set X, E 0 = ∅ ∧ E 1 = ∅ ∧
      (∀ n, IsCompact (E n)) ∧ (∀ n, E n ⊆ S) ∧
      (∀ n, E n ⊆ interior (E (n+1))) ∧
      (∀ C : Set X, IsCompact C → C ⊆ S → ∃ n, C ⊆ E n) := by
  let : LocallyCompactSpace S := ho.locallyCompactSpace
  let K := (CompactExhaustion.choice S).shiftr.shiftr
  let E (n : ℕ) := Subtype.val '' K n
  refine ⟨E, image_empty _, image_empty _, fun n => (K.isCompact n).image continuous_subtype_val,
    ?_, ?_, ?_⟩
  · rintro n _ ⟨x, _, rfl⟩
    exact x.property
  · intro n
    exact (image_mono (K.subset_interior_succ n)).trans
      (interior_maximal (image_mono interior_subset)
        (ho.isOpenMap_subtype_val _ isOpen_interior))
  · intro C hC hS
    have hpre : IsCompact ((Subtype.val : S → X) ⁻¹' C) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hC
      · rwa [Subtype.range_coe]
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hpre
    exact ⟨n, fun x hx => ⟨⟨x, hS hx⟩, hn hx, rfl⟩⟩

namespace Atlas

lemma patch_big (A : Atlas X) {V K W D : Set X} (hv : IsOpen V)
    [SecondCountableTopology V] (hk : IsCompact K) (hw : IsOpen W)
    (hkw : K ⊆ W) (hwd : W ⊆ D) (hd : IsCompact D) (hdv : D ⊆ V) :
    ∃ a : Set X, K ⊆ a ∧ a ⊆ W ∧
      ∀ C : Set X, IsCompact C → C ⊆ A.U → C ∩ a ∈ cut C A.F := by
  classical
  have : SecondCountableTopology (A.U ∩ V : Set X) :=
    (IsEmbedding.inclusion inter_subset_right).secondCountableTopology
  obtain ⟨E, h0, h1, hc, hs, hi, hh⟩ := exhaust (A.op.inter hv)
  have hm : Monotone E := monotone_nat_of_le_succ fun n => (hi n).trans interior_subset
  have step (n : ℕ) : ∃ a ∈ A.F,
      (K ∩ E (n+2)) \ interior (E (n+1)) ⊆ a ∧ a ⊆ W \ E n := by
    refine A.patch _ _ ((hk.inter (hc _)).diff isOpen_interior)
      (fun _ hx => (hs _ hx.1.2).1) (hw.sdiff (hc n).isClosed) ?_
    exact fun _ hx => ⟨hkw hx.1.1, fun hn => hx.2 (hi n hn)⟩
  choose f hf hfk hfw using step
  let a := (K \ A.U) ∪ ⋃ n, f n
  have ha : K ⊆ a := by
    intro x hx
    by_cases hu : x ∈ A.U
    · have he : ∃ n, x ∈ E n := by
        obtain ⟨n, hn⟩ := hh {x} isCompact_singleton
          (singleton_subset_iff.mpr ⟨hu, hdv (hwd (hkw hx))⟩)
        exact ⟨n, hn (mem_singleton _)⟩
      have hz := Nat.find_spec he
      have hm' : ∀ {m}, m < Nat.find he → x ∉ E m := fun h => Nat.find_min he h
      apply Or.inr
      generalize Nat.find he = m at hz hm'
      match m with
      | 0 => simp [h0] at hz
      | 1 => simp [h1] at hz
      | n+2 =>
        exact mem_iUnion.mpr ⟨n, hfk n ⟨⟨hx, hz⟩,
          fun h => hm' (Nat.lt_succ_self _) (interior_subset h)⟩⟩
    · exact Or.inl ⟨hx, hu⟩
  refine ⟨a, ha, union_subset (fun _ h => hkw h.1)
    (iUnion_subset fun n _ h => (hfw n h).1), ?_⟩
  intro C hC hU
  obtain ⟨m, hm'⟩ := hh (C ∩ D) (hC.inter hd) (inter_subset_inter hU hdv)
  have fin : (⋃ n < m, f n) ∈ A.F := by
    clear hm'
    induction m with
    | zero => simpa using A.zero
    | succ n ih =>
      rw [Set.biUnion_lt_succ]
      exact A.add _ ih _ (hf n)
  refine ⟨_, fin, ?_⟩
  change C ∩ (⋃ n < m, f n) = C ∩ a
  ext x
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨n, _, hn⟩ := mem_iUnion₂.mp hy
    exact ⟨hx, Or.inr (mem_iUnion.mpr ⟨n, hn⟩)⟩
  · rintro ⟨hx, hy | hy⟩
    · exact False.elim (hy.2 (hU hx))
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    have lt : n < m := lt_of_not_ge fun e => (hfw n hn).2
      (hm e (hm' ⟨hx, hwd (hfw n hn).1⟩))
    exact ⟨hx, mem_iUnion₂.mpr ⟨n, lt, hn⟩⟩

lemma cut_new (A : Atlas X) {V : Set X} (hv : IsOpen V)
    [SecondCountableTopology V] (K : Set X) (hk : IsCompact K) (hu : K ⊆ A.U ∪ V) :
    (cut K A.F).Countable := by
  have : SecondCountableTopology (A.U ∩ V : Set X) :=
    (IsEmbedding.inclusion inter_subset_right).secondCountableTopology
  obtain ⟨E, -, -, hc, hs, -, hh⟩ := exhaust (A.op.inter hv)
  obtain ⟨D, hd, hl, hdu⟩ := exists_compact_between (hk.diff hv) A.op
    (fun _ hx => (hu hx.1).resolve_right hx.2)
  have small (n : ℕ) : (cut K (cut (D ∪ E n) A.F)).Countable :=
    (A.small _ (hd.union (hc _)) (union_subset hdu ((hs _).trans inter_subset_left))).image _
  refine (countable_iUnion small).mono ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨C, hC, haC, hCU⟩ := A.supp _ ha
  obtain ⟨n, hn⟩ := hh ((K ∩ C) \ interior D)
    ((hk.inter hC).diff isOpen_interior) (fun x h => ⟨hCU h.1.2,
      Classical.byContradiction fun hv' => h.2 (hl ⟨h.1.1, hv'⟩)⟩)
  refine mem_iUnion.mpr ⟨n, _, ⟨_, ha, rfl⟩, ?_⟩
  change K ∩ ((D ∪ E n) ∩ a) = K ∩ a
  ext x
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, or_iff_not_imp_left.mpr (fun he =>
      hn ⟨⟨hx, haC h⟩, fun he' => he (interior_subset he')⟩), h⟩

end Atlas
end Atlas461


open Set TopologicalSpace Topology
namespace Atlas461

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

lemma compact_basis {V : Set X} (hv : IsOpen V) [SecondCountableTopology V] :
    ∃ B : Set (Set X), B.Countable ∧
      ∀ K W : Set X, IsCompact K → K ⊆ V → IsOpen W → K ⊆ W →
        ∃ B₀ ∈ B, K ⊆ B₀ ∧ IsOpen B₀ ∧ IsCompact (closure B₀) ∧ closure B₀ ⊆ V ∩ W := by
  let B := (fun b => (Subtype.val : V → X) '' b) '' countableBasis V
  refine ⟨fu B, fu_count ((countable_countableBasis V).image _), ?_⟩
  intro K W hk hkv hw hkw
  obtain ⟨C, hc, hi, hs⟩ := exists_compact_between hk (hv.inter hw) (subset_inter hkv hkw)
  let T := {b ∈ B | b ⊆ interior C}
  have ho : ∀ b ∈ T, IsOpen b := by
    rintro _ ⟨⟨b, hb, rfl⟩, _⟩
    exact hv.isOpenMap_subtype_val b ((isBasis_countableBasis V).isOpen hb)
  have cover : K ⊆ ⋃ b ∈ T, b := by
    intro x hx
    obtain ⟨b, hb, hxb, hbc⟩ := (isBasis_countableBasis V).exists_subset_of_mem_open
      (a := (⟨x, hkv hx⟩ : V)) (hi hx : (⟨x, hkv hx⟩ : V) ∈ Subtype.val ⁻¹' interior C)
      (isOpen_interior.preimage continuous_subtype_val)
    exact mem_iUnion₂.mpr ⟨_, ⟨⟨_, hb, rfl⟩, image_subset_iff.mpr hbc⟩, mem_image_of_mem _ hxb⟩
  obtain ⟨S, ht, hf, hks⟩ := hk.elim_finite_subcover_image (c := id) ho cover
  have hsC : ⋃₀ S ⊆ C := sUnion_subset fun _ hb => (ht hb).2.trans interior_subset
  refine ⟨⋃₀ S, ⟨S, hf, fun _ h => (ht h).1, rfl⟩, ?_, isOpen_sUnion (fun _ h => ho _ (ht h)),
    hc.closure_of_subset hsC, (closure_minimal hsC hc.isClosed).trans hs⟩
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (hks hx)
  exact mem_sUnion.mpr ⟨b, hb, hxb⟩

namespace Atlas

lemma batch (A : Atlas X) {V : Set X} (hv : IsOpen V) [SecondCountableTopology V] :
    ∃ G : Set (Set X), G.Countable ∧
      (∀ a ∈ G, ∃ D, IsCompact D ∧ a ⊆ D ∧ D ⊆ V) ∧
      (∀ C, IsCompact C → C ⊆ A.U → cut C G ⊆ cut C A.F) ∧
      ∀ (K W : Set X), IsCompact K → K ⊆ V → IsOpen W → K ⊆ W →
        ∃ a ∈ G, K ⊆ interior a ∧ a ⊆ W := by
  classical
  obtain ⟨B, hb, hbasis⟩ := compact_basis hv
  let L := {p ∈ B ×ˢ B | IsCompact (closure p.1) ∧ IsOpen p.2 ∧
    closure p.1 ⊆ p.2 ∧ IsCompact (closure p.2) ∧ closure p.2 ⊆ V}
  have : Countable L := ((hb.prod hb).mono (sep_subset _ _)).to_subtype
  have h (p : L) : ∃ a : Set X, closure p.val.1 ⊆ a ∧ a ⊆ p.val.2 ∧
      ∀ C : Set X, IsCompact C → C ⊆ A.U → C ∩ a ∈ cut C A.F := by
    obtain ⟨hc, ho, hs, hk, ht⟩ := p.property.2
    exact A.patch_big hv hc ho hs subset_closure hk ht
  choose f h₁ h₂ h₃ using h
  refine ⟨range f, countable_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, p.property.2.2.2.2.1, (h₂ p).trans subset_closure, p.property.2.2.2.2.2⟩
  · rintro C hc hcu _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact h₃ p C hc hcu
  · intro K W hk hkv hw hkw
    obtain ⟨b, hbb, hkb, hbo, hbc, hbs⟩ := hbasis K W hk hkv hw hkw
    obtain ⟨c, hcb, hkc, hco, hcc, hcs⟩ := hbasis (closure b) W hbc
      (hbs.trans inter_subset_left) hw (hbs.trans inter_subset_right)
    let p : L := ⟨(b,c), ⟨hbb, hcb⟩, hbc, hco, hkc, hcc, hcs.trans inter_subset_left⟩
    exact ⟨_, mem_range_self p, hkb.trans (interior_maximal (subset_closure.trans (h₁ p)) hbo),
      (h₂ p).trans (subset_closure.trans (hcs.trans inter_subset_right))⟩

lemma enlarge (A : Atlas X) {V : Set X} (hv : IsOpen V) [SecondCountableTopology V] :
    ∃ M : Atlas X, A ≤ M ∧ V ⊆ M.U := by
  obtain ⟨G, hg, supp, compat, patch⟩ := A.batch hv
  let F := fu (A.F ∪ G)
  have fs : ∀ a ∈ F, ∃ D, IsCompact D ∧ a ⊆ D ∧ D ⊆ A.U ∪ V := by
    intro a ha
    refine fu_ind (fun b => ∃ D, IsCompact D ∧ b ⊆ D ∧ D ⊆ A.U ∪ V) ?_
      ⟨∅, isCompact_empty, Subset.rfl, empty_subset _⟩ ?_ ha
    · rintro t (h | h)
      · obtain ⟨C, hc, hs, ht⟩ := A.supp _ h
        exact ⟨C, hc, hs, ht.trans subset_union_left⟩
      · obtain ⟨C, hc, hs, ht⟩ := supp _ h
        exact ⟨C, hc, hs, ht.trans subset_union_right⟩
    · rintro a b ⟨C, hc, ha, hC⟩ ⟨D, hd, hb, hD⟩
      exact ⟨C ∪ D, hc.union hd, union_subset_union ha hb, union_subset hC hD⟩
  have fp : ∀ (K W : Set X), IsCompact K → K ⊆ A.U ∪ V → IsOpen W → K ⊆ W →
      ∃ a ∈ F, K ⊆ a ∧ a ⊆ W := by
    intro K W hk huv hw hkw
    obtain ⟨g, hgg, hkg, hgw⟩ := patch _ _ (hk.diff A.op)
      (fun _ h => (huv h.1).resolve_left h.2) hw (fun _ h => hkw h.1)
    obtain ⟨a, haf, hka, haw⟩ := A.patch _ _ (hk.diff isOpen_interior)
      (fun _ h => Classical.byContradiction fun hx => h.2 (hkg ⟨h.1, hx⟩)) hw
      (fun _ h => hkw h.1)
    refine ⟨a ∪ g, fu_union (mem_fu (Or.inl haf)) (mem_fu (Or.inr hgg)), ?_, union_subset haw hgw⟩
    intro x hx
    by_cases t : x ∈ interior g
    · exact Or.inr (interior_subset t)
    · exact Or.inl (hka ⟨hx,t⟩)
  have ft : ∀ K, IsCompact K → K ⊆ A.U ∪ V → (cut K F).Countable := by
    intro K hk hu
    apply cut_fu_count
    unfold cut
    rw [image_union]
    exact (A.cut_new hv K hk hu).union (hg.image _)
  let M : Atlas X := ⟨A.U ∪ V, F, A.op.union hv, fu_empty _, fun _ h _ g => fu_union h g,
    fs, fp, ft⟩
  refine ⟨M, ⟨subset_union_left, fun _ h => mem_fu (Or.inl h), ?_⟩, subset_union_right⟩
  intro K hk hu
  apply cut_union A.zero A.add (G := A.F ∪ G)
  rintro _ ⟨a, ha | ha, rfl⟩
  · exact ⟨a, ha, rfl⟩
  · exact compat K hk hu ⟨a, ha, rfl⟩

lemma full (h : ∀ x : X, ∃ V : Set X, x ∈ V ∧ IsOpen V ∧ SecondCountableTopology V) :
    ∃ A : Atlas X, A.U = univ := by
  obtain ⟨A, hA⟩ := zorn_le_nonempty (chain_upper (X := X))
  refine ⟨A, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨V, hx, hv, ht⟩ := h x
  obtain ⟨M, hm, hs⟩ := A.enlarge hv
  exact usub (hA hm) (hs hx)

end Atlas
end Atlas461


open Set TopologicalSpace Topology Filter
namespace Atlas461

variable {X : Type} [TopologicalSpace X]

def LocalMetric (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ MetrizableSpace U

def Charted (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ SecondCountableTopology U

def OmegaBound (X : Type) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, s.Countable → IsCompact (closure s)

lemma first_of_metric (h : LocalMetric X) : FirstCountableTopology X := by
  constructor
  intro x
  obtain ⟨U, hx, hu, hm⟩ := h x
  have e : map (Subtype.val : U → X) (𝓝 (⟨x,hx⟩ : U)) = 𝓝 x :=
    hu.isOpenEmbedding_subtypeVal.map_nhds_eq _
  rw [← e]
  infer_instance

lemma cc_of_bound (h : OmegaBound X) : CountablyCompactSpace X := by
  apply isCountablyCompact_univ_iff.mp
  apply IsCountablyCompact.of_seq_clusterPt
  intro f _
  obtain ⟨a, _, ha⟩ := (h _ (countable_range f)).isCountablyCompact.seq_clusterPt f
    (Eventually.of_forall fun n => subset_closure (mem_range_self n))
  exact ⟨a, mem_univ _, ha⟩

variable [T2Space X]

lemma shrink_closed (h : OmegaBound X) [FirstCountableTopology X]
    {x : X} {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ C ∈ 𝓝 x, IsClosed C ∧ C ⊆ U := by
  classical
  obtain ⟨s, hs⟩ := (𝓝 x).exists_antitone_basis
  by_contra hn
  have step (n : ℕ) : ∃ y ∈ closure (s n), y ∉ U :=
    not_subset.mp (fun ha => hn ⟨_, mem_of_superset (hs.toHasBasis.mem_of_mem (i := n) trivial)
      subset_closure, isClosed_closure, ha⟩)
  choose y hys hyu using step
  obtain ⟨a, _, φ, hφ, ht⟩ := (h _ (countable_range y)).tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  have hne : x ≠ a := by
    rintro rfl
    obtain ⟨n, hn⟩ := (ht.eventually hu).exists
    exact hyu (φ n) hn
  obtain ⟨V,W,hv,hw,hx,ha,hd⟩ := t2_separation hne
  obtain ⟨n, _, hn⟩ := hs.toHasBasis.mem_iff.mp (hv.mem_nhds hx)
  have hc : a ∈ closure V := by
    apply isClosed_closure.mem_of_tendsto ht
    exact (hφ.tendsto_atTop.eventually (eventually_ge_atTop n)).mono
      fun i hi => closure_mono ((hs.antitone hi).trans hn) (hys _)
  exact disjoint_left.mp (hd.symm.closure_right hw) ha hc

lemma local_of_metric (h : LocalMetric X) (hb : OmegaBound X) : LocallyCompactSpace X := by
  have : FirstCountableTopology X := first_of_metric h
  have : CountablyCompactSpace X := cc_of_bound hb
  constructor
  intro x W hw
  obtain ⟨U, hx, hu, hm⟩ := h x
  obtain ⟨C, hC, hc, ht⟩ := shrink_closed hb (inter_mem hw (hu.mem_nhds hx))
  have : MetrizableSpace C := (IsEmbedding.inclusion (ht.trans inter_subset_right)).metrizableSpace
  have : SeqCompactSpace C := isSeqCompact_iff_seqCompactSpace.mp hc.isCountablyCompact.isSeqCompact
  refine ⟨C, hC, ht.trans inter_subset_left, isCompact_iff_compactSpace.mpr ?_⟩
  exact isCompact_univ_iff.mp ((isSeqCompact_univ_iff.mpr inferInstance).isCompact)

omit [T2Space X] in
lemma charts_of_metric (h : LocalMetric X) [LocallyCompactSpace X] : Charted X := by
  intro x
  obtain ⟨U, hx, hu, hm⟩ := h x
  obtain ⟨C, hc, hi, hs⟩ := exists_compact_between isCompact_singleton hu
    (singleton_subset_iff.mpr hx)
  have : MetrizableSpace C := (IsEmbedding.inclusion hs).metrizableSpace
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have : SecondCountableTopology C := inferInstance
  exact ⟨interior C, hi (mem_singleton _), isOpen_interior,
    (IsEmbedding.inclusion (interior_subset (s := C))).secondCountableTopology⟩

end Atlas461


open Set TopologicalSpace Topology Cardinal
namespace Atlas461

variable {X I : Type} [TopologicalSpace X]

def Weight (X : Type) [TopologicalSpace X] (κ : Cardinal.{0}) : Prop :=
  IsLeast {c | ∃ B : Set (Set X), IsTopologicalBasis B ∧ ((Cardinal.mk B)) = c} κ

lemma chart_lower {κ : Cardinal.{0}} (hk : ℵ₀ < κ) (hw : Weight X κ)
    (V : I → Set X) (ho : ∀ i, IsOpen (V i)) (hc : ⋃ i, V i = Set.univ)
    (hs : ∀ i, SecondCountableTopology (V i)) : κ ≤ (Cardinal.mk I) := by
  let B (i : I) := image (Subtype.val : V i → X) '' countableBasis (V i)
  have hb : IsTopologicalBasis (⋃ i, B i) :=
    isTopologicalBasis_of_cover ho hc fun i => isBasis_countableBasis (V i)
  have h0 : κ ≤ (Cardinal.mk (⋃ i, B i)) := hw.2 ⟨_, hb, rfl⟩
  have h1 : κ ≤ max (Cardinal.mk I) ℵ₀ := by
    refine h0.trans ((mk_iUnion_le B).trans (Cardinal.mul_le_of_le (le_max_right _ _) (le_max_left _ _) ?_))
    apply ciSup_le' (fun i => ?_)
    exact (le_aleph0_iff_set_countable.mpr ((countable_countableBasis (V i)).image _)).trans
      (le_max_right _ _)
  exact (le_max_iff.mp h1).resolve_right hk.not_ge

lemma count_image_on_chart (V : I → Set X) (ho : ∀ i, IsOpen (V i))
    (q : X → I) (hq : ∀ x, x ∈ V (q x))
    (hmin : ∀ x i, x ∈ V i → ¬ WellOrderingRel i (q x))
    (C : Set X) [SecondCountableTopology C] : (q '' C).Countable := by
  classical
  let T := {b ∈ countableBasis C | ∃ i, b ⊆ (Subtype.val : C → X) ⁻¹' V i}
  have : Countable T := ((countable_countableBasis C).mono (sep_subset _ _)).to_subtype
  let S (b : T) := {i | b.val ⊆ (Subtype.val : C → X) ⁻¹' V i}
  let z (b : T) := WellOrderingRel.isWellOrder.wf.min (S b) b.property.2
  apply (countable_range z).mono
  rintro _ ⟨x,hx,rfl⟩
  let y : C := ⟨x,hx⟩
  obtain ⟨b,hb,hy,hs⟩ := (isBasis_countableBasis C).exists_subset_of_mem_open
    (show y ∈ Subtype.val ⁻¹' V (q x) from hq x)
    ((ho _).preimage continuous_subtype_val)
  let t : T := ⟨b, hb, q x, hs⟩
  refine ⟨t, ?_⟩
  exact WellOrderingRel.isWellOrder.wf.min_eq_of_forall_not_lt (s := S t)
    (m := q x) hs (fun i hi => hmin x i (hi hy))

lemma chart_upper {κ : Cardinal.{0}} (hw : Weight X κ)
    (V : I → Set X) (ho : ∀ i, IsOpen (V i))
    (q : X → I) (hq : ∀ x, x ∈ V (q x))
    (hmin : ∀ x i, x ∈ V i → ¬ WellOrderingRel i (q x))
    (r : range q → X) (hr : ∀ i, q (r i) = i.val) : (Cardinal.mk (range q)) ≤ κ := by
  classical
  obtain ⟨B,hb,rfl⟩ := hw.1
  choose b hbB hbr hbs using fun i : range q =>
    hb.exists_subset_of_mem_open (hq (r i)) (ho _)
  let f : range q → B := fun i => ⟨b i, hbB i⟩
  apply Cardinal.mk_le_of_injective (f := f)
  intro i j e
  have eb : b i = b j := congrArg Subtype.val e
  have hi : ¬ WellOrderingRel (q (r i)) (q (r j)) :=
    hmin (r j) _ (hbs i (eb.symm ▸ hbr j))
  have hj : ¬ WellOrderingRel (q (r j)) (q (r i)) :=
    hmin (r i) _ (hbs j (eb ▸ hbr i))
  apply Subtype.ext
  rw [← hr, ← hr]
  exact Std.Trichotomous.trichotomous _ _ hi hj

lemma local_rep {κ : Cardinal.{0}} (hk : ℵ₀ < κ) (hw : Weight X κ)
    [T2Space X] [LocallyCompactSpace X] (h : Charted X) :
    ∃ (Y : Type) (r : Y → X) (V : Y → Set X), (Cardinal.mk Y) = κ ∧
      (∀ i, IsOpen (V i)) ∧ (∀ i, IsCompact (closure (V i))) ∧
      (⋃ i, V i) = Set.univ ∧ ∀ K : Set X, IsCompact K → (r ⁻¹' K).Countable := by
  classical
  have ch (x : X) : ∃ U : Set X,
      x ∈ U ∧ IsOpen U ∧ SecondCountableTopology U ∧ IsCompact (closure U) := by
    obtain ⟨W,hx,ho,hs⟩ := h x
    obtain ⟨C,hc,hi,hwc⟩ := exists_compact_subset ho hx
    exact ⟨interior C, hi, isOpen_interior,
      (IsEmbedding.inclusion (interior_subset.trans hwc)).secondCountableTopology,
      hc.closure_of_subset interior_subset⟩
  choose V hV ho hs hc using ch
  have pick (x : X) : ∃ i, x ∈ V i ∧ ∀ j, x ∈ V j → ¬ WellOrderingRel j i :=
    WellOrderingRel.isWellOrder.wf.has_min {i | x ∈ V i} ⟨x, hV x⟩
  choose q hq hmin using pick
  choose r hr using fun i : range q => i.property
  let W (i : range q) := V i.val
  have hwc : (⋃ i, W i) = Set.univ := iUnion_eq_univ_iff.mpr fun x =>
    ⟨⟨q x, mem_range_self _⟩, hq x⟩
  have hsmall : (Cardinal.mk (range q)) ≤ κ := chart_upper hw V ho q hq hmin r hr
  have hlarge : κ ≤ (Cardinal.mk (range q)) := chart_lower hk hw W (fun i => ho i.val) hwc
    (fun i => hs i.val)
  refine ⟨range q, r, W, le_antisymm hsmall hlarge, fun i => ho i.val, fun i => hc i.val, hwc, ?_⟩
  intro K hK
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V ho
    (fun x _ => mem_iUnion.mpr ⟨_, hV x⟩)
  have ct : (⋃ i ∈ (t : Set X), q '' V i).Countable :=
    t.countable_toSet.biUnion (fun i _ => count_image_on_chart V ho q hq hmin _)
  apply (ct.preimage (f := (Subtype.val : range q → X)) Subtype.val_injective).mono
  intro i hi
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (ht hi)
  exact mem_iUnion₂.mpr ⟨j,hj,r i,hx,hr i⟩

end Atlas461


open Set TopologicalSpace Topology Cardinal
namespace Atlas461

def HasFamily (κ : Cardinal.{0}) : Prop :=
  ∃ (Y : Type) (F : Set (Set Y)), ((∀ s ∈ F, s.Countable ∧ s.Infinite) ∧
    ∀ a : Set Y, a.Countable → (∃ s ∈ F, a ⊆ s) ∧
      (Set.image (fun s ↦ a ∩ s) F).Countable) ∧ ((Cardinal.mk F)) = κ

lemma family_countable : HasFamily ℵ₀ := by
  let f (n : ℕ) := Set.Ici n
  have hi : Function.Injective f := fun _ _ e => Set.Ici_injective e
  refine ⟨ℕ, range f, ⟨?_, ?_⟩, by simpa using mk_range_eq_of_injective hi⟩
  · rintro _ ⟨n,rfl⟩
    refine ⟨to_countable _, ?_⟩
    have h : Function.Injective (fun m : ℕ => n + m) := fun _ _ e => Nat.add_left_cancel e
    apply (Set.infinite_range_of_injective h).mono
    rintro _ ⟨m,rfl⟩
    exact Nat.le_add_right _ _
  · intro a _
    exact ⟨⟨_, mem_range_self 0, fun _ _ => Nat.zero_le _⟩, (countable_range f).image _⟩

lemma family_lower {Y : Type} {F : Set (Set Y)} (hy : ℵ₀ < (Cardinal.mk Y))
    (hc : ∀ s ∈ F, s.Countable) (hs : ∀ a : Set Y, a.Countable → ∃ s ∈ F, a ⊆ s) :
    (Cardinal.mk Y) ≤ (Cardinal.mk F) := by
  have h : (⋃ s : F, s.val) = Set.univ := by
    refine iUnion_eq_univ_iff.mpr (fun y => ?_)
    obtain ⟨s, hf, hys⟩ := hs {y} (countable_singleton _)
    exact ⟨⟨s, hf⟩, hys (mem_singleton _)⟩
  have le : (Cardinal.mk Y) ≤ max (Cardinal.mk F) ℵ₀ := by
    calc
      (Cardinal.mk Y) = (Cardinal.mk (⋃ s : F, s.val)) := by rw [h, mk_univ]
      _ ≤ (Cardinal.mk F) * ⨆ s : F, (Cardinal.mk (s.val)) := mk_iUnion_le _
      _ ≤ max (Cardinal.mk F) ℵ₀ := by
        apply Cardinal.mul_le_of_le (le_max_right _ _) (le_max_left _ _)
        exact ciSup_le' fun s => (le_aleph0_iff_set_countable.mpr (hc _ s.property)).trans
          (le_max_right _ _)
  exact (le_max_iff.mp le).resolve_right hy.not_ge

variable {X Y : Type} [TopologicalSpace X]

lemma cofinal_compacts (V : Y → Set X) (ho : ∀ i, IsOpen (V i))
    (hc : ∀ i, IsCompact (closure (V i))) (hu : (⋃ i, V i) = Set.univ) :
    ∃ K : Finset Y → Set X, (∀ s, IsCompact (K s)) ∧
      ∀ C : Set X, IsCompact C → ∃ s, C ⊆ K s := by
  refine ⟨fun t => ⋃ i ∈ t, closure (V i), fun s => s.isCompact_biUnion (fun i _ => hc i), ?_⟩
  intro C hC
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover V ho (hu ▸ subset_univ _)
  exact ⟨s, hs.trans (iUnion₂_mono fun _ _ => subset_closure)⟩

lemma make_family (A : Atlas X) (hA : A.U = Set.univ) (h : OmegaBound X)
    (hy : ℵ₀ < (Cardinal.mk Y)) (r : Y → X) (hr : ∀ K : Set X, IsCompact K → (r ⁻¹' K).Countable)
    (K : Finset Y → Set X) (hk : ∀ s, IsCompact (K s))
    (hc : ∀ C : Set X, IsCompact C → ∃ s, C ⊆ K s) : HasFamily ((Cardinal.mk Y)) := by
  classical
  have : Infinite Y := aleph0_le_mk_iff.mp hy.le
  obtain ⟨S, -, hs, hsi⟩ := (Set.infinite_univ (α := Y)).exists_subset_countable_infinite
  choose P hp hpK _ using fun s => A.patch (K s) Set.univ (hk s)
    (by rw [hA]; exact subset_univ _) isOpen_univ (subset_univ _)
  let z (s : Finset Y) := S ∪ r ⁻¹' P s
  let F := range z
  have small : ∀ a ∈ F, a.Countable := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨D, hd, hpd, -⟩ := A.supp _ (hp s)
    exact hs.union ((hr D hd).mono (preimage_mono hpd))
  have cofinal : ∀ a : Set Y, a.Countable → ∃ b ∈ F, a ⊆ b := by
    intro a ha
    obtain ⟨s, hks⟩ := hc _ (h _ (ha.image r))
    exact ⟨_, mem_range_self s, fun _ hx =>
      Or.inr (hpK s (hks (subset_closure (mem_image_of_mem r hx))))⟩
  have countable (a : Set Y) (ha : a.Countable) : (cut a F).Countable := by
    let C := closure (r '' a)
    have ht := A.small C (h _ (ha.image r)) (by rw [hA]; exact subset_univ _)
    let g (t : Set X) := a ∩ (S ∪ r ⁻¹' t)
    refine (ht.image g).mono ?_
    rintro _ ⟨_, ⟨s,rfl⟩, rfl⟩
    refine ⟨_, ⟨P s, hp s, rfl⟩, ?_⟩
    change a ∩ (S ∪ r ⁻¹' (C ∩ P s)) = a ∩ (S ∪ r ⁻¹' P s)
    ext y
    constructor
    · rintro ⟨hy, hys | hym⟩
      · exact ⟨hy,Or.inl hys⟩
      · exact ⟨hy,Or.inr hym.2⟩
    · rintro ⟨hy, hys | hym⟩
      · exact ⟨hy,Or.inl hys⟩
      · exact ⟨hy,Or.inr ⟨subset_closure (mem_image_of_mem r hy), hym⟩⟩
  refine ⟨Y, F, ⟨fun a ha => ⟨small a ha, ?_⟩, fun a ha => ⟨cofinal a ha, countable a ha⟩⟩,
    le_antisymm (mk_range_le.trans_eq (mk_finset_of_infinite Y)) (family_lower hy small cofinal)⟩
  obtain ⟨s,rfl⟩ := ha
  exact hsi.mono subset_union_left

lemma reverse (κ : Cardinal.{0}) (hk : ℵ₀ ≤ κ)
    (hh : ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ OmegaBound X ∧
      LocalMetric X ∧ Weight X κ) : HasFamily κ := by
  rcases hk.eq_or_lt with e | e
  · exact e ▸ family_countable
  obtain ⟨X, _, _, ho, hm, hw⟩ := hh
  have : LocallyCompactSpace X := local_of_metric hm ho
  have hv := charts_of_metric hm
  obtain ⟨A, hA⟩ := Atlas.full hv
  obtain ⟨Y,r,V,hk,op,hc,hu,hr⟩ := local_rep e hw hv
  obtain ⟨K,hK,hcof⟩ := cofinal_compacts V op hc hu
  rw [← hk]
  exact make_family A hA ho (hk.symm ▸ e) r hr K hK hcof

end Atlas461

theorem Conjectures.BookProblems.BookProblem461 : (
by
  classical
  exact
    ∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ →
          ((∃ (Y : Type) (F : Set (Set Y)), ((∀ s ∈ F, s.Countable ∧ s.Infinite) ∧
        ∀ a : Set Y, a.Countable → (∃ s ∈ F, a ⊆ s) ∧ (Set.image (fun s ↦ a ∩ s) F).Countable) ∧ (Cardinal.mk F) = κ) ↔
            ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ (∀ s : Set X, s.Countable → IsCompact (closure s)) ∧
              (∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ TopologicalSpace.MetrizableSpace U) ∧
              IsLeast {c | ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧ (Cardinal.mk B) = c} κ)
) := by
  intro κ hκ
  exact ⟨NyikosForward461.realize κ hκ, Atlas461.reverse κ hκ⟩
