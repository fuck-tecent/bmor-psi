import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Controls

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
namespace Records
open SimpleGraph Layer
open scoped Classical
noncomputable section
namespace Serving

variable {A B : Type} {J T : B → Finset A} {R : Set B} {u m n : ℕ}

 


theorem peel (u : ℕ) (q : ℕ → ℕ) :
    ∃ l, ∀ {A B : Type} (J T : B → Finset A) (R : Set B) (μ : Set B → ℕ),
      μ ∅ = 0 → Monotone μ → (∀ U V, μ (U ∪ V) ≤ μ U + μ V) →
      (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
      l < μ R →
      ∃ S ⊆ R, ∃ D : Finset A, ∃ b, q b < μ S ∧
        (∀ x ∈ S, D ⊆ J x ∪ T x) ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ J x, a ∈ T y → a ∉ D) ∧
        ∀ a, μ {x | x ∈ S ∧ a ∈ (J x ∪ T x) \ D} ≤ b := by
  induction u with
  | zero =>
    refine ⟨q 0,?_⟩
    intro A B J T R μ zero mono add width safe big
    refine ⟨R,Set.Subset.refl _,∅,0,big,by simp,by simp,?_⟩
    intro a
    have e : {x | x ∈ R ∧ a ∈ (J x ∪ T x) \ ∅} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨hx,h⟩
      simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (width x hx))] at h
    rw [e]
    exact zero.le
  | succ u ih =>
    obtain ⟨l,ih⟩ := ih
    refine ⟨q (l+l),?_⟩
    intro A B J T R μ zero mono add width safe big
    by_cases low : ∀ a, μ {x | x ∈ R ∧ a ∈ J x ∪ T x} ≤ l+l
    · exact ⟨R,Set.Subset.refl _,∅,l+l,big,by simp,by simp,by simpa using low⟩
    push Not at low
    obtain ⟨a,ha⟩ := low
    have choose : ∃ S ⊆ R, l < μ S ∧ ((∀ x ∈ S, a ∈ J x) ∨ (∀ x ∈ S, a ∈ T x)) := by
      let U := {x | x ∈ R ∧ a ∈ J x}
      let V := {x | x ∈ R ∧ a ∈ T x}
      have inc : {x | x ∈ R ∧ a ∈ J x ∪ T x} ⊆ U ∪ V := fun x hx =>
        (Finset.mem_union.mp hx.2).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨hx.1,h⟩)
      by_cases hi : l < μ U
      · exact ⟨U,Set.sep_subset _ _,hi,Or.inl (fun _ h => h.2)⟩
      have bound := ha.trans_le ((mono inc).trans (add U V))
      exact ⟨V,Set.sep_subset _ _,by omega,Or.inr (fun _ h => h.2)⟩
    obtain ⟨S,sub,hs,side⟩ := choose
    have mem (x) (hx : x ∈ S) : a ∈ J x ∪ T x :=
      Finset.mem_union.mpr (side.imp (fun h => h _ hx) (fun h => h _ hx))
    have eq (x) : (J x).erase a ∪ (T x).erase a = (J x ∪ T x).erase a := by
      ext; simp; tauto
    have small (x) (hx : x ∈ S) : ((J x).erase a ∪ (T x).erase a).card ≤ u := by
      rw [eq,Finset.card_erase_of_mem (mem x hx)]
      have := width x (sub hx)
      omega
    obtain ⟨Z,hz,D,b,gt,common,ok,cost⟩ :=
      ih (fun x => (J x).erase a) (fun x => (T x).erase a) S μ zero mono add small
        (fun x hx => (safe x (sub hx)).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hs
    refine ⟨Z,hz.trans sub,insert a D,b,gt,?_,?_,?_⟩
    · intro x hx
      have lo := common x hx
      rw [eq] at lo
      exact Finset.insert_subset (mem x (hz hx)) (lo.trans (Finset.erase_subset _ _))
    · intro x hx y hy z jx ty
      have ne : z ≠ a := by
        rintro rfl
        rcases side with j|t
        · exact Finset.disjoint_left.mp (safe y (sub (hz hy))) (j _ (hz hy)) ty
        exact Finset.disjoint_left.mp (safe x (sub (hz hx))) jx (t _ (hz hx))
      exact fun h => ok x hx y hy z (Finset.mem_erase.mpr ⟨ne,jx⟩)
        (Finset.mem_erase.mpr ⟨ne,ty⟩) ((Finset.mem_insert.mp h).resolve_left ne)
    · intro z
      refine le_trans (mono ?_) (cost z)
      rintro x ⟨hx,h⟩
      refine ⟨hx,?_⟩
      rw [eq]
      simp at h ⊢; tauto

theorem coverMatching [Finite B] (L : B → Finset A) (S : Set B) :
    ∃ E : Finset B, Eligible L S E ∧ E.card = mat L S ∧
      ∀ x ∈ S, x ∉ E → ¬ Disjoint (L x) (E.biUnion L) := by
  obtain ⟨D,hd,eq⟩ := matWitness L S
  refine ⟨D,hd,eq,?_⟩
  intro x hx no dis
  have eligible : Eligible L S (insert x D) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hx
      exact hd.1 hy
    intro i hi j hj ij
    rcases Finset.mem_insert.mp hi with rfl|mi <;>
      rcases Finset.mem_insert.mp hj with rfl|mj
    · exact (ij rfl).elim
    · exact dis.mono_right (Finset.subset_biUnion_of_mem L mj)
    · exact (dis.mono_right (Finset.subset_biUnion_of_mem L mi)).symm
    exact hd.2 i mi j mj ij
  have bound := matBound L eligible
  rw [Finset.card_insert_of_notMem no,eq] at bound
  omega

theorem sunflower (u m : ℕ) :
    ∃ l, ∀ {A B : Type} [Finite B] (J T : B → Finset A) (R : Set B),
      (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
      l < R.ncard →
      ∃ (P : Finset B) (D : Finset A), (↑P : Set B) ⊆ R ∧ m < P.card ∧
        (∀ x ∈ P, D ⊆ J x ∪ T x) ∧
        (∀ x ∈ P, ∀ y ∈ P, Disjoint (J x) (T y)) ∧
        Separated (fun x => (J x ∪ T x) \ D) P := by
  obtain ⟨l,applyPeel⟩ := peel u (fun b => m + m*u*b)
  refine ⟨l,?_⟩
  intro A B _ J T R width safe big
  let := Fintype.ofFinite B
  obtain ⟨S,sub,D,b,gt,common,ok,tr⟩ :=
    applyPeel J T R Set.ncard (Set.ncard_empty _)
      (fun _ _ h => Set.ncard_le_ncard h) Set.ncard_union_le width safe big
  let L := fun x => (J x ∪ T x) \ D
  obtain ⟨P,hp,_,hits⟩ := coverMatching L S
  refine ⟨P,D,hp.1.trans sub,?_,fun _ h => common _ (hp.1 h),?_,hp.2⟩
  · by_contra! small
    let F := P.biUnion L
    let trace := fun a => {x | x ∈ S ∧ a ∈ L x}
    have card : F.card ≤ m*u := by
      exact (Finset.card_biUnion_le_card_mul _ _ u (fun x hx =>
        (Finset.card_le_card Finset.sdiff_subset).trans (width _ (sub (hp.1 hx))))).trans
          (Nat.mul_le_mul_right _ small)
    have inc : S.toFinset ⊆ P ∪ F.biUnion (fun a => (trace a).toFinset) := by
      intro x hx
      have mem := Set.mem_toFinset.mp hx
      by_cases h : x ∈ P
      · exact Finset.mem_union_left _ h
      obtain ⟨a,ha,hf⟩ := Finset.not_disjoint_iff.mp (hits x mem h)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨a,hf,Set.mem_toFinset.mpr ⟨mem,ha⟩⟩)
    rw [Set.ncard_eq_toFinset_card'] at gt
    apply gt.not_ge
    refine (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add small ((Finset.card_biUnion_le_card_mul _ _ b ?_).trans
        (Nat.mul_le_mul_right _ card))))
    intro a _
    rw [← Set.ncard_eq_toFinset_card']
    exact tr a
  · intro x hx y hy
    by_cases e : x = y
    · subst y; exact safe _ (sub (hp.1 hx))
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have no := ok x (hp.1 hx) y (hp.1 hy) a ha hb
    exact Finset.disjoint_left.mp (hp.2 _ hx _ hy e)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha,no⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hb,no⟩)


variable {g : Graph} {r h d D K a v : ℕ} {p : Blocks g r} {i : Fin r}
    {U Y : Set g.V} {C : Finset g.V} {W : Set p.B} {w : ℕ → ℕ}
    {F : Graph → Prop} {σ : ℕ}

structure Canopy (p : Blocks g r) (Y : Set g.V) (W : Set p.B)
    (i : Fin r) (J T : p.B → Finset A) (d h : ℕ) where
  tree : Full d h ↪g g.G
  top : Finset p.B
  sub : ↑top ⊆ W
  layout : ∀ u, tree u ∈ Y ∨ ∃ b ∈ top, tree u = p.pos (b,i)
  childAt : shoots d h → p.B
  mem : ∀ z, childAt z ∈ W
  outside : ∀ z, childAt z ∉ top
  inj : Function.Injective childAt
  edge : ∀ x z, g.G.Adj (tree x) (p.pos (childAt z,i)) ↔ x = z.1.val
  guard : ∀ z b, b ∈ top ∨ b ∈ Set.range childAt → Disjoint (J b) (T (childAt z))

theorem finishCanopy {R : Finset p.B} {J : p.B → Finset A}
    (sub : U ⊆ p.X) (adm : Admissible p (h+2) n K U C)
    (hn : places d (h+1) ≤ n) (large : Nat.card (shoots d (h+1))*n < D)
    (wit : Witnesses p C J i R D v) (sw : W ⊆ ↑R)
    (can : Canopy p (outsideRows g (h+2) U C) W i J wit.T d h) :
    p.Result d (h+2) K := by
  let := Fintype.ofFinite (Addr d (h+1))
  let := Fintype.ofFinite (shoots d (h+1))
  let b := can.childAt
  let s := fun z => p.pos (b z,i)
  have bs (z) : b z ∈ R := sw (can.mem z)
  have outside (x z) : can.tree x ≠ s z := by
    intro eq
    rcases can.layout x with hx|⟨v,hv,ev⟩
    · rw [eq] at hx
      exact p.outside _ (sub hx.1.1)
    have e : b z = v := congrArg Prod.fst (p.pos.injective (eq.symm.trans ev))
    apply can.outside z
    change b z ∈ can.top
    rwa [e]
  have inj : Function.Injective s := fun _ _ e =>
    can.inj (congrArg Prod.fst (p.pos.injective e))
  obtain ⟨f,old,new⟩ := graft can.tree s inj outside can.edge (fun _ _ => p.independent _ _ _)
  let j := fun z : shoots d (h+1) => (exact_depth z.1).choose
  have loc (z : shoots d (h+1)) : z.1.val = child (j z) := (exact_depth z.1).choose_spec
  let m := Fintype.card (shoots d (h+1))
  let e : shoots d (h+1) ≃ Fin m := Fintype.equivFin _
  let P := fun l => wit.pool (b (j (e.symm l)))
  let V := outsideRows g (h+2) U C
  let X := (Finset.univ.image f).filter (· ∈ V)
  have inside (l) : P l ⊆ C := wit.sub _ (bs _)
  have count : X.card + m ≤ n := by
    have card : X.card ≤ Nat.card (Addr d (h+1)) := by
      refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
      simp [Nat.card_eq_fintype_card]
    unfold places at hn
    rw [Nat.card_eq_fintype_card (α := shoots d (h+1))] at hn
    exact (Nat.add_le_add_right card _).trans hn
  have big (l) : m*n < (P l).card := by
    rw [Nat.card_eq_fintype_card] at large
    unfold P
    rw [wit.size _ (bs _)]
    exact large
  obtain ⟨y,hy,distinct,avoid⟩ := adm.samplePrivate P inside X
    (fun _ hx => (Finset.mem_filter.mp hx).2.1.1) count big
  have inC (z) : y (e z) ∈ C := inside _ (hy _)
  have inP (z) : y (e z) ∈ wit.pool (b (j z)) := by
    have a := hy (e z)
    simpa only [P,e.symm_apply_apply] using a
  let := Fintype.ofFinite (shoots d h)
  have layout (x) : f x ∈ V ∨ ∃ u ∈ can.top ∪ Finset.univ.image b, f x = p.pos (u,i) := by
    let := Fintype.ofFinite (shoots d h)
    rcases split x with ⟨w,rfl⟩|⟨w,rfl⟩
    · rw [old]
      rcases can.layout w with h|⟨u,hu,rfl'⟩
      · exact Or.inl h
      exact Or.inr ⟨u,Finset.mem_union_left _ hu,rfl'⟩
    rw [new]
    exact Or.inr ⟨b w,Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩),rfl⟩
  have miss (z : shoots d (h+1)) (u) (hu : u ∈ can.top ∨ u ∈ Set.range b)
      (ne : b (j z) ≠ u) : ¬ g.G.Adj (p.pos (u,i)) (y (e z)) := by
    have mem : u ∈ R := by
      rcases hu with h|⟨v,rfl⟩
      · exact sw (can.sub h)
      exact bs _
    exact fun e' => wit.meet _ (bs _) u mem ne ⟨_,inP z,e'.symm⟩ (can.guard _ u hu)
  have diff (x z) : f x ≠ y (e z) := by
    intro eq
    rcases layout x with h|⟨u,_,hu⟩
    · exact h.2 (eq.symm ▸ inC z)
    exact p.outside _ ((eq.symm.trans hu) ▸ sub (adm.sub (inC z)))
  have attach (x z) : g.G.Adj (f x) (y (e z)) ↔ x = z.1.val := by
    constructor
    · intro edge
      rcases split x with ⟨v,rfl⟩|⟨v,rfl⟩
      · rw [old] at edge
        rcases can.layout v with hv|⟨u,hu,eq⟩
        · exact (hv.1.2 ⟨by omega,_,inC z,edge⟩).elim
        rw [eq] at edge
        exact (miss z u (Or.inl hu) (fun e => can.outside _ (e.symm ▸ hu)) edge).elim
      rw [new] at edge
      by_cases eq : b (j z) = b v
      · rw [loc,can.inj eq]
      exact (miss z _ (Or.inr ⟨v,rfl⟩) eq edge).elim
    · rintro rfl
      rw [loc,new]
      exact (show g.G.Adj (y (e z)) (s (j z)) from wit.contact _ (bs _) _ (inP z)).symm
  obtain ⟨f',old',new'⟩ := graft f (y ∘ e) (distinct.comp e.injective) diff attach
    (fun z w => adm.ind (by omega) _ (inC z) _ (inC w))
  refine ⟨i,f',?_,?_⟩
  · intro x
    rcases split x with ⟨v,rfl⟩|⟨z,rfl⟩
    · rw [old']
      exact (layout v).imp (fun h => sub h.1.1) (fun ⟨u,_,hu⟩ => ⟨u,hu⟩)
    rw [new']
    exact Or.inl (sub (adm.sub (inC z)))
  intro x hx
  obtain ⟨z,hz⟩ := exact_depth (d:=d) (h:=h+1) ⟨x,hx⟩
  change x = child z at hz
  rw [hz,new',Function.comp_apply]
  refine ⟨sub (adm.sub (inC z)),lt_of_lt_of_le (avoid (e z)) (p.mono ?_)⟩
  rintro u ⟨hu,miss⟩
  refine ⟨hu,?_⟩
  rintro _ ⟨⟨v,rfl⟩,hv⟩ ne mem'
  apply miss
  refine ⟨f' v,?_,mem'⟩
  rcases split v with ⟨v,rfl⟩|⟨t,rfl⟩
  · rw [old'] at hv ⊢
    rcases layout v with h|⟨u,_,eq⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,h⟩)
    exact (p.outside _ (eq ▸ hv)).elim
  rw [new',Function.comp_apply] at ne ⊢
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨e t,Finset.mem_erase.mpr ⟨fun h => ne (congrArg y h),Finset.mem_univ _⟩,rfl⟩)


def room (d h u v : ℕ) := Nat.card (Addr d h)*u + Nat.card (shoots d h)*v

theorem canopyLarge {J T : p.B → Finset A}
    (width : ∀ x, (J x ∪ T x).card ≤ u)
    (safe : ∀ x ∈ W, Disjoint (J x) (T x))
    (names : ∀ x ∈ W, (J x ∪ T x).Nonempty)
    (top : TopPools p Y W i (fun x => J x ∪ T x) d h (room d h u u)) :
    Nonempty (Canopy p Y W i J T d h) := by
  let L := fun x => J x ∪ T x
  let E := top.top.biUnion L
  have count : E.card ≤ Nat.card (Addr d h)*u :=
    (Finset.card_biUnion_le_card_mul _ _ u (fun x _ => width x)).trans
      (Nat.mul_le_mul_right _ top.small)
  choose P size sep ok using fun x : EndPt d h => top.choices x.val x.property
  obtain ⟨f,hf,dis⟩ := chooseAll (I:=shoots d h) L (fun z => P z.1) E u width
    (fun z => sep z.1) (fun z => (Nat.add_le_add_right count _).trans_lt (size z.1))
  have good (z) := ok z.1 (f z) (hf z).1
  have inj : Function.Injective f := by
    intro z w eq
    by_contra ne
    obtain ⟨a,ha⟩ := names _ (good z).1
    exact Finset.disjoint_left.mp (dis z w ne) ha (eq ▸ ha)
  refine ⟨⟨top.tree,top.top,top.inside,top.layout,f,fun z => (good z).1,
    fun z => (good z).2.1,inj,?_,?_⟩⟩
  · intro x z
    constructor
    · intro edge
      rcases top.layout x with h|⟨u,_,e⟩
      · exact top.tree.injective (((good z).2.2 _ ⟨⟨x,rfl⟩,h⟩).mp edge)
      rw [e] at edge
      exact (p.independent _ _ _ edge).elim
    · rintro rfl
      exact ((good z).2.2 _ ⟨⟨_,rfl⟩,top.leaves _ z.1.property⟩).mpr rfl
  · rintro z b (hb|⟨w,rfl⟩)
    · exact (hf z).2.symm.mono
        (Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem L hb)) Finset.subset_union_right
    by_cases e : w = z
    · subst w; exact safe _ (good z).1
    exact (dis _ _ e).mono Finset.subset_union_left Finset.subset_union_right


 


structure Bouquet (J T : B → Finset A) (R : Set B) (u m : ℕ) where
  H : Finset A
  width : H.card ≤ u
  hit : ∀ x ∈ R, ¬ Disjoint (J x ∪ T x) H
  trace : ∀ a ∈ H, ∃ x ∈ R, a ∈ J x ∪ T x
  pool : Finset B
  sub : ↑pool ⊆ R
  big : m < pool.card
  core : Finset A
  part : core ⊆ H
  sep : Separated (fun x => (J x ∪ T x) \ core) pool
  ok : ∀ x ∈ pool, ∀ y ∈ pool, Disjoint (J x) (T y)

theorem bouquets (u m n : ℕ) :
    ∃ l, ∀ {A B : Type} [Finite B] (J T : B → Finset A) (R : Set B),
      (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
      (∀ x ∈ R, (J x ∪ T x).Nonempty) →
      mat (fun x => J x ∪ T x) R ≤ n → l < R.ncard →
      Nonempty (Bouquet J T R (n*u+u) m) := by
  obtain ⟨l,hl⟩ := sunflower u m
  refine ⟨l,?_⟩
  intro A B _ J T R width safe names low high
  obtain ⟨P,D,sub,big,common,ok,sep⟩ := hl J T R width safe high
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt big)
  let L := fun x => J x ∪ T x
  obtain ⟨E,he,eq,hit⟩ := coverMatching L R
  refine ⟨⟨E.biUnion L ∪ D,?_,?_,?_,P,sub,big,D,Finset.subset_union_right,sep,ok⟩⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_
      ((Finset.card_le_card (common _ hz)).trans (width _ (sub hz))))
    refine (Finset.card_biUnion_le_card_mul _ _ u (fun x hx => width _ (he.1 hx))).trans ?_
    exact Nat.mul_le_mul_right _ (eq.le.trans low)
  · intro x hx dis
    by_cases e : x ∈ E
    · obtain ⟨c,hc⟩ := names _ hx
      exact Finset.disjoint_left.mp dis hc (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨x,e,hc⟩))
    exact hit x hx e (dis.mono_right Finset.subset_union_left)
  · intro a ha
    rcases Finset.mem_union.mp ha with he'|hd
    · obtain ⟨x,hx,mem⟩ := Finset.mem_biUnion.mp he'
      exact ⟨x,he.1 hx,mem⟩
    exact ⟨z,sub hz,common z hz hd⟩

theorem canopySmall {J T : p.B → Finset A}
    (width : ∀ x, (J x ∪ T x).card ≤ u)
    (kits : ∀ y : Y, Bouquet J T (W ∩ p.slice i y.val) v (room d h v (u+1)))
    (tree : Full d h ↪g g.G) (mem : ∀ x, tree x ∈ Y)
    (avoid : ∀ z : EndPt d h, ∀ x, z.val ≠ x →
      Disjoint (kits ⟨tree z.val,mem _⟩).H (kits ⟨tree x,mem _⟩).H) :
    Nonempty (Canopy p Y W i J T d h) := by
  let := Fintype.ofFinite (Addr d h)
  let k := fun x => kits ⟨tree x,mem x⟩
  let H := fun x => (k x).H
  let D := Finset.univ.biUnion H
  have count : D.card ≤ Nat.card (Addr d h)*v :=
    (Finset.card_biUnion_le_card_mul _ _ v (fun x _ => (k x).width)).trans (by
      simp [Nat.card_eq_fintype_card])
  let L := fun b => J b ∪ T b
  let diff := fun x b => L b \ (k x).core
  let lab := fun z : Addr d h × p.B =>
    (insert (.inr z.2) ((diff z.1 z.2).map Function.Embedding.inl) : Finset (A ⊕ p.B))
  let pack (x : Addr d h) : p.B ↪ Addr d h × p.B :=
    ⟨fun b => (x,b),fun _ _ eq => congrArg Prod.snd eq⟩
  let pool := fun x => (k x).pool.map (pack x)
  have narrow (z) : (lab z).card ≤ u+1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    rw [Finset.card_map]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (width _)
  have sep (x) (b) (hb : b ∈ pool x) (c) (hc : c ∈ pool x) (ne : b ≠ c) :
      Disjoint (lab b) (lab c) := by
    obtain ⟨b,mb,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c,mc,rfl⟩ := Finset.mem_map.mp hc
    have n : b ≠ c := fun e => ne (congrArg (pack x) e)
    apply Finset.disjoint_left.mpr
    rintro (a|a) ha ha' <;> simp [lab,pack] at ha ha'
    · exact Finset.disjoint_left.mp ((k x).sep b mb c mc n) ha ha'
    exact n (ha.symm.trans ha')
  obtain ⟨f,hf,pair⟩ := chooseAll (I:=shoots d h) lab (fun z => pool z.1.val)
    (D.map Function.Embedding.inl) (u+1) narrow (fun z => sep z.1.val)
    (fun z => by rw [Finset.card_map]; unfold pool; rw [Finset.card_map]
                 exact (Nat.add_le_add_right count _).trans_lt (k z.1.val).big)
  let b := fun z => (f z).2
  have pick (z : shoots d h) : b z ∈ (k z.1.val).pool ∧ f z = (z.1.val,b z) := by
    obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp (hf z).1
    unfold b
    rw [← eq]
    exact ⟨hv,rfl⟩
  have good (z : shoots d h) := (k z.1.val).sub (pick z).1
  have inj : Function.Injective b := by
    intro z w eq
    by_contra ne
    exact Finset.disjoint_left.mp (pair _ _ ne) (Finset.mem_insert_self _ _)
      (Finset.mem_insert.mpr (Or.inl (congrArg Sum.inr eq)))
  have clear (z : shoots d h) (a) (ha : a ∈ diff z.1.val (b z)) (x) : a ∉ H x := by
    intro hx
    have dis := (hf z).2
    rw [(pick z).2] at dis
    exact Finset.disjoint_left.mp dis (Finset.mem_insert_of_mem
      (Finset.mem_map_of_mem _ ha)) (Finset.mem_map_of_mem _
        (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hx⟩))
  have misses (z : shoots d h) (x) (ne : z.1.val ≠ x) : Disjoint (L (b z)) (H x) := by
    apply Finset.disjoint_left.mpr
    intro a ha hx
    by_cases h : a ∈ (k z.1.val).core
    · exact Finset.disjoint_left.mp (avoid _ _ ne) ((k z.1.val).part h) hx
    exact clear z a (Finset.mem_sdiff.mpr ⟨ha,h⟩) x hx
  refine ⟨⟨tree,∅,by simp,fun x => Or.inl (mem x),b,fun z => (good z).1,by simp,inj,?_,?_⟩⟩
  · intro x z
    constructor
    · intro e
      by_contra ne
      exact (k x).hit _ ⟨(good z).1,e⟩ (misses z x (Ne.symm ne))
    · rintro rfl; exact (good z).2
  · rintro z y (h|⟨w,rfl⟩)
    · exact (Finset.notMem_empty _ h).elim
    by_cases eq : w.1.val = z.1.val
    · have hw := (pick w).1
      rw [eq] at hw
      exact (k z.1.val).ok _ hw _ (pick z).1
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    have left := Finset.mem_union_left (T (b w)) ha
    have right := Finset.mem_union_right (J (b z)) ha'
    have dw : a ∈ diff w.1.val (b w) := Finset.mem_sdiff.mpr ⟨left,
      fun h => Finset.disjoint_left.mp (misses z _ (Ne.symm eq)) right ((k w.1.val).part h)⟩
    have dz : a ∈ diff z.1.val (b z) := Finset.mem_sdiff.mpr ⟨right,
      fun h => Finset.disjoint_left.mp (misses w _ eq) left ((k z.1.val).part h)⟩
    have dis := pair w z (fun e => eq (congrArg (fun u : shoots d h => u.1.val) e))
    rw [(pick w).2,(pick z).2] at dis
    exact Finset.disjoint_left.mp dis
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ dw))
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ dz))



def Canopy.enlarge {J T : p.B → Finset A} (can : Canopy p Y W i J T d h)
    (sub : Y ⊆ U) : Canopy p U W i J T d h :=
  {can with layout := fun x => (can.layout x).imp_left (fun h => sub h)}

variable {Z : Type} {G : SimpleGraph Z} {β : ℕ → ℕ} {k : ℕ}

 
theorem lowDegree (norm : Normal G k F β) (hg : F g) (sub : Y ⊆ p.X) (i : Fin r)
    (W : Set p.B) (M : ℕ) :
    χ g.G {y | y ∈ reached p i Y W ∧ (W ∩ p.slice i y).ncard ≤ M} ≤ β M := by
  let := p.fin
  let f := fun b => p.pos (b,i)
  let S := f '' W
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst (p.pos.injective e)
  refine le_trans (chi_mono _ ?_) (norm.sparse g hg S M)
  rintro x ⟨⟨hx,b,hb,e⟩,low⟩
  refine ⟨?_,(Set.ncard_pos (Set.toFinite _)).mpr ⟨f b,⟨b,hb,rfl⟩,e⟩,?_⟩
  · rintro ⟨b,_,rfl⟩
    exact p.outside _ (sub hx)
  have inc : S ∩ g.G.neighborSet x ⊆ f '' (W ∩ p.slice i x) := by
    rintro _ ⟨⟨b,hb,rfl⟩,e⟩
    exact ⟨b,⟨hb,e⟩,rfl⟩
  exact (Set.ncard_le_ncard inc).trans ((Set.ncard_image_of_injective _ inj).le.trans low)

theorem construct (norm : Normal G k F β) (hd : 2 ≤ d)
    (ver : Vertex F h) (cov : Cover F h) (σ u a : ℕ) :
    ∃ N, ∀ g, F g → ∀ r (p : Blocks g r) (w : ℕ → ℕ), p.Regular σ w →
      ∀ (i : Fin r) (Y : Set g.V), Y ⊆ p.X → ∀ W : Set p.B,
      ∀ {A : Type} (J T : p.B → Finset A),
        (∀ x, (J x ∪ T x).card ≤ u) → (∀ x ∈ W, Disjoint (J x) (T x)) →
        (∀ x ∈ W, (J x ∪ T x).Nonempty) →
        (∀ z, χ g.G (reached p i Y {x | x ∈ W ∧ z ∈ J x ∪ T x}) ≤ a) →
        N < χ g.G (reached p i Y W) → Nonempty (Canopy p Y W i J T d h) := by
  obtain ⟨n,top⟩ := topThreshold hd cov σ (room d h u u)
  let v := n*u+u
  let m := room d h v (u+1)
  obtain ⟨M,bouquet⟩ := bouquets u m n
  obtain ⟨l,tree⟩ := ver d hd v a
  refine ⟨n + β M + l,?_⟩
  intro g hg r p w reg i Y sub W A J T width safe names trace big
  let := p.fin
  let L := fun b => J b ∪ T b
  let Q := reached p i Y W
  let rich := {x | x ∈ Q ∧ n < mat L (W ∩ p.slice i x)}
  have sr : rich ⊆ Y := fun _ h => h.1.1
  by_cases high : n < χ g.G rich
  · obtain ⟨pools⟩ := top g hg r p w reg rich (sr.trans sub) i W L high (fun _ h => h.2)
    obtain ⟨can⟩ := canopyLarge width safe names pools
    exact ⟨can.enlarge sr⟩
  let poor := {x | x ∈ Q ∧ mat L (W ∩ p.slice i x) ≤ n ∧ M < (W ∩ p.slice i x).ncard}
  have sp : poor ⊆ Y := fun _ h => h.1.1
  have high' : l < χ g.G poor := by
    by_contra! low
    apply big.not_ge
    refine le_trans (chi_mono _ ?_) ((chi_union _ _ _).trans (Nat.add_le_add
      ((chi_union _ _ _).trans (Nat.add_le_add (not_lt.mp high)
        (lowDegree norm hg sub i W M))) low))
    intro x hx
    rcases lt_or_ge n (mat L (W ∩ p.slice i x)) with lt|le
    · exact Or.inl (Or.inl ⟨hx,lt⟩)
    rcases lt_or_ge M (W ∩ p.slice i x).ncard with gt|lo
    · exact Or.inr ⟨hx,le,gt⟩
    exact Or.inl (Or.inr ⟨hx,lo⟩)
  let kits := fun x : poor =>
    Classical.choice (bouquet J T (W ∩ p.slice i x.val) (fun b _ => width b)
      (fun b h => safe b h.1) (fun b h => names b h.1) x.property.2.1 x.property.2.2)
  have tr (z) : χ (g.sub poor).G {x : poor | z ∈ (kits x).H} ≤ a := by
    obtain ⟨f,hf,pf⟩ := (chi_le _ _ _).mp (trace z)
    have inc (x : poor) (hx : z ∈ (kits x).H) :
        x.val ∈ reached p i Y {b | b ∈ W ∧ z ∈ J b ∪ T b} := by
      obtain ⟨b,hb,mem⟩ := (kits x).trace z hx
      exact ⟨sp x.property,b,⟨hb.1,mem⟩,hb.2⟩
    exact (chi_le _ _ _).mpr ⟨fun x : poor => f x.val,fun x hx => hf _ (inc x hx),
      fun x hx y hy => pf _ (inc x hx) _ (inc y hy)⟩
  obtain ⟨f,hf⟩ := tree (g.sub poor) (norm.hereditary _ hg poor) (by rw [chi_sub]; exact high')
    (fun x : poor => (kits x).H) (fun x => (kits x).width) tr
  let t : Full d h ↪g g.G :=
    ⟨⟨fun x => (show poor from f x).val,fun _ _ e => f.injective (Subtype.ext e)⟩,f.map_rel_iff⟩
  obtain ⟨can⟩ := canopySmall (Y:=poor) width kits t (fun x => (show poor from f x).property)
    (fun z x ne => hf z.val z.property x ne)
  exact ⟨can.enlarge sp⟩

theorem erasure (norm : Normal G k F β) (hd : 2 ≤ d)
    (ver : Vertex F h) (cov : Cover F h) (σ u : ℕ) :
    ∃ N, ∀ g, F g → ∀ r (p : Blocks g r) (w : ℕ → ℕ), p.Regular σ w →
      ∀ (i : Fin r) (Y : Set g.V), Y ⊆ p.X → ∀ R : Set p.B,
      ∀ {A : Type} (J T : p.B → Finset A),
        (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
        N < χ g.G (reached p i Y R) → Nonempty (Canopy p Y R i J T d h) := by
  choose q run using fun a => construct norm hd ver cov σ (u+1) (a + β 1)
  obtain ⟨N,applyPeel⟩ := peel u q
  refine ⟨N,?_⟩
  intro g hg r p w reg i Y sub R A J T width safe big
  let μ := fun S => χ g.G (reached p i Y S)
  have zero : μ ∅ = 0 := by simp [μ,reached,chi_zero]
  have mono : Monotone μ := by
    intro S S' inc
    apply chi_mono
    rintro y ⟨hy,b,hb,he⟩
    exact ⟨hy,b,inc hb,he⟩
  have add (S V) : μ (S ∪ V) ≤ μ S + μ V := by
    refine le_trans (chi_mono _ ?_) (chi_union _ _ _)
    rintro y ⟨hy,b,hb,he⟩
    exact hb.imp (fun h => ⟨hy,b,h,he⟩) (fun h => ⟨hy,b,h,he⟩)
  obtain ⟨W,sw,D,a,gt,_,ok,cost⟩ := applyPeel J T R μ zero mono add width safe big
  let : DecidableEq (A ⊕ p.B) := Classical.typeDecidableEq _
  let left := fun x => (if x ∈ W then
    insert (.inr x) (((J x) \ D).map Function.Embedding.inl) else ∅ : Finset (A ⊕ p.B))
  let right := fun x => (if x ∈ W then
    ((T x \ D).map Function.Embedding.inl) else ∅ : Finset (A ⊕ p.B))
  have memL (x) (hx : x ∈ W) (a) : Sum.inl a ∈ left x ↔ a ∈ J x ∧ a ∉ D := by
    simp [left,hx]
  have memR (x) (hx : x ∈ W) (a) : Sum.inl a ∈ right x ↔ a ∈ T x ∧ a ∉ D := by
    simp [right,hx]
  have names (x) (hx : x ∈ W) (b) : Sum.inr b ∈ left x ∪ right x ↔ b = x := by
    simp [left,right,hx]
  have narrow (x) : (left x ∪ right x).card ≤ u+1 := by
    by_cases hx : x ∈ W
    · have inc : left x ∪ right x ⊆ insert (Sum.inr x) ((J x ∪ T x).map Function.Embedding.inl) := by
        rintro (a|b) ha
        · rw [Finset.mem_union,memL _ hx,memR _ hx] at ha
          exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _
            (Finset.mem_union.mpr (ha.imp And.left And.left)))
        exact Finset.mem_insert.mpr (Or.inl (congrArg Sum.inr ((names _ hx b).mp ha)))
      refine (Finset.card_le_card inc).trans ((Finset.card_insert_le _ _).trans ?_)
      rw [Finset.card_map]; exact Nat.succ_le_succ (width x (sw hx))
    simp [left,right,hx]
  have sep (x) (hx : x ∈ W) : Disjoint (left x) (right x) := by
    apply Finset.disjoint_left.mpr
    rintro (a|b) hl hr
    · exact Finset.disjoint_left.mp (safe x (sw hx))
        ((memL _ hx _).mp hl).1 ((memR _ hx _).mp hr).1
    simp [right,hx] at hr
  have tr (z : A ⊕ p.B) : μ {b | b ∈ W ∧ z ∈ left b ∪ right b} ≤ a + β 1 := by
    cases z with
    | inl z =>
      refine le_trans (mono ?_) ((cost z).trans (Nat.le_add_right _ _))
      rintro x ⟨hx,mem⟩
      rw [Finset.mem_union,memL _ hx,memR _ hx] at mem
      exact ⟨hx,Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (mem.imp And.left And.left),
        mem.elim And.right And.right⟩⟩
    | inr b =>
      refine le_trans (chi_mono _ ?_) (((chi_le _ _ _).mpr
        (localFromM norm _ hg (p.pos (b,i)))).trans (Nat.le_add_left _ _))
      rintro y ⟨_,x,⟨hx,mem⟩,e⟩
      rw [(names _ hx _).mp mem]
      exact (show g.G.Adj y (p.pos (x,i)) from e).symm
  obtain ⟨can⟩ := run a g hg r p w reg i Y sub W left right narrow sep
    (fun x hx => ⟨_,(names x hx _).mpr rfl⟩) tr gt
  refine ⟨⟨can.tree,can.top,can.sub.trans sw,can.layout,can.childAt,fun z => sw (can.mem z),
    can.outside,can.inj,can.edge,?_⟩⟩
  intro z x hx
  have h : x ∈ W := by
    rcases hx with ht|⟨v,rfl⟩
    · exact can.sub ht
    exact can.mem _
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have no := ok _ h _ (can.mem z) a ha hb
  exact Finset.disjoint_left.mp (can.guard z x hx) ((memL _ h _).mpr ⟨ha,no⟩)
    ((memR _ (can.mem z) _).mpr ⟨hb,no⟩)

end Serving

 


theorem claim14 {Z : Type} {G : SimpleGraph Z} {β : ℕ → ℕ} {k : ℕ} {F : Graph → Prop}
    (norm : Normal G k F β) : PoolsBound F := by
  intro h d hd r _ σ K w s ver cov n hn a H
  let D := Nat.card (shoots d (h+1))*n+1
  obtain ⟨c,make⟩ := Serving.erasure norm hd ver cov σ (a + D*(H*a))
  refine ⟨D,c,?_⟩
  rintro j U sub C adm A J width i R ⟨wit⟩
  by_contra! big
  obtain ⟨can⟩ := make _ (s.member j) r _ w (s.reg j) i (outsideRows _ (h+2) U C)
    (fun _ h => sub h.1.1) ↑R J wit.T
    (fun x hx => (Finset.card_union_le _ _).trans (Nat.add_le_add (width x) (wit.width x hx)))
    wit.safe big
  exact s.fails j (Serving.finishCanopy sub adm hn (Nat.lt_succ_self _) wit
    (Set.Subset.refl _) can)
end
end Records
end GS
