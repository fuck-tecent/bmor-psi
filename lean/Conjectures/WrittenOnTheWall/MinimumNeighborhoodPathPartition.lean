import Mathlib

/-
Written on the Wall II, conjecture 418b (E. DeLaVina).
Mathematical inspiration: Luke Ivers, Universal Proof of Written on the Wall II,
Conjecture 418b, Zenodo https://zenodo.org/records/25133514 (Apache-2.0).
Independent formalization; no code from the cited archive is reused.
-/

section
namespace DotWOW418b
open Finset SimpleGraph

def tally {V : Type*} [DecidableEq V] (S : Finset V) (L : List V) : ℕ :=
  L.countP (fun x => x ∈ S)

theorem tally_cons {V : Type*} [DecidableEq V] (S : Finset V) (v : V) (L : List V) :
    tally S (v::L) = tally S L + (if v ∈ S then 1 else 0) := by
  simp [tally,List.countP_cons]

theorem tally_append {V : Type*} [DecidableEq V] (S : Finset V) (L M : List V) :
    tally S (L++M) = tally S L + tally S M := by simp [tally,List.countP_append]

theorem tally_reverse {V : Type*} [DecidableEq V] (S : Finset V) (L : List V) :
    tally S L.reverse = tally S L := by simp [tally]

/-- Credit each occurrence in X to its successor in B, with the final vertex exempt. -/
theorem walk_tally {V : Type*} [DecidableEq V] {G : SimpleGraph V} (X B : Finset V)
    (hxb : ∀ u ∈ X, ∀ v, G.Adj u v → v ∈ B) {a z : V} (w : G.Walk a z) :
    tally X w.support + (if a ∈ B then 1 else 0) ≤
    tally B w.support + (if z ∈ X then 1 else 0) := by
  induction w with
  | nil =>
    simp [tally,List.countP_cons,Nat.add_comm]
  | @cons u v z huv w ih =>
    rw [Walk.support_cons,tally_cons,tally_cons]
    have hi : (if u ∈ X then 1 else 0) ≤ (if v ∈ B then 1 else 0) := by
      by_cases hu : u ∈ X
      · simp [hu,hxb u hu v huv]
      · simp [hu]
    omega

theorem walk_tally_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} (X B : Finset V)
    (hxb : ∀ u ∈ X, ∀ v, G.Adj u v → v ∈ B) {a z : V} (w : G.Walk a z) :
    tally X w.support ≤ tally B w.support + 1 := by
  have hh := walk_tally X B hxb w
  by_cases hz : z ∈ X <;> simp [hz] at hh <;> omega

/-- When there is a clean anchor, match successors toward it on each side. -/
theorem walk_tally_anchor {V : Type*} [DecidableEq V] {G : SimpleGraph V} (X B : Finset V)
    (hxb : ∀ u ∈ X, ∀ v, G.Adj u v → v ∈ B)
    {a z v : V} (w : G.Walk a z) (hv : v ∈ w.support) (hx : v ∉ X) (hb : v ∉ B) :
    tally X w.support ≤ tally B w.support := by
  let l := w.takeUntil v hv
  let r := w.dropUntil v hv
  have hl := walk_tally X B hxb l
  have hr := walk_tally X B hxb r.reverse
  simp only [hx,ite_false,Walk.support_reverse,tally_reverse,Nat.add_zero] at hl hr
  have hd : ∀ (S : Finset V), v ∉ S → tally S w.support=tally S l.support+tally S r.support := by
    intro S hn
    have he : l.append r=w := w.take_spec hv
    rw [← he, Walk.support_append, tally_append]
    have ht := congrArg (tally S) r.cons_tail_support
    rw [tally_cons,ite_eq_right hn,Nat.add_zero] at ht
    rw [ht]
  rw [hd X hx,hd B hb]
  omega

theorem support_card_eq_tally {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : Finset V) {x y : V} {w : G.Walk x y} (hw : w.IsPath) :
    (w.support.toFinset ∩ P).card=tally P w.support := by
  unfold tally
  rw [← hw.support_nodup.card_eq_countP]
  rfl

theorem leaf_at_endpoint {V : Type*} {G : SimpleGraph V} {z : V}
    (hl : ∀ a b, G.Adj z a → G.Adj z b → a=b)
    {x y : V} (w : G.Walk x y) (hw : w.IsPath) (hz : z ∈ w.support) : z=x ∨ z=y := by
  induction w with
  | nil => exact Or.inl (by simpa using hz)
  | @cons a b c hab p ih =>
    rcases List.mem_cons.mp hz with rfl | hp
    · exact Or.inl rfl
    have hh := (Walk.cons_isPath_iff hab p).1 hw
    rcases ih hh.1 hp with he | he
    · subst b
      cases p with
      | nil => exact Or.inr rfl
      | @cons _ d _ hzd q =>
        have ha : a=d := hl a d hab.symm hzd
        exact False.elim (hh.2 (ha.symm ▸ List.mem_cons_of_mem _ q.start_mem_support))
    · exact Or.inr he

theorem leaf_card_le_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : Finset V) (hl : ∀ z ∈ P, ∀ a b, G.Adj z a → G.Adj z b → a=b)
    {x y : V} {w : G.Walk x y} (hw : w.IsPath) : (w.support.toFinset ∩ P).card ≤ 2 := by
  have h : w.support.toFinset ∩ P ⊆ ({x,y} : Finset V) := by
    intro z hz
    obtain ⟨hz,hp⟩ := mem_inter.mp hz
    exact mem_insert.mpr ((leaf_at_endpoint (hl z hp) w hw (List.mem_toFinset.mp hz)).imp_right mem_singleton.mpr)
  exact (card_le_card h).trans card_le_two

end DotWOW418b
end

section
namespace DotWOW418b
open Finset SimpleGraph

def Indep {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v

def Dominates {V : Type*} (G : SimpleGraph V) (T I : Finset V) : Prop :=
  ∀ x ∈ T, x ∉ I → ∃ y ∈ I, G.Adj x y

noncomputable def near {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) : Finset V :=
  open scoped Classical in univ.filter (fun x => ∃ u ∈ T, G.Adj u x)

theorem in_near {V : Type*} [Fintype V] {G : SimpleGraph V} {T : Finset V} {x : V} :
    x ∈ near G T ↔ ∃ u ∈ T, G.Adj u x := by simp [near]

theorem near_mono {V : Type*} [Fintype V] {G : SimpleGraph V} {T S : Finset V} (h : T ⊆ S) :
    near G T ⊆ near G S := by
  intro x hx
  obtain ⟨u,hu,he⟩ := in_near.mp hx
  exact in_near.mpr ⟨u,h hu,he⟩

theorem indep_insert {V : Type*} [DecidableEq V] {G : SimpleGraph V} {I : Finset V} {x : V}
    (hI : Indep G I) (hn : ∀ y ∈ I, ¬G.Adj x y) : Indep G (insert x I) := by
  intro u hu v hv ha
  rcases mem_insert.mp hu with rfl|hu'
  · rcases mem_insert.mp hv with rfl|hv
    · exact G.loopless.irrefl _ ha
    · exact hn _ hv ha
  · rcases mem_insert.mp hv with rfl|hv
    · exact hn _ hu' ha.symm
    · exact hI _ hu' _ hv ha

theorem extend {V : Type*} [DecidableEq V] (G : SimpleGraph V) {P T : Finset V}
    (hPT : P ⊆ T) (hP : Indep G P) :
    ∃ I : Finset V, P ⊆ I ∧ I ⊆ T ∧ Indep G I ∧ Dominates G T I := by
  classical
  let C := T.powerset.filter (fun I => P ⊆ I ∧ Indep G I)
  have hn : C.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr hPT, subset_rfl, hP⟩⟩
  obtain ⟨I,hI,hmax⟩ := exists_max_image C (fun S => S.card) hn
  have hI' := mem_filter.mp hI
  refine ⟨I,hI'.2.1,mem_powerset.mp hI'.1,hI'.2.2,?_⟩
  intro x hx hnot
  by_contra! hxI
  have hs : insert x I ⊆ T := insert_subset hx (mem_powerset.mp hI'.1)
  have hm : insert x I ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr hs,hI'.2.1.trans (subset_insert ..),indep_insert hI'.2.2 hxI⟩
  have hcard := hmax _ hm
  rw [card_insert_of_notMem hnot] at hcard
  omega

theorem extend_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V) (T : Finset V) :
    ∃ I : Finset V, I ⊆ T ∧ Indep G I ∧ Dominates G T I := by
  obtain ⟨I,_,hI,hP,hD⟩ := extend G (empty_subset T)
    (show Indep G ∅ from fun _ hu => False.elim (notMem_empty _ hu))
  exact ⟨I,hI,hP,hD⟩

structure Completion {V : Type*} (G : SimpleGraph V) (A I₀ : Finset V) where
  I : Finset V
  J : Finset V
  extendsI : I₀ ⊆ I
  outside : ∀ x ∈ I, x ∉ A
  inside : J ⊆ A
  indepI : Indep G I
  indepJ : Indep G J
  noCross : ∀ x ∈ J, ∀ y ∈ I, ¬G.Adj x y
  dominatesI : ∀ x, x ∉ A → x ∉ I → ∃ y ∈ I, G.Adj x y
  dominatesAll : ∀ x, x ∉ I → x ∉ J → ∃ y, (y ∈ I ∨ y ∈ J) ∧ G.Adj x y

theorem completion {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A I₀ : Finset V)
    (hI₀ : Indep G I₀) (hout : ∀ x ∈ I₀, x ∉ A) : Nonempty (Completion G A I₀) := by
  classical
  let T : Finset V := univ \ A
  have hsub : I₀ ⊆ T := fun x hx => mem_sdiff.mpr ⟨mem_univ _, hout x hx⟩
  obtain ⟨I,h₀,hI,hi,hdom⟩ := extend G hsub hI₀
  let W := A \ near G I
  obtain ⟨J,hJ,hj,hdom'⟩ := extend_empty G W
  refine ⟨⟨I,J,h₀,fun x hx => (mem_sdiff.mp (hI hx)).2,
    hJ.trans sdiff_subset,hi,hj,?_,?_,?_⟩⟩
  · intro x hx y hy h
    exact (mem_sdiff.mp (hJ hx)).2 (in_near.mpr ⟨y,hy,h.symm⟩)
  · intro x hxa hxi
    exact hdom x (mem_sdiff.mpr ⟨mem_univ _,hxa⟩) hxi
  · intro x hxi hxj
    by_cases hxa : x ∈ A
    · by_cases hxn : x ∈ near G I
      · obtain ⟨y,hy,ha⟩ := in_near.mp hxn
        exact ⟨y,Or.inl hy,ha.symm⟩
      obtain ⟨y,hy,ha⟩ := hdom' x (mem_sdiff.mpr ⟨hxa,hxn⟩) hxj
      exact ⟨y,Or.inr hy,ha⟩
    · obtain ⟨y,hy,ha⟩ := hdom x (mem_sdiff.mpr ⟨mem_univ _,hxa⟩) hxi
      exact ⟨y,Or.inl hy,ha⟩

theorem Completion.near_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V} {A I₀ : Finset V}
    (C : Completion G A I₀) {x : V} (hx : x ∈ near G C.J) : x ∉ C.I ∧ x ∉ C.J := by
  obtain ⟨y,hy,ha⟩ := in_near.mp hx
  exact ⟨fun h => C.noCross y hy x h ha,fun h => C.indepJ y hy x h ha⟩

theorem Completion.dom_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A I₀ : Finset V} (C : Completion G A I₀) :
    sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ Indep G D ∧
      ∀ v : V, v ∉ D → ∃ w ∈ D, G.Adj v w} ≤ (G.induce ((A : Set V)ᶜ)).indepNum + C.J.card := by
  classical
  let f : {x // x ∈ C.I} ↪ ↥((A : Set V)ᶜ) :=
    ⟨fun x => ⟨x.val,C.outside x.val x.property⟩,fun x y h => Subtype.ext (congrArg (fun z : ↥((A : Set V)ᶜ) => z.val) h)⟩
  let M := C.I.attach.map f
  have hM : (G.induce ((A : Set V)ᶜ)).IsIndepSet (M : Set _) := by
    intro u hu v hv _
    obtain ⟨u',_,rfl⟩ := mem_map.mp hu
    obtain ⟨v',_,rfl⟩ := mem_map.mp hv
    exact C.indepI _ u'.property _ v'.property
  have hI : C.I.card ≤ (G.induce ((A : Set V)ᶜ)).indepNum := by
    simpa [M] using hM.card_le_indepNum
  have hu : Indep G (C.I ∪ C.J) := by
    intro x hx y hy ha
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact C.indepI x hx y hy ha
    · exact C.noCross y hy x hx ha.symm
    · exact C.noCross x hx y hy ha
    · exact C.indepJ x hx y hy ha
  have hd : ∀ x : V, x ∉ C.I ∪ C.J → ∃ y ∈ C.I ∪ C.J, G.Adj x y := by
    intro x hx
    obtain ⟨y,hy,he⟩ := C.dominatesAll x (fun h => hx (mem_union_left _ h)) (fun h => hx (mem_union_right _ h))
    exact ⟨y,mem_union.mpr hy,he⟩
  have hmem : (C.I ∪ C.J).card ∈ {k : ℕ | ∃ D : Finset V, D.card = k ∧ Indep G D ∧
      ∀ v : V, v ∉ D → ∃ w ∈ D, G.Adj v w} := ⟨_,rfl,hu,hd⟩
  exact (Nat.sInf_le hmem).trans ((card_union_le _ _).trans (Nat.add_le_add_right hI _))

end DotWOW418b
end

section
namespace DotWOW418b
open Finset SimpleGraph
open scoped BigOperators

def IsCover {V : Type*} [DecidableEq V] (G : SimpleGraph V) (F : Finset (Finset V)) : Prop :=
  (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
  (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
  ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S

noncomputable def coverNumber {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (Finset V), F.card=k ∧ IsCover G F}

theorem has_cover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ F : Finset (Finset V), IsCover G F := by
  let F := (univ : Finset V).image (fun x => ({x} : Finset V))
  refine ⟨F,?_,?_,?_⟩
  · intro S hS T hT hne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hS
    obtain ⟨y,_,rfl⟩ := mem_image.mp hT
    exact disjoint_singleton.mpr (fun e => hne (congrArg singleton e))
  · intro x
    exact ⟨{x},mem_image_of_mem _ (mem_univ _),mem_singleton_self _⟩
  · intro S hS
    obtain ⟨x,_,rfl⟩ := mem_image.mp hS
    exact ⟨x,x,Walk.nil,Walk.IsPath.nil,by simp⟩

theorem min_cover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ F : Finset (Finset V), F.card=coverNumber G ∧ IsCover G F := by
  obtain ⟨F,hF⟩ := has_cover G
  exact Nat.sInf_mem (show {k : ℕ | ∃ F : Finset (Finset V), F.card=k ∧ IsCover G F}.Nonempty
    from ⟨F.card,F,rfl,hF⟩)

theorem cover_pos {V : Type*} [Nonempty V] [DecidableEq V] {G : SimpleGraph V}
    {F : Finset (Finset V)} (hF : IsCover G F) : 1 ≤ F.card := by
  let x : V := Classical.choice inferInstance
  obtain ⟨S,hS,_⟩ := hF.2.1 x
  exact card_pos.mpr ⟨S,hS⟩

theorem cover_count {V : Type*} [DecidableEq V] {G : SimpleGraph V} {F : Finset (Finset V)}
    (hF : IsCover G F) (Z : Finset V) : Z.card = ∑ S ∈ F, (S ∩ Z).card := by
  have he : F.biUnion (fun S => S ∩ Z) = Z := by
    ext x
    constructor
    · intro h
      obtain ⟨S,_,hx⟩ := mem_biUnion.mp h
      exact (mem_inter.mp hx).2
    · intro hx
      obtain ⟨S,hS,hx'⟩ := hF.2.1 x
      exact mem_biUnion.mpr ⟨S,hS, mem_inter.mpr ⟨hx',hx⟩⟩
  trans (F.biUnion (fun S => S ∩ Z)).card
  · rw [he]
  apply card_biUnion
  intro S hS T hT hne
  exact (hF.1 S hS T hT hne).mono inter_subset_left inter_subset_left

theorem cover_tally {V : Type*} [DecidableEq V] {G : SimpleGraph V} {F : Finset (Finset V)}
    (hF : IsCover G F) (X B : Finset V) (hxb : ∀ u ∈ X, ∀ v, G.Adj u v → v ∈ B) :
    X.card ≤ B.card+F.card := by
  have h : ∀ S ∈ F, (S ∩ X).card ≤ (S ∩ B).card+1 := by
    intro S hS
    obtain ⟨x,y,w,hw,rfl⟩ := hF.2.2 S hS
    rw [support_card_eq_tally X hw,support_card_eq_tally B hw]
    exact walk_tally_le X B hxb w
  have q := sum_le_sum h
  simpa [sum_add_distrib,← cover_count hF X,← cover_count hF B] using q

theorem cover_anchor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {F : Finset (Finset V)} (hF : IsCover G F) (h1 : F.card=1)
    (X B : Finset V) (hxb : ∀ u ∈ X, ∀ v, G.Adj u v → v ∈ B)
    (z : V) (hx : z ∉ X) (hb : z ∉ B) : X.card ≤ B.card := by
  obtain ⟨S,hS⟩ := card_eq_one.mp h1
  have hs (v : V) : v ∈ S := by simpa [hS] using hF.2.1 v
  obtain ⟨a,b,w,hw,he⟩ := hF.2.2 S (by simp [hS])
  have hz := List.mem_toFinset.mp (he.symm ▸ hs z)
  have hh := walk_tally_anchor X B hxb w hz hx hb
  rw [← support_card_eq_tally X hw,← support_card_eq_tally B hw,he] at hh
  rw [cover_count hF X,cover_count hF B,hS,sum_singleton,sum_singleton]
  exact hh

theorem cover_leaves {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {F : Finset (Finset V)} (hF : IsCover G F) (L : Finset V)
    (hl : ∀ z ∈ L, ∀ a b, G.Adj z a → G.Adj z b → a=b) : L.card ≤ 2*F.card := by
  have h : ∀ S ∈ F, (S ∩ L).card ≤ 2 := by
    intro S hS
    obtain ⟨x,y,w,hw,rfl⟩ := hF.2.2 S hS
    exact leaf_card_le_two L hl hw
  have q := sum_le_sum h
  simpa [Nat.mul_comm,← cover_count hF L] using q

end DotWOW418b
end

section
namespace DotWOW418b
open SimpleGraph Finset
open scoped Sym2

noncomputable def edgesIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (U : Finset V) : Finset (Sym2 V) :=
  open scoped Classical in G.edgeFinset.filter (fun e => e.toFinset ⊆ U)

theorem in_edgesIn {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {U : Finset V} {u v : V} :
    s(u,v) ∈ edgesIn G U ↔ G.Adj u v ∧ u ∈ U ∧ v ∈ U := by
  simp [edgesIn,mem_edgeFinset,mem_edgeSet,Sym2.toFinset_mk_eq,insert_subset_iff]

/-- Edges crossing a disjoint two-colouring remember uniquely their vertex on either side. -/
theorem charge {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (U B K : Finset V) (hdis : Disjoint B K)
    (hn : ∀ x ∈ B, ∃ y ∈ K, G.Adj x y ∧ x ∈ U ∧ y ∈ U) :
    B.card ≤ (edgesIn G U).card := by
  classical
  let f (x : V) : Sym2 V := if h : x ∈ B then s(x,(hn x h).choose) else Sym2.diag x
  have hf x (hx : x ∈ B) : f x = s(x,(hn x hx).choose) := by simp [f,hx]
  apply card_le_card_of_injOn f
  · intro x hx
    change x ∈ B at hx
    rw [hf x hx]
    exact in_edgesIn.mpr (hn x hx).choose_spec.2
  · intro x hx y hy he
    change x ∈ B at hx
    change y ∈ B at hy
    rw [hf x hx,hf y hy,Sym2.eq_iff] at he
    exact he.elim And.left (fun h => False.elim
      (disjoint_left.mp hdis hx (h.1.symm ▸ (hn y hy).choose_spec.1)))

theorem Completion.charge_inside {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {A I₀ : Finset V} (C : Completion G A I₀)
    (hpos : ∀ x, ∃ y, G.Adj x y) (h : ∀ x ∈ C.J, ∀ y, G.Adj x y → y ∈ A) :
    C.J.card ≤ (edgesIn G (near G A)).card := by
  apply charge (near G A) C.J (univ \ C.J) disjoint_sdiff
  intro x hx
  obtain ⟨y,ha⟩ := hpos x
  refine ⟨y,mem_sdiff.mpr ⟨mem_univ _,fun hy => C.indepJ x hx y hy ha⟩,ha,?_,?_⟩
  · exact in_near.mpr ⟨y,h x hx y ha,ha.symm⟩
  · exact in_near.mpr ⟨x,C.inside hx,ha⟩

theorem Completion.near_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {A I₀ : Finset V} (C : Completion G A I₀)
    (h₀ : I₀ ⊆ near G A \ A) (hmax : Dominates G (near G A \ A) I₀) :
    (near G C.J).card ≤ (edgesIn G (near G A)).card := by
  classical
  have hdis : Disjoint (near G C.J) (C.I ∪ C.J) := by
    rw [Finset.disjoint_left]
    intro x hx hu
    exact (mem_union.mp hu).elim (C.near_disjoint hx).1 (C.near_disjoint hx).2
  apply charge (near G A) (near G C.J) (C.I ∪ C.J) hdis
  intro x hx
  have hu := near_mono C.inside hx
  by_cases ha : x ∈ A
  · obtain ⟨y,hy,hxy⟩ := in_near.mp hx
    exact ⟨y,mem_union_right _ hy,hxy.symm,hu,in_near.mpr ⟨x,ha,hxy.symm⟩⟩
  · have hnot : x ∉ I₀ := fun h => (C.near_disjoint hx).1 (C.extendsI h)
    obtain ⟨y,hy,hxy⟩ := hmax x (mem_sdiff.mpr ⟨hu,ha⟩) hnot
    exact ⟨y,mem_union_left _ (C.extendsI hy),hxy,hu,(mem_sdiff.mp (h₀ hy)).1⟩

theorem Completion.whole_out_inside {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A I₀ : Finset V} (C : Completion G A I₀)
    (h₀ : near G A \ A ⊆ I₀) :
    ∀ x ∈ C.J, ∀ y, G.Adj x y → y ∈ A := by
  intro x hx y ha
  by_contra hy
  have hm : y ∈ near G A \ A := mem_sdiff.mpr ⟨in_near.mpr ⟨x,C.inside hx,ha⟩,hy⟩
  exact C.noCross x hx y (C.extendsI (h₀ hm)) ha

theorem Completion.emptyI_inside {V : Type*} {G : SimpleGraph V} {A I₀ : Finset V}
    (C : Completion G A I₀) (he : C.I = ∅) : ∀ x, x ∈ A := by
  intro x
  by_contra hn
  obtain ⟨y,hy,_⟩ := C.dominatesI x hn (by simp [he])
  simp [he] at hy

theorem no_edge_of_card_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {U : Finset V} (h : (edgesIn G U).card=0) : Indep G U := by
  intro u hu v hv ha
  have he := in_edgesIn.mpr ⟨ha,hu,hv⟩
  simp [card_eq_zero.mp h] at he

end DotWOW418b
end

section
namespace DotWOW418b
open SimpleGraph Finset
open scoped Sym2

noncomputable def domNumber {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, D.card=k ∧ Indep G D ∧
    ∀ v : V, v ∉ D → ∃ w ∈ D, G.Adj v w}

noncomputable def leavesFor {V : Type*} (G : SimpleGraph V) (A : Finset V) (z : V) : Finset V :=
  open scoped Classical in A.filter (fun u => ∀ v, G.Adj u v → v=z)

theorem pick_fewer_leaves {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    {F : Finset (Finset V)} (hF : IsCover G F) (hpos : ∀ x, ∃ y, G.Adj x y)
    {x y : V} (hne : x ≠ y) :
    ∃ z, (z=x ∨ z=y) ∧ (leavesFor G A z).card ≤ F.card := by
  classical
  let X := leavesFor G A x
  let Y := leavesFor G A y
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro z hx hy
    obtain ⟨w,hw⟩ := hpos z
    exact hne (((mem_filter.mp hx).2 w hw).symm.trans ((mem_filter.mp hy).2 w hw))
  have hleaf : ∀ z ∈ X ∪ Y, ∀ a b, G.Adj z a → G.Adj z b → a=b := by
    intro z hz a b ha hb
    rcases mem_union.mp hz with hx|hy
    · exact ((mem_filter.mp hx).2 a ha).trans (((mem_filter.mp hx).2 b hb).symm)
    · exact ((mem_filter.mp hy).2 a ha).trans (((mem_filter.mp hy).2 b hb).symm)
  have h := cover_leaves hF (X ∪ Y) hleaf
  rw [card_union_of_disjoint hXY] at h
  by_cases hx : X.card ≤ F.card
  · exact ⟨x,Or.inl rfl,hx⟩
  exact ⟨y,Or.inr rfl,(show Y.card ≤ F.card by omega)⟩

theorem only_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {U : Finset V} {x y u v : V} (hE : edgesIn G U = {s(x,y)})
    (hu : u ∈ U) (hv : v ∈ U) (ha : G.Adj u v) : (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  have h := in_edgesIn.mpr ⟨ha,hu,hv⟩
  rw [hE,mem_singleton] at h
  exact Sym2.eq_iff.mp h

theorem single_edge {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (A : Finset V) (hpos : ∀ x, ∃ y, G.Adj x y)
    {F : Finset (Finset V)} (hF : IsCover G F) (hE : (edgesIn G (near G A)).card=1) :
    domNumber G ≤ (G.induce ((A : Set V)ᶜ)).indepNum + F.card := by
  classical
  let U := near G A
  obtain ⟨e,he⟩ := card_eq_one.mp hE
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
  have he' : edgesIn G U = {s(x,y)} := he
  have hxy := (in_edgesIn.mp (show s(x,y) ∈ edgesIn G U by simp [he'])).1
  by_cases hA : x ∈ A ∨ y ∈ A
  · have hi : Indep G (U \ A) := by
      intro u hu v hv ha
      obtain ⟨hU,hn⟩ := mem_sdiff.mp hu
      obtain ⟨hU',hn'⟩ := mem_sdiff.mp hv
      rcases only_pair he' hU hU' ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hA.elim hn hn'
      · exact hA.elim hn' hn
    obtain ⟨C⟩ := completion G A (U \ A) hi (fun _ hu => (mem_sdiff.mp hu).2)
    have h := C.charge_inside hpos (C.whole_out_inside subset_rfl)
    rw [hE] at h
    exact C.dom_bound.trans (Nat.add_le_add_left (h.trans (cover_pos hF)) _)
  push Not at hA
  have hOut : ∀ u ∈ U, u ∉ A := by
    intro u hu hau
    obtain ⟨v,hv,hvu⟩ := in_near.mp hu
    have hvu' : v ∈ U := in_near.mpr ⟨u,hau,hvu.symm⟩
    rcases only_pair he' hu hvu' hvu.symm with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact hA.1 hau
    · exact hA.2 hau
  obtain ⟨z,hz,hsmall⟩ := pick_fewer_leaves (A:=A) hF hpos hxy.ne
  let I₀ := U.erase z
  have hi : Indep G I₀ := by
    intro u hu v hv ha
    obtain ⟨huz,hu'⟩ := mem_erase.mp hu
    obtain ⟨hvz,hv'⟩ := mem_erase.mp hv
    rcases only_pair he' hu' hv' ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hz.elim (fun e => huz e.symm) (fun e => hvz e.symm)
    · exact hz.elim (fun e => hvz e.symm) (fun e => huz e.symm)
  obtain ⟨C⟩ := completion G A I₀ hi (fun u hu => hOut u (mem_erase.mp hu).2)
  have hc : C.J ⊆ leavesFor G A z := by
    intro u hu
    simp only [leavesFor,mem_filter]
    refine ⟨C.inside hu,?_⟩
    intro v hv
    by_contra hne
    have hn : v ∈ I₀ := mem_erase.mpr ⟨hne,in_near.mpr ⟨u,C.inside hu,hv⟩⟩
    exact C.noCross u hu v (C.extendsI hn) hv
  exact C.dom_bound.trans (Nat.add_le_add_left ((card_le_card hc).trans hsmall) _)

end DotWOW418b
end

section
namespace DotWOW418b
open Finset SimpleGraph

theorem mul_room {e p : ℕ} (he : 2 ≤ e) (hp : 2 ≤ p) : e+p ≤ e*p := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hp
  calc
    (2+a)+(2+b) ≤ 4+2*a+2*b+a*b := by omega
    _ = (2+a)*(2+b) := by ring

theorem bound_for_cover {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (A : Finset V) (hpos : ∀ x, ∃ y, G.Adj x y)
    {F : Finset (Finset V)} (hF : IsCover G F) :
    domNumber G ≤ (G.induce ((A : Set V)ᶜ)).indepNum + (edgesIn G (near G A)).card * F.card := by
  classical
  let U := near G A
  let e := (edgesIn G U).card
  change _ ≤ _ + e*F.card
  by_cases h0 : e=0
  · have hi : Indep G U := no_edge_of_card_zero h0
    obtain ⟨C⟩ := completion G A (U \ A) (fun u hu v hv => hi u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1)
      (fun u hu => (mem_sdiff.mp hu).2)
    have hd := C.charge_inside hpos (C.whole_out_inside subset_rfl)
    exact C.dom_bound.trans (Nat.add_le_add_left (show C.J.card ≤ e*F.card by rw [h0,zero_mul]; exact hd.trans h0.le) _)
  by_cases h1 : e=1
  · rw [h1,one_mul]
    exact single_edge G A hpos hF h1
  have he : 2 ≤ e := by omega
  obtain ⟨I₀,hI₀,hind,hdom⟩ := extend_empty G (U \ A)
  obtain ⟨C⟩ := completion G A I₀ hind (fun u hu => (mem_sdiff.mp (hI₀ hu)).2)
  have hB : (near G C.J).card ≤ e := C.near_card hI₀ hdom
  have hxb : ∀ u ∈ C.J, ∀ v, G.Adj u v → v ∈ near G C.J :=
    fun u hu v hv => in_near.mpr ⟨u,hu,hv⟩
  apply C.dom_bound.trans
  apply Nat.add_le_add_left
  by_cases hp : F.card=1
  · rw [hp,mul_one]
    rcases C.I.eq_empty_or_nonempty with hI|hI
    · exact C.charge_inside hpos (fun _ _ y _ => C.emptyI_inside hI y)
    obtain ⟨z,hz⟩ := hI
    have hx : z ∉ C.J := fun hm => C.outside z hz (C.inside hm)
    have hb : z ∉ near G C.J := fun hm => (C.near_disjoint hm).1 hz
    exact (cover_anchor hF hp C.J (near G C.J) hxb z hx hb).trans hB
  have hp' : 2 ≤ F.card := by have := cover_pos hF; omega
  exact (cover_tally hF C.J (near G C.J) hxb).trans
    ((Nat.add_le_add_right hB _).trans (mul_room he hp'))

theorem bound {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (A : Finset V) (hpos : ∀ x, ∃ y, G.Adj x y) :
    domNumber G ≤ (G.induce ((A : Set V)ᶜ)).indepNum + (edgesIn G (near G A)).card * coverNumber G := by
  obtain ⟨F,hFe,hF⟩ := min_cover G
  rw [← hFe]
  exact bound_for_cover G A hpos hF

end DotWOW418b
end

open SimpleGraph

theorem Conjectures.WrittenOnTheWall.MinimumNeighborhoodPathPartition : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card V → 
      let ι := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        (∀ v ∈ D, ∀ w ∈ D, ¬ G.Adj v w) ∧
        ∀ v : V, v ∉ D → ∃ w ∈ D, G.Adj v w}
      let p := sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
        (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
        (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
        ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}
      let A := Finset.univ.filter (fun v => G.degree v = G.minDegree)
      let U := Finset.univ.filter (fun w => ∃ v ∈ A, G.Adj v w)
      let e := (G.edgeFinset.filter (fun xy => xy.toFinset ⊆ U)).card
      ι ≤ (G.induce ((A : Set V)ᶜ)).indepNum + e*p) := by
  classical
  intro V ft de G dr hG hcard ι p A U e
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hU : DotWOW418b.near G A = U := by
    ext v
    simp [DotWOW418b.near,U]
  have hE : DotWOW418b.edgesIn G U = G.edgeFinset.filter (fun f => f.toFinset ⊆ U) := by
    ext f
    simp [DotWOW418b.edgesIn]
  have h := DotWOW418b.bound G A (fun x => hG.preconnected.exists_adj_of_nontrivial x)
  rw [hU,hE] at h
  exact h
