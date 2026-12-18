import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Short
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.OrdinaryMore

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph Thinning

structure Forest {V : Type} (R D : V → V → Prop)
    (S : ℕ → Set V) (b h : ℕ) : Prop where
  apart : ∀ i j, i < j → j ≤ h → Disjoint (S i) (S j)
  next : ∀ i, i < h → ∀ x ∈ S i, ∀ y, R x y → y ∈ S (i+1)
  parent : ∀ x y z, R x z → R y z → x = y
  step : ∀ x y, R x y → D y x
  cap : ∀ i j, i < j → j ≤ h → ∀ y ∈ S j, {x | x ∈ S i ∧ D y x}.ncard ≤ b
  induced : ∀ p : ℕ → V, p 0 ∈ S 0 → (∀ i, i < h → R (p i) (p (i+1))) →
    ∀ i j, i < j → j ≤ h → D (p j) (p i) → i+1 = j

namespace Forest

variable {V : Type} {G : SimpleGraph V} {R D : V → V → Prop} {S : ℕ → Set V}
    {b h m n k : ℕ}

abbrev Child (x y : Addr n h) := ∃ i, y.val = i :: x.val

 
structure Tree (R : V → V → Prop) (S : ℕ → Set V) (n h : ℕ) where
  p : Addr n h → V
  inj : Function.Injective p
  mem : ∀ x, p x ∈ S x.val.length
  step : ∀ x y, Child x y → R (p x) (p y)

 

theorem unfoldMarks [Finite V] (F : Forest R D S b h)
    {x : V} (hx : x ∈ S 0) (mark : O18Marked R m h x) :
    Nonempty (Tree R S m h) := by
  let A := fun i => {y | y ∈ S i ∧ O18Marked R m (h-i) y}
  have lifts : ∀ i < h, Profiles.Lift R m (A i) (A (i+1)) := by
    intro i hi y hy
    have hy' : O18Marked R m (h-i) y := hy.2
    rw [show h-i = (h-(i+1))+1 by omega,O18Marked] at hy'
    apply hy'.trans
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro z ⟨edge,hd⟩
    exact ⟨⟨F.next _ hi _ hy.1 _ edge,hd⟩,edge,fun u _ hu => F.parent _ _ _ hu edge⟩
  obtain ⟨c,hc⟩ := HeightProof.children A lifts
  let p := HeightProof.loc c x
  have mem (u : List (Fin m)) (hu : u.length ≤ h) : p u ∈ A u.length := by
    induction u with
    | nil => exact ⟨hx,mark⟩
    | cons i u ih =>
      have lt : u.length < h := hu
      exact ((hc _ lt _ (ih lt.le)).2 i).1
  have edge (i : Fin m) (u : List (Fin m)) (hu : u.length < h) : R (p u) (p (i::u)) :=
    ((hc _ hu _ (mem u hu.le)).2 i).2.1
  have same (u v : List (Fin m)) (hu : u.length ≤ h) (eq : u.length = v.length)
      (pe : p u = p v) : u = v := by
    induction u generalizing v with
    | nil => exact (List.length_eq_zero_iff.mp eq.symm).symm
    | cons i u ih =>
      cases v with
      | nil => simp at eq
      | cons j v =>
        simp only [List.length_cons,Nat.succ.injEq] at eq
        have lt : u.length < h := hu
        have r := edge i u lt
        rw [pe] at r
        obtain rfl := ih v lt.le eq (F.parent _ _ _ r (edge j v (eq ▸ lt)))
        exact congrArg (· :: u) ((hc _ lt _ (mem u lt.le)).1 pe)
  refine ⟨⟨fun x => p x.val,?_,fun x => (mem _ x.property).1,?_⟩⟩
  · rintro ⟨u,hu⟩ ⟨v,hv⟩ (pe : p u = p v)
    apply Subtype.ext
    apply same u v hu _ pe
    have hv' : p u ∈ S v.length := pe.symm ▸ (mem v hv).1
    rcases lt_trichotomy u.length v.length with l|e|g
    · exact False.elim (Set.disjoint_left.mp (F.apart _ _ l hv) (mem u hu).1 hv')
    · exact e
    · exact False.elim (Set.disjoint_left.mp (F.apart _ _ g hu) hv' (mem u hu).1)
  · rintro ⟨u,hu⟩ ⟨v,hv⟩ ⟨i,e⟩
    change v = i :: u at e
    subst v
    exact edge i u hv

def Tree.thin (t : Tree R S m h) (q : Full n h ↪g Full m h)
    (level : ∀ x, (q x).val.length = x.val.length) : Tree R S n h where
  p := t.p ∘ q
  inj := t.inj.comp q.injective
  mem x := (level x) ▸ t.mem (q x)
  step x y ch := by
    have adj : (Full m h).Adj (q x) (q y) := q.map_rel_iff.mpr (Or.inr ch)
    apply t.step
    refine adj.resolve_left ?_
    rintro ⟨i,eq⟩
    obtain ⟨j,hj⟩ := ch
    have dep := congrArg List.length eq
    rw [List.length_cons,level,level,hj,List.length_cons] at dep
    omega

 
theorem comparable (F : Forest R D S b h) (t : Tree R S n h)
    (pos : 0 < n) {x y : Addr n h} {B : List (Fin n)}
    (pref : y.val.reverse = x.val.reverse ++ B) (lt : x.val.length < y.val.length)
    (adj : D (t.p y) (t.p x)) : Child x y := by
  let L := y.val.reverse ++ List.replicate h (⟨0,pos⟩ : Fin n)
  have size : h ≤ L.length := by simp [L]
  let a : ℕ → Addr n h := fun i => address h (L.take i)
  have word (i : ℕ) (hi : i ≤ h) : (a i).val = (L.take i).reverse := by
    change (address h (L.take i)).val = _
    rw [address,dite_eq_left (List.length_take_le _ _ |>.trans hi)]
  have inc (i) (hi : i < h) : Child (a i) (a (i+1)) := by
    have hi' : i < L.length := hi.trans_le size
    refine ⟨L[i],?_⟩
    rw [word _ hi,word _ hi.le,List.take_add_one,List.getElem?_eq_getElem hi']
    simp
  have root : t.p (a 0) ∈ S 0 := by
    have r := t.mem (a 0)
    rwa [word _ (Nat.zero_le _),List.take_zero,List.reverse_nil,List.length_nil] at r
  have px : a x.val.length = x := by
    apply Subtype.ext
    rw [word _ x.property]
    unfold L
    rw [pref,List.append_assoc,← List.length_reverse (as := x.val),
      List.take_left,List.reverse_reverse]
  have py : a y.val.length = y := by
    apply Subtype.ext
    rw [word _ y.property]
    unfold L
    rw [← List.length_reverse (as := y.val),List.take_left,List.reverse_reverse]
  have len := F.induced (fun i => t.p (a i)) root (fun i hi => t.step _ _ (inc i hi))
    _ _ lt y.property (by simpa only [px,py] using adj)
  have e := inc x.val.length (lt.trans_le y.property)
  rwa [px,len,py] at e


 
abbrev Stable (t : Tree R S n h) (D : V → V → Prop) : Prop :=
  ∀ {x y u v : Addr n h} {s a b w A B : List (Fin n)},
    Pattern s a b x y → Pattern w A B u v →
    s.length = w.length → a.length = A.length → b.length = B.length →
    (D (t.p x) (t.p y) ↔ D (t.p u) (t.p v)) ∧
    (D (t.p y) (t.p x) ↔ D (t.p v) (t.p u))

open Canonical

 

theorem forbidFork [Finite V] (F : Forest R D S b h) (t : Tree R S n h)
    (big : b+1 < n) (stable : Stable t D)
    {x y : Addr n h} {s L M : List (Fin n)} {i j : Fin n}
    (hx : x.val.reverse = s ++ i::L) (hy : y.val.reverse = s ++ j::M)
    (ij : i ≠ j) (lt : x.val.length < y.val.length) (ed : D (t.p y) (t.p x)) : False := by
  let X := fun u => t.p (ray h s u (L.length+1))
  let Y := fun v => t.p (ray h s v (M.length+1))
  have lx : x.val.length = s.length + (L.length+1) := by
    rw [← List.length_reverse,hx,List.length_append,List.length_cons]
  have ly : y.val.length = s.length + (M.length+1) := by
    rw [← List.length_reverse,hy,List.length_append,List.length_cons]
  have hm : s.length + (L.length+1) ≤ h := lx ▸ x.property
  have hn : s.length + (M.length+1) ≤ h := ly ▸ y.property
  have ex : ∃ v, ∀ u, u ≠ v → D (Y v) (X u) := by
    rcases lt_or_gt_of_ne ij with l|g
    · let v : Fin n := ⟨n-1,by omega⟩
      have last : v.val = n-1 := rfl
      have hxy : Pattern s (i::L) (j::M) x y :=
        ⟨hx,hy,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,l⟩)⟩
      refine ⟨v,fun u uv => ?_⟩
      exact (stable hxy (pat (show u < v by omega) hm hn) rfl (by simp) (by simp)).2.mp ed
    · let v : Fin n := ⟨0,by omega⟩
      have first : v.val = 0 := rfl
      have hxy : Pattern s (j::M) (i::L) y x :=
        ⟨hy,hx,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,g⟩)⟩
      refine ⟨v,fun u uv => ?_⟩
      exact (stable hxy (pat (show v < u by omega) hn hm) rfl (by simp) (by simp)).1.mp ed
  obtain ⟨v,hv⟩ := ex
  have inY : Y v ∈ S y.val.length := by
    simpa only [level v hn,ly,Y] using t.mem (ray h s v (M.length+1))
  have inX (u) : X u ∈ S x.val.length := by
    simpa only [level u hm,lx,X] using t.mem (ray h s u (L.length+1))
  let A := Finset.univ.erase v
  have sub : X '' (A : Set (Fin n)) ⊆ {z | z ∈ S x.val.length ∧ D (Y v) z} := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨inX _,hv _ (Finset.mem_erase.mp hu).1⟩
  have cap := (Set.ncard_le_ncard sub).trans (F.cap _ _ lt y.property _ inY)
  have inj : Function.Injective X := t.inj.comp (separate hm)
  rw [Set.ncard_image_of_injective _ inj,Set.ncard_coe_finset,
    show A.card = n-1 by simp [A]] at cap
  omega

 

theorem levelFree (t : Tree R S n h) (stable : Stable t G.Adj)
    (clique : G.CliqueFree n) {x y : Addr n h}
    (same : x.val.length = y.val.length) (ed : G.Adj (t.p x) (t.p y)) : False := by
  obtain ⟨s,L,M,hx,hy,hs⟩ := Canonical.split x.val.reverse y.val.reverse
  have len : L.length = M.length := by
    have dep : x.val.reverse.length = y.val.reverse.length := by simpa using same
    rw [hx,hy,List.length_append,List.length_append] at dep
    omega
  have neq : x.val.reverse ≠ y.val.reverse :=
    fun e => ed.ne (congrArg t.p (Subtype.ext (List.reverse_inj.mp e)))
  rcases hs with rfl|rfl|⟨i,j,A,B,rfl,rfl,ne⟩
  · exact neq (by rw [hx,hy,List.length_eq_zero_iff.mp len.symm])
  · exact neq (by rw [hx,hy,List.length_eq_zero_iff.mp len])
  have hm : s.length + (A.length+1) ≤ h := by
    simpa [hx] using (show x.val.reverse.length ≤ h by simpa using x.property)
  let X := fun i => t.p (ray h s i (A.length+1))
  have inj : Function.Injective X := t.inj.comp (separate hm)
  have pair (u v : Fin n) (uv : u < v) : G.Adj (X u) (X v) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · have pq : Pattern s (i::A) (j::B) x y :=
        ⟨hx,hy,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,lt⟩)⟩
      exact (stable pq (pat uv hm hm) rfl (by simp) (by simpa using len.symm)).1.mp ed
    · have pq : Pattern s (j::B) (i::A) y x :=
        ⟨hy,hx,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,gt⟩)⟩
      exact (stable pq (pat uv hm hm) rfl (by simpa using len.symm) (by simp)).1.mp ed.symm
  classical
  apply clique (Finset.univ.image X)
  refine ⟨?_,by rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]⟩
  intro u hu v hv ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  rcases lt_or_gt_of_ne (show i ≠ j from fun eq => ne (congrArg X eq)) with lt|gt
  · exact pair i j lt
  · exact (pair j i gt).symm


 

theorem inducedTree [Finite V] (F : Forest R D S b h) (t : Tree R S n h)
    (big : b+1 < n) (stable : Stable t D) (under : ∀ x y, D x y → G.Adj x y)
    (orient : ∀ x y, G.Adj (t.p x) (t.p y) →
      (x.val.length < y.val.length ∧ D (t.p y) (t.p x)) ∨
      (y.val.length < x.val.length ∧ D (t.p x) (t.p y))) : Full n h ⊴ G := by
  have directed (x y : Addr n h) (lt : x.val.length < y.val.length)
      (ed : D (t.p y) (t.p x)) : Child x y := by
    obtain ⟨s,L,M,hx,hy,hs⟩ := Canonical.split x.val.reverse y.val.reverse
    rcases hs with rfl|rfl|⟨i,j,A,B,rfl,rfl,ne⟩
    · rw [List.append_nil] at hx
      exact comparable F t (by omega) (hy.trans (by rw [hx])) lt ed
    · have dep : x.val.reverse.length < y.val.reverse.length := by simpa using lt
      rw [hx,hy,List.length_append,List.append_nil] at dep
      omega
    · exact False.elim (forbidFork F t big stable hx hy ne lt ed)
  refine ⟨⟨⟨t.p,t.inj⟩,?_⟩⟩
  intro x y
  constructor
  · intro adj
    rcases orient x y adj with ⟨lt,e⟩|⟨lt,e⟩
    · exact Or.inr (directed _ _ lt e)
    · exact Or.inl (directed _ _ lt e)
  · rintro (ch|ch)
    · exact under _ _ (F.step _ _ (t.step _ _ ch))
    · exact (under _ _ (F.step _ _ (t.step _ _ ch))).symm

end Forest

open Forest
variable {W : Type} {T : SimpleGraph W} {d h : ℕ}

 
theorem o18Forest (sub : T ⊴ Full d h) (k b : ℕ) :
    ∃ M, ∀ {V : Type} [Finite V] (G : SimpleGraph V) (R : V → V → Prop) (S : ℕ → Set V),
      G.CliqueFree (k+1) → ¬ T ⊴ G → Forest R G.Adj S b h →
      ∀ x ∈ S 0, ¬ O18Marked R M h x := by
  let n := d + k + b + 2
  obtain ⟨m,hm⟩ := Thinning.pairs Prop n h
  refine ⟨m,?_⟩
  intro V _ G R S clique free F x hx mark
  obtain ⟨u⟩ := unfoldMarks F hx mark
  obtain ⟨q,level,_,hom⟩ := hm m le_rfl (fun x y => G.Adj (u.p x) (u.p y))
  let t := u.thin q level
  have stable : Stable t G.Adj := by
    intro x y v w a b c d e f P Q eq1 eq2 eq3
    have z := Prod.mk.inj (hom P Q eq1 eq2 eq3)
    exact ⟨Iff.of_eq z.1,Iff.of_eq z.2⟩
  apply free
  apply (sub.trans (HeightProof.extend (show d ≤ n by unfold n; omega))).trans
  refine inducedTree F t (by unfold n; omega) stable (fun _ _ e => e) ?_
  intro x y ed
  rcases lt_trichotomy x.val.length y.val.length with lt|eq|gt
  · exact Or.inl ⟨lt,ed.symm⟩
  · have large : k+1 ≤ n := by unfold n; omega
    exact (levelFree t stable (CliqueFree.mono large clique) eq ed).elim
  · exact Or.inr ⟨gt,ed⟩

 

theorem a18Forest (sub : T ⊴ Full d h) (a b : ℕ) :
    ∃ M, ∀ (f : Frame T a) (e : Bool) (R : f.g.V → f.g.V → Prop) (S : ℕ → Set f.g.V),
      Forest R (f.dir e) S b h → ∀ x ∈ S 0, ¬ O18Marked R M h x := by
  let n := d + a + b + 3
  obtain ⟨m,hm⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) n h
  refine ⟨m,?_⟩
  intro f e R S F x hx mark
  obtain ⟨u⟩ := unfoldMarks F hx mark
  obtain ⟨q,level,_,hom⟩ := hm m le_rfl (fun x y => tag f (u.p x) (u.p y))
  let t := u.thin q level
  have reg : TreeHomogeneous f t.p := hom
  have stable : Stable t (f.dir e) := by
    intro x y v w a b c d i j P Q eq1 eq2 eq3
    have z := Prod.mk.inj (reg P Q eq1 eq2 eq3)
    have l := (Canonical.tests z.1).2.2.2.2
    have r := (Canonical.tests z.2).2.2.2.2
    cases e
    · exact ⟨r,l⟩
    · exact ⟨l,r⟩
  have st (x y : Addr n h) (ch : Child x y) : f.dir (!e) (t.p x) (t.p y) :=
    (f.dir_symm _ _ _).mpr (F.step _ _ (t.step x y ch))
  obtain ⟨_,cl⟩ := classify f (!e) t.p (by unfold n; omega) (by unfold n; omega) st
    (fun _ _ _ eq => t.inj eq) reg
  apply f.free
  apply (sub.trans (HeightProof.extend (show d ≤ n by unfold n; omega))).trans
  refine inducedTree F t (by unfold n; omega) stable
    (fun x y r => f.arrowSub ((f.adj_iff_dir e x y).mpr (Or.inl r))) ?_
  intro x y ed
  rcases cl x y ed with ⟨dep,dir⟩|⟨dep,dir⟩
  · exact Or.inl ⟨by omega,(f.dir_symm _ _ _).mp dir⟩
  · exact Or.inr ⟨by omega,(f.dir_symm _ _ _).mp dir⟩

end GS
