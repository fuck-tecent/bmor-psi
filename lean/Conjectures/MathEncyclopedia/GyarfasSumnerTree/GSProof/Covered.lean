import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Branch
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Place
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Uncovered

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph Profiles

namespace Post
variable {b h : ℕ}

theorem parent (x : Addr b h) (hx : 0 < x.val.length) :
    ∃ (u : Addr b h) (i : Fin b), x.val = i :: u.val := by
  rcases x with ⟨_ | ⟨i,s⟩,hs⟩
  · simp at hx
  · exact ⟨⟨s,Nat.le_of_succ_le hs⟩,i,rfl⟩

theorem sibling {x y u : Addr b h} {i j : Fin b}
    (a : x.val = i :: u.val) (c : y.val = j :: u.val) (lt : i < j) :
    x.val.reverse < y.val.reverse := by
  rw [a,c,List.reverse_cons,List.reverse_cons]
  generalize u.val.reverse = v
  induction v with
  | nil => exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.rel lt)
  | cons z v ih => simpa using ih

def extra (c : Bool) (x y : Addr b h) : Prop :=
  c = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
    i < j ∧ x.val = i :: s ∧ y.val = k :: j :: s
end Post

theorem covered {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree) (a : ℕ) :
    NoLayers T a true := by
  classical
  let := Fintype.ofFinite W
  intro l
  let h := Fintype.card W
  let b := h+a+3
  obtain ⟨n,hn⟩ := place (T := T) a l b (h+1)
  refine ⟨0,n,?_⟩
  intro f e w c uni
  obtain ⟨t,p,bound,lt,lex,interval,earlier,earlier2,it,mem,eq,hom⟩ := hn f e w c uni
  have pick (x y) (ch : ∃ i, x.val = i :: y.val) :
      p x ∈ w.R (t x) (t y) ∧ f.dir e (p x) (p y) := by
    rw [eq x y ch]
    exact w.covered _ _ (lt x y ch) (bound y) (uni.1 _ _ (lt x y ch) (bound y)) _ (mem y)
  have hide (x y z) (ch : ∃ i, x.val = i :: y.val) (gt : t y < t z) :
      ¬ f.H.Adj (p x) (p z) :=
    w.avoid _ _ _ (lt x y ch) gt (bound z) _ (pick x y ch).1 _ (mem z)
  have inj : Function.Injective p := by
    intro x y hxy
    rcases lt_trichotomy (t x) (t y) with d|d|d
    · exact (Set.disjoint_left.mp (w.apart _ _ d (bound y)) (mem x) (hxy.symm ▸ mem y)).elim
    · exact it x y d
    · exact (Set.disjoint_left.mp (w.apart _ _ d (bound x)) (mem y) (hxy ▸ mem x)).elim
  have step (x y) (ch : ∃ i, y.val = i :: x.val) : f.dir (!e) (p x) (p y) :=
    (f.dir_symm e _ _).mpr (pick y x ch).2
  obtain ⟨_,cl⟩ := classify f (!e) p (by dsimp [b]; omega) (by dsimp [b]; omega)
    step (fun _ _ _ h => inj h) hom
  have check (x y v u : Addr b (h+1)) (cx : ∃ i, x.val = i :: u.val) (cy : ∃ i, y.val = i :: v.val)
      (cv : ∃ i, v.val = i :: u.val) (xv : t x < t v) :
      f.dir e (p y) (p x) ↔ c = true := by
    have len : x.val.length = v.val.length := by
      obtain ⟨i,hi⟩ := cx
      obtain ⟨j,hj⟩ := cv
      rw [hi,hj,List.length_cons,List.length_cons]
    have cmp := uni.2 _ _ _ _ (earlier y x v cy len xv) (lt y v cy)
      (lt v u cv) (bound u) _ (mem u)
    unfold Test at cmp
    rwa [← eq v u cv,← eq y v cy,← eq x u cx] at cmp
  have forward (x y : Addr b (h+1)) (dep : x.val.length + 1 = y.val.length)
      (edge : f.dir (!e) (p x) (p y)) :
      (∃ i, y.val = i :: x.val) ∨ Post.extra c x y := by
    obtain ⟨v,k,yk⟩ := Post.parent y (by omega)
    rw [yk,List.length_cons,Nat.succ.injEq] at dep
    have cy : ∃ i, y.val = i :: v.val := ⟨k,yk⟩
    have adj := (f.adj_iff_dir (!e) _ _).mpr (Or.inl edge)
    rcases lt_trichotomy (t x) (t v) with xv|xv|xv
    · have pos : 0 < x.val.length := by
        by_contra! zero
        have ex := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zero)
        have ev := List.length_eq_zero_iff.mp (show v.val.length = 0 by omega)
        have : x = v := Subtype.ext (ex.trans ev.symm)
        exact xv.ne (congrArg t this)
      obtain ⟨u,i,xi⟩ := Post.parent x pos
      obtain ⟨z,j,vj⟩ := Post.parent v (by omega)
      have cx : ∃ i, x.val = i :: u.val := ⟨i,xi⟩
      have cv : ∃ j, v.val = j :: z.val := ⟨j,vj⟩
      have len : u.val.length = z.val.length := by
        simpa [xi,vj] using dep
      have eqp : u = z := by
        rcases lt_trichotomy (t v) (t u) with vu|vu|vu
        · exact interval _ _ _ _ cx cv len xv vu
        · have : v = u := it _ _ vu
          rw [← this,vj,List.length_cons] at len
          omega
        · exact (hide x u y cx (earlier2 y u v z cy cv len (vu.trans (lt v z cv))) adj).elim
      subst z
      have ij : i < j := by
        rcases lt_trichotomy i j with h|h|h
        · exact h
        · subst i
          exact (xv.ne (congrArg t (Subtype.ext (xi.trans vj.symm)))).elim
        · exact (xv.not_ge (lex v x dep.symm (Post.sibling vj xi h)).le).elim
      exact Or.inr ⟨(check x y v u cx cy cv xv).mp ((f.dir_symm e _ _).mp edge),
        i,j,k,u.val,ij,xi,by rw [yk,vj]⟩
    · exact Or.inl (by rw [it x v xv]; exact cy)
    · exact (hide _ _ _ cy xv adj.symm).elim
  have back (x y : Addr b (h+1)) (edge : (∃ i, y.val = i :: x.val) ∨ Post.extra c x y) :
      f.g.G.Adj (p x) (p y) := by
    apply f.arrowSub
    apply (f.adj_iff_dir e _ _).mpr
    apply Or.inr
    rcases edge with ch | ⟨hc,i,j,k,s,ij,xi,yk⟩
    · exact (pick y x ch).2
    have sv : (j::s).length ≤ h+1 := by
      have hy := y.property
      rw [yk] at hy
      exact Nat.le_of_succ_le hy
    let u : Addr b (h+1) := ⟨s,Nat.le_of_succ_le sv⟩
    let v : Addr b (h+1) := ⟨j::s,sv⟩
    have xv := lex x v (by simp [v,xi]) (Post.sibling (u := u) xi rfl ij)
    exact (check x y v u ⟨i,xi⟩ ⟨k,yk⟩ ⟨j,rfl⟩ xv).mpr hc
  apply f.free
  apply (universal ht (Fintype.equivFin W).toEmbedding).trans
  apply branch (show h < b by dsimp [b]; omega) p inj c
  intro x y
  constructor
  · intro adj
    rcases cl x y adj with ⟨d,r⟩|⟨d,r⟩
    · exact (forward x y d r).imp_right fun e => Or.inr (Or.inl e)
    · exact Or.inr ((forward y x d r).imp_right Or.inr)
  · rintro (ch|ch|ex|ex)
    · exact back x y (Or.inl ch)
    · exact (back y x (Or.inl ch)).symm
    · exact back x y (Or.inr ex)
    · exact (back y x (Or.inr ex)).symm

theorem profiles {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree) (a : ℕ) : ProfileBound T a :=
  profile (short ht a) (fun c => by cases c; exact uncovered ht a; exact covered ht a)
end GS
