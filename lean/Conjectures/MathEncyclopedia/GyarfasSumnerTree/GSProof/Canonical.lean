import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Arrows
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Thinning

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph Thinning
variable {W : Type} {T : SimpleGraph W} {a d h : ℕ}

def tag (f : Frame T a) (x y : f.g.V) : Prop × Prop × Prop × Prop × Prop :=
  (x = y, f.g.G.Adj x y, f.γ x < f.γ y, f.γ x = f.γ y, f.D x y)

abbrev TreeHomogeneous (f : Frame T a) (p : Addr d h → f.g.V) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y → Pattern t A B u v →
    s.length = t.length → a.length = A.length → b.length = B.length →
    (tag f (p x) (p y),tag f (p y) (p x)) = (tag f (p u) (p v),tag f (p v) (p u))

namespace Canonical
variable {f : Frame T a} {p : Addr d h → f.g.V} {e : Bool}

theorem tests {x y u v : f.g.V} (eq : tag f x y = tag f u v) :
    (x = y ↔ u = v) ∧ (f.g.G.Adj x y ↔ f.g.G.Adj u v) ∧
    (f.γ x < f.γ y ↔ f.γ u < f.γ v) ∧ (f.γ x = f.γ y ↔ f.γ u = f.γ v) ∧
    (f.D x y ↔ f.D u v) := by
  simpa only [tag,Prod.mk.injEq,eq_iff_iff] using eq

 
theorem split (l m : List (Fin d)) :
    ∃ s u v, l = s ++ u ∧ m = s ++ v ∧ (u = [] ∨ v = [] ∨
      ∃ i j L M, u = i::L ∧ v = j::M ∧ i ≠ j) := by
  induction l generalizing m with
  | nil => exact ⟨[],[],m,rfl,rfl,Or.inl rfl⟩
  | cons i l ih =>
    cases m with
    | nil => exact ⟨[],i::l,[],rfl,rfl,Or.inr (Or.inl rfl)⟩
    | cons j m =>
      by_cases h : i = j
      · subst j
        obtain ⟨s,u,v,rfl,rfl,hs⟩ := ih m
        exact ⟨i::s,u,v,rfl,rfl,hs⟩
      · exact ⟨[],i::l,j::m,rfl,rfl,Or.inr (Or.inr ⟨i,j,l,m,rfl,rfl,h⟩)⟩

 

def ray (h : ℕ) (s : List (Fin d)) (i : Fin d) (n : ℕ) : Addr d h :=
  address h (s ++ List.replicate n i)

theorem word {s : List (Fin d)} {n : ℕ} (i : Fin d) (hn : s.length + n ≤ h) :
    (ray h s i n).val.reverse = s ++ List.replicate n i := by
  rw [ray,address,dite_eq_left (by simpa using hn)]
  exact List.reverse_reverse _

theorem level {s : List (Fin d)} {n : ℕ} (i : Fin d) (hn : s.length + n ≤ h) :
    (ray h s i n).val.length = s.length + n := by
  rw [← List.length_reverse,word i hn,List.length_append,List.length_replicate]

theorem child {s : List (Fin d)} {n : ℕ} (i : Fin d) (hn : s.length + (n+1) ≤ h) :
    (ray h s i (n+1)).val = i :: (ray h s i n).val := by
  apply List.reverse_inj.mp
  rw [word i hn,List.reverse_cons,word i (show s.length + n ≤ h by omega),
    List.replicate_succ',List.append_assoc]

theorem separate {s : List (Fin d)} {n : ℕ} (hn : s.length + (n+1) ≤ h) :
    Function.Injective (fun i => ray h s i (n+1)) := by
  intro i j he
  have a := congrArg Subtype.val he
  change (ray h s i (n+1)).val = (ray h s j (n+1)).val at a
  rw [child i hn,child j hn] at a
  exact (List.cons.inj a).1

theorem pat {s : List (Fin d)} {m n : ℕ} {i j : Fin d} (lt : i < j)
    (hm : s.length + (m+1) ≤ h) (hn : s.length + (n+1) ≤ h) :
    Pattern s (List.replicate (m+1) i) (List.replicate (n+1) j)
      (ray h s i (m+1)) (ray h s j (n+1)) :=
  ⟨word _ hm,word _ hn,Or.inr (Or.inr ⟨i,j,_,_,List.replicate_succ,
    List.replicate_succ,lt⟩)⟩

 

theorem cloneBoth (reg : TreeHomogeneous f p) {s L M : List (Fin d)} {i j : Fin d}
    {x y : Addr d h} (hx : x.val.reverse = s ++ i::L)
    (hy : y.val.reverse = s ++ j::M) (ne : i ≠ j) :
    ∃ t : Fin d, ∀ u : Fin d, u ≠ t →
      tag f (p x) (p y) =
        tag f (p (ray h s u (L.length+1))) (p (ray h s t (M.length+1))) ∧
      tag f (p y) (p x) =
        tag f (p (ray h s t (M.length+1))) (p (ray h s u (L.length+1))) := by
  have hm : s.length + (L.length+1) ≤ h := by
    simpa [hx] using (show x.val.reverse.length ≤ h by simpa using x.property)
  have hn : s.length + (M.length+1) ≤ h := by
    simpa [hy] using (show y.val.reverse.length ≤ h by simpa using y.property)
  rcases lt_or_gt_of_ne ne with ij|ij
  · let t : Fin d := ⟨d-1,by omega⟩
    refine ⟨t,fun u ut => ?_⟩
    have lt : u < t := by have ht : t.val = d-1 := rfl; omega
    have orig : Pattern s (i::L) (j::M) x y := ⟨hx,hy,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,ij⟩)⟩
    have hh := reg orig (pat lt hm hn) rfl (by simp) (by simp)
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  · let t : Fin d := ⟨0,by omega⟩
    refine ⟨t,fun u ut => ?_⟩
    have lt : t < u := by have ht : t.val = 0 := rfl; omega
    have orig : Pattern s (j::M) (i::L) y x := ⟨hy,hx,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,ij⟩)⟩
    have hh := reg orig (pat lt hn hm) rfl (by simp) (by simp)
    exact ⟨congrArg Prod.snd hh,congrArg Prod.fst hh⟩

theorem clone (reg : TreeHomogeneous f p) {s L M : List (Fin d)} {i j : Fin d}
    {x y : Addr d h} (hx : x.val.reverse = s ++ i::L)
    (hy : y.val.reverse = s ++ j::M) (ne : i ≠ j) :
    ∃ t : Fin d, ∀ u : Fin d, u ≠ t →
      tag f (p x) (p y) =
        tag f (p (ray h s u (L.length+1))) (p (ray h s t (M.length+1))) := by
  obtain ⟨t,ht⟩ := cloneBoth reg hx hy ne
  exact ⟨t,fun u hu => (ht u hu).1⟩

theorem colors (reg : TreeHomogeneous f p) {s : List (Fin d)} {n : ℕ}
    (hn : s.length + (n+1) ≤ h) (i j : Fin d) (ne : i ≠ j)
    (eq : f.γ (p (ray h s i (n+1))) = f.γ (p (ray h s j (n+1)))) (u v : Fin d) :
    f.γ (p (ray h s u (n+1))) = f.γ (p (ray h s v (n+1))) := by
  let F := fun i => f.γ (p (ray h s i (n+1)))
  have ordered : ∃ i j, i < j ∧ F i = F j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  obtain ⟨a,b,ab,hab⟩ := ordered
  have use (u v) (uv : u < v) : F u = F v :=
    (tests (congrArg Prod.fst
      (reg (pat ab hn hn) (pat uv hn hn) rfl (by simp) (by simp)))).2.2.2.1.mp hab
  rcases lt_trichotomy u v with uv|rfl|vu
  · exact use u v uv
  · rfl
  · exact (use v u vu).symm

 

theorem chainEdge (Z : ℕ → f.g.V) {H : ℕ}
    (step : ∀ i, i < H → f.dir e (Z i) (Z (i+1))) {m n : ℕ}
    (hm : m ≤ H) (hn : n ≤ H) (z : f.g.V) (col : f.γ z = f.γ (Z m)) :
    (z = Z n → m = n) ∧
    (f.g.G.Adj z (Z n) → f.γ z < f.γ (Z n) →
      f.D z (Z n) ∧ ((e = true ∧ m+1 = n) ∨ (e = false ∧ n+1 = m))) := by
  cases e with
  | true =>
    have st (i : ℕ) (hi : i < H) : f.D (Z i) (Z (i+1)) := step i hi
    have mono : ∀ i j, i < j → j ≤ H → f.γ (Z i) < f.γ (Z j) := by
      intro i j ij
      induction j, ij using Nat.le_induction with
      | base => exact fun hi => (f.rule.mp (st i hi)).2.1
      | succ j _ ih => exact fun hj => (ih (by omega)).trans (f.rule.mp (st j hj)).2.1
    refine ⟨fun eq => ?_, fun adj lt => ?_⟩
    · rw [eq] at col
      rcases lt_trichotomy m n with lt|eq|gt
      · exact ((mono m n lt hn).ne col.symm).elim
      · exact eq
      · exact ((mono n m gt hm).ne col).elim
    · have mn : m < n := by
        rw [col] at lt
        rcases lt_trichotomy m n with l|rfl|g
        · exact l
        · exact (lt.ne rfl).elim
        · exact (lt.asymm (mono n m g hm)).elim
      have eq : m+1 = n := by
        by_contra he
        have hb := f.rule.mp (st (n-1) (by omega))
        rw [show n-1+1 = n by omega] at hb
        have lower := hb.2.2 z adj lt
        rw [col] at lower
        exact lower.not_gt (mono _ _ (by omega) (by omega))
      have hb := f.rule.mp (st m (by omega))
      rw [eq] at hb
      exact ⟨f.rule.mpr ⟨adj,lt,by rw [col]; exact hb.2.2⟩,Or.inl ⟨rfl,eq⟩⟩
  | false =>
    have st (i : ℕ) (hi : i < H) : f.D (Z (i+1)) (Z i) := step i hi
    have mono : ∀ i j, i < j → j ≤ H → f.γ (Z j) < f.γ (Z i) := by
      intro i j ij
      induction j, ij using Nat.le_induction with
      | base => exact fun hi => (f.rule.mp (st i hi)).2.1
      | succ j _ ih => exact fun hj => (f.rule.mp (st j hj)).2.1.trans (ih (by omega))
    refine ⟨fun eq => ?_, fun adj lt => ?_⟩
    · rw [eq] at col
      rcases lt_trichotomy m n with lt|eq|gt
      · exact ((mono m n lt hn).ne col).elim
      · exact eq
      · exact ((mono n m gt hm).ne col.symm).elim
    · have nm : n < m := by
        rw [col] at lt
        rcases lt_trichotomy n m with l|rfl|g
        · exact l
        · exact (lt.ne rfl).elim
        · exact (lt.asymm (mono m n g hn)).elim
      have hb := f.rule.mp (st n (by omega))
      have eq : n+1 = m := by
        by_contra he
        have lower := hb.2.2 z adj lt
        rw [col] at lower
        exact lower.not_gt (mono _ _ (by omega) (by omega))
      rw [eq] at hb
      exact ⟨f.rule.mpr ⟨adj,lt,by rw [col]; exact hb.2.2⟩,Or.inr ⟨rfl,eq⟩⟩

 


theorem modelPair (ha : a+1 < d) (hd : 2 < d)
    (same : ∀ x y, x.val.length = y.val.length → p x = p y → x = y)
    (reg : TreeHomogeneous f p) (x y : Addr d h)
    (rel : p x = p y ∨ (f.g.G.Adj (p x) (p y) ∧ f.γ (p x) < f.γ (p y))) :
    ∃ (s : List (Fin d)) (i : Fin d) (m n : ℕ) (z : f.g.V),
      x.val.length = s.length + m ∧ y.val.length = s.length + n ∧
      tag f (p x) (p y) = tag f z (p (ray h s i n)) ∧
      f.γ z = f.γ (p (ray h s i m)) := by
  classical
  obtain ⟨s,L,M,hx,hy,hs⟩ := split x.val.reverse y.val.reverse
  have lx : x.val.length = s.length + L.length := by
    rw [← List.length_reverse,hx,List.length_append]
  have ly : y.val.length = s.length + M.length := by
    rw [← List.length_reverse,hy,List.length_append]
  have hm : s.length + L.length ≤ h := lx ▸ x.property
  have hn : s.length + M.length ≤ h := ly ▸ y.property
  rcases hs with hnil|hs
  · let t : Fin d := ⟨0,by omega⟩
    have bt : Before (List.replicate L.length t) (List.replicate M.length t) :=
      Or.inl (by simp [hnil])
    have orig : Pattern s L M x y := ⟨hx,hy,Or.inl hnil⟩
    exact ⟨s,t,L.length,M.length,p (ray h s t L.length),lx,ly,
      congrArg Prod.fst (reg orig ⟨word _ hm,word _ hn,bt⟩ rfl (by simp) (by simp)),rfl⟩
  rcases hs with hnil|⟨i,j,U,V,rfl,rfl,ij⟩
  · let t : Fin d := ⟨0,by omega⟩
    have bt : Before (List.replicate L.length t) (List.replicate M.length t) :=
      Or.inr (Or.inl (by simp [hnil]))
    have orig : Pattern s L M x y := ⟨hx,hy,Or.inr (Or.inl hnil)⟩
    exact ⟨s,t,L.length,M.length,p (ray h s t L.length),lx,ly,
      congrArg Prod.fst (reg orig ⟨word _ hm,word _ hn,bt⟩ rfl (by simp) (by simp)),rfl⟩
  · obtain ⟨t,ht⟩ := clone reg hx hy ij
    let S := Finset.univ.erase t
    have card : S.card = d-1 := by simp [S]
    let X := fun u => ray h s u (U.length+1)
    let Y := p (ray h s t (V.length+1))
    simp only [List.length_cons] at hm hn lx ly
    have use (u) (hu : u ∈ S) := ht u (Finset.mem_erase.mp hu).1
    rcases rel with eq|⟨adj,lt⟩
    · obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
      have coll : p (X u) = p (X v) :=
        ((tests (use u hu)).1.mp eq).trans ((tests (use v hv)).1.mp eq).symm
      exact (uv (separate hm (same (X u) (X v) ((level u hm).trans
        (level v hm).symm) coll))).elim
    · have low (u) (hu : u ∈ S) : f.γ (p (X u)) ∈ f.smaller Y :=
        ⟨p (X u),((tests (use u hu)).2.1.mp adj).symm,rfl,
          (tests (use u hu)).2.2.1.mp lt⟩
      have small : (f.smaller Y).ncard < (S : Set (Fin d)).ncard := by
        rw [Set.ncard_coe_finset,card]
        exact lt_of_le_of_lt (f.lower Y) (by omega)
      obtain ⟨u,hu,v,_,ne,eq⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to small
        (f := fun u => f.γ (p (X u))) low (f.finite_smaller Y)
      exact ⟨s,t,U.length+1,V.length+1,p (X u),lx,ly,use u hu,
        colors reg hm u v ne eq u t⟩

theorem onRay (step : ∀ x y, (∃ i, y.val = i :: x.val) → f.dir e (p x) (p y))
    (s : List (Fin d)) (i : Fin d) (m n : ℕ) (z : f.g.V)
    (hm : s.length + m ≤ h) (hn : s.length + n ≤ h)
    (col : f.γ z = f.γ (p (ray h s i m))) :
    (z = p (ray h s i n) → m = n) ∧
    (f.g.G.Adj z (p (ray h s i n)) → f.γ z < f.γ (p (ray h s i n)) →
      f.D z (p (ray h s i n)) ∧
      ((e = true ∧ m+1 = n) ∨ (e = false ∧ n+1 = m))) :=
  chainEdge (fun k => p (ray h s i k)) (H := h-s.length)
    (fun k hk => step _ _ ⟨i,child _ (by omega)⟩) (by omega) (by omega) z col

end Canonical
open Canonical

 


theorem classify (f : Frame T a) (e : Bool) (p : Addr d h → f.g.V)
    (ha : a+1 < d) (hd : 2 < d)
    (step : ∀ x y, (∃ i, y.val = i :: x.val) → f.dir e (p x) (p y))
    (same : ∀ x y, x.val.length = y.val.length → p x = p y → x = y)
    (reg : TreeHomogeneous f p) :
    Function.Injective p ∧ ∀ x y, f.g.G.Adj (p x) (p y) →
      (x.val.length+1 = y.val.length ∧ f.dir e (p x) (p y)) ∨
      (y.val.length+1 = x.val.length ∧ f.dir e (p y) (p x)) := by
  have bx (x : Addr d h) : x.val.length ≤ h := x.property
  constructor
  · intro x y he
    obtain ⟨s,i,m,n,z,lx,ly,t,c⟩ := modelPair ha hd same reg x y (Or.inl he)
    have mn := (onRay step s i m n z (lx ▸ bx x) (ly ▸ bx y) c).1 ((tests t).1.mp he)
    exact same x y (by omega) he
  · have forward (x y : Addr d h) (adj : f.g.G.Adj (p x) (p y))
        (lt : f.γ (p x) < f.γ (p y)) :
        (x.val.length+1 = y.val.length ∧ f.dir e (p x) (p y)) ∨
        (y.val.length+1 = x.val.length ∧ f.dir e (p y) (p x)) := by
      obtain ⟨s,i,m,n,z,lx,ly,t,c⟩ := modelPair ha hd same reg x y (Or.inr ⟨adj,lt⟩)
      have tr := tests t
      obtain ⟨arrow,he⟩ := (onRay step s i m n z (lx ▸ bx x) (ly ▸ bx y) c).2
        (tr.2.1.mp adj) (tr.2.2.1.mp lt)
      have D := tr.2.2.2.2.mpr arrow
      rcases he with ⟨rfl,eq⟩|⟨rfl,eq⟩
      · exact Or.inl ⟨by omega,D⟩
      · exact Or.inr ⟨by omega,D⟩
    intro x y adj
    rcases lt_or_gt_of_ne (f.proper _ _ adj) with lt|lt
    · exact forward x y adj lt
    · exact (forward y x adj.symm lt).symm
end GS
