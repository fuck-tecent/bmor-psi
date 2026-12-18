import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Short
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Uniform

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph Profiles

namespace Uncovered

variable {W : Type} {T : SimpleGraph W} {a l m d h : ℕ} {f : Frame T a}
    {e : Bool} {p : Addr d h → f.g.V}

abbrev Child {b : ℕ} (x y : Addr b h) := ∃ i, y.val = i :: x.val

 

theorem chooseTree (z : Layers f e l m (h+1)) :
    ∃ p : Addr m h → f.g.V, (∀ x, p x ∈ z.A (h-x.val.length)) ∧
      (∀ x y, Child x y → f.dir e (p y) (p x)) ∧
      ∀ x y u, Child x y → Child x u → p y = p u → y = u := by
  classical
  have one (k : ℕ) (x : f.g.V) : ∃ c : Fin m → f.g.V, k < h → x ∈ z.A (h-k) →
      Function.Injective c ∧ ∀ i, c i ∈ z.A (h-(k+1)) ∧ f.dir e (c i) x := by
    by_cases he : k < h ∧ x ∈ z.A (h-k)
    · let B := {y | y ∈ z.A (h-(k+1)) ∧ f.dir e y x}
      let := Fintype.ofFinite B
      have b : m ≤ Fintype.card B := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact z.enough (h-(k+1)) (h-k) (by omega) (by omega) x he.2
      let g := (Fin.castLEEmb b).trans (Fintype.equivFin B).symm.toEmbedding
      exact ⟨fun i => (g i).val,fun _ _ =>
        ⟨Subtype.val_injective.comp g.injective,fun i => (g i).property⟩⟩
    · exact ⟨fun _ => x,fun hk hx => (he ⟨hk,hx⟩).elim⟩
  choose c hc using one
  obtain ⟨r,hr⟩ := z.exists_pt h (Nat.lt_succ_self _)
  let p := HeightProof.loc c r
  have mem (u : List (Fin m)) (hu : u.length ≤ h) : p u ∈ z.A (h-u.length) := by
    induction u with
    | nil => exact hr
    | cons i u ih =>
      have lt : u.length < h := hu
      exact ((hc _ _ lt (ih lt.le)).2 i).1
  refine ⟨fun x => p x.val,fun x => mem _ x.property,?_,?_⟩
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨i,hi⟩
    change y = i :: x at hi
    subst y
    exact ((hc _ _ hy (mem _ hx)).2 i).2
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨u,hu⟩ ⟨i,hi⟩ ⟨j,hj⟩ pe
    change y = i :: x at hi
    change u = j :: x at hj
    subst y u
    exact Subtype.ext (congrArg (· :: x) ((hc _ _ hy (mem _ hx)).1 pe))

theorem mapsChild (q : Full d h ↪g Full m h)
    (level : ∀ x, (q x).val.length = x.val.length)
    {x y : Addr d h} (ch : Child x y) : Child (q x) (q y) := by
  have adj : (Full m h).Adj (q x) (q y) := q.map_rel_iff.mpr (Or.inr ch)
  refine adj.resolve_left ?_
  rintro ⟨i,eq⟩
  obtain ⟨j,hj⟩ := ch
  have dep := congrArg List.length eq
  rw [List.length_cons,level,level,hj,List.length_cons] at dep
  omega

abbrev Same (p : Addr d h → f.g.V) (k : ℕ) := ∀ x y : Addr d h,
  x.val.length = k → y.val.length = k → p x = p y → x = y

open Canonical

 


theorem uniqueParent (z : Layers f e l m (h+1)) {t} (hu : Uniform z false t)
    (big : l+1 < d)
    (mem : ∀ x, p x ∈ z.A (h-x.val.length))
    (reg : TreeHomogeneous f p) {x y : Addr d h}
    (dep : x.val.length+1 = y.val.length) (same : Same p x.val.length)
    (arr : f.dir e (p y) (p x)) : Child x y := by
  obtain ⟨s,U,V,hx,hy,r⟩ := Canonical.split x.val.reverse y.val.reverse
  have lx : x.val.length = s.length + U.length := by
    rw [← List.length_reverse,hx,List.length_append]
  have ly : y.val.length = s.length + V.length := by
    rw [← List.length_reverse,hy,List.length_append]
  rcases r with rfl|rfl|⟨i,j,L,M,rfl,rfl,ne⟩
  · rw [List.append_nil] at hx
    have : V.length = 1 := by rw [List.length_nil] at lx; omega
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp this
    exact ⟨i,List.reverse_inj.mp (by rw [List.reverse_cons,hx,hy])⟩
  · rw [List.length_nil] at ly
    omega
  rw [List.length_cons] at lx ly
  obtain ⟨t,ht⟩ := cloneBoth reg hx hy ne
  let A := fun i => ray h s i (L.length+1)
  let B := ray h s t (M.length+1)
  have dl : s.length + (L.length+1) ≤ h := lx ▸ x.property
  have dm : s.length + (M.length+1) ≤ h := ly ▸ y.property
  have ha (i : Fin d) : (A i).val.length = x.val.length := (level _ dl).trans lx.symm
  have hb : B.val.length = y.val.length := (level _ dm).trans ly.symm
  have inj : Function.Injective (p ∘ A) := by
    intro i j eq
    exact separate dl (same _ _ (ha i) (ha j) eq)
  let I := h - y.val.length
  let J := h - x.val.length
  have ij : I < J := by have := y.property; unfold I J; omega
  have jn : J < h+1 := by unfold J; omega
  have eB : p B ∈ z.A I := by rw [show I = h - B.val.length by rw [hb]]; exact mem _
  have ub := z.uncovered I J ij jn (hu.1 I J ij jn) _ eB
  let S := (Set.univ : Set (Fin d)) \ {t}
  have inc : (p ∘ A) '' S ⊆ {y | y ∈ z.A J ∧ f.dir e (p B) y} := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_,?_⟩
    · simpa only [ha,J,Function.comp_apply] using mem (A u)
    · have hp := ht u hu.2
      cases e
      · exact (tests hp.1).2.2.2.2.mp arr
      · exact (tests hp.2).2.2.2.2.mp arr
  have bound := (Set.ncard_le_ncard inc).trans ub
  rw [Set.ncard_image_of_injective _ inj] at bound
  have cs := Set.ncard_insert_le t S
  rw [show insert t S = Set.univ from Set.insert_sdiff_singleton.trans
    (Set.insert_eq_of_mem (Set.mem_univ t)),Set.ncard_univ,Nat.card_fin] at cs
  omega

theorem sameLevel (z : Layers f e l m (h+1)) {t} (hu : Uniform z false t)
    (big : l+1 < d) (mem : ∀ x, p x ∈ z.A (h-x.val.length)) (reg : TreeHomogeneous f p)
    (step : ∀ x y, Child x y → f.dir e (p y) (p x))
    (sib : ∀ x y u, Child x y → Child x u → p y = p u → y = u) (k : ℕ) : Same p k := by
  induction k with
  | zero =>
    intro x y hx hy _
    exact Subtype.ext ((List.length_eq_zero_iff.mp hx).trans (List.length_eq_zero_iff.mp hy).symm)
  | succ k ih =>
    rintro ⟨_|⟨i,x⟩,hx⟩ ⟨_|⟨j,y⟩,hy⟩ dx dy eq <;>
      simp only [List.length_nil,List.length_cons,Nat.zero_ne_add_one,Nat.succ.injEq] at dx dy
    let a : Addr d h := ⟨x,(Nat.le_succ _).trans hx⟩
    let u : Addr d h := ⟨i::x,hx⟩
    let v : Addr d h := ⟨j::y,hy⟩
    have e1 : f.dir e (p u) (p a) := step _ _ ⟨i,rfl⟩
    change p u = p v at eq
    rw [eq] at e1
    have dep : a.val.length+1 = v.val.length := by simp [a,v,dx,dy]
    have sa : Same p a.val.length := by simpa [a,dx] using ih
    have e2 := uniqueParent z hu big mem reg dep sa e1
    exact sib a u v ⟨i,rfl⟩ e2 eq

end Uncovered

open Uncovered

 
theorem uncovered {W : Type} [Finite W] {T : SimpleGraph W}
    (ht : T.IsTree) (a : ℕ) : Profiles.NoLayers T a false := by
  intro l
  let := Fintype.ofFinite W
  let h := Fintype.card W
  let d := h + l + a + 3
  have sub : T ⊴ Full d h :=
    universal ht ((Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb (by unfold d h; omega)))
  obtain ⟨m,hm⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) d h
  refine ⟨m,h+1,?_⟩
  intro f e z t hu
  obtain ⟨r,mem,step,sib⟩ := chooseTree z
  obtain ⟨q,level,_,reg⟩ := hm m le_rfl (fun x y => tag f (r x) (r y))
  let p := r ∘ q
  have mp (x : Addr d h) : p x ∈ z.A (h - x.val.length) := by
    simpa only [level,p,Function.comp_apply] using mem (q x)
  have sp (x y) (ch : Child x y) : f.dir e (p y) (p x) := step _ _ (mapsChild q level ch)
  have si (x y u) (cy : Child x y) (cu : Child x u) (eq : p y = p u) : y = u :=
    q.injective (sib _ _ _ (mapsChild q level cy) (mapsChild q level cu) eq)
  have big : l+1 < d := by unfold d; omega
  have same := sameLevel z hu big mp reg sp si
  obtain ⟨inj,cl⟩ := classify f (!e) p (by unfold d; omega) (by unfold d; omega)
    (fun _ _ ch => (f.dir_symm _ _ _).mpr (sp _ _ ch))
    (fun x y dep => same _ x y dep rfl) reg
  have par (x y : Addr d h) (dep : x.val.length+1 = y.val.length)
      (arr : f.dir (!e) (p x) (p y)) : Child x y :=
    uniqueParent z hu big mp reg dep (same _) ((f.dir_symm _ _ _).mp arr)
  have adj (x y) (ch : Child x y) : f.g.G.Adj (p y) (p x) :=
    f.arrowSub ((f.adj_iff_dir e _ _).mpr (Or.inl (sp _ _ ch)))
  apply f.free
  apply sub.trans
  refine ⟨⟨⟨p,inj⟩,?_⟩⟩
  intro x y
  constructor
  · intro r
    rcases cl x y r with ⟨dep,u⟩|⟨dep,u⟩
    · exact Or.inr (par _ _ dep u)
    · exact Or.inl (par _ _ dep u)
  · rintro (r|r)
    · exact adj _ _ r
    · exact (adj _ _ r).symm

end GS
