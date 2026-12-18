import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_PlanarFaceDelete
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 

 
def faceStep (d : V × V) : V × V := (d.2, P.rot d.2 d.1)

lemma dartSeq_eq_iterate (u v : V) (n : ℕ) : P.dartSeq u v n = P.faceStep^[n] (u, v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

 
lemma dartSeq_shift (u v : V) (m n : ℕ) :
    P.dartSeq u v (m + n) = P.dartSeq (P.dartSeq u v m).1 (P.dartSeq u v m).2 n := by
  rw [dartSeq_eq_iterate, dartSeq_eq_iterate, dartSeq_eq_iterate, Nat.add_comm,
    Function.iterate_add_apply]

lemma faceStep_adj {d : V × V} (h : P.adj d.1 d.2) : P.adj (P.faceStep d).1 (P.faceStep d).2 :=
  P.rot_adj (P.adj_symm h)

lemma faceStep_inj {d e : V × V} (hd : P.adj d.1 d.2) (he : P.adj e.1 e.2)
    (h : P.faceStep d = P.faceStep e) : d = e := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨e1, e2⟩ := e
  simp only [faceStep, Prod.mk.injEq] at h hd he
  obtain ⟨rfl, h2⟩ := h
  rw [P.rot_inj (P.adj_symm hd) (P.adj_symm he) h2]

lemma faceStep_iterate_adj {d : V × V} (h : P.adj d.1 d.2) (n : ℕ) :
    P.adj (P.faceStep^[n] d).1 (P.faceStep^[n] d).2 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact P.faceStep_adj ih

lemma faceStep_iterate_inj {d e : V × V} (hd : P.adj d.1 d.2) (he : P.adj e.1 e.2) (n : ℕ)
    (h : P.faceStep^[n] d = P.faceStep^[n] e) : d = e := by
  induction n generalizing d e with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact P.faceStep_inj hd he (ih (P.faceStep_adj hd) (P.faceStep_adj he) h)

 
lemma faceStep_period {d : V × V} (h : P.adj d.1 d.2) : ∃ n, 0 < n ∧ P.faceStep^[n] d = d := by
  have hmem : ∀ n, P.faceStep^[n] d ∈ P.verts ×ˢ P.verts := fun n =>
    Finset.mem_product.2 ⟨P.adj_mem (P.faceStep_iterate_adj h n),
      P.adj_mem' (P.faceStep_iterate_adj h n)⟩
  let f : ℕ → (P.verts ×ˢ P.verts : Finset (V × V)) := fun n => ⟨P.faceStep^[n] d, hmem n⟩
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ i j, i < j → P.faceStep^[i] d = P.faceStep^[j] d →
      ∃ n, 0 < n ∧ P.faceStep^[n] d = d := by
    intro i j hij he
    refine ⟨j - i, by omega, ?_⟩
    have : P.faceStep^[i] (P.faceStep^[j - i] d) = P.faceStep^[i] d := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij.le]; exact he.symm
    exact P.faceStep_iterate_inj (P.faceStep_iterate_adj h _) h i this
  have hf' : P.faceStep^[i] d = P.faceStep^[j] d := congrArg Subtype.val hf
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt hf'
  · exact key j i hlt hf'.symm

lemma dartSeq_adj {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)

lemma dartSeq_periodic {u v : V} (h : P.adj u v) : ∃ n, 0 < n ∧ P.dartSeq u v n = (u, v) := by
  obtain ⟨n, hn, he⟩ := P.faceStep_period (d := (u, v)) h
  exact ⟨n, hn, by rw [dartSeq_eq_iterate]; exact he⟩

 
lemma dartOnFace_symm {u v a b : V} (h : P.adj u v) (hf : P.DartOnFace u v a b) :
    P.DartOnFace a b u v := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨p, hp, hpe⟩ := P.faceStep_period (d := (u, v)) h
  refine ⟨(p - 1) * n, ?_⟩
  rw [dartSeq_eq_iterate] at hn ⊢
  rw [← hn, ← Function.iterate_add_apply]
  have hpn : (p - 1) * n + n = p * n := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [hpn]
  exact Function.IsPeriodicPt.mul_const (f := P.faceStep) (m := p) (x := (u, v)) hpe n

 
lemma dartOnFace_trans {u v a b c d : V} (h1 : P.DartOnFace u v a b) (h2 : P.DartOnFace a b c d) :
    P.DartOnFace u v c d := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  refine ⟨n + m, ?_⟩
  rw [dartSeq_shift, hn]; exact hm

lemma dartOnFace_refl (u v : V) : P.DartOnFace u v u v := ⟨0, rfl⟩

lemma dartOnFace_one (u v : V) : P.DartOnFace u v v (P.rot v u) := ⟨1, rfl⟩

 
lemma dartOnFace_step_iff {a b u v : V} (h : P.adj u v) :
    P.DartOnFace a b v (P.rot v u) ↔ P.DartOnFace a b u v :=
  ⟨fun h1 => P.dartOnFace_trans h1 (P.dartOnFace_symm h (P.dartOnFace_one u v)),
    fun h1 => P.dartOnFace_trans h1 (P.dartOnFace_one u v)⟩

 

 
def FaceBd (a b x y : V) : Prop := P.adj x y ∧ (P.DartOnFace a b x y ↔ ¬ P.DartOnFace a b y x)

lemma faceBd_symm {a b x y : V} (h : P.FaceBd a b x y) : P.FaceBd a b y x :=
  ⟨P.adj_symm h.1, by have := h.2; tauto⟩

 
lemma faceBd_even {a b : V} (v : V) :
    Even (P.verts.filter (fun u => P.FaceBd a b v u)).card := by
  set A := P.verts.filter (fun u => P.adj v u ∧ P.DartOnFace a b u v) with hA
  set B := P.verts.filter (fun u => P.adj v u ∧ P.DartOnFace a b v u) with hB
  have himg : A.image (P.rot v) = B := by
    ext w
    simp only [Finset.mem_image, hA, hB, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨-, hvu, hf⟩, rfl⟩
      exact ⟨P.adj_mem' (P.rot_adj hvu), P.rot_adj hvu,
        (P.dartOnFace_step_iff (P.adj_symm hvu)).2 hf⟩
    · rintro ⟨-, hvw, hf⟩
      refine ⟨P.rotInv v w, ⟨P.adj_mem' (P.rotInv_adj hvw), P.rotInv_adj hvw, ?_⟩,
        P.rot_rotInv hvw⟩
      have h' : P.DartOnFace a b v (P.rot v (P.rotInv v w)) := by rw [P.rot_rotInv hvw]; exact hf
      exact (P.dartOnFace_step_iff (P.adj_symm (P.rotInv_adj hvw))).1 h'
  have hcard : B.card = A.card := by
    rw [← himg]
    exact Finset.card_image_of_injOn (fun x hx y hy hxy =>
      P.rot_inj (Finset.mem_filter.1 hx).2.1 (Finset.mem_filter.1 hy).2.1 hxy)
  have hsplit : P.verts.filter (fun u => P.FaceBd a b v u) = (B \ A) ∪ (A \ B) := by
    ext u
    rw [Finset.mem_filter]
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, hA, hB]
    unfold FaceBd
    tauto
  have hdisj : (B \ A) ∩ (A \ B) = ∅ := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro h; exact absurd h.1.1 h.2.2
    · intro h; simp at h
  have e1 := Finset.card_union_add_card_inter (B \ A) (A \ B)
  have e2 := Finset.card_sdiff_add_card_inter B A
  have e3 := Finset.card_sdiff_add_card_inter A B
  rw [hdisj, Finset.card_empty, ← hsplit] at e1
  rw [Finset.inter_comm] at e2
  exact ⟨A.card - (A ∩ B).card, by omega⟩

 

 
inductive Merged (D : P.SubData) (u0 v0 : V) : V → V → Prop
  | base : Merged D u0 v0 u0 v0
  | step {a b : V} : Merged D u0 v0 a b → Merged D u0 v0 b (P.rot b a)
  | cross {a b : V} : Merged D u0 v0 a b → ¬ D.K a b → Merged D u0 v0 b a

lemma merged_adj (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) {a b : V}
    (h : P.Merged D u0 v0 a b) : P.adj a b := by
  induction h with
  | base => exact h0
  | step _ ih => exact P.rot_adj (P.adj_symm ih)
  | cross _ _ ih => exact P.adj_symm ih

lemma merged_dartSeq (D : P.SubData) (u0 v0 : V) (n : ℕ) :
    P.Merged D u0 v0 (P.dartSeq u0 v0 n).1 (P.dartSeq u0 v0 n).2 := by
  induction n with
  | zero => exact Merged.base
  | succ n ih => exact Merged.step ih

 
lemma onFace_merged (D : P.SubData) {u0 v0 x : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x) :
    ∃ u, P.Merged D u0 v0 u x := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨p, hp, hpe⟩ := P.dartSeq_periodic h0
  refine ⟨(P.dartSeq u0 v0 (n + p - 1)).1, ?_⟩
  have h := P.merged_dartSeq D u0 v0 (n + p - 1)
  have hnp : P.dartSeq u0 v0 (p + n) = P.dartSeq u0 v0 n := by
    rw [dartSeq_shift, hpe]
  have h2 : (P.dartSeq u0 v0 (n + p - 1 + 1)).1 = x := by
    rw [Nat.sub_add_cancel (show 1 ≤ n + p by omega), Nat.add_comm, hnp]; exact hn
  have he : (P.dartSeq u0 v0 (n + p - 1)).2 = x := h2
  rw [he] at h; exact h

 
private lemma bool_flip_aux {p q r : Bool} {X Y : Prop} (h : p ≠ q ↔ (X ↔ ¬ Y)) :
    (q = r ↔ Y) ↔ (p = r ↔ X) := by
  cases p <;> cases q <;> cases r <;> by_cases hX : X <;> by_cases hY : Y <;> simp_all

 
theorem merged_sameFace (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) {a b c d : V}
    (hab : D.K a b) (hcd : D.K c d) (h1 : P.Merged D u0 v0 a b) (h2 : P.Merged D u0 v0 c d)
    (hconn : (P.restrict D).ReachIn ↑D.W a c) : (P.restrict D).DartOnFace a b c d := by
  set Q := P.restrict D with hQ
  
  let E : V → V → Prop := Q.FaceBd a b
  have hEK : ∀ {x y}, E x y → D.K x y := fun h => h.1
  have hEs : ∀ {x y}, E x y → E y x := fun h => Q.faceBd_symm h
  have hEadj : ∀ {x y}, E x y → P.adj x y := fun h => D.K_adj h.1
  have hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card := by
    intro v
    have : P.verts.filter (fun u => E v u) = Q.verts.filter (fun u => E v u) := by
      ext u; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨-, h⟩; exact ⟨D.K_mem (D.K_symm (hEK h)), h⟩
      · rintro ⟨-, h⟩; exact ⟨P.adj_mem' (hEadj h), h⟩
    rw [this]; exact Q.faceBd_even (a := a) (b := b) v
  obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEadj hEv
  
  have hM : ∀ {x y}, P.Merged D u0 v0 x y → s x y = s u0 v0 := by
    intro x y hm
    induction hm with
    | base => rfl
    | @step x y hm ih => rw [hface (P.merged_adj D h0 hm), ih]
    | @cross x y hm hK ih =>
      have hxy := P.merged_adj D h0 hm
      have : s x y = s y x := by
        by_contra hne
        exact hK (hEK ((hflip hxy).1 hne))
      rw [← this, ih]
  
  have hsK : ∀ {x y}, D.K x y → s y (Q.rot y x) = s x y := fun h =>
    subRot_side D.K_adj E hEK s hface hflip h (D.K_symm h)
  
  let R : V → V → Prop := fun x y => (s x y = s a b ↔ Q.DartOnFace a b x y)
  have hRab : R a b := ⟨fun _ => Q.dartOnFace_refl a b, fun _ => rfl⟩
  have hR1 : ∀ {x y}, D.K x y → (R y (Q.rot y x) ↔ R x y) := by
    intro x y h
    show (s y (Q.rot y x) = s a b ↔ Q.DartOnFace a b y (Q.rot y x)) ↔
      (s x y = s a b ↔ Q.DartOnFace a b x y)
    rw [hsK h, Q.dartOnFace_step_iff (a := a) (b := b) (show Q.adj x y from h)]
  have hR2 : ∀ {x y}, D.K x y → (R y x ↔ R x y) := by
    intro x y h
    have h' : s x y ≠ s y x ↔ (Q.DartOnFace a b x y ↔ ¬ Q.DartOnFace a b y x) :=
      (hflip (D.K_adj h)).trans ⟨fun he => he.2, fun he => ⟨h, he⟩⟩
    show (s y x = s a b ↔ Q.DartOnFace a b y x) ↔ (s x y = s a b ↔ Q.DartOnFace a b x y)
    exact bool_flip_aux h'
  have hR3 : ∀ {x y z}, D.K x y → D.K x z → R x y → R x z := by
    intro x y z hy hz hr
    have key : ∀ n, R x ((Q.rot x)^[n] y) := by
      intro n
      induction n with
      | zero => exact hr
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hw : D.K x ((Q.rot x)^[n] y) := Q.rot_iterate_adj (show Q.adj x y from hy) n
        exact (hR1 (D.K_symm hw)).2 ((hR2 hw).2 ih)
    obtain ⟨n, hn⟩ := Q.rot_orbit (show Q.adj x y from hy) (show Q.adj x z from hz)
    rw [← hn]; exact key n
  have hR4 : ∀ x, Relation.ReflTransGen (Q.adjIn ↑D.W) a x → ∀ y, D.K x y → R x y := by
    intro x hx
    induction hx with
    | refl => intro y hy; exact hR3 hab hy hRab
    | @tail x' x'' _ hst ih =>
      intro y hy
      have hk : D.K x' x'' := hst.1
      exact hR3 (D.K_symm hk) hy ((hR2 hk).2 (ih x'' hk))
  exact (hR4 c hconn d hcd).1 (by rw [hM h2, hM h1])

 

lemma merged_subRot (D : P.SubData) {u0 v0 u x : V} (hx : P.Merged D u0 v0 u x)
    (hex : ∃ k, 0 < k ∧ D.K x ((P.rot x)^[k] u)) :
    P.Merged D u0 v0 x ((P.rot x)^[Nat.find hex] u) := by
  have hm : ∀ j, 0 < j → j ≤ Nat.find hex → P.Merged D u0 v0 x ((P.rot x)^[j] u) := by
    intro j hj0 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with hj | hpos
      · subst hj; exact Merged.step hx
      · have hjlt : j < Nat.find hex := by omega
        have hnot := Nat.find_min hex hjlt
        have hnK : ¬ D.K x ((P.rot x)^[j] u) := fun hK => hnot ⟨hpos, hK⟩
        have := Merged.cross (ih hpos (by omega)) hnK
        rw [Function.iterate_succ_apply']
        exact Merged.step this
  exact hm _ (Nat.find_spec hex).1 le_rfl

 
theorem merged_onFace (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) {a b u x : V}
    (hab : D.K a b) (h1 : P.Merged D u0 v0 a b) (hx : P.Merged D u0 v0 u x) (hxW : x ∈ D.W)
    (hxdeg : ∃ w, D.K x w) (hconn : (P.restrict D).ReachIn ↑D.W a x) :
    (P.restrict D).OnFace a b x := by
  have hux : P.adj u x := P.merged_adj D h0 hx
  obtain ⟨w, hw⟩ := hxdeg
  have hex : ∃ k, 0 < k ∧ D.K x ((P.rot x)^[k] u) := by
    obtain ⟨n, hn⟩ := P.rot_orbit (P.adj_symm hux) (D.K_adj hw)
    obtain ⟨p, hp, hpu⟩ := P.rot_period (P.adj_symm hux)
    refine ⟨n + p, by omega, ?_⟩
    rw [Function.iterate_add_apply, hpu, hn]; exact hw
  have hy := P.merged_subRot D hx hex
  obtain ⟨n, hn⟩ := P.merged_sameFace D h0 hab (Nat.find_spec hex).2 h1 hy hconn
  exact ⟨n, by show ((P.restrict D).dartSeq a b n).1 = x; rw [hn]⟩

end PGraph

end GNW
end Source_PlanarFaceDelete

section Source_PlanarInsert
open Classical

namespace GNW

 

 
noncomputable def cycIns {V : Type*} (f : V → V) (x y u : V) : V :=
  if u = x then y else if u = y then f x else f u

section cycIns

variable {V : Type*} {S : V → Prop} {f : V → V} {x y : V}

lemma cycIns_mem (hS : ∀ {u}, S u → S (f u)) (hx : S x) {u : V} (hu : S u ∨ u = y) :
    S (cycIns f x y u) ∨ cycIns f x y u = y := by
  unfold cycIns
  split_ifs with h1 h2
  · exact Or.inr rfl
  · exact Or.inl (hS hx)
  · rcases hu with hu | hu
    · exact Or.inl (hS hu)
    · exact absurd hu h2

lemma cycIns_inj (hS : ∀ {u}, S u → S (f u)) (hinj : ∀ {u w}, S u → S w → f u = f w → u = w)
    (hx : S x) (hy : ¬ S y) {u w : V} (hu : S u ∨ u = y) (hw : S w ∨ w = y)
    (h : cycIns f x y u = cycIns f x y w) : u = w := by
  have hfx : S (f x) := hS hx
  have key : ∀ {u}, S u ∨ u = y → u ≠ y → S u := fun hu hne => hu.resolve_right hne
  unfold cycIns at h
  by_cases hux : u = x
  · by_cases hwx : w = x
    · rw [hux, hwx]
    · exfalso
      rw [if_pos hux, if_neg hwx] at h
      by_cases hwy : w = y
      · rw [if_pos hwy] at h; exact hy (h ▸ hfx)
      · rw [if_neg hwy] at h; exact hy (h ▸ hS (key hw hwy))
  · by_cases hwx : w = x
    · exfalso
      rw [if_neg hux, if_pos hwx] at h
      by_cases huy : u = y
      · rw [if_pos huy] at h; exact hy (h.symm ▸ hfx)
      · rw [if_neg huy] at h; exact hy (h.symm ▸ hS (key hu huy))
    · rw [if_neg hux, if_neg hwx] at h
      by_cases huy : u = y
      · by_cases hwy : w = y
        · rw [huy, hwy]
        · rw [if_pos huy, if_neg hwy] at h
          exact absurd (hinj hx (key hw hwy) h).symm hwx
      · by_cases hwy : w = y
        · rw [if_neg huy, if_pos hwy] at h
          exact absurd (hinj (key hu huy) hx h) hux
        · rw [if_neg huy, if_neg hwy] at h
          exact hinj (key hu huy) (key hw hwy) h

lemma cycIns_iterate_mem (hS : ∀ {u}, S u → S (f u)) {u : V} (hu : S u) (n : ℕ) : S (f^[n] u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact hS ih

lemma cycIns_orbit (hS : ∀ {u}, S u → S (f u)) (horb : ∀ {u w}, S u → S w → ∃ n, f^[n] u = w)
    (hx : S x) (hy : ¬ S y) {u w : V} (hu : S u ∨ u = y) (hw : S w ∨ w = y) :
    ∃ n, (cycIns f x y)^[n] u = w := by
  set g := cycIns f x y with hg
  have hfx : S (f x) := hS hx
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  have gx : g x = y := by simp [hg, cycIns]
  have gy : g y = f x := by simp [hg, cycIns, hxy.symm]
  have step : ∀ {u}, S u → ∃ k, g^[k] u = f u := by
    intro u hu
    by_cases hux : u = x
    · refine ⟨2, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hux, gx, gy]
    · refine ⟨1, ?_⟩
      have huy : u ≠ y := fun e => hy (e ▸ hu)
      simp [hg, cycIns, hux, huy]
  have lift : ∀ n {u}, S u → ∃ k, g^[k] u = f^[n] u := by
    intro n
    induction n with
    | zero => intro u _; exact ⟨0, rfl⟩
    | succ n ih =>
      intro u hu
      obtain ⟨k, hk⟩ := ih hu
      obtain ⟨k', hk'⟩ := step (cycIns_iterate_mem (S := S) (f := f) hS hu n)
      refine ⟨k' + k, ?_⟩
      rw [Function.iterate_add_apply, hk, hk', Function.iterate_succ_apply']
  have reach : ∀ {u w}, S u → S w → ∃ k, g^[k] u = w := by
    intro u w hu hw
    obtain ⟨n, hn⟩ := horb hu hw
    obtain ⟨k, hk⟩ := lift n hu
    exact ⟨k, hk.trans hn⟩
  rcases hu with hu | rfl
  · rcases hw with hw | rfl
    · exact reach hu hw
    · obtain ⟨k, hk⟩ := reach hu hx
      exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, gx]⟩
  · rcases hw with hw | rfl
    · obtain ⟨k, hk⟩ := reach hfx hw
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, gy, hk]⟩
    · exact ⟨0, rfl⟩

end cycIns

namespace PGraph

variable {V : Type*} (P : PGraph V)

 

lemma ins_dartSeq_succ (u v : V) (n : ℕ) :
    P.dartSeq u v (n + 1) = ((P.dartSeq u v n).2, P.rot (P.dartSeq u v n).2 (P.dartSeq u v n).1) :=
  rfl

lemma ins_dartSeq_add (u v : V) (n k : ℕ) :
    P.dartSeq u v (n + k) = P.dartSeq (P.dartSeq u v n).1 (P.dartSeq u v n).2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, ins_dartSeq_succ, ih, ins_dartSeq_succ]

lemma ins_dartSeq_adj {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)

 
lemma ins_succ_inj {p q p' q' : V} (h : P.adj p q) (h' : P.adj p' q')
    (e : (q, P.rot q p) = (q', P.rot q' p')) : (p, q) = (p', q') := by
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e
  rw [P.rot_inj (P.adj_symm h) (P.adj_symm h') e2]

lemma ins_dartSeq_cancel {u v : V} (h : P.adj u v) (p : ℕ) :
    ∀ i, P.dartSeq u v (i + p) = P.dartSeq u v i → P.dartSeq u v p = (u, v) := by
  intro i
  induction i with
  | zero => intro e; rw [Nat.zero_add] at e; exact e
  | succ i ih =>
    intro e
    apply ih
    rw [Nat.add_right_comm, ins_dartSeq_succ, ins_dartSeq_succ] at e
    exact P.ins_succ_inj (P.ins_dartSeq_adj h _) (P.ins_dartSeq_adj h _) e

 
lemma ins_dartSeq_period {u v : V} (h : P.adj u v) : ∃ p, 0 < p ∧ P.dartSeq u v p = (u, v) := by
  have hmaps : ∀ n ∈ Finset.range ((P.verts ×ˢ P.verts).card + 1),
      P.dartSeq u v n ∈ P.verts ×ˢ P.verts := by
    intro n _
    have := P.ins_dartSeq_adj h n
    exact Finset.mem_product.2 ⟨P.adj_mem this, P.adj_mem' this⟩
  obtain ⟨i, -, j, -, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, by omega, P.ins_dartSeq_cancel h (j - i) i ?_⟩
    rw [Nat.add_sub_cancel' hlt.le]; exact e.symm
  · refine ⟨i - j, by omega, P.ins_dartSeq_cancel h (i - j) j ?_⟩
    rw [Nat.add_sub_cancel' hlt.le]; exact e

lemma ins_dartSeq_mul_add {u v : V} {p : ℕ} (hp : P.dartSeq u v p = (u, v)) (q r : ℕ) :
    P.dartSeq u v (p * q + r) = P.dartSeq u v r := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm, ins_dartSeq_add, hp, ih]

lemma ins_dartSeq_mod {u v : V} {p : ℕ} (hp : P.dartSeq u v p = (u, v)) (n : ℕ) :
    P.dartSeq u v n = P.dartSeq u v (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p]
  exact P.ins_dartSeq_mul_add hp _ _

 
lemma ins_dartOnFace_symm {u v a b : V} (h : P.adj u v) (hf : P.DartOnFace u v a b) :
    P.DartOnFace a b u v := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨p, hp0, hp⟩ := P.ins_dartSeq_period h
  refine ⟨p * (k + 1) - k, ?_⟩
  have hle : k ≤ p * (k + 1) := by nlinarith
  have := P.ins_dartSeq_add u v k (p * (k + 1) - k)
  rw [Nat.add_sub_cancel' hle, hk] at this
  rw [← this, ← Nat.add_zero (p * (k + 1)), P.ins_dartSeq_mul_add hp]
  rfl

 
lemma ins_dartOnFace_trans {u v a b c d : V} (h1 : P.DartOnFace u v a b)
    (h2 : P.DartOnFace a b c d) : P.DartOnFace u v c d := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k + l, by rw [ins_dartSeq_add, hk, hl]⟩

lemma ins_dartOnFace_refl (u v : V) : P.DartOnFace u v u v := ⟨0, rfl⟩

 
lemma ins_dartSeq_noReturn {x y p q : V} {m : ℕ} (hm : P.dartSeq x y m = (p, q))
    (hne : (p, q) ≠ (x, y)) (hmin : ∀ t, 0 < t → t < m → P.dartSeq x y t ≠ (p, q))
    {t : ℕ} (ht0 : 0 < t) (htm : t < m) : P.dartSeq x y t ≠ (x, y) := by
  intro e
  have hmod := P.ins_dartSeq_mod e m
  rw [hm] at hmod
  have hlt : m % t < t := Nat.mod_lt _ ht0
  rcases Nat.eq_zero_or_pos (m % t) with h0 | hpos
  · rw [h0] at hmod; exact hne hmod
  · exact hmin _ hpos (by omega) hmod.symm

 
lemma ins_side_dartSeq {s : V → V → Bool} (hface : ∀ {u v}, P.adj u v → s v (P.rot v u) = s u v)
    {u v : V} (h : P.adj u v) (n : ℕ) : s (P.dartSeq u v n).1 (P.dartSeq u v n).2 = s u v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ins_dartSeq_succ]; exact (hface (P.ins_dartSeq_adj h n)).trans ih

 
lemma ins_dartSeq_congr {Q : PGraph V} (h : P.rot = Q.rot) (u v : V) (n : ℕ) :
    P.dartSeq u v n = Q.dartSeq u v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ins_dartSeq_succ, ins_dartSeq_succ, ih, h]

 

lemma ins_card_filter_xor (s : Finset V) (p q r c : V → Prop) [DecidablePred p]
    [DecidablePred q] [DecidablePred r] [DecidablePred c] (hr : ∀ x, r x ↔ ¬ (p x ↔ q x))
    (hc : ∀ x, c x ↔ p x ∧ q x) :
    (s.filter r).card + 2 * (s.filter c).card = (s.filter p).card + (s.filter q).card := by
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h1 := hr x
  have h2 := hc x
  by_cases hp : p x <;> by_cases hq : q x <;> by_cases hrx : r x <;> by_cases hcx : c x <;>
    simp [hp, hq, hrx, hcx] at h1 h2 ⊢

lemma ins_even_filter_xor (s : Finset V) (p q r : V → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] (hr : ∀ x, r x ↔ ¬ (p x ↔ q x)) (hp : Even (s.filter p).card)
    (hq : Even (s.filter q).card) : Even (s.filter r).card := by
  have := ins_card_filter_xor s p q r (fun x => p x ∧ q x) hr (fun _ => Iff.rfl)
  rw [Nat.even_iff] at hp hq ⊢
  omega

 

 
def insAdj (a b : V) (u v : V) : Prop := P.adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)

 
noncomputable def insRot (a b a' b' : V) (v u : V) : V :=
  if v = a then cycIns (P.rot a) a' b u else if v = b then cycIns (P.rot b) b' a u else P.rot v u

section insertEdgeData

variable {P} {a b a' b' : V}

lemma insAdj_symm {u v : V} (h : P.insAdj a b u v) : P.insAdj a b v u := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (P.adj_symm h)
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inr (Or.inl ⟨h2, h1⟩)

lemma insAdj_of_adj {u v : V} (h : P.adj u v) : P.insAdj a b u v := Or.inl h

lemma insAdj_ab : P.insAdj a b a b := Or.inr (Or.inl ⟨rfl, rfl⟩)

lemma insAdj_ba : P.insAdj a b b a := Or.inr (Or.inr ⟨rfl, rfl⟩)

lemma insAdj_at_a (hab : a ≠ b) (u : V) : P.insAdj a b a u ↔ P.adj a u ∨ u = b := by
  unfold insAdj
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hab
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, h⟩)

lemma insAdj_at_b (hab : a ≠ b) (u : V) : P.insAdj a b b u ↔ P.adj b u ∨ u = a := by
  unfold insAdj
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
    · exact Or.inl h
    · exact absurd h.symm hab
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨rfl, h⟩)

lemma insAdj_at_other {v : V} (hva : v ≠ a) (hvb : v ≠ b) (u : V) :
    P.insAdj a b v u ↔ P.adj v u := by
  unfold insAdj
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h hva
    · exact absurd h hvb
  · exact Or.inl

lemma insRot_at_a (u : V) : P.insRot a b a' b' a u = cycIns (P.rot a) a' b u := by
  unfold insRot; rw [if_pos rfl]

lemma insRot_at_b (hab : a ≠ b) (u : V) : P.insRot a b a' b' b u = cycIns (P.rot b) b' a u := by
  unfold insRot; rw [if_neg (Ne.symm hab), if_pos rfl]

lemma insRot_at_other {v : V} (hva : v ≠ a) (hvb : v ≠ b) (u : V) :
    P.insRot a b a' b' v u = P.rot v u := by
  unfold insRot; rw [if_neg hva, if_neg hvb]

lemma insRot_a_a' : P.insRot a b a' b' a a' = b := by
  rw [insRot_at_a]; unfold cycIns; rw [if_pos rfl]

lemma insRot_a_b (hba' : b ≠ a') : P.insRot a b a' b' a b = P.rot a a' := by
  rw [insRot_at_a]; unfold cycIns; rw [if_neg hba', if_pos rfl]

lemma insRot_b_b' (hab : a ≠ b) : P.insRot a b a' b' b b' = a := by
  rw [insRot_at_b hab]; unfold cycIns; rw [if_pos rfl]

lemma insRot_b_a (hab : a ≠ b) (hab' : a ≠ b') : P.insRot a b a' b' b a = P.rot b b' := by
  rw [insRot_at_b hab]; unfold cycIns; rw [if_neg hab', if_pos rfl]

 
lemma insRot_old (hab : a ≠ b) (hnadj : ¬ P.adj a b) {u v : V} (h : P.adj u v)
    (h1 : ¬ (u = a' ∧ v = a)) (h2 : ¬ (u = b' ∧ v = b)) : P.insRot a b a' b' v u = P.rot v u := by
  by_cases hva : v = a
  · rw [hva] at h h1 ⊢
    rw [insRot_at_a]
    have hua' : u ≠ a' := fun e => h1 ⟨e, rfl⟩
    have hub : u ≠ b := by rintro rfl; exact hnadj (P.adj_symm h)
    unfold cycIns; rw [if_neg hua', if_neg hub]
  · by_cases hvb : v = b
    · rw [hvb] at h h2 ⊢
      rw [insRot_at_b hab]
      have hub' : u ≠ b' := fun e => h2 ⟨e, rfl⟩
      have hua : u ≠ a := by rintro rfl; exact hnadj h
      unfold cycIns; rw [if_neg hub', if_neg hua]
    · exact insRot_at_other hva hvb u

 
lemma insRot_swap (hab : a ≠ b) : P.insRot a b a' b' = P.insRot b a b' a' := by
  funext v u
  unfold insRot
  by_cases hva : v = a
  · rw [if_pos hva, if_neg (hva ▸ hab), if_pos hva]
  · rw [if_neg hva]
    by_cases hvb : v = b
    · rw [if_pos hvb, if_pos hvb]
    · rw [if_neg hvb, if_neg hvb, if_neg hva]

lemma insAdj_irrefl (hab : a ≠ b) (v : V) : ¬ P.insAdj a b v v := by
  rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact P.adj_irrefl v h
  · exact hab (h1.symm.trans h2)
  · exact hab (h2.symm.trans h1)

lemma insRot_adj (hab : a ≠ b) (ha : P.adj a a') (hb : P.adj b b') {v u : V}
    (h : P.insAdj a b v u) : P.insAdj a b v (P.insRot a b a' b' v u) := by
  by_cases hva : v = a
  · rw [hva] at h ⊢
    rw [insAdj_at_a hab] at h ⊢
    rw [insRot_at_a]
    exact cycIns_mem (S := P.adj a) (f := P.rot a) (fun h => P.rot_adj h) ha h
  · by_cases hvb : v = b
    · rw [hvb] at h ⊢
      rw [insAdj_at_b hab] at h ⊢
      rw [insRot_at_b hab]
      exact cycIns_mem (S := P.adj b) (f := P.rot b) (fun h => P.rot_adj h) hb h
    · rw [insAdj_at_other hva hvb] at h ⊢
      rw [insRot_at_other hva hvb]
      exact P.rot_adj h

lemma insRot_inj (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {v u w : V} (hu : P.insAdj a b v u) (hw : P.insAdj a b v w)
    (h : P.insRot a b a' b' v u = P.insRot a b a' b' v w) : u = w := by
  by_cases hva : v = a
  · rw [hva] at hu hw h
    rw [insAdj_at_a hab] at hu hw
    rw [insRot_at_a, insRot_at_a] at h
    exact cycIns_inj (S := P.adj a) (f := P.rot a) (fun h => P.rot_adj h)
      (fun h1 h2 e => P.rot_inj h1 h2 e) ha hnadj hu hw h
  · by_cases hvb : v = b
    · rw [hvb] at hu hw h
      rw [insAdj_at_b hab] at hu hw
      rw [insRot_at_b hab, insRot_at_b hab] at h
      exact cycIns_inj (S := P.adj b) (f := P.rot b) (fun h => P.rot_adj h)
        (fun h1 h2 e => P.rot_inj h1 h2 e) hb (fun h => hnadj (P.adj_symm h)) hu hw h
    · rw [insAdj_at_other hva hvb] at hu hw
      rw [insRot_at_other hva hvb, insRot_at_other hva hvb] at h
      exact P.rot_inj hu hw h

lemma insRot_orbit (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {v u w : V} (hu : P.insAdj a b v u) (hw : P.insAdj a b v w) :
    ∃ n, (P.insRot a b a' b' v)^[n] u = w := by
  by_cases hva : v = a
  · rw [hva] at hu hw ⊢
    rw [insAdj_at_a hab] at hu hw
    have e : P.insRot a b a' b' a = cycIns (P.rot a) a' b := funext fun u => insRot_at_a u
    rw [e]
    exact cycIns_orbit (S := P.adj a) (f := P.rot a) (fun h => P.rot_adj h)
      (fun h1 h2 => P.rot_orbit h1 h2) ha hnadj hu hw
  · by_cases hvb : v = b
    · rw [hvb] at hu hw ⊢
      rw [insAdj_at_b hab] at hu hw
      have e : P.insRot a b a' b' b = cycIns (P.rot b) b' a := funext fun u => insRot_at_b hab u
      rw [e]
      exact cycIns_orbit (S := P.adj b) (f := P.rot b) (fun h => P.rot_adj h)
        (fun h1 h2 => P.rot_orbit h1 h2) hb (fun h => hnadj (P.adj_symm h)) hu hw
    · rw [insAdj_at_other hva hvb] at hu hw
      have e : P.insRot a b a' b' v = P.rot v := funext fun u => insRot_at_other hva hvb u
      rw [e]
      exact P.rot_orbit hu hw

lemma insRot_iterate_adj (hab : a ≠ b) (ha : P.adj a a') (hb : P.adj b b') {v u : V}
    (h : P.insAdj a b v u) (n : ℕ) : P.insAdj a b v ((P.insRot a b a' b' v)^[n] u) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact insRot_adj hab ha hb ih

 
lemma insSucc_inj (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {p q p' q' : V} (h : P.insAdj a b p q) (h' : P.insAdj a b p' q')
    (e : (q, P.insRot a b a' b' q p) = (q', P.insRot a b a' b' q' p')) : (p, q) = (p', q') := by
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e
  rw [insRot_inj hab hnadj ha hb (insAdj_symm h) (insAdj_symm h') e2]

 

theorem insertEdge_jordan_noab (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a')
    (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) (E : V → V → Prop)
    (hEs : ∀ {u v}, E u v → E v u) (hEa : ∀ {u v}, E u v → P.insAdj a b u v)
    (hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card) (hEab : ¬ E a b) :
    ∃ s : V → V → Bool, (∀ {u v}, P.insAdj a b u v → s v (P.insRot a b a' b' v u) = s u v) ∧
      (∀ {u v}, P.insAdj a b u v → (s u v ≠ s v u ↔ E u v)) := by
  have hEadj : ∀ {u v}, E u v → P.adj u v := by
    intro u v h
    rcases hEa h with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h'
    · exact absurd (h1 ▸ h2 ▸ h) hEab
    · exact absurd (hEs (h1 ▸ h2 ▸ h)) hEab
  obtain ⟨s, hs1, hs2⟩ := P.jordan E hEs hEadj hEv
  have ha'a : P.adj a' a := P.adj_symm ha
  have hb'b : P.adj b' b := P.adj_symm hb
  have hsab : s b' b = s a' a := by
    obtain ⟨n, hn⟩ := hface
    have := P.ins_side_dartSeq hs1 ha'a n
    rw [hn] at this; exact this
  have hba' : b ≠ a' := by rintro rfl; exact hnadj ha
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  let s' : V → V → Bool := fun u v =>
    if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then s a' a else s u v
  have s'_old : ∀ {u v}, P.adj u v → s' u v = s u v := by
    intro u v h
    have hn : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hnadj (h1 ▸ h2 ▸ h)
      · exact hnadj (P.adj_symm (h1 ▸ h2 ▸ h))
    simp only [s']; rw [if_neg hn]
  have s'_ab : s' a b = s a' a := by simp [s']
  have s'_ba : s' b a = s a' a := by simp [s']
  refine ⟨s', ?_, ?_⟩
  · intro u v huv
    rcases huv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases e1 : u = a' ∧ v = a
      · obtain ⟨e1, e2⟩ := e1
        rw [e1, e2] at h ⊢
        rw [insRot_a_a', s'_ab, s'_old h]
      · by_cases e2 : u = b' ∧ v = b
        · obtain ⟨e1, e2⟩ := e2
          rw [e1, e2] at h ⊢
          rw [insRot_b_b' hab, s'_ba, s'_old h, hsab]
        · rw [insRot_old hab hnadj h e1 e2, s'_old (P.rot_adj (P.adj_symm h)), s'_old h]
          exact hs1 h
    · rw [h1, h2, insRot_b_a hab hab', s'_old (P.rot_adj hb), s'_ab, hs1 hb'b, hsab]
    · rw [h1, h2, insRot_a_b hba', s'_old (P.rot_adj ha), s'_ba, hs1 ha'a]
  · intro u v huv
    rcases huv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [s'_old h, s'_old (P.adj_symm h)]; exact hs2 h
    · rw [h1, h2, s'_ab, s'_ba]
      exact ⟨fun h => absurd rfl h, fun h => absurd h hEab⟩
    · rw [h1, h2, s'_ab, s'_ba]
      exact ⟨fun h => absurd rfl h, fun h => absurd (hEs h) hEab⟩

 

 
def insFaceA (P : PGraph V) (a b b' : V) (m : ℕ) (d : V × V) : Prop :=
  d = (a, b) ∨ ∃ t, 1 ≤ t ∧ t ≤ m ∧ P.dartSeq b' b t = d

 
lemma insSeg_rot (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ}
    (hm : P.dartSeq b' b m = (a', a)) (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a))
    {t : ℕ} (ht0 : 0 < t) (htm : t < m) :
    P.insRot a b a' b' (P.dartSeq b' b t).2 (P.dartSeq b' b t).1 =
      P.rot (P.dartSeq b' b t).2 (P.dartSeq b' b t).1 := by
  have hb'b : P.adj b' b := P.adj_symm hb
  have hne : (a', a) ≠ (b', b) := fun e => hab (Prod.mk.inj e).2
  have h1 := hmin t ht0 htm
  have h2 := P.ins_dartSeq_noReturn hm hne hmin ht0 htm
  apply insRot_old hab hnadj (P.ins_dartSeq_adj hb'b t)
  · rintro ⟨e1, e2⟩; exact h1 (Prod.ext e1 e2)
  · rintro ⟨e1, e2⟩; exact h2 (Prod.ext e1 e2)

lemma insFaceA_fwd (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ} (hm0 : 0 < m)
    (hm : P.dartSeq b' b m = (a', a)) (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a))
    {u v : V} (hA : P.insFaceA a b b' m (u, v)) :
    P.insFaceA a b b' m (v, P.insRot a b a' b' v u) := by
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  rcases hA with e | ⟨t, ht1, htm, e⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1, e2]
    right; refine ⟨1, le_rfl, hm0, ?_⟩
    rw [insRot_b_a hab hab']; rfl
  · rcases lt_or_eq_of_le htm with htm | htm
    · have hr := insSeg_rot hab hnadj hb hm hmin (t := t) (by omega) htm
      rw [e] at hr
      dsimp only at hr
      right; refine ⟨t + 1, by omega, by omega, ?_⟩
      rw [ins_dartSeq_succ, e]; dsimp only; rw [hr]
    · rw [htm, hm] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← e1, ← e2]
      left; rw [insRot_a_a']

lemma insFaceA_bwd (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {m : ℕ} (hm0 : 0 < m) (hm : P.dartSeq b' b m = (a', a))
    (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a))
    {u v : V} (huv : P.insAdj a b u v) (hA : P.insFaceA a b b' m (v, P.insRot a b a' b' v u)) :
    P.insFaceA a b b' m (u, v) := by
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  rcases hA with e | ⟨t, ht1, htm, e⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1] at e2 huv
    have hu : u = a' := insRot_inj hab hnadj ha hb (insAdj_symm huv) (insAdj_of_adj ha)
      (e2.trans insRot_a_a'.symm)
    right; exact ⟨m, hm0, le_rfl, by rw [hm, hu, e1]⟩
  · rcases Nat.lt_or_ge 1 t with h1t | h1t
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      have hr := insSeg_rot hab hnadj hb hm hmin (t := k) (by omega) (by omega)
      have hd := P.ins_dartSeq_adj (P.adj_symm hb) k
      rw [ins_dartSeq_succ, ← hr] at e
      have := insSucc_inj hab hnadj ha hb (insAdj_of_adj hd) huv e
      right; exact ⟨k, by omega, by omega, by rw [← this]⟩
    · have ht : t = 1 := by omega
      rw [ht] at e
      change (b, P.rot b b') = (v, P.insRot a b a' b' v u) at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← e1] at e2 huv
      have hu : u = a := insRot_inj hab hnadj ha hb (insAdj_symm huv) insAdj_ba
        (e2.symm.trans (insRot_b_a hab hab').symm)
      left; rw [hu, ← e1]

lemma insFaceA_ab {m : ℕ} : P.insFaceA a b b' m (a, b) := Or.inl rfl

lemma insFaceA_not_ba (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ} :
    ¬ P.insFaceA a b b' m (b, a) := by
  rintro (e | ⟨t, -, -, e⟩)
  · exact hab (Prod.mk.inj e).2
  · have := P.ins_dartSeq_adj (P.adj_symm hb) t
    rw [e] at this
    exact hnadj (P.adj_symm this)

lemma ins_xor_ne_iff (x1 x2 y1 y2 : Bool) :
    (xor x1 y1 ≠ xor x2 y2) ↔ ¬ ((x1 ≠ x2) ↔ (y1 ≠ y2)) := by
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp

lemma ins_xor_cancel (p q : Prop) : ¬ (¬ (p ↔ q) ↔ q) ↔ p := by
  tauto

theorem insertEdge_jordan (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a')
    (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) (E : V → V → Prop)
    (hEs : ∀ {u v}, E u v → E v u) (hEa : ∀ {u v}, E u v → P.insAdj a b u v)
    (hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card) :
    ∃ s : V → V → Bool, (∀ {u v}, P.insAdj a b u v → s v (P.insRot a b a' b' v u) = s u v) ∧
      (∀ {u v}, P.insAdj a b u v → (s u v ≠ s v u ↔ E u v)) := by
  by_cases hEab : E a b
  swap
  · exact insertEdge_jordan_noab hab hnadj ha hb hface E hEs hEa hEv hEab
  
  have hex : ∃ m, 0 < m ∧ P.dartSeq b' b m = (a', a) := by
    obtain ⟨n, hn⟩ := P.ins_dartOnFace_symm (P.adj_symm ha) hface
    refine ⟨n, Nat.pos_of_ne_zero ?_, hn⟩
    rintro rfl
    exact hab (Prod.mk.inj hn).2.symm
  set m := Nat.find hex with hmdef
  have hm0 : 0 < m := (Nat.find_spec hex).1
  have hm : P.dartSeq b' b m = (a', a) := (Nat.find_spec hex).2
  have hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a) :=
    fun t ht0 htm e => Nat.find_min hex htm ⟨ht0, e⟩
  set A := P.insFaceA a b b' m with hA
  let χ : V → V → Bool := fun u v => decide (A (u, v))
  have hmemv : ∀ {u v}, P.insAdj a b u v → u ∈ P.verts := by
    rintro u v (h | ⟨h1, -⟩ | ⟨h1, -⟩)
    · exact P.adj_mem h
    · exact h1 ▸ P.adj_mem ha
    · exact h1 ▸ P.adj_mem hb
  have hχface : ∀ {u v}, P.insAdj a b u v → χ v (P.insRot a b a' b' v u) = χ u v := by
    intro u v huv
    simp only [χ]
    exact decide_eq_decide.2 ⟨insFaceA_bwd hab hnadj ha hb hm0 hm hmin huv,
      insFaceA_fwd hab hnadj hb hm0 hm hmin⟩
  
  let F : V → V → Prop := fun u v => P.insAdj a b u v ∧ χ u v ≠ χ v u
  have hFs : ∀ {u v}, F u v → F v u := fun ⟨h1, h2⟩ => ⟨insAdj_symm h1, Ne.symm h2⟩
  have hFv : ∀ v, Even (P.verts.filter (fun u => F v u)).card := by
    intro v
    have hXY : P.verts.filter (fun u => P.insAdj a b v u ∧ A (v, u)) =
        (P.verts.filter (fun u => P.insAdj a b v u ∧ A (u, v))).image (P.insRot a b a' b' v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hw, hvw, hAw⟩
        obtain ⟨n, hn⟩ := insRot_orbit hab hnadj ha hb (insRot_adj hab ha hb hvw) hvw
        have hvu : P.insAdj a b v ((P.insRot a b a' b' v)^[n] w) := insRot_iterate_adj hab ha hb hvw n
        have hru : P.insRot a b a' b' v ((P.insRot a b a' b' v)^[n] w) = w := by
          rw [← Function.iterate_succ_apply' (P.insRot a b a' b' v), Function.iterate_succ_apply]
          exact hn
        refine ⟨_, ⟨hmemv (insAdj_symm hvu), hvu, ?_⟩, hru⟩
        apply insFaceA_bwd hab hnadj ha hb hm0 hm hmin (insAdj_symm hvu)
        rw [hru]; exact hAw
      · rintro ⟨u, ⟨-, hvu, hAu⟩, rfl⟩
        have h2 := insRot_adj hab ha hb hvu
        exact ⟨hmemv (insAdj_symm h2), h2, insFaceA_fwd hab hnadj hb hm0 hm hmin hAu⟩
    have hcard : (P.verts.filter (fun u => P.insAdj a b v u ∧ A (v, u))).card =
        (P.verts.filter (fun u => P.insAdj a b v u ∧ A (u, v))).card := by
      rw [hXY]
      apply Finset.card_image_of_injOn
      intro u hu w hw e
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hu hw
      exact insRot_inj hab hnadj ha hb hu.2.1 hw.2.1 e
    have key := ins_card_filter_xor P.verts (fun u => P.insAdj a b v u ∧ A (v, u))
      (fun u => P.insAdj a b v u ∧ A (u, v)) (fun u => F v u)
      (fun u => (P.insAdj a b v u ∧ A (v, u)) ∧ (P.insAdj a b v u ∧ A (u, v)))
      (by
        intro u
        simp only [F, χ, ne_eq, decide_eq_decide]
        constructor
        · rintro ⟨hI, hne⟩ h
          exact hne ⟨fun x => (h.1 ⟨hI, x⟩).2, fun y => (h.2 ⟨hI, y⟩).2⟩
        · intro h
          by_cases hI : P.insAdj a b v u
          · exact ⟨hI, fun hxy => h ⟨fun hx => ⟨hI, hxy.1 hx.2⟩, fun hy => ⟨hI, hxy.2 hy.2⟩⟩⟩
          · exact absurd ⟨fun h1 => absurd h1.1 hI, fun h1 => absurd h1.1 hI⟩ h)
      (fun _ => Iff.rfl)
    rw [Nat.even_iff]
    omega
  
  let E' : V → V → Prop := fun u v => ¬ (E u v ↔ F u v)
  have hFab : F a b := by
    refine ⟨insAdj_ab, ?_⟩
    simp only [χ, ne_eq, decide_eq_decide]
    exact fun h => insFaceA_not_ba hab hnadj hb (h.1 insFaceA_ab)
  have hE's : ∀ {u v}, E' u v → E' v u := by
    intro u v h h'
    exact h ⟨fun e => hFs (h'.1 (hEs e)), fun e => hEs (h'.2 (hFs e))⟩
  have hE'a : ∀ {u v}, E' u v → P.insAdj a b u v := by
    intro u v h
    by_cases he : E u v
    · exact hEa he
    · by_cases hf : F u v
      · exact hf.1
      · exact absurd ⟨fun e => absurd e he, fun e => absurd e hf⟩ h
  have hE'v : ∀ v, Even (P.verts.filter (fun u => E' v u)).card := fun v =>
    ins_even_filter_xor P.verts (fun u => E v u) (fun u => F v u) (fun u => E' v u)
      (fun _ => Iff.rfl) (hEv v) (hFv v)
  have hE'ab : ¬ E' a b := fun h => h ⟨fun _ => hFab, fun _ => hEab⟩
  obtain ⟨s1, hs1, hs2⟩ := insertEdge_jordan_noab hab hnadj ha hb hface E' hE's hE'a
    (fun v => by convert hE'v v) hE'ab
  refine ⟨fun u v => xor (s1 u v) (χ u v), ?_, ?_⟩
  · intro u v huv
    simp only
    rw [hs1 huv, hχface huv]
  · intro u v huv
    rw [ins_xor_ne_iff, hs2 huv]
    have hF : F u v ↔ χ u v ≠ χ v u := ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩
    rw [← hF]
    exact ins_xor_cancel _ _

end insertEdgeData


end PGraph

end GNW


 

namespace GNW

namespace PGraph

variable {V : Type*}

 
noncomputable def insertEdge (P : PGraph V) (a b a' b' : V) (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) : PGraph V where
  verts := P.verts
  adj := P.insAdj a b
  adj_symm := fun h => insAdj_symm h
  adj_irrefl := insAdj_irrefl hab
  adj_mem := fun {u v} h => by
    rcases h with h | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact P.adj_mem h
    · exact h1 ▸ P.adj_mem ha
    · exact h1 ▸ P.adj_mem hb
  rot := P.insRot a b a' b'
  rot_adj := fun h => insRot_adj hab ha hb h
  rot_inj := fun hu hw h => insRot_inj hab hnadj ha hb hu hw h
  rot_orbit := fun hu hw => insRot_orbit hab hnadj ha hb hu hw
  jordan := fun E hEs hEa hEv => insertEdge_jordan hab hnadj ha hb hface E hEs hEa hEv

section insertEdge

variable (P : PGraph V) {a b a' b' : V} (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b)

@[simp] lemma insertEdge_verts : (P.insertEdge a b a' b' hab hnadj ha hb hface).verts = P.verts := rfl
@[simp] lemma insertEdge_adj :
    (P.insertEdge a b a' b' hab hnadj ha hb hface).adj = P.insAdj a b := rfl
@[simp] lemma insertEdge_rot :
    (P.insertEdge a b a' b' hab hnadj ha hb hface).rot = P.insRot a b a' b' := rfl

end insertEdge

 
noncomputable def mirror (P : PGraph V) : PGraph V where
  verts := P.verts
  adj := P.adj
  adj_symm := P.adj_symm
  adj_irrefl := P.adj_irrefl
  adj_mem := P.adj_mem
  rot := P.rotInv
  rot_adj := fun h => P.rotInv_adj h
  rot_inj := fun {v u w} hu hw h => by
    rw [← P.rot_rotInv hu, ← P.rot_rotInv hw, h]
  rot_orbit := fun {v u w} hu hw => by
    obtain ⟨m, hm⟩ := P.rot_orbit hw hu
    refine ⟨m, ?_⟩
    rw [← hm]
    clear hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        P.rotInv_rot (P.rot_iterate_adj hw m)]
      exact ih
  jordan := fun E hEs hEa hEv => by
    obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEa hEv
    refine ⟨fun u v => s v u, fun {u v} h => ?_, fun {u v} h => ?_⟩
    · have hw : P.adj v (P.rotInv v u) := P.rotInv_adj (P.adj_symm h)
      have := hface (P.adj_symm hw)
      rw [P.rot_rotInv (P.adj_symm h)] at this
      exact this.symm
    · have := hflip (P.adj_symm h)
      constructor
      · intro hne; exact hEs (this.1 hne)
      · intro he; exact this.2 (hEs he)

@[simp] lemma mirror_verts (P : PGraph V) : P.mirror.verts = P.verts := rfl
@[simp] lemma mirror_adj (P : PGraph V) : P.mirror.adj = P.adj := rfl
@[simp] lemma mirror_rot (P : PGraph V) : P.mirror.rot = P.rotInv := rfl

end PGraph

end GNW
end Source_PlanarInsert

section Source_PlanarGlue
open Classical

namespace GNW

 

section UsesEdge

variable {V : Type*}

lemma usesEdge_comm {l : List V} {a b : V} : UsesEdge l a b ↔ UsesEdge l b a := by
  unfold UsesEdge; exact Or.comm

lemma UsesEdge.symm {l : List V} {a b : V} (h : UsesEdge l a b) : UsesEdge l b a :=
  usesEdge_comm.1 h

lemma UsesEdge.mono {l m : List V} {a b : V} (h : UsesEdge l a b) (hlm : l <:+: m) :
    UsesEdge m a b :=
  h.imp (fun h' => h'.trans hlm) (fun h' => h'.trans hlm)

lemma UsesEdge.append_right {l : List V} {a b : V} (h : UsesEdge l a b) (m : List V) :
    UsesEdge (l ++ m) a b :=
  h.mono (List.prefix_append l m).isInfix

lemma UsesEdge.append_left {l : List V} {a b : V} (h : UsesEdge l a b) (m : List V) :
    UsesEdge (m ++ l) a b :=
  h.mono (List.suffix_append m l).isInfix

lemma usesEdge_reverse {l : List V} {a b : V} : UsesEdge l.reverse a b ↔ UsesEdge l a b := by
  unfold UsesEdge
  have h1 : [a, b] <:+: l.reverse ↔ [b, a] <:+: l := by
    rw [show [a, b] = [b, a].reverse by simp, List.reverse_infix]
  have h2 : [b, a] <:+: l.reverse ↔ [a, b] <:+: l := by
    rw [show [b, a] = [a, b].reverse by simp, List.reverse_infix]
  rw [h1, h2, or_comm]

lemma UsesEdge.reverse {l : List V} {a b : V} (h : UsesEdge l a b) : UsesEdge l.reverse a b :=
  usesEdge_reverse.2 h

 
lemma usesEdge_append_of_getLast_head {l₁ l₂ : List V} {a b : V} (ha : l₁.getLast? = some a)
    (hb : l₂.head? = some b) : UsesEdge (l₁ ++ l₂) a b := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 ha
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hb
  left
  exact ⟨s, t, by simp⟩

lemma UsesEdge.mem_left {l : List V} {a b : V} (h : UsesEdge l a b) : a ∈ l := by
  rcases h with h | h
  · exact h.subset (by simp)
  · exact h.subset (by simp)

lemma UsesEdge.mem_right {l : List V} {a b : V} (h : UsesEdge l a b) : b ∈ l :=
  h.symm.mem_left

end UsesEdge

namespace PGraph

variable {V : Type*} (P : PGraph V)

 

lemma adjIn_symm {A : Set V} {a b : V} (h : P.adjIn A a b) : P.adjIn A b a :=
  ⟨P.adj_symm h.1, h.2.2, h.2.1⟩

lemma reachIn_refl (A : Set V) (u : V) : P.ReachIn A u u := Relation.ReflTransGen.refl

lemma reachIn_of_adjIn {A : Set V} {u v : V} (h : P.adjIn A u v) : P.ReachIn A u v :=
  Relation.ReflTransGen.single h

lemma reachIn_of_adj {A : Set V} {u v : V} (h : P.adj u v) (hu : u ∈ A) (hv : v ∈ A) :
    P.ReachIn A u v :=
  P.reachIn_of_adjIn ⟨h, hu, hv⟩

lemma reachIn_symm {A : Set V} {u v : V} (h : P.ReachIn A u v) : P.ReachIn A v u := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (P.adjIn_symm hbc) ih

lemma reachIn_comm {A : Set V} {u v : V} : P.ReachIn A u v ↔ P.ReachIn A v u :=
  ⟨P.reachIn_symm, P.reachIn_symm⟩

lemma reachIn_trans {A : Set V} {u v w : V} (h₁ : P.ReachIn A u v) (h₂ : P.ReachIn A v w) :
    P.ReachIn A u w :=
  Relation.ReflTransGen.trans h₁ h₂

 
lemma reachIn_mono {A B : Set V} (hAB : A ⊆ B) {u v : V} (h : P.ReachIn A u v) :
    P.ReachIn B u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1, hAB hbc.2.1, hAB hbc.2.2⟩

lemma reachIn_mem_left {A : Set V} {u v : V} (h : P.ReachIn A u v) (hne : u ≠ v) :
    u ∈ A ∧ u ∈ P.verts := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
  · exact absurd h hne
  · exact ⟨hc.2.1, P.adj_mem hc.1⟩

lemma reachIn_mem_right {A : Set V} {u v : V} (h : P.ReachIn A u v) (hne : u ≠ v) :
    v ∈ A ∧ v ∈ P.verts :=
  P.reachIn_mem_left (P.reachIn_symm h) (Ne.symm hne)

 
lemma reachIn_mem_of_mem {A : Set V} {u v : V} (h : P.ReachIn A u v) (hu : u ∈ A) : v ∈ A := by
  by_cases huv : u = v
  · exact huv ▸ hu
  · exact (P.reachIn_mem_right h huv).1

 
lemma reachIn_of_isChain {A : Set V} :
    ∀ (l : List V) (x : V), (x :: l).IsChain P.adj → (∀ z ∈ x :: l, z ∈ A) →
      ∀ y, (x :: l).getLast? = some y → P.ReachIn A x y
  | [], x, _, _, y, hy => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hy; exact Relation.ReflTransGen.refl
  | b :: t, x, hc, hA, y, hy => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hy
    have ih := reachIn_of_isChain t b hc.2 (fun z hz => hA z (List.mem_cons_of_mem _ hz)) y hy
    exact Relation.ReflTransGen.head ⟨hc.1, hA x (by simp), hA b (by simp)⟩ ih

 

section Paths

variable {P}

lemma IsPath.ne_nil {l : List V} (h : P.IsPath l) : l ≠ [] := h.1

lemma IsPath.isChain {l : List V} (h : P.IsPath l) : l.IsChain P.adj := h.2.1

lemma IsPath.nodup {l : List V} (h : P.IsPath l) : l.Nodup := h.2.2.1

lemma IsPath.mem_verts {l : List V} (h : P.IsPath l) {z : V} (hz : z ∈ l) : z ∈ P.verts :=
  h.2.2.2 z hz

lemma IsPath.toFinset_subset {l : List V} (h : P.IsPath l) : l.toFinset ⊆ P.verts :=
  fun _ hz => h.mem_verts (List.mem_toFinset.1 hz)

lemma IsPath.card_toFinset {l : List V} (h : P.IsPath l) : l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup h.nodup

 
lemma IsPath.adj_of_usesEdge {l : List V} (h : P.IsPath l) {a b : V} (hab : UsesEdge l a b) :
    P.adj a b := by
  rcases hab with hab | hab
  · exact List.isChain_pair.1 (h.isChain.subsegment hab)
  · exact P.adj_symm (List.isChain_pair.1 (h.isChain.subsegment hab))

 
lemma IsPath.subsegment {l l' : List V} (h : P.IsPath l) (h' : l' <:+: l) (hne : l' ≠ []) :
    P.IsPath l' :=
  ⟨hne, h.isChain.subsegment h', h.nodup.sublist h'.sublist, fun _ hx => h.mem_verts (h'.subset hx)⟩

lemma IsPath.take {l : List V} (h : P.IsPath l) {n : ℕ} (hn : 0 < n) : P.IsPath (l.take n) :=
  h.subsegment (List.take_prefix n l).isInfix (by
    rw [Ne, List.take_eq_nil_iff]; rintro (h0 | h0); · omega
    · exact h.ne_nil h0)

lemma IsPath.drop {l : List V} (h : P.IsPath l) {n : ℕ} (hn : n < l.length) :
    P.IsPath (l.drop n) :=
  h.subsegment (List.drop_suffix n l).isInfix (by
    rw [Ne, List.drop_eq_nil_iff]; omega)

lemma IsPath.reverse {l : List V} (h : P.IsPath l) : P.IsPath l.reverse :=
  ⟨by simpa using h.ne_nil, List.isChain_reverse.2 (h.isChain.imp fun _ _ hab => P.adj_symm hab),
    List.nodup_reverse.2 h.nodup, fun _ hx => h.mem_verts (List.mem_reverse.1 hx)⟩

lemma IsPathFT.isPath {l : List V} {x y : V} (h : P.IsPathFT l x y) : P.IsPath l := h.1

lemma IsPathFT.head? {l : List V} {x y : V} (h : P.IsPathFT l x y) : l.head? = some x := h.2.1

lemma IsPathFT.getLast? {l : List V} {x y : V} (h : P.IsPathFT l x y) : l.getLast? = some y :=
  h.2.2

lemma IsPathFT.mem_verts {l : List V} {x y : V} (h : P.IsPathFT l x y) {z : V} (hz : z ∈ l) :
    z ∈ P.verts :=
  h.1.mem_verts hz

lemma IsPathFT.first_mem {l : List V} {x y : V} (h : P.IsPathFT l x y) : x ∈ l :=
  List.mem_of_mem_head? (by rw [h.2.1]; rfl)

lemma IsPathFT.last_mem {l : List V} {x y : V} (h : P.IsPathFT l x y) : y ∈ l :=
  List.mem_of_getLast? h.2.2

lemma IsPathFT.first_mem_verts {l : List V} {x y : V} (h : P.IsPathFT l x y) : x ∈ P.verts :=
  h.mem_verts h.first_mem

lemma IsPathFT.last_mem_verts {l : List V} {x y : V} (h : P.IsPathFT l x y) : y ∈ P.verts :=
  h.mem_verts h.last_mem

lemma IsPathFT.reverse {l : List V} {x y : V} (h : P.IsPathFT l x y) : P.IsPathFT l.reverse y x :=
  ⟨h.1.reverse, by rw [List.head?_reverse, h.2.2], by rw [List.getLast?_reverse, h.2.1]⟩

lemma isPathFT_singleton {x : V} (hx : x ∈ P.verts) : P.IsPathFT [x] x x :=
  ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton _, List.nodup_singleton _,
    fun z hz => by rw [List.mem_singleton.1 hz]; exact hx⟩, rfl, rfl⟩

 
lemma IsPathFT.eq_singleton {l : List V} {x : V} (h : P.IsPathFT l x x) : l = [x] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  cases t with
  | nil => rfl
  | cons b t =>
    exfalso
    have hl := h.2.2
    rw [List.getLast?_cons_cons] at hl
    have hx : x ∈ b :: t := List.mem_of_getLast? hl
    exact (List.nodup_cons.1 h.1.nodup).1 hx

 
lemma IsPathFT.two_le_length {l : List V} {x y : V} (h : P.IsPathFT l x y) (hxy : x ≠ y) :
    2 ≤ l.length := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  cases t with
  | nil =>
    exfalso; have := h.2.2
    simp only [List.getLast?_singleton, Option.some.injEq] at this
    exact hxy this
  | cons b t => simp

lemma IsPathFT.ne_of_two_le_length {l : List V} {x y : V} (h : P.IsPathFT l x y)
    (hl : 2 ≤ l.length) : x ≠ y := by
  rintro rfl; rw [h.eq_singleton] at hl; simp at hl

 
lemma IsPathFT.cons {l : List V} {x y a : V} (h : P.IsPathFT l x y) (hax : P.adj a x)
    (ha : a ∉ l) : P.IsPathFT (a :: l) a y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  refine ⟨⟨List.cons_ne_nil _ _, List.isChain_cons_cons.2 ⟨hax, h.1.isChain⟩,
    List.nodup_cons.2 ⟨ha, h.1.nodup⟩, ?_⟩, rfl, ?_⟩
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact P.adj_mem hax
    · exact h.mem_verts hz
  · rw [List.getLast?_cons_cons]; exact h.2.2

 
lemma IsPathFT.concat {l : List V} {x y a : V} (h : P.IsPathFT l x y) (hya : P.adj y a)
    (ha : a ∉ l) : P.IsPathFT (l ++ [a]) x a := by
  have := (h.reverse.cons (P.adj_symm hya) (by simpa using ha)).reverse
  simpa using this

 
lemma IsPathFT.split {l₁ l₂ : List V} {a x y : V} (h : P.IsPathFT (l₁ ++ a :: l₂) x y) :
    P.IsPathFT (l₁ ++ [a]) x a ∧ P.IsPathFT (a :: l₂) a y := by
  have hpre : l₁ ++ [a] <:+: l₁ ++ a :: l₂ := by
    have : l₁ ++ a :: l₂ = (l₁ ++ [a]) ++ l₂ := by simp
    rw [this]; exact (List.prefix_append _ _).isInfix
  have hsuf : a :: l₂ <:+: l₁ ++ a :: l₂ := (List.suffix_append _ _).isInfix
  refine ⟨⟨h.1.subsegment hpre (by simp), ?_, by simp⟩, ⟨h.1.subsegment hsuf (by simp), rfl, ?_⟩⟩
  · rw [← h.2.1]; cases l₁ <;> simp
  · rw [← h.2.2, List.getLast?_append]
    cases hl : (a :: l₂).getLast? with
    | none => simp at hl
    | some c => rfl

 
lemma IsPathFT.exists_split {l : List V} {x y a : V} (h : P.IsPathFT l x y) (ha : a ∈ l) :
    ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ P.IsPathFT (l₁ ++ [a]) x a ∧ P.IsPathFT (a :: l₂) a y := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  exact ⟨l₁, l₂, rfl, h.split.1, h.split.2⟩

 
lemma IsPathFT.reachIn {l : List V} {x y : V} {A : Set V} (h : P.IsPathFT l x y)
    (hA : ∀ z ∈ l, z ∈ A) : P.ReachIn A x y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  exact P.reachIn_of_isChain t x h.1.isChain hA y h.2.2

end Paths

 
lemma isPathFT_append {l₁ l₂ : List V} {x v y : V} (h₁ : P.IsPathFT l₁ x v) (h₂ : P.IsPathFT l₂ v y)
    (hdisj : ∀ z, z ∈ l₁ → z ∈ l₂ → z = v) : P.IsPathFT (l₁ ++ l₂.tail) x y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h₂.2.1
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 h₁.2.2
  simp only [List.tail_cons]
  have hvt : v ∉ t := (List.nodup_cons.1 h₂.1.nodup).1
  refine ⟨⟨by simp, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact h₁.1.isChain.append_overlap h₂.1.isChain (List.cons_ne_nil _ _)
  · refine List.Nodup.append h₁.1.nodup (List.nodup_cons.1 h₂.1.nodup).2 ?_
    intro z hz1 hz2
    have := hdisj z hz1 (List.mem_cons_of_mem _ hz2)
    subst this; exact hvt hz2
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact h₁.mem_verts hz
    · exact h₂.mem_verts (List.mem_cons_of_mem _ hz)
  · rw [List.head?_append, h₁.2.1]; rfl
  · cases t with
    | nil =>
      have := h₂.2.2
      simp only [List.getLast?_singleton, Option.some.injEq] at this
      subst this; simp
    | cons b t =>
      have hy := h₂.2.2
      rw [List.getLast?_cons_cons] at hy
      rw [List.getLast?_append, hy]; rfl

 
theorem exists_isPathFT_of_reachIn {A : Set V} {u v : V} (h : P.ReachIn A u v)
    (hu : u ∈ P.verts) (huA : u ∈ A) : ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∈ A := by
  have hv : v ∈ P.verts ∧ v ∈ A := by
    by_cases huv : u = v
    · exact huv ▸ ⟨hu, huA⟩
    · obtain ⟨h1, h2⟩ := P.reachIn_mem_right h huv; exact ⟨h2, h1⟩
  clear hu huA
  unfold ReachIn at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[v], isPathFT_singleton hv.1, by simpa using hv.2⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hl, hlA⟩ := ih
    by_cases hal : a ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hal
      exact ⟨a :: l₂, hl.split.2, fun z hz => hlA z (List.mem_append_right _ hz)⟩
    · refine ⟨a :: l, hl.cons hac.1 hal, ?_⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hac.2.1
      · exact hlA z hz

 
theorem Connected.exists_isPathFT {P : PGraph V} (hc : P.Connected) {u v : V} (hu : u ∈ P.verts)
    (hv : v ∈ P.verts) : ∃ l, P.IsPathFT l u v := by
  obtain ⟨l, hl, -⟩ := P.exists_isPathFT_of_reachIn (hc u hu v hv) hu hu
  exact ⟨l, hl⟩

lemma reachIn_iff_exists_isPathFT {A : Set V} {u v : V} (hu : u ∈ P.verts) (huA : u ∈ A) :
    P.ReachIn A u v ↔ ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∈ A :=
  ⟨fun h => P.exists_isPathFT_of_reachIn h hu huA, fun ⟨_, hl, hA⟩ => hl.reachIn hA⟩

 

lemma mem_comp {S : Finset V} {u w : V} :
    w ∈ P.comp S u ↔ w ∈ P.verts \ S ∧ P.ReachIn ↑(P.verts \ S) u w := by
  unfold comp; rw [Finset.mem_filter]

lemma mem_att {S : Finset V} {u p : V} :
    p ∈ P.att S u ↔ p ∈ S ∧ ∃ w ∈ P.comp S u, P.adj w p := by
  unfold att; rw [Finset.mem_filter]

lemma comp_subset (S : Finset V) (u : V) : P.comp S u ⊆ P.verts \ S := Finset.filter_subset _ _

lemma att_subset (S : Finset V) (u : V) : P.att S u ⊆ S := Finset.filter_subset _ _

lemma not_mem_comp_of_mem {S : Finset V} {u w : V} (hw : w ∈ S) : w ∉ P.comp S u :=
  fun h => (Finset.mem_sdiff.1 (P.comp_subset S u h)).2 hw

lemma mem_verts_of_mem_comp {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : w ∈ P.verts :=
  (Finset.mem_sdiff.1 (P.comp_subset S u hw)).1

lemma not_mem_of_mem_comp {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : w ∉ S :=
  (Finset.mem_sdiff.1 (P.comp_subset S u hw)).2

lemma mem_comp_self {S : Finset V} {u : V} (hu : u ∈ P.verts \ S) : u ∈ P.comp S u :=
  P.mem_comp.2 ⟨hu, Relation.ReflTransGen.refl⟩

 
lemma comp_eq_empty {S : Finset V} {u : V} (hu : u ∉ P.verts \ S) : P.comp S u = ∅ := by
  ext w
  simp only [Finset.notMem_empty, iff_false]
  intro hw
  rw [mem_comp] at hw
  have hne : u ≠ w := fun h => hu (h ▸ hw.1)
  exact hu (P.reachIn_mem_left hw.2 hne).1

lemma att_eq_empty {S : Finset V} {u : V} (hu : u ∉ P.verts \ S) : P.att S u = ∅ := by
  ext p; simp [mem_att, P.comp_eq_empty hu]

lemma comp_nonempty_iff {S : Finset V} {u : V} : (P.comp S u).Nonempty ↔ u ∈ P.verts \ S :=
  ⟨fun ⟨_, hw⟩ => by_contra fun hu => by simp [P.comp_eq_empty hu] at hw,
    fun hu => ⟨u, P.mem_comp_self hu⟩⟩

lemma mem_of_mem_comp {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : u ∈ P.verts \ S :=
  P.comp_nonempty_iff.1 ⟨w, hw⟩

lemma comp_eq_of_mem {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) :
    P.comp S w = P.comp S u := by
  rw [mem_comp] at hw
  ext z; simp only [mem_comp]
  constructor
  · rintro ⟨hz, h⟩; exact ⟨hz, P.reachIn_trans hw.2 h⟩
  · rintro ⟨hz, h⟩; exact ⟨hz, P.reachIn_trans (P.reachIn_symm hw.2) h⟩

lemma att_eq_of_mem {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : P.att S w = P.att S u := by
  unfold att; rw [P.comp_eq_of_mem hw]

lemma mem_comp_symm {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : u ∈ P.comp S w := by
  rw [P.comp_eq_of_mem hw]; exact P.mem_comp_self (P.mem_of_mem_comp hw)

 
lemma comp_eq_or_disjoint (S : Finset V) (u w : V) :
    P.comp S u = P.comp S w ∨ Disjoint (P.comp S u) (P.comp S w) := by
  by_cases h : ∃ z, z ∈ P.comp S u ∧ z ∈ P.comp S w
  · obtain ⟨z, hzu, hzw⟩ := h
    left; rw [← P.comp_eq_of_mem hzu, P.comp_eq_of_mem hzw]
  · right; rw [Finset.disjoint_left]; intro z hzu hzw; exact h ⟨z, hzu, hzw⟩

 
lemma mem_comp_of_adj {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u) (hadj : P.adj w z)
    (hz : z ∉ S) : z ∈ P.comp S u := by
  rw [mem_comp] at hw ⊢
  have hz' : z ∈ P.verts \ S := Finset.mem_sdiff.2 ⟨P.adj_mem' hadj, hz⟩
  exact ⟨hz', hw.2.tail ⟨hadj, hw.1, hz'⟩⟩

 
lemma mem_att_of_adj {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u) (hadj : P.adj w z)
    (hz : z ∈ S) : z ∈ P.att S u :=
  P.mem_att.2 ⟨hz, w, hw, hadj⟩

lemma mem_comp_or_att_of_adj {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u)
    (hadj : P.adj w z) : z ∈ P.comp S u ∨ z ∈ P.att S u := by
  by_cases hz : z ∈ S
  · exact Or.inr (P.mem_att_of_adj hw hadj hz)
  · exact Or.inl (P.mem_comp_of_adj hw hadj hz)

 
lemma reachIn_comp {S : Finset V} {u w : V} (h : P.ReachIn ↑(P.verts \ S) u w) :
    P.ReachIn ↑(P.comp S u) u w := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    have hb : b ∈ P.comp S u := P.mem_comp.2 ⟨hbc.2.1, hab⟩
    have hc : c ∈ P.comp S u := P.mem_comp.2 ⟨hbc.2.2, hab.tail hbc⟩
    exact ih.tail ⟨hbc.1, hb, hc⟩

 
lemma reachIn_of_mem_comp {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u)
    (hz : z ∈ P.comp S u) : P.ReachIn ↑(P.comp S u) w z := by
  rw [← P.comp_eq_of_mem hw] at hz ⊢
  exact P.reachIn_comp (P.mem_comp.1 hz).2

 
lemma mem_comp_of_reachIn_compl_att {S : Finset V} {u z : V} (hu : u ∈ P.verts \ S)
    (h : P.ReachIn ↑(P.verts \ P.att S u) u z) : z ∈ P.comp S u := by
  unfold ReachIn at h
  induction h with
  | refl => exact P.mem_comp_self hu
  | @tail b c _ hbc ih =>
    have hc : c ∉ P.att S u := (Finset.mem_sdiff.1 hbc.2.2).2
    rcases P.mem_comp_or_att_of_adj ih hbc.1 with h | h
    · exact h
    · exact absurd h hc

 
lemma mem_comp_of_reachIn_compl_att' {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u)
    (h : P.ReachIn ↑(P.verts \ P.att S u) w z) : z ∈ P.comp S u := by
  rw [← P.att_eq_of_mem hw] at h
  rw [← P.comp_eq_of_mem hw]
  exact P.mem_comp_of_reachIn_compl_att (P.comp_subset S u hw) h

 

 
lemma comp_subset_comp {S T : Finset V} (hST : S ⊆ T) (u : V) : P.comp T u ⊆ P.comp S u := by
  intro w hw
  rw [mem_comp] at hw ⊢
  have hsub : P.verts \ T ⊆ P.verts \ S := Finset.sdiff_subset_sdiff (subset_refl _) hST
  exact ⟨hsub hw.1, P.reachIn_mono (Finset.coe_subset.2 hsub) hw.2⟩

 
lemma att_subset_of_subset {S T : Finset V} (hST : S ⊆ T) (u : V) :
    P.att T u ⊆ P.att S u ∪ (T ∩ P.comp S u) := by
  intro p hp
  obtain ⟨hpT, w, hw, hwp⟩ := P.mem_att.1 hp
  have hwS := P.comp_subset_comp hST u hw
  by_cases hpS : p ∈ S
  · exact Finset.mem_union_left _ (P.mem_att_of_adj hwS hwp hpS)
  · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hpT, P.mem_comp_of_adj hwS hwp hpS⟩)

 
lemma comp_att_eq_of_disjoint {S T : Finset V} (hST : S ⊆ T) {u : V}
    (hdisj : ∀ z ∈ T, z ∉ P.comp S u) :
    P.comp T u = P.comp S u ∧ P.att T u = P.att S u := by
  have hcomp : P.comp T u = P.comp S u := by
    refine Finset.Subset.antisymm (P.comp_subset_comp hST u) ?_
    intro w hw
    have hsub : (↑(P.comp S u) : Set V) ⊆ ↑(P.verts \ T) := by
      intro z hz
      exact Finset.mem_sdiff.2 ⟨P.mem_verts_of_mem_comp hz, fun h => hdisj z h hz⟩
    exact P.mem_comp.2 ⟨hsub hw, P.reachIn_mono hsub (P.reachIn_comp (P.mem_comp.1 hw).2)⟩
  refine ⟨hcomp, ?_⟩
  ext p
  rw [mem_att, mem_att, hcomp]
  constructor
  · rintro ⟨hpT, w, hw, hwp⟩
    refine ⟨?_, w, hw, hwp⟩
    by_contra hpS
    exact hdisj p hpT (P.mem_comp_of_adj hw hwp hpS)
  · rintro ⟨hpS, h⟩; exact ⟨hST hpS, h⟩

 

lemma controls_iff {S : Finset V} {X : Set V} :
    P.Controls S X ↔ ∀ x ∈ X, x ∈ P.verts \ S → (P.att S x).card ≤ 2 := by
  constructor
  · intro h x hx hxS
    exact h x hxS ⟨x, P.mem_comp_self hxS, hx⟩
  · rintro h u - ⟨w, hw, hwX⟩
    rw [← P.att_eq_of_mem hw]
    exact h w hwX (P.comp_subset S u hw)

 
lemma Controls.mono {P : PGraph V} {S : Finset V} {X Y : Set V} (h : P.Controls S X)
    (hYX : Y ⊆ X) : P.Controls S Y :=
  fun u hu ⟨w, hw, hwY⟩ => h u hu ⟨w, hw, hYX hwY⟩

lemma controls_union {S : Finset V} {X Y : Set V} :
    P.Controls S (X ∪ Y) ↔ P.Controls S X ∧ P.Controls S Y := by
  refine ⟨fun h => ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩, ?_⟩
  rintro ⟨hX, hY⟩ u hu ⟨w, hw, hwXY⟩
  rcases hwXY with hwX | hwY
  · exact hX u hu ⟨w, hw, hwX⟩
  · exact hY u hu ⟨w, hw, hwY⟩

lemma controls_empty (S : Finset V) : P.Controls S ∅ := fun _ _ ⟨_, _, h⟩ => by simp at h

 
lemma controls_of_disjoint {S : Finset V} {X : Set V} (hX : ∀ x ∈ X, x ∉ P.verts \ S) :
    P.Controls S X :=
  fun u _ ⟨w, hw, hwX⟩ => absurd (P.comp_subset S u hw) (hX w hwX)

lemma controls_of_subset {S : Finset V} {X : Set V} (hX : X ⊆ ↑S) : P.Controls S X :=
  P.controls_of_disjoint fun x hx hxS => (Finset.mem_sdiff.1 hxS).2 (hX hx)

lemma controls_inter_iff {S : Finset V} {X : Set V} :
    P.Controls S X ↔ P.Controls S (X ∩ ↑(P.verts \ S)) := by
  constructor
  · intro h; exact h.mono Set.inter_subset_left
  · intro h u hu ⟨w, hw, hwX⟩
    exact h u hu ⟨w, hw, hwX, P.comp_subset S u hw⟩

 
lemma isTutte_of_controls {S : Finset V} {X : Set V} (h : P.Controls S X)
    (hX : ↑(P.verts \ S) ⊆ X) : P.IsTutte S :=
  fun u hu => le_trans (h u hu ⟨u, P.mem_comp_self hu, hX hu⟩) (by norm_num)

 
lemma isTutte_iff_forall_comp {S : Finset V} :
    P.IsTutte S ↔ ∀ u ∈ P.verts \ S, ∀ w ∈ P.comp S u, (P.att S w).card ≤ 3 := by
  constructor
  · intro h u hu w hw; rw [P.att_eq_of_mem hw]; exact h u hu
  · intro h u hu; exact h u hu u (P.mem_comp_self hu)

 

lemma reachIn_of_restrict (D : P.SubData) {A : Set V} {u v : V}
    (h : (P.restrict D).ReachIn A u v) : P.ReachIn A u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨D.K_adj hbc.1, hbc.2.1, hbc.2.2⟩

 
lemma restrict_isPath_iff (D : P.SubData) {l : List V} :
    (P.restrict D).IsPath l ↔ P.IsPath l ∧ (∀ x ∈ l, x ∈ D.W) ∧ ∀ a b, [a, b] <:+: l → D.K a b := by
  constructor
  · rintro ⟨hne, hc, hnd, hW⟩
    exact ⟨⟨hne, hc.imp fun _ _ h => D.K_adj h, hnd, fun x hx => D.W_sub (hW x hx)⟩, hW,
      fun a b hab => List.isChain_pair.1 (hc.subsegment hab)⟩
  · rintro ⟨⟨hne, -, hnd, -⟩, hW, hK⟩
    exact ⟨hne, (List.isChain_isInfix l).imp fun a b h => hK a b h, hnd, hW⟩

lemma IsPath.of_restrict {P : PGraph V} {D : P.SubData} {l : List V}
    (h : (P.restrict D).IsPath l) : P.IsPath l :=
  ((P.restrict_isPath_iff D).1 h).1

lemma IsPathFT.of_restrict {P : PGraph V} {D : P.SubData} {l : List V} {x y : V}
    (h : (P.restrict D).IsPathFT l x y) : P.IsPathFT l x y :=
  ⟨IsPath.of_restrict h.1, h.2.1, h.2.2⟩

@[simp] lemma deleteVerts_verts (Z : Finset V) : (P.deleteVerts Z).verts = P.verts \ Z := rfl

lemma deleteVerts_adj (Z : Finset V) {a b : V} :
    (P.deleteVerts Z).adj a b ↔ P.adj a b ∧ a ∉ Z ∧ b ∉ Z := Iff.rfl

lemma deleteVerts_adjIn (Z : Finset V) (A : Set V) {a b : V} :
    (P.deleteVerts Z).adjIn A a b ↔ P.adjIn (A \ ↑Z) a b := by
  unfold adjIn
  rw [deleteVerts_adj]
  simp only [Set.mem_sdiff, Finset.mem_coe]
  tauto

lemma deleteVerts_reachIn (Z : Finset V) (A : Set V) :
    (P.deleteVerts Z).ReachIn A = P.ReachIn (A \ ↑Z) := by
  unfold ReachIn
  congr 1
  ext a b
  exact P.deleteVerts_adjIn Z A

 
lemma deleteVerts_connected_iff (Z : Finset V) :
    (P.deleteVerts Z).Connected ↔
      ∀ u ∈ P.verts \ Z, ∀ v ∈ P.verts \ Z, P.ReachIn ↑(P.verts \ Z) u v := by
  unfold Connected
  rw [deleteVerts_verts, deleteVerts_reachIn]
  have : (↑(P.verts \ Z) : Set V) \ ↑Z = ↑(P.verts \ Z) := by
    ext x; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff]; tauto
  rw [this]

 
lemma deleteVerts_isPath_iff (Z : Finset V) {l : List V} :
    (P.deleteVerts Z).IsPath l ↔ P.IsPath l ∧ ∀ x ∈ l, x ∉ Z := by
  unfold deleteVerts
  rw [restrict_isPath_iff]
  constructor
  · rintro ⟨hp, hW, -⟩
    exact ⟨hp, fun x hx => (Finset.mem_sdiff.1 (hW x hx)).2⟩
  · rintro ⟨hp, hZ⟩
    refine ⟨hp, fun x hx => Finset.mem_sdiff.2 ⟨hp.mem_verts hx, hZ x hx⟩, ?_⟩
    intro a b hab
    exact ⟨List.isChain_pair.1 (hp.isChain.subsegment hab), hZ a (hab.subset (by simp)),
      hZ b (hab.subset (by simp))⟩

lemma deleteVerts_isPathFT_iff (Z : Finset V) {l : List V} {x y : V} :
    (P.deleteVerts Z).IsPathFT l x y ↔ P.IsPathFT l x y ∧ ∀ z ∈ l, z ∉ Z := by
  unfold IsPathFT
  rw [deleteVerts_isPath_iff]
  tauto

 
lemma deleteEdge_isPath_iff (a b : V) {l : List V} :
    (P.deleteEdge a b).IsPath l ↔ P.IsPath l ∧ ¬ UsesEdge l a b := by
  unfold deleteEdge
  rw [restrict_isPath_iff]
  constructor
  · rintro ⟨hp, -, hK⟩
    refine ⟨hp, ?_⟩
    rintro (h | h)
    · exact (hK a b h).2 (Or.inl ⟨rfl, rfl⟩)
    · exact (hK b a h).2 (Or.inr ⟨rfl, rfl⟩)
  · rintro ⟨hp, hU⟩
    refine ⟨hp, fun x hx => hp.mem_verts hx, ?_⟩
    intro x y hxy
    refine ⟨List.isChain_pair.1 (hp.isChain.subsegment hxy), ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hU (Or.inl hxy)
    · exact hU (Or.inr hxy)

lemma deleteEdge_isPathFT_iff (a b : V) {l : List V} {x y : V} :
    (P.deleteEdge a b).IsPathFT l x y ↔ P.IsPathFT l x y ∧ ¬ UsesEdge l a b := by
  unfold IsPathFT
  rw [deleteEdge_isPath_iff]
  tauto

 

 

theorem comp_att_restrict (D : P.SubData) (X : Finset V) (hX : X ⊆ D.W)
    (hbd : ∀ {a b}, P.adj a b → a ∈ D.W → a ∉ X → D.K a b)
    {S : Finset V} (hXS : X ⊆ S) {u : V} (hu : u ∈ D.W \ S) :
    P.comp S u = (P.restrict D).comp (S ∩ D.W) u ∧ P.att S u = (P.restrict D).att (S ∩ D.W) u := by
  have hQv : (P.restrict D).verts \ (S ∩ D.W) = D.W \ S := by
    ext x; simp only [restrict_verts, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have fwd : ∀ w, P.ReachIn ↑(P.verts \ S) u w →
      w ∈ D.W ∧ (P.restrict D).ReachIn ↑(D.W \ S) u w := by
    intro w h
    unfold ReachIn at h
    induction h with
    | refl => exact ⟨(Finset.mem_sdiff.1 hu).1, Relation.ReflTransGen.refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, ih⟩ := ih
      have hbS : b ∉ S := (Finset.mem_sdiff.1 hbc.2.1).2
      have hcS : c ∉ S := (Finset.mem_sdiff.1 hbc.2.2).2
      have hK : D.K b c := hbd hbc.1 hb (fun h => hbS (hXS h))
      have hc : c ∈ D.W := D.K_mem (D.K_symm hK)
      exact ⟨hc, Relation.ReflTransGen.tail ih
        ⟨hK, Finset.mem_sdiff.2 ⟨hb, hbS⟩, Finset.mem_sdiff.2 ⟨hc, hcS⟩⟩⟩
  have bwd : ∀ w, (P.restrict D).ReachIn ↑(D.W \ S) u w → P.ReachIn ↑(P.verts \ S) u w := by
    intro w h
    have hsub : (↑(D.W \ S) : Set V) ⊆ ↑(P.verts \ S) :=
      Finset.coe_subset.2 (Finset.sdiff_subset_sdiff D.W_sub (subset_refl _))
    exact P.reachIn_mono hsub (P.reachIn_of_restrict D h)
  have hcomp : P.comp S u = (P.restrict D).comp (S ∩ D.W) u := by
    ext w
    rw [mem_comp, mem_comp, hQv]
    constructor
    · rintro ⟨hw, h⟩
      obtain ⟨hwW, h'⟩ := fwd w h
      exact ⟨Finset.mem_sdiff.2 ⟨hwW, (Finset.mem_sdiff.1 hw).2⟩, h'⟩
    · rintro ⟨hw, h⟩
      exact ⟨Finset.mem_sdiff.2 ⟨D.W_sub (Finset.mem_sdiff.1 hw).1, (Finset.mem_sdiff.1 hw).2⟩,
        bwd w h⟩
  refine ⟨hcomp, ?_⟩
  ext p
  rw [mem_att, mem_att, ← hcomp]
  simp only [restrict_adj, Finset.mem_inter]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    have hwW : w ∈ D.W := (fwd w (P.mem_comp.1 hw).2).1
    have hwS : w ∉ S := P.not_mem_of_mem_comp hw
    have hK := hbd hwp hwW (fun h => hwS (hXS h))
    exact ⟨⟨hpS, D.K_mem (D.K_symm hK)⟩, w, hw, hK⟩
  · rintro ⟨⟨hpS, -⟩, w, hw, hK⟩
    exact ⟨hpS, w, hw, D.K_adj hK⟩

 

 
def KConnected (k : ℕ) : Prop :=
  k < P.verts.card ∧ ∀ Z : Finset V, Z.card < k → (P.deleteVerts Z).Connected

 
theorem tutte_four_connected_all (h4 : P.KConnected 4) {S : Finset V} (hS : S ⊆ P.verts)
    (hcard : 4 ≤ S.card) (hT : P.IsTutte S) : S = P.verts := by
  refine Finset.Subset.antisymm hS ?_
  intro u hu
  by_contra huS
  have hu' : u ∈ P.verts \ S := Finset.mem_sdiff.2 ⟨hu, huS⟩
  have hA : (P.att S u).card ≤ 3 := hT u hu'
  obtain ⟨s, hsS, hsA⟩ : ∃ s ∈ S, s ∉ P.att S u := by
    have : ¬ S ⊆ P.att S u := fun hsub => by
      have := Finset.card_le_card hsub
      omega
    exact Finset.not_subset.1 this
  have hconn := (P.deleteVerts_connected_iff _).1 (h4.2 (P.att S u) (by omega))
  have huA : u ∈ P.verts \ P.att S u :=
    Finset.mem_sdiff.2 ⟨hu, fun h => huS (P.att_subset S u h)⟩
  have hsA' : s ∈ P.verts \ P.att S u := Finset.mem_sdiff.2 ⟨hS hsS, hsA⟩
  have hs : s ∈ P.comp S u := P.mem_comp_of_reachIn_compl_att hu' (hconn u huA s hsA')
  exact P.not_mem_of_mem_comp hs hsS

end PGraph

end GNW
end Source_PlanarGlue
