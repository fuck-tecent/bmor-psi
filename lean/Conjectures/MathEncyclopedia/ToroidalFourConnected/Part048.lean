import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part032
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part037
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part044
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part045
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscExtendLocalChain
open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

 

 
def lcQs (k1 k2 : ℕ) : List V := (E.Q.drop k1).take (k2 + 1 - k1)

lemma lcc_length {k1 k2 : ℕ} (hk : k2 < E.Q.length) : (E.lcQs k1 k2).length = k2 + 1 - k1 := by
  simp only [lcQs, List.length_take, List.length_drop]
  omega

lemma lcc_getElem {k1 k2 i : ℕ} (h : i < (E.lcQs k1 k2).length) :
    (E.lcQs k1 k2)[i] = E.qi (k1 + i) := by
  have h' : k1 + i < E.Q.length := by
    simp only [lcQs, List.length_take, List.length_drop] at h
    omega
  simp only [lcQs, List.getElem_take, List.getElem_drop]
  exact (E.qi_eq_getElem h').symm

lemma lcc_infix (k1 k2 : ℕ) : E.lcQs k1 k2 <:+: E.Q :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

lemma lcc_mem_Q {k1 k2 : ℕ} {x : V} (hx : x ∈ E.lcQs k1 k2) : x ∈ E.Q :=
  (E.lcc_infix k1 k2).subset hx

lemma lcQs_empty {k1 k2 : ℕ} (h : k2 < k1) : E.lcQs k1 k2 = [] := by
  unfold lcQs
  rw [show k2 + 1 - k1 = 0 by omega, List.take_zero]

lemma lcQs_cons {k1 k2 : ℕ} (h : k1 ≤ k2) (hk : k2 < E.Q.length) :
    E.lcQs k1 k2 = E.qi k1 :: E.lcQs (k1 + 1) k2 := by
  have hk1 : k1 < E.Q.length := by omega
  unfold lcQs
  rw [List.drop_eq_getElem_cons hk1, show k2 + 1 - k1 = (k2 + 1 - (k1 + 1)) + 1 by omega,
    List.take_succ_cons, E.qi_eq_getElem hk1]

lemma lcQs_concat {k1 k2 : ℕ} (h : k1 ≤ k2 + 1) (hk : k2 + 1 < E.Q.length) :
    E.lcQs k1 (k2 + 1) = E.lcQs k1 k2 ++ [E.qi (k2 + 1)] := by
  unfold lcQs
  rw [show k2 + 1 + 1 - k1 = (k2 + 1 - k1) + 1 by omega, List.take_add_one, List.getElem?_drop,
    show k1 + (k2 + 1 - k1) = k2 + 1 by omega, List.getElem?_eq_getElem hk, Option.toList_some,
    E.qi_eq_getElem hk]

lemma lcc_self {k : ℕ} (hk : k < E.Q.length) : E.lcQs k k = [E.qi k] := by
  rw [E.lcQs_cons le_rfl hk, E.lcQs_empty (show k < k + 1 by omega)]

lemma lcc_last {k1 k2 : ℕ} (h : k1 ≤ k2) (hk : k2 < E.Q.length) :
    ∃ L, E.lcQs k1 k2 = L ++ [E.qi k2] := by
  rcases k2 with _ | k2
  · obtain rfl : k1 = 0 := by omega
    exact ⟨[], by simp [E.lcc_self hk]⟩
  · exact ⟨E.lcQs k1 k2, E.lcQs_concat h hk⟩

lemma mem_lcQs {k1 k2 : ℕ} (hk : k2 < E.Q.length) {x : V} :
    x ∈ E.lcQs k1 k2 ↔ ∃ j, k1 ≤ j ∧ j ≤ k2 ∧ E.qi j = x := by
  have hlen := E.lcc_length (k1 := k1) hk
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨k1 + i, by omega, by omega, (E.lcc_getElem hi).symm⟩
  · rintro ⟨j, h1, h2, rfl⟩
    have hj : j - k1 < (E.lcQs k1 k2).length := by omega
    refine ⟨j - k1, hj, ?_⟩
    rw [E.lcc_getElem, show k1 + (j - k1) = j by omega]

lemma lcQs_isPathFT {k1 k2 : ℕ} (h : k1 ≤ k2) (hk : k2 < E.Q.length) :
    E.D.Γ.IsPathFT (E.lcQs k1 k2) (E.qi k1) (E.qi k2) := by
  have hlen := E.lcc_length (k1 := k1) hk
  have h0 : 0 < (E.lcQs k1 k2).length := by omega
  have h1 : (E.lcQs k1 k2).length - 1 < (E.lcQs k1 k2).length := by omega
  refine ⟨E.hQ.1.subsegment (E.lcc_infix k1 k2) (List.ne_nil_of_length_pos h0), ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, E.lcc_getElem, Nat.add_zero]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem h1, E.lcc_getElem,
      show k1 + ((E.lcQs k1 k2).length - 1) = k2 by omega]

 
lemma lcQs_pair {k1 k2 j : ℕ} (h1 : k1 ≤ j) (h2 : j < k2) (hk : k2 < E.Q.length) :
    [E.qi j, E.qi (j + 1)] <:+: E.lcQs k1 k2 := by
  have hlen := E.lcc_length (k1 := k1) hk
  have h := ELoc.pair_infix_getElem (E.lcQs k1 k2) (j - k1) (by omega)
  rwa [E.lcc_getElem, E.lcc_getElem, show k1 + (j - k1) = j by omega,
    show k1 + (j - k1 + 1) = j + 1 by omega] at h

 



 
def lcStart (l0 : List V) (σ' : ℕ) : List V :=
  l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse

 
def lcEnd (l0 : List V) (σ : ℕ) : List V := l0.reverse ++ E.lcQs 0 σ

variable {l0 : List V} {r : V}

lemma mem_lcStart {σ' : ℕ} {x : V} :
    x ∈ E.lcStart l0 σ' ↔ x ∈ l0 ∨ ∃ j, σ' ≤ j ∧ j < E.Q.length ∧ E.qi j = x := by
  have h2 := E.two_le_length
  rw [lcStart, List.mem_append, List.mem_reverse, List.mem_reverse,
    E.mem_lcQs (show E.Q.length - 1 < E.Q.length by omega)]
  constructor
  · rintro (h | ⟨j, h1, h2', h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, by omega, h3⟩
  · rintro (h | ⟨j, h1, h2', h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, by omega, h3⟩

lemma mem_lcEnd {σ : ℕ} (hσ : σ < E.Q.length) {x : V} :
    x ∈ E.lcEnd l0 σ ↔ x ∈ l0 ∨ ∃ j, j ≤ σ ∧ E.qi j = x := by
  rw [lcEnd, List.mem_append, List.mem_reverse, E.mem_lcQs hσ]
  constructor
  · rintro (h | ⟨j, -, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h2, h3⟩
  · rintro (h | ⟨j, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, Nat.zero_le _, h2, h3⟩

 
lemma lcc_l0_not_Q (hrQ : r ∉ E.Q) (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {x : V} (hx : x ∈ l0) :
    x ∉ E.Q := by
  by_cases hxr : x = r
  · rw [hxr]; exact hrQ
  · exact hl0Q x hx hxr

lemma lcStart_isPathFT (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ' : ℕ} (hσ' : σ' < E.Q.length) :
    E.D.Γ.IsPathFT (E.lcStart l0 σ') r (E.qi σ') := by
  have h2 := E.two_le_length
  have hL := (E.lcQs_isPathFT (show σ' ≤ E.Q.length - 1 by omega)
    (show E.Q.length - 1 < E.Q.length by omega)).reverse
  have hω : E.D.ω ∉ (E.lcQs σ' (E.Q.length - 1)).reverse := fun h =>
    E.hQω (E.lcc_mem_Q (List.mem_reverse.1 h))
  have hadj : E.D.Γ.adj E.D.ω (E.qi (E.Q.length - 1)) := by
    rw [E.qi_last]; exact E.D.t_adj _
  refine PGraph.isPathFT_append _ hl0.reverse (hL.cons hadj hω) (fun z hz1 hz2 => ?_)
  rcases List.mem_cons.1 hz2 with rfl | hz2
  · rfl
  · exact absurd (E.lcc_mem_Q (List.mem_reverse.1 hz2))
      (E.lcc_l0_not_Q hrQ hl0Q (List.mem_reverse.1 hz1))

lemma lcEnd_isPathFT (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ : ℕ} (hσ : σ < E.Q.length) :
    E.D.Γ.IsPathFT (E.lcEnd l0 σ) r (E.qi σ) := by
  have hL := E.lcQs_isPathFT (Nat.zero_le σ) hσ
  have hω : E.D.ω ∉ E.lcQs 0 σ := fun h => E.hQω (E.lcc_mem_Q h)
  have hadj : E.D.Γ.adj E.D.ω (E.qi 0) := by
    rw [E.qi_zero]; exact E.D.t_adj _
  refine PGraph.isPathFT_append _ hl0.reverse (hL.cons hadj hω) (fun z hz1 hz2 => ?_)
  rcases List.mem_cons.1 hz2 with rfl | hz2
  · rfl
  · exact absurd (E.lcc_mem_Q hz2) (E.lcc_l0_not_Q hrQ hl0Q (List.mem_reverse.1 hz1))

 
lemma lcStart_pair (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) {σ' : ℕ} (hσ' : σ' < E.Q.length) :
    [E.nxt σ', E.qi σ'] <:+: E.lcStart l0 σ' := by
  unfold nxt lcStart
  split_ifs with h
  · have hp := E.lcQs_pair (k1 := σ') (le_refl σ') (show σ' < E.Q.length - 1 by omega)
      (show E.Q.length - 1 < E.Q.length by omega)
    have hp' := hp.reverse
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hp'
    exact hp'.trans (List.suffix_append _ _).isInfix
  · have hσ : σ' = E.Q.length - 1 := by omega
    rw [hσ, E.lcc_self (show E.Q.length - 1 < E.Q.length by omega), List.reverse_singleton]
    exact ELoc.pair_infix_append (by rw [List.getLast?_reverse]; exact hl0.head?) rfl

 
lemma lcEnd_rev (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) {σ : ℕ} (hσ : σ < E.Q.length) :
    ∃ d, (E.lcEnd l0 σ).reverse = E.qi σ :: E.prev σ :: d := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl0.head?
  unfold lcEnd prev
  rcases σ with _ | σ
  · refine ⟨t, ?_⟩
    rw [E.lcc_self hσ]
    simp
  · obtain ⟨L, hL⟩ := E.lcc_last (Nat.zero_le σ) (show σ < E.Q.length by omega)
    refine ⟨L.reverse ++ E.D.ω :: t, ?_⟩
    rw [E.lcQs_concat (Nat.zero_le _) hσ, hL]
    simp

 
lemma lcStart_not_usesEdge (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q) (hrω : r ≠ E.D.ω)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ' : ℕ} (hσ' : σ' < E.Q.length) :
    ¬ UsesEdge (E.lcStart l0 σ') (E.qi 0) E.D.ω := by
  have h2 := E.two_le_length
  have hnd : (l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse).Nodup :=
    (E.lcStart_isPathFT hl0 hrQ hl0Q hσ').1.nodup
  have hlast : (E.lcQs σ' (E.Q.length - 1)).reverse.head? = some (E.qi (E.Q.length - 1)) := by
    rw [List.head?_reverse]
    exact (E.lcQs_isPathFT (show σ' ≤ E.Q.length - 1 by omega)
      (show E.Q.length - 1 < E.Q.length by omega)).getLast?
  have hωq : [E.D.ω, E.qi (E.Q.length - 1)] <:+:
      l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse :=
    ELoc.pair_infix_append (by rw [List.getLast?_reverse]; exact hl0.head?) hlast
  have hbQ : ∀ x ∈ l0, x ∉ E.Q := fun x hx => E.lcc_l0_not_Q hrQ hl0Q hx
  show ¬ UsesEdge (l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse) (E.qi 0) E.D.ω
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl0.head?
  cases t with
  | nil =>
    have h := hl0.getLast?
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact absurd h.symm hrω
  | cons b t =>
    have hbω : [b, E.D.ω] <:+:
        (E.D.ω :: b :: t).reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse :=
      ⟨t.reverse, (E.lcQs σ' (E.Q.length - 1)).reverse, by simp⟩
    rintro (h | h)
    · apply hbQ b (by simp)
      rw [ELoc.pair_unique_left hnd hbω h]
      exact E.qi_mem (by omega)
    · have := E.qi_inj (by omega) (by omega) (ELoc.pair_unique_right hnd h hωq)
      omega

 
lemma lcEnd_not_usesEdge (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q) (hrω : r ≠ E.D.ω)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ : ℕ} (hσ : σ < E.Q.length) :
    ¬ UsesEdge (E.lcEnd l0 σ) E.D.ω (E.qi (E.Q.length - 1)) := by
  have h2 := E.two_le_length
  have hnd : (l0.reverse ++ E.lcQs 0 σ).Nodup := (E.lcEnd_isPathFT hl0 hrQ hl0Q hσ).1.nodup
  have hωq : [E.D.ω, E.qi 0] <:+: l0.reverse ++ E.lcQs 0 σ :=
    ELoc.pair_infix_append (by rw [List.getLast?_reverse]; exact hl0.head?)
      (E.lcQs_isPathFT (Nat.zero_le σ) hσ).head?
  have hbQ : ∀ x ∈ l0, x ∉ E.Q := fun x hx => E.lcc_l0_not_Q hrQ hl0Q hx
  show ¬ UsesEdge (l0.reverse ++ E.lcQs 0 σ) E.D.ω (E.qi (E.Q.length - 1))
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl0.head?
  cases t with
  | nil =>
    have h := hl0.getLast?
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact absurd h.symm hrω
  | cons b t =>
    have hbω : [b, E.D.ω] <:+: (E.D.ω :: b :: t).reverse ++ E.lcQs 0 σ :=
      ⟨t.reverse, E.lcQs 0 σ, by simp⟩
    rintro (h | h)
    · have := E.qi_inj (by omega) (by omega) (ELoc.pair_unique_right hnd hωq h)
      omega
    · apply hbQ b (by simp)
      rw [ELoc.pair_unique_left hnd hbω h]
      exact E.qi_mem (by omega)

end ExtData

end GNW
end Source_DiscExtendLocalChain

section Source_EmbeddingBridge
namespace GNW

open SimpleGraph

universe u

 
theorem isToroidal_of_hasTorusDrawing {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : HasTorusDrawing G) : G.IsToroidal := by
  obtain ⟨Dr⟩ := h
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Bridge.isToroidal_of_subsingleton G
  · exact Bridge.isToroidal_of_drawing Dr

 
def TorusDrawingBridgeNonempty : Prop :=
  ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V), HasTorusDrawing G → G.IsToroidal

theorem torusDrawingBridgeNonempty : TorusDrawingBridgeNonempty.{u} :=
  fun _ _ _ _ h => isToroidal_of_hasTorusDrawing h

 
theorem isToroidal_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) : G.IsToroidal := by
  refine ⟨G, le_rfl, fun u => isEmptyElim u, ?_⟩
  refine ⟨{ σ := 1, fst_σ := fun d => isEmptyElim d.fst, sameCycle := fun d => isEmptyElim d.fst },
    ?_⟩
  unfold SimpleGraph.RotationSystem.euler
  have h1 : Nat.card V = 0 := Nat.card_of_isEmpty
  have h2 : Nat.card G.edgeSet = 0 := by
    rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u _ => exact isEmptyElim u
  rw [h1, h2]
  positivity

 
theorem torusDrawingBridge : TorusDrawingBridge.{u} := by
  intro V _ G h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact isToroidal_of_isEmpty G
  · exact isToroidal_of_hasTorusDrawing h

 
theorem grunbaumNashWilliamsTop_of' (h : GrunbaumNashWilliams.{u}) :
    GrunbaumNashWilliamsTop.{u} := by
  intro V _ _ G _ h4 hd
  have h2 := two_le_natCard_of_four_connected h4
  haveI : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  exact h V G h4 (isToroidal_of_hasTorusDrawing hd)

end GNW
end Source_EmbeddingBridge

section Source_PlanarOzekiFin
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} {P : PGraph V}

namespace OzStep1

variable (X : P.OzStep1)

 

section Rot

variable {ty : ℕ} (hty : X.j + 1 < ty ∧ ty < X.n) (hyc : P.faceSeq X.u0 X.v0 ty = X.y)

include hty in
lemma rot_c (t : ℕ) :
    P.faceSeq (P.faceSeq X.u0 X.v0 ty) (P.faceSeq X.u0 X.v0 (ty + 1)) t =
      P.faceSeq X.u0 X.v0 (ty + t) := tyf_faceSeq_shift ty t

include hty in
lemma rot_seg :
    (P.segList (P.faceSeq X.u0 X.v0 ty) (P.faceSeq X.u0 X.v0 (ty + 1)) (X.n - ty)
      (X.n - ty + X.j)).toFinset = P.outerSeg X.u0 X.v0 X.j := by
  ext z
  rw [List.mem_toFinset, P.mem_segList, P.mem_outerSeg]
  constructor
  · rintro ⟨t, h1, h2, rfl⟩
    refine ⟨t - (X.n - ty), by omega, ?_⟩
    rw [X.rot_c hty t, show ty + t = (t - (X.n - ty)) + X.n by omega, X.hC.seq_add_n]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s + (X.n - ty), by omega, by omega, ?_⟩
    rw [X.rot_c hty, show ty + (s + (X.n - ty)) = s + X.n by omega, X.hC.seq_add_n]

include hty hyc in
lemma rot_hT : P.IsPathFT X.T.reverse
    (P.faceSeq (P.faceSeq X.u0 X.v0 ty) (P.faceSeq X.u0 X.v0 (ty + 1)) 0)
    (P.faceSeq (P.faceSeq X.u0 X.v0 ty) (P.faceSeq X.u0 X.v0 (ty + 1)) (X.n - ty + X.j + 1)) := by
  have h := X.hT.reverse
  rw [X.rot_c hty 0, X.rot_c hty (X.n - ty + X.j + 1),
    show ty + (X.n - ty + X.j + 1) = (X.j + 1) + X.n by omega, X.hC.seq_add_n, Nat.add_zero, hyc]
  exact h

include hty in
lemma rot_onFace (t : ℕ) :
    P.OnFace X.u0 X.v0 (P.faceSeq (P.faceSeq X.u0 X.v0 ty) (P.faceSeq X.u0 X.v0 (ty + 1)) t) :=
  ⟨ty + t, (X.rot_c hty t).symm⟩

 
noncomputable def toTY : P.TYSet where
  u0 := P.faceSeq X.u0 X.v0 ty
  v0 := P.faceSeq X.u0 X.v0 (ty + 1)
  n := X.n
  i := X.n - ty
  j := X.n - ty + X.j
  T := X.T.reverse
  hC := X.hC.shift ty
  hi := by omega
  hij := by omega
  hjn := by omega
  hT := X.rot_hT hty hyc
  hTS := by
    intro z hz
    rw [X.rot_seg hty]
    exact P.not_mem_of_mem_comp (X.hTK z (List.mem_reverse.1 hz))
  hT1 := by
    rw [X.rot_seg hty, List.toFinset_reverse]
    exact X.hT1
  hT2 := by
    rw [X.rot_seg hty, List.toFinset_reverse]
    rintro w hw ⟨z, hz, hcase⟩
    apply X.hT2 w hw
    rcases hcase with ⟨s, hs, hzs⟩ | ⟨t, -, -, rfl⟩
    · refine Or.inl ⟨s, hs, P.mem_att.2 ⟨Finset.mem_union_left _ hs, z, hz, hzs⟩⟩
    · exact Or.inr ⟨_, hz, X.rot_onFace hty t⟩
  Ex := {z | ∃ t, ty < t ∧ t < X.n ∧ P.faceSeq X.u0 X.v0 t = z}

end Rot

end OzStep1

 

namespace TYSet

variable (X : P.TYSet)

 
lemma ozf_run_left {w : V} {t' : ℕ} (ht0 : 0 < t') (hti : t' < X.i)
    (hc : X.c t' ∈ P.comp X.R w) :
    ∃ t1, 1 ≤ t1 ∧ t1 ≤ t' ∧ (∀ t, t1 ≤ t → t ≤ t' → X.c t ∈ P.comp X.R w) ∧
      X.c (t1 - 1) ∈ X.TAtt w := by
  have hex : ∃ a, ∀ t, a ≤ t → t ≤ t' → X.c t ∈ P.comp X.R w :=
    ⟨t', fun t h1 h2 => by rw [show t = t' by omega]; exact hc⟩
  have h1 := Nat.find_spec hex
  have ht1 : Nat.find hex ≤ t' :=
    Nat.find_min' hex (fun t h1 h2 => by rw [show t = t' by omega]; exact hc)
  have hc0 : X.c 0 ∉ P.comp X.R w := X.T_not_comp X.hT.first_mem
  have ht1pos : 1 ≤ Nat.find hex := by
    by_contra h
    exact hc0 (h1 0 (by omega) (by omega))
  have hprev : X.c (Nat.find hex - 1) ∉ P.comp X.R w := by
    intro hin
    refine Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) (fun t ha hb => ?_)
    rcases Nat.eq_or_lt_of_le ha with h | h
    · rw [← h]; exact hin
    · exact h1 t (by omega) hb
  have hadj : P.adj (X.c (Nat.find hex)) (X.c (Nat.find hex - 1)) := by
    have := X.c_adj (Nat.find hex - 1)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    exact P.adj_symm this
  have hatt : X.c (Nat.find hex - 1) ∈ P.att X.R w := by
    rcases P.mem_comp_or_att_of_adj (h1 _ le_rfl ht1) hadj with h | h
    · exact absurd h hprev
    · exact h
  have hnS : X.c (Nat.find hex - 1) ∉ X.S := by
    intro hS
    obtain ⟨s, hs1, hs2, hs⟩ := X.mem_S.1 hS
    have := X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) hs
    omega
  exact ⟨Nat.find hex, ht1pos, ht1, h1, X.mem_TAtt.2 ⟨hatt, hnS⟩⟩

 
lemma ozf_run_right {w : V} {t' : ℕ} (hti : t' < X.i) (hc : X.c t' ∈ P.comp X.R w) :
    ∃ t2, t' ≤ t2 ∧ t2 < X.i ∧ (∀ t, t' ≤ t → t ≤ t2 → X.c t ∈ P.comp X.R w) ∧
      X.c (t2 + 1) ∈ P.att X.R w := by
  have hiS : X.c X.i ∉ P.comp X.R w := X.S_not_comp (X.c_mem_S le_rfl X.hij)
  have hex : ∃ d, X.c (t' + d + 1) ∉ P.comp X.R w :=
    ⟨X.i - t' - 1, by rw [show t' + (X.i - t' - 1) + 1 = X.i by omega]; exact hiS⟩
  have hd := Nat.find_spec hex
  have hall : ∀ e, e ≤ Nat.find hex → X.c (t' + e) ∈ P.comp X.R w := by
    intro e he
    induction e with
    | zero => simpa using hc
    | succ e ih =>
      have := Nat.find_min hex (show e < Nat.find hex by omega)
      rw [not_not] at this
      rw [show t' + (e + 1) = t' + e + 1 by omega]; exact this
  have hlt : t' + Nat.find hex < X.i := by
    by_contra h
    exact hiS (by
      have := hall (X.i - t') (by omega)
      rwa [show t' + (X.i - t') = X.i by omega] at this)
  have hadj : P.adj (X.c (t' + Nat.find hex)) (X.c (t' + Nat.find hex + 1)) := X.c_adj _
  have hatt : X.c (t' + Nat.find hex + 1) ∈ P.att X.R w := by
    rcases P.mem_comp_or_att_of_adj (hall _ le_rfl) hadj with h | h
    · exact absurd h hd
    · exact h
  refine ⟨t' + Nat.find hex, by omega, hlt, fun t h1 h2 => ?_, hatt⟩
  have := hall (t - t') (by omega)
  rwa [show t' + (t - t') = t by omega] at this

 

theorem ozf_special_grp
    (hEx : ∀ z, z ∈ X.Ex ↔ ∃ t, 0 < t ∧ t < X.i ∧ X.c t = z)
    (hC3 : ∀ w ∈ P.verts \ X.R, (X.SAtt w).Nonempty → ∀ t, 0 < t → t < X.i →
      X.c t ∈ P.comp X.R w → (X.TAtt w).card ≤ 1)
    {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    (hIIa : TYIIaProp (X.J (X.nxt m) m))
    (hfar : ∃ z ∈ X.Wg (X.nxt m) m, z ∈ X.Ex ∧ z ∉ X.U (X.nxt m) m) :
    ∃ l, X.GrpPathSpec (X.nxt m) m l := by
  have hga := X.mem_grp.1 (X.nxt_mem_grp hg)
  have hmj := hm.2.1
  have hjn := X.j_lt_n
  obtain ⟨zf, hzW, hzEx, hzU⟩ := hfar
  obtain ⟨t0, ht0, ht0i, rfl⟩ := (hEx zf).1 hzEx
  
  have hGof : ∀ t, t < X.i → X.c t ∈ X.Wg (X.nxt m) m → X.c t ∉ X.U (X.nxt m) m →
      X.c t ∈ X.GComp (X.nxt m) m := by
    intro t hti hW hU
    rcases X.mem_Wg.1 hW with h | h | h
    · exfalso
      obtain ⟨s, h1, h2, hs⟩ := X.mem_arc.1 h
      have := X.c_inj (by omega) (by omega) hs
      omega
    · exact h
    · exact absurd h hU
  have hG := hGof t0 ht0i hzW hzU
  obtain ⟨hwR, hSsub, hSne, -, -⟩ := X.mem_GComp.1 hG
  have hcw : X.c t0 ∈ P.comp X.R (X.c t0) := P.mem_comp_self hwR
  have hcard := hC3 _ hwR hSne t0 ht0 ht0i hcw
  obtain ⟨t1, ht1, ht1t, hrun1, hz⟩ := X.ozf_run_left ht0 ht0i hcw
  obtain ⟨t2, ht2t, ht2i, hrun2, hatt2⟩ := X.ozf_run_right ht0i hcw
  have hTw : ∀ p ∈ X.TAtt (X.c t0), p = X.c (t1 - 1) := fun p hp =>
    Finset.card_le_one.1 hcard p hp _ hz
  
  have ht2 : t2 + 1 = X.i := by
    by_contra hne
    have hnS : X.c (t2 + 1) ∉ X.S := by
      intro hS
      obtain ⟨s, hs1, hs2, hs⟩ := X.mem_S.1 hS
      have := X.c_inj (by omega) (by omega) hs
      omega
    have h1 := hTw _ (X.mem_TAtt.2 ⟨hatt2, hnS⟩)
    have := X.c_inj (by omega) (by omega) h1
    omega
  have hai : X.nxt m = X.i := by
    have hiS : X.i ∈ X.SAtt (X.c t0) :=
      X.mem_SAtt.2 ⟨le_rfl, X.hij, by rw [← ht2]; exact hatt2⟩
    have := hSsub hiS
    rw [Finset.mem_Icc] at this
    omega
  
  have hzU' : X.c (t1 - 1) ∈ X.U (X.nxt m) m := X.mem_U.2 ⟨_, hG, hz⟩
  have hUeq : X.U (X.nxt m) m = {X.c (t1 - 1)} := by
    ext p
    rw [Finset.mem_singleton]
    constructor
    · intro hp
      obtain ⟨w', hw', hp'⟩ := X.mem_U.1 hp
      rcases X.TAtt_eq_or_comp_eq hg hG hw' hz hp' with h | h
      · exact h.symm
      · have e : X.TAtt w' = X.TAtt (X.c t0) := X.TAtt_eq_of_mem_comp
          (show w' ∈ P.comp X.R (X.c t0) by rw [h]; exact P.mem_comp_self (X.mem_GComp.1 hw').1)
        exact hTw p (e ▸ hp')
    · rintro rfl; exact hzU'
  
  have hfarRun : ∀ t, 0 < t → t < X.i → X.c t ∈ X.Wg (X.nxt m) m →
      X.c t ∉ X.U (X.nxt m) m → t1 ≤ t := by
    intro t h0 hti hW hU
    have hG' := hGof t hti hW hU
    obtain ⟨hwR', -, -, -, -⟩ := X.mem_GComp.1 hG'
    obtain ⟨s1, hs1, hs1t, -, hzs⟩ := X.ozf_run_left h0 hti (P.mem_comp_self hwR')
    have hin : X.c (s1 - 1) ∈ X.U (X.nxt m) m := X.mem_U.2 ⟨_, hG', hzs⟩
    rw [hUeq, Finset.mem_singleton] at hin
    have := X.c_inj (by omega) (by omega) hin
    omega
  
  have hmemW : ∀ s, t1 - 1 ≤ s → s ≤ m → X.c s ∈ X.Wg (X.nxt m) m := by
    intro s h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [← h]; exact X.mem_Wg.2 (Or.inr (Or.inr hzU'))
    · rcases Nat.lt_or_ge s X.i with h3 | h3
      · have hc : X.c s ∈ P.comp X.R (X.c t0) := by
          rcases Nat.lt_or_ge s t0 with h4 | h4
          · exact hrun1 s (by omega) h4.le
          · exact hrun2 s h4 (by omega)
        exact X.mem_Wg_of_mem_comp hG hc
      · exact X.c_mem_Wg (by omega) h2
  have hK : ∀ s, t1 - 1 ≤ s → s < m → (X.Jd (X.nxt m) m).K (X.c s) (X.c (s + 1)) :=
    fun s h1 h2 => X.Jd_K_iff.2 ⟨X.c_adj s, hmemW s h1 h2.le, hmemW (s + 1) (by omega) h2⟩
  have hface : ∀ r, t1 - 1 + r ≤ m →
      (X.J (X.nxt m) m).faceSeq (X.c (t1 - 1)) (X.c (t1 - 1 + 1)) r = X.c (t1 - 1 + r) :=
    P.tyf_restrict_faceSeq_seg (X.Jd (X.nxt m) m) X.u0 X.v0 hK
  have h0 : (X.J (X.nxt m) m).adj (X.c (t1 - 1)) (X.c (t1 - 1 + 1)) := hK _ le_rfl (by omega)
  have hseg : (X.J (X.nxt m) m).SegInj (X.c (t1 - 1)) (X.c (t1 - 1 + 1)) 0 (m - (t1 - 1)) := by
    intro s t _ hs _ ht h
    rw [hface s (by omega), hface t (by omega)] at h
    have := X.c_inj (by omega) (by omega) h
    omega
  obtain ⟨l, hl, hzl, hlt, hlc⟩ := hIIa h0 (show 0 < X.i - (t1 - 1) by omega)
    (show X.i - (t1 - 1) < m - (t1 - 1) by omega) hseg
  rw [hface _ (by omega), hface _ (by omega), show t1 - 1 + (X.i - (t1 - 1)) = X.i by omega,
    show t1 - 1 + (m - (t1 - 1)) = m by omega] at hl
  have hf0 : (X.J (X.nxt m) m).faceSeq (X.c (t1 - 1)) (X.c (t1 - 1 + 1)) 0 = X.c (t1 - 1) := rfl
  rw [hf0] at hzl hlt hlc
  have hSet : l.toFinset ∪ X.U (X.nxt m) m = insert (X.c (t1 - 1)) l.toFinset := by
    rw [hUeq]; ext p; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hca : X.c (X.nxt m) = X.c X.i := by rw [hai]
  refine ⟨l, by rw [hca]; exact hl, ?_, by rw [hSet]; exact hlt, ?_⟩
  · intro p hp; rw [hUeq, Finset.mem_singleton] at hp; rw [hp]; exact hzl
  · rw [hSet]
    unfold Ctl
    rw [controls_union]
    constructor
    · refine hlc.mono ?_
      rintro p ⟨t, h1, h2, rfl⟩
      refine ⟨t - (t1 - 1), Nat.zero_le _, by omega, ?_⟩
      rw [hface _ (by omega), show t1 - 1 + (t - (t1 - 1)) = t by omega]
    · rw [controls_inter_iff]
      refine hlc.mono ?_
      rintro p ⟨hpE, hpJ⟩
      obtain ⟨t, h0', hti, rfl⟩ := (hEx p).1 hpE
      have hpJ' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hpJ)
      have hpU : X.c t ∉ X.U (X.nxt m) m := fun h =>
        hpJ'.2 (by rw [hUeq] at h; rw [Finset.mem_singleton.1 h]; exact Finset.mem_insert_self _ _)
      have ht1' := hfarRun t h0' hti hpJ'.1 hpU
      refine ⟨t - (t1 - 1), Nat.zero_le _, by omega, ?_⟩
      rw [hface _ (by omega), show t1 - 1 + (t - (t1 - 1)) = t by omega]

 
theorem ozf_grpOK
    (hEx : ∀ z, z ∈ X.Ex ↔ ∃ t, 0 < t ∧ t < X.i ∧ X.c t = z)
    (hC3 : ∀ w ∈ P.verts \ X.R, (X.SAtt w).Nonempty → ∀ t, 0 < t → t < X.i →
      X.c t ∈ P.comp X.R w → (X.TAtt w).card ≤ 1)
    (hJ : ∀ m, X.IsCut m → X.i < m → (X.grp m).Nonempty →
      TYIIbProp (X.J (X.nxt m) m) ∧ TYI0Prop (X.J (X.nxt m) m) ∧ TYIIaProp (X.J (X.nxt m) m)) :
    X.GrpOK := by
  intro m hm him hg
  by_cases hfar : ∃ z ∈ X.Wg (X.nxt m) m, z ∈ X.Ex ∧ z ∉ X.U (X.nxt m) m
  · exact X.ozf_special_grp hEx hC3 hm him hg (hJ m hm him hg).2.2 hfar
  · push_neg at hfar
    exact X.grp_path_exists hm him hg ⟨(hJ m hm him hg).1, (hJ m hm him hg).2.1⟩
      (fun z hz hzE => hfar z hz hzE)

end TYSet

 

namespace TYSet

variable (X : P.TYSet)

lemma ozf_far_caseA (hJ : X.GrpOK) {m : ℕ} (hm : X.OnTile m) {u : V} (huW : u ∈ X.Wg (X.nxt m) m)
    (huL : u ∉ X.L.toFinset) :
    (∃ w ∈ P.comp X.L.toFinset u, w ∈ X.Ex) → (P.att X.L.toFinset u).card ≤ 2 := by
  have hm' := hm
  obtain ⟨hcut, him, hg, hsub⟩ := hm
  have hs := X.pathOf_spec hcut him hg hJ
  set a := X.nxt m with ha
  set Xb : Finset V := insert (X.c a) (insert (X.c m) (X.U a m)) with hXb
  have hXW : Xb ⊆ X.Wg a m := by
    intro z hz
    rw [hXb, Finset.mem_insert, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact X.mem_Wg.2 (Or.inl (X.c_mem_arc le_rfl (X.nxt_lt (by omega)).le))
    · exact X.mem_Wg.2 (Or.inl (X.c_mem_arc (X.nxt_lt (by omega)).le le_rfl))
    · exact X.mem_Wg.2 (Or.inr (Or.inr hz))
  have hbd : ∀ {x y : V}, P.adj x y → x ∈ (X.Jd a m).W → x ∉ Xb → (X.Jd a m).K x y :=
    fun hxy hx hxX => ⟨hxy, hx, X.Wg_closed hcut him hg hx hxX hxy⟩
  have hXL : Xb ⊆ X.L.toFinset := by
    intro z hz
    rw [hXb, Finset.mem_insert, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact X.mem_L_toFinset.2 (Or.inr (hsub _ hs.1.first_mem))
    · exact X.mem_L_toFinset.2 (Or.inr (hsub _ hs.1.last_mem))
    · exact X.mem_L_toFinset.2 (Or.inl (X.U_sub_T hz))
  obtain ⟨hc, hatt⟩ := P.comp_att_restrict (X.Jd a m) Xb hXW hbd hXL
    (u := u) (Finset.mem_sdiff.2 ⟨huW, huL⟩)
  have e : X.L.toFinset ∩ (X.Jd a m).W = (X.pathOf m).toFinset ∪ X.U a m := X.fin_inter hJ hm'
  rw [e] at hc hatt
  have huS' : u ∈ (X.J a m).verts \ ((X.pathOf m).toFinset ∪ X.U a m) := by
    refine Finset.mem_sdiff.2 ⟨huW, fun h => huL ?_⟩
    have : u ∈ X.L.toFinset ∩ X.Wg a m := by rw [X.fin_inter hJ hm']; exact h
    exact (Finset.mem_inter.1 this).1
  rintro ⟨w, hw, hwE⟩
  rw [hatt]
  apply hs.2.2.2 u huS'
  have hwJ : w ∈ (X.J a m).comp ((X.pathOf m).toFinset ∪ X.U a m) u := by
    rw [hc] at hw; exact hw
  exact ⟨w, hwJ, Or.inr hwE⟩

lemma ozf_far_caseB (hJ : X.GrpOK) {u : V} (huv : u ∈ P.verts) (huL : u ∉ X.L.toFinset)
    (hno : ∀ m, X.OnTile m → u ∉ X.Wg (X.nxt m) m)
    (hT2Ex : ∀ w ∈ P.verts \ X.R, (∃ z ∈ P.comp X.R w, z ∈ X.Ex) → (X.TAtt w).card ≤ 2)
    (hC3Ex : ∀ w ∈ P.verts \ X.R, (X.SAtt w).Nonempty → (∃ z ∈ P.comp X.R w, z ∈ X.Ex) →
      (X.TAtt w).card ≤ 1) :
    (∃ w ∈ P.comp X.L.toFinset u, w ∈ X.Ex) → (P.att X.L.toFinset u).card ≤ 2 := by
  have tspec := X.tile_spec hJ X.cut_j
  have cov := tspec.2.2
  have huT : u ∉ X.T := fun h => huL (X.mem_L_toFinset.2 (Or.inl h))
  have hutile : u ∉ X.tile X.j := fun h => huL (X.mem_L_toFinset.2 (Or.inr h))
  have huS : u ∉ X.S := by
    intro hS
    obtain ⟨y, hy1, hy2, rfl⟩ := X.mem_S.1 hS
    rcases cov y hy1 hy2 with ⟨-, hin, -⟩ | ⟨m', hm', him', -, hg', h1, h2, hsub⟩
    · exact hutile hin
    · exact hno m' ⟨hm', him', hg', hsub⟩ (X.mem_Wg.2 (Or.inl (X.c_mem_arc h1.le h2.le)))
  have huR : u ∈ P.verts \ X.R :=
    Finset.mem_sdiff.2 ⟨huv, fun h => (X.mem_R.1 h).elim huS huT⟩
  
  have hSA : ∀ y ∈ X.SAtt u, X.IsCut y ∧ X.c y ∈ X.tile X.j ∧
      (X.i < y → (X.grp y).Nonempty → ∀ z ∈ X.pathOf y, z ∈ X.tile X.j) := by
    intro y hy
    obtain ⟨hy1, hy2, -⟩ := X.mem_SAtt.1 hy
    rcases cov y hy1 hy2 with h | ⟨m', hm', him', -, hg', h1, h2, hsub⟩
    · exact h
    · exfalso
      have hcut' := (X.nxt_cut hm' him').1
      have hsubI := X.SAtt_sub_of_between hcut' hm' huR hy h1 h2
      apply hno m' ⟨hm', him', hg', hsub⟩
      refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, hsubI, ⟨y, hy⟩, ?_, ?_⟩)))
      · intro h; rw [h, Finset.mem_singleton] at hy; omega
      · intro h; rw [h, Finset.mem_singleton] at hy; omega
  
  have hlt : ∀ p ∈ X.SAtt u, ∀ q ∈ X.SAtt u, p < q → False := by
    intro p hp q hq hpq
    obtain ⟨hcq, -, hgrpq⟩ := hSA q hq
    have hpi := (X.mem_SAtt.1 hp).1
    have hpg : p ∈ X.grp q := X.mem_grp.2 ⟨hpi, hpq, u, huR, hp, hq⟩
    have hg : (X.grp q).Nonempty := ⟨p, hpg⟩
    have hiq : X.i < q := by omega
    have hsub := hgrpq hiq hg
    have hnp : X.nxt q ≤ p := X.nxt_le_of_mem_grp hpg
    have hnq := X.nxt_lt (show 0 < q by omega)
    have hcutn := (X.nxt_cut hcq hiq).1
    have hS : X.SAtt u ⊆ Finset.Icc (X.nxt q) q := by
      intro y hy
      rw [Finset.mem_Icc]
      constructor
      · by_contra h
        exact hcutn.2.2 u huR y hy q hq ⟨by omega, hnq⟩
      · by_contra h
        exact hcq.2.2 u huR p hp y hy ⟨hpq, by omega⟩
    apply hno q ⟨hcq, hiq, hg, hsub⟩
    refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, hS, ⟨q, hq⟩, ?_, ?_⟩)))
    · intro h; rw [h, Finset.mem_singleton] at hq; omega
    · intro h; rw [h, Finset.mem_singleton] at hp; omega
  have hcard1 : (X.SAtt u).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    rcases lt_trichotomy p q with h | h | h
    · exact (hlt p hp q hq h).elim
    · exact h
    · exact (hlt q hq p hp h).elim
  
  have hattL : P.att X.R u ⊆ X.L.toFinset := by
    intro p hp
    rcases X.att_cases hp with ⟨y, hy, rfl⟩ | hpT
    · exact X.mem_L_toFinset.2 (Or.inr (hSA y hy).2.1)
    · exact X.mem_L_toFinset.2 (Or.inl (X.TAtt_mem_T hpT))
  have hdisj : ∀ z ∈ X.L.toFinset, z ∉ P.comp X.R u := by
    intro z hz hzc
    have hzR : z ∉ X.R := P.not_mem_of_mem_comp hzc
    rcases X.mem_L_toFinset.1 hz with hzT | hzt
    · exact hzR (X.mem_R.2 (Or.inr hzT))
    · rcases tspec.2.1 z hzt with ⟨y, hy, -, rfl⟩ | ⟨m', hm', him', -, hg', hz'⟩
      · exact hzR (X.mem_R.2 (Or.inl (X.c_mem_S hy.1 hy.2.1)))
      · rcases X.fin_pathOf_mem hJ hm' him' hg' hz' with h | h
        · exact hzR (X.mem_R.2 (Or.inl (X.fin_arc_sub hm' him' h)))
        · apply hno m' (X.onTile_of_cut hJ hm' him' hg')
          have hSAz := X.SAtt_eq_of_mem_comp hzc
          obtain ⟨-, h1, h2, h3, h4⟩ := X.mem_GComp.1 h
          rw [hSAz] at h1 h2 h3 h4
          exact X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, h1, h2, h3, h4⟩)))
  obtain ⟨hcompeq, hatteq⟩ := P.tyf_comp_att_eq_of_att_subset huR hattL hdisj
  
  have hsplit : P.att X.R u ⊆ (X.SAtt u).image X.c ∪ X.TAtt u := by
    intro p hp
    rcases X.att_cases hp with ⟨y, hy, rfl⟩ | hpT
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
    · exact Finset.mem_union_right _ hpT
  have hcard : (P.att X.R u).card ≤ (X.SAtt u).card + (X.TAtt u).card :=
    (Finset.card_le_card hsplit).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
  rw [hatteq, hcompeq]
  rintro ⟨w, hw, hwE⟩
  rcases (X.SAtt u).eq_empty_or_nonempty with h | hne
  · rw [h, Finset.card_empty] at hcard
    have := hT2Ex u huR ⟨w, hw, hwE⟩
    omega
  · have := hC3Ex u huR hne ⟨w, hw, hwE⟩
    omega

 
theorem ozf_fin_far (hJ : X.GrpOK)
    (hT2Ex : ∀ w ∈ P.verts \ X.R, (∃ z ∈ P.comp X.R w, z ∈ X.Ex) → (X.TAtt w).card ≤ 2)
    (hC3Ex : ∀ w ∈ P.verts \ X.R, (X.SAtt w).Nonempty → (∃ z ∈ P.comp X.R w, z ∈ X.Ex) →
      (X.TAtt w).card ≤ 1) :
    P.Controls X.L.toFinset X.Ex := by
  intro u hu hw
  obtain ⟨huv, huL⟩ := Finset.mem_sdiff.1 hu
  by_cases h : ∃ m, X.OnTile m ∧ u ∈ X.Wg (X.nxt m) m
  · obtain ⟨m, hm, huW⟩ := h
    exact X.ozf_far_caseA hJ hm huW huL hw
  · push_neg at h
    exact X.ozf_far_caseB hJ huv huL h hT2Ex hC3Ex hw

end TYSet

 

lemma tyI0_of_G {Q : PGraph V} (h : OzekiGProp Q) : TYI0Prop Q := by
  intro u0 v0 x y h0 hx hy hyf hxy hr
  have hxv : x ∈ Q.verts := by
    obtain ⟨n, rfl⟩ := hx; exact Q.adj_mem (Q.adj_faceSeq h0 n)
  obtain ⟨l, hl, -⟩ := Q.exists_isPathFT_of_reachIn hr hxv hxv
  obtain ⟨l', hl', -, ht, hc⟩ := h OzReq.none h0 hx hy hyf hxy trivial ⟨l, hl, trivial⟩
  exact ⟨l', hl', ht, hc⟩

namespace OzStep1

variable (X : P.OzStep1) {ty : ℕ} (hty : X.j + 1 < ty ∧ ty < X.n)
  (hyc : P.faceSeq X.u0 X.v0 ty = X.y)

lemma toTY_c (t : ℕ) : (X.toTY hty hyc).c t = X.c (ty + t) := X.rot_c hty t

lemma toTY_i : (X.toTY hty hyc).i = X.n - ty := rfl

lemma toTY_j : (X.toTY hty hyc).j = X.n - ty + X.j := rfl

lemma toTY_n : (X.toTY hty hyc).n = X.n := rfl

lemma toTY_T : (X.toTY hty hyc).T = X.T.reverse := rfl

lemma toTY_S : (X.toTY hty hyc).S = X.S := X.rot_seg hty

lemma toTY_R : (X.toTY hty hyc).R = X.R := by
  show (X.toTY hty hyc).S ∪ X.T.reverse.toFinset = X.S ∪ X.T.toFinset
  rw [X.toTY_S, List.toFinset_reverse]

lemma toTY_Ex (z : V) : z ∈ (X.toTY hty hyc).Ex ↔
    ∃ t, 0 < t ∧ t < (X.toTY hty hyc).i ∧ (X.toTY hty hyc).c t = z := by
  show (∃ t, ty < t ∧ t < X.n ∧ P.faceSeq X.u0 X.v0 t = z) ↔ _
  rw [toTY_i]
  constructor
  · rintro ⟨t, h1, h2, rfl⟩
    exact ⟨t - ty, by omega, by omega, by rw [X.toTY_c]; congr 1; omega⟩
  · rintro ⟨t, h1, h2, rfl⟩
    exact ⟨ty + t, by omega, by omega, (X.toTY_c hty hyc t).symm⟩

 
lemma toTY_C3 : ∀ w ∈ P.verts \ (X.toTY hty hyc).R, ((X.toTY hty hyc).SAtt w).Nonempty →
    ∀ t, 0 < t → t < (X.toTY hty hyc).i → (X.toTY hty hyc).c t ∈ P.comp (X.toTY hty hyc).R w →
      ((X.toTY hty hyc).TAtt w).card ≤ 1 := by
  intro w hw hS t ht0 hti hct
  have hR := X.toTY_R hty hyc
  have hSeq := X.toTY_S hty hyc
  obtain ⟨p, hp⟩ := hS
  obtain ⟨hp1, hp2, hpatt⟩ := (X.toTY hty hyc).mem_SAtt.1 hp
  have hpS := (X.toTY hty hyc).c_mem_S hp1 hp2
  unfold TYSet.TAtt
  rw [hR, hSeq]
  rw [hR] at hw hct hpatt
  rw [hSeq] at hpS
  rw [X.toTY_c] at hct
  rw [toTY_i] at hti
  exact X.claim3 hw ⟨_, hpS, hpatt⟩ (t' := ty + t) (by omega) (by omega) hct

include hyc in
 

lemma toTY_J_card {m : ℕ} (hm : (X.toTY hty hyc).IsCut m) (him : (X.toTY hty hyc).i < m)
    (hg : ((X.toTY hty hyc).grp m).Nonempty) :
    ((X.toTY hty hyc).J ((X.toTY hty hyc).nxt m) m).verts.card < P.verts.card := by
  set Y := X.toTY hty hyc with hY
  have hga := Y.mem_grp.1 (Y.nxt_mem_grp hg)
  apply Finset.card_lt_card
  show Y.Wg (Y.nxt m) m ⊂ P.verts
  rw [Finset.ssubset_iff_of_subset (Y.Wg_sub_verts _ _)]
  by_contra hall
  push_neg at hall
  have hTU : ∀ z ∈ X.T, z ∈ Y.U (Y.nxt m) m := fun z hz =>
    Y.mem_U_of_T_Wg hga.1 hm.2.1 (show z ∈ X.T.reverse from List.mem_reverse.2 hz)
      (hall z (X.hT.mem_verts hz))
  have hUc := Y.U_card hm him hg
  rcases X.hlen with h3 | ⟨-, hcut⟩
  · have hsub : X.T.toFinset ⊆ Y.U (Y.nxt m) m := fun z hz => hTU z (List.mem_toFinset.1 hz)
    have := Finset.card_le_card hsub
    rw [X.hT.isPath.card_toFinset] at this
    omega
  · 
    have hu2 := hTU _ X.hT.first_mem
    have hy := hTU _ X.hT.last_mem
    obtain ⟨w₁, hw₁, hu₁⟩ := Y.mem_U.1 hu2
    obtain ⟨w₂, hw₂, hy₂⟩ := Y.mem_U.1 hy
    have hyw : X.y ∈ Y.TAtt w₁ := by
      rcases Y.TAtt_eq_or_comp_eq hg hw₁ hw₂ hu₁ hy₂ with h | h
      · exact absurd h.symm X.hyu
      · have e : Y.TAtt w₂ = Y.TAtt w₁ := Y.TAtt_eq_of_mem_comp
          (show w₂ ∈ P.comp Y.R w₁ by rw [h]; exact P.mem_comp_self (Y.mem_GComp.1 hw₂).1)
        exact e ▸ hy₂
    have hR := X.toTY_R hty hyc
    have hua : P.faceSeq X.u0 X.v0 (X.j + 1) ∈ P.att X.R w₁ := by
      have := (Y.mem_TAtt.1 hu₁).1; rwa [hR] at this
    have hya : X.y ∈ P.att X.R w₁ := by
      have := (Y.mem_TAtt.1 hyw).1; rwa [hR] at this
    obtain ⟨-, x', hx', hx'u⟩ := P.mem_att.1 hua
    obtain ⟨-, y', hy', hy'y⟩ := P.mem_att.1 hya
    obtain ⟨p', hp', hp'A⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hx' hy')
      (P.mem_verts_of_mem_comp hx') hx'
    have hyR : X.y ∈ X.R := Finset.mem_union_right _ (List.mem_toFinset.2 X.hT.last_mem)
    have huR : P.faceSeq X.u0 X.v0 (X.j + 1) ∈ X.R :=
      Finset.mem_union_right _ (List.mem_toFinset.2 X.hT.first_mem)
    have hyp : X.y ∉ p' := fun h => P.not_mem_of_mem_comp (hp'A _ h) hyR
    have hp2 := hp'.concat hy'y hyp
    have hup : P.faceSeq X.u0 X.v0 (X.j + 1) ∉ p' ++ [X.y] := by
      intro h
      rcases List.mem_append.1 h with h | h
      · exact P.not_mem_of_mem_comp (hp'A _ h) huR
      · exact X.hyu (List.mem_singleton.1 h).symm
    have hl := hp2.cons (P.adj_symm hx'u) hup
    
    have hx'K : x' ∈ X.K := by
      have hu2K : P.faceSeq X.u0 X.v0 (X.j + 1) ∈ X.K := X.hTK _ X.hT.first_mem
      exact P.mem_comp_of_adj hu2K (P.adj_symm hx'u)
        (fun h => P.not_mem_of_mem_comp hx' (Finset.mem_union_left _ h))
    have hx'T : x' ∉ X.T := fun h =>
      P.not_mem_of_mem_comp hx' (Finset.mem_union_right _ (List.mem_toFinset.2 h))
    have hlK : ∀ z ∈ P.faceSeq X.u0 X.v0 (X.j + 1) :: (p' ++ [X.y]),
        z ∈ P.comp (P.outerSeg X.u0 X.v0 X.j) (P.faceSeq X.u0 X.v0 (X.j + 1)) := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact X.hTK _ X.hT.first_mem
      · rcases List.mem_append.1 hz with hz | hz
        · have hzc : z ∈ P.comp X.R x' := by
            rw [P.comp_eq_of_mem hx']; exact hp'A z hz
          exact (X.comp_sub_K hx'K hx'T hzc).1
        · rw [List.mem_singleton.1 hz]; exact X.hTK _ X.hT.last_mem
    have huse := hcut _ hl hlK
    have hhead := oz2_second hl.1.nodup huse
    obtain ⟨q, hq⟩ := List.head?_eq_some_iff.1 hp'.2.1
    rw [hq] at hhead
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
    exact P.not_mem_of_mem_comp hx' (hhead ▸ hyR)

 
lemma toTY_hJ
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ TYIIaProp Q ∧ TYIIbProp Q) :
    ∀ m, (X.toTY hty hyc).IsCut m → (X.toTY hty hyc).i < m →
      ((X.toTY hty hyc).grp m).Nonempty →
      TYIIbProp ((X.toTY hty hyc).J ((X.toTY hty hyc).nxt m) m) ∧
      TYI0Prop ((X.toTY hty hyc).J ((X.toTY hty hyc).nxt m) m) ∧
      TYIIaProp ((X.toTY hty hyc).J ((X.toTY hty hyc).nxt m) m) := by
  intro m hm him hg
  have hc := X.toTY_J_card hty hyc hm him hg
  exact ⟨(hIH _ hc).2.2, tyI0_of_G (ozekiG_of_IH hIH _ hc), (hIH _ hc).2.1⟩

lemma toTY_grpOK
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ TYIIaProp Q ∧ TYIIbProp Q) : (X.toTY hty hyc).GrpOK :=
  (X.toTY hty hyc).ozf_grpOK (X.toTY_Ex hty hyc) (X.toTY_C3 hty hyc) (X.toTY_hJ hty hyc hIH)

 
lemma toTY_T2Ex : ∀ w ∈ P.verts \ (X.toTY hty hyc).R,
    (∃ z ∈ P.comp (X.toTY hty hyc).R w, z ∈ (X.toTY hty hyc).Ex) →
      ((X.toTY hty hyc).TAtt w).card ≤ 2 := by
  intro w hw ⟨z, hz, hzE⟩
  have hR := X.toTY_R hty hyc
  unfold TYSet.TAtt
  rw [hR, X.toTY_S]
  rw [hR] at hw hz
  obtain ⟨t, -, -, rfl⟩ := (X.toTY_Ex hty hyc z).1 hzE
  rw [X.toTY_c] at hz
  exact X.hT2 w hw (Or.inr ⟨_, hz, ⟨ty + t, rfl⟩⟩)

lemma toTY_C3Ex : ∀ w ∈ P.verts \ (X.toTY hty hyc).R, ((X.toTY hty hyc).SAtt w).Nonempty →
    (∃ z ∈ P.comp (X.toTY hty hyc).R w, z ∈ (X.toTY hty hyc).Ex) →
      ((X.toTY hty hyc).TAtt w).card ≤ 1 := by
  intro w hw hS ⟨z, hz, hzE⟩
  obtain ⟨t, h0, hti, rfl⟩ := (X.toTY_Ex hty hyc z).1 hzE
  exact X.toTY_C3 hty hyc w hw hS t h0 hti hz

include hty hyc in
 
theorem ozeki_fin_ty
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ TYIIaProp Q ∧ TYIIbProp Q) :
    ∃ L, P.IsPathFT L (X.c 0) X.y ∧ UsesEdge L (X.c X.j) (X.c (X.j + 1)) ∧
      P.IsTutte L.toFinset ∧ P.Controls L.toFinset {z | P.OnFace X.u0 X.v0 z} := by
  set Y := X.toTY hty hyc with hY
  have hJ := X.toTY_grpOK hty hyc hIH
  obtain ⟨ht, hc⟩ := Y.fin_tutte_controls hJ
  have hfar := Y.ozf_fin_far hJ (X.toTY_T2Ex hty hyc) (X.toTY_C3Ex hty hyc)
  have hn := X.hC.seq_add_n
  have hc0 : Y.c 0 = X.y := by rw [X.toTY_c]; exact hyc
  have hci : Y.c Y.i = X.c 0 := by
    rw [X.toTY_c, X.toTY_i, show ty + (X.n - ty) = 0 + X.n by omega]; exact hn 0
  have hcj : Y.c Y.j = X.c X.j := by
    rw [X.toTY_c, X.toTY_j, show ty + (X.n - ty + X.j) = X.j + X.n by omega]; exact hn _
  have hcj1 : Y.c (Y.j + 1) = X.c (X.j + 1) := by
    rw [X.toTY_c, X.toTY_j, show ty + (X.n - ty + X.j + 1) = X.j + 1 + X.n by omega]; exact hn _
  have hL := (Y.L_path hJ).reverse
  rw [hc0, hci] at hL
  have hLe := (Y.L_usesEdge hJ).reverse
  rw [hcj, hcj1] at hLe
  refine ⟨Y.L.reverse, hL, hLe, by rw [List.toFinset_reverse]; exact ht, ?_⟩
  rw [List.toFinset_reverse]
  have hboth := (P.controls_union (S := Y.L.toFinset)).2 ⟨hc, hfar⟩
  refine hboth.mono ?_
  intro z hz
  obtain ⟨s, hs, rfl⟩ := (X.hC.onFace_iff z).1 hz
  rcases Nat.lt_or_ge ty s with h | h
  · right
    exact (X.toTY_Ex hty hyc _).2 ⟨s - ty, by omega, by rw [X.toTY_i]; omega,
      by rw [X.toTY_c]; congr 1; omega⟩
  · left
    refine ⟨X.n - ty + s, by rw [X.toTY_i]; omega, by rw [X.toTY_n]; omega, ?_⟩
    show Y.c (X.n - ty + s) = _
    rw [X.toTY_c, show ty + (X.n - ty + s) = s + X.n by omega]
    exact hn s

end OzStep1

 

theorem OzStep1.ozeki_fin (X : P.OzStep1)
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ TYIIaProp Q ∧ TYIIbProp Q) :
    ∃ L, P.IsPathFT L (X.c 0) X.y ∧ UsesEdge L (X.c X.j) (X.c (X.j + 1)) ∧
      P.IsTutte L.toFinset ∧ P.Controls L.toFinset {z | P.OnFace X.u0 X.v0 z} :=
  X.ozeki_fin_ty X.hty X.hyc hIH

end PGraph

end GNW
end Source_PlanarOzekiFin
