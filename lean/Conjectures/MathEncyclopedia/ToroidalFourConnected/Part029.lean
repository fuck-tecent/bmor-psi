import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part006
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part021
import Mathlib.Data.List.GetD

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscOuterList
open Classical

namespace GNW

namespace OuterP

variable {V : Type*}

 
def Tri (Q : List V) (ω p v n : V) : Prop :=
  ∃ j < Q.length, (ω :: Q).getD j ω = p ∧ Q.getD j ω = v ∧ Q.getD (j + 1) ω = n

 
def splice (Q P : List V) (i j : ℕ) : List V := Q.take (i + 1) ++ P ++ Q.drop j

section list

variable {Q P : List V} {ω : V}

private lemma gd {l : List V} {n : ℕ} {d : V} (hn : n < l.length) : l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

private lemma gd_none {l : List V} {n : ℕ} {d : V} (hn : l.length ≤ n) : l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn, Option.getD_none]

lemma tri_index {j : ℕ} (hj : j < Q.length) :
    Tri Q ω ((ω :: Q).getD j ω) (Q.getD j ω) (Q.getD (j + 1) ω) :=
  ⟨j, hj, rfl, rfl, rfl⟩

lemma getD_mem {j : ℕ} (hj : j < Q.length) : Q.getD j ω ∈ Q := by
  rw [gd hj]; exact List.getElem_mem hj

lemma tri_mem {p v n : V} (h : Tri Q ω p v n) : v ∈ Q := by
  obtain ⟨j, hj, -, rfl, -⟩ := h
  exact getD_mem hj

lemma exists_index_of_mem {v : V} (h : v ∈ Q) : ∃ j < Q.length, Q.getD j ω = v := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  exact ⟨j, hj, gd hj⟩

lemma index_inj (hQ : Q.Nodup) {j j' : ℕ} (hj : j < Q.length) (hj' : j' < Q.length)
    (h : Q.getD j ω = Q.getD j' ω) : j = j' := by
  rw [gd hj, gd hj'] at h
  exact hQ.getElem_inj_iff.1 h

lemma splice_length {i j : ℕ} (hij : i < j) (hj : j ≤ Q.length) :
    (splice Q P i j).length = i + 1 + P.length + (Q.length - j) := by
  simp only [splice, List.length_append, List.length_take, List.length_drop]
  omega

 
private lemma splice_getD_le {i j m : ℕ} {d : V} (hm : m ≤ i) (hmQ : m < Q.length) :
    (splice Q P i j).getD m d = Q.getD m d := by
  rw [splice, List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_take]; omega),
    List.getElem?_take_of_lt (by omega)]

 
private lemma splice_getD_ge {i j m : ℕ} {d : V} (hi : i < Q.length) (hm : j ≤ m) :
    (splice Q P i j).getD (i + 1 + P.length + (m - j)) d = Q.getD m d := by
  have hL : (Q.take (i + 1) ++ P).length = i + 1 + P.length := by
    simp only [List.length_append, List.length_take]; omega
  have e : i + 1 + P.length + (m - j) = (Q.take (i + 1) ++ P).length + (m - j) := by rw [hL]
  rw [e, splice, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_drop,
    Nat.add_sub_of_le hm]

 
private lemma splice_getD_mid {i j k : ℕ} {d : V} (hi : i < Q.length) (hk : k < P.length) :
    (splice Q P i j).getD (i + 1 + k) d = P.getD k d := by
  have hT : (Q.take (i + 1)).length = i + 1 := by simp only [List.length_take]; omega
  have e : i + 1 + k = (Q.take (i + 1)).length + k := by rw [hT]
  rw [e, splice, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

lemma mem_splice {i j : ℕ} {z : V} (h : z ∈ splice Q P i j) : z ∈ Q ∨ z ∈ P := by
  simp only [splice, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (List.mem_of_mem_take h)
  · exact Or.inr h
  · exact Or.inl (List.mem_of_mem_drop h)

lemma mem_splice_of_le {i j l : ℕ} (hl : l ≤ i) (hlQ : l < Q.length) :
    Q.getD l ω ∈ splice Q P i j := by
  rw [gd hlQ]
  have h : Q[l] ∈ Q.take (i + 1) := by
    rw [List.mem_iff_getElem?]
    exact ⟨l, by rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlQ]⟩
  exact List.mem_append_left _ (List.mem_append_left _ h)

lemma mem_splice_of_ge {i j l : ℕ} (hl : j ≤ l) (hlQ : l < Q.length) :
    Q.getD l ω ∈ splice Q P i j := by
  rw [gd hlQ]
  have h : Q[l] ∈ Q.drop j := by
    rw [List.mem_iff_getElem?]
    exact ⟨l - j, by rw [List.getElem?_drop, Nat.add_sub_of_le hl, List.getElem?_eq_getElem hlQ]⟩
  exact List.mem_append_right _ h

lemma mem_splice_of_mem {i j : ℕ} {z : V} (hz : z ∈ P) : z ∈ splice Q P i j :=
  List.mem_append_left _ (List.mem_append_right _ hz)

 
lemma not_mem_splice (hQ : Q.Nodup) (hP : ∀ z ∈ P, z ∉ Q) {i j l : ℕ} (hl1 : i < l)
    (hl2 : l < j) (hj : j < Q.length) : Q.getD l ω ∉ splice Q P i j := by
  have hlQ : l < Q.length := by omega
  rw [gd hlQ]
  intro hmem
  simp only [splice, List.mem_append] at hmem
  rcases hmem with (h1 | h1) | h1
  · obtain ⟨m, hm, he⟩ := List.getElem_of_mem h1
    rw [List.getElem_take] at he
    have := hQ.getElem_inj_iff.1 he
    simp only [List.length_take] at hm
    omega
  · exact hP _ h1 (List.getElem_mem _)
  · obtain ⟨m, hm, he⟩ := List.getElem_of_mem h1
    rw [List.getElem_drop] at he
    have := hQ.getElem_inj_iff.1 he
    omega

lemma splice_tri_lt {i j l : ℕ} (hij : i < j) (hj : j < Q.length) (hl : l < i) :
    Tri (splice Q P i j) ω ((ω :: Q).getD l ω) (Q.getD l ω) (Q.getD (l + 1) ω) := by
  refine ⟨l, by rw [splice_length hij hj.le]; omega, ?_, splice_getD_le (by omega) (by omega),
    splice_getD_le (by omega) (by omega)⟩
  cases l with
  | zero => rw [List.getD_cons_zero, List.getD_cons_zero]
  | succ l =>
    rw [List.getD_cons_succ, List.getD_cons_succ, splice_getD_le (by omega) (by omega)]

lemma splice_tri_gt {i j l : ℕ} (hij : i < j) (hj : j < Q.length) (hl : j < l)
    (hlQ : l < Q.length) :
    Tri (splice Q P i j) ω ((ω :: Q).getD l ω) (Q.getD l ω) (Q.getD (l + 1) ω) := by
  have hi : i < Q.length := by omega
  refine ⟨i + 1 + P.length + (l - j), by rw [splice_length hij hj.le]; omega, ?_,
    splice_getD_ge hi hl.le, ?_⟩
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have e : i + 1 + P.length + (l' + 1 - j) = (i + 1 + P.length + (l' - j)) + 1 := by omega
    rw [e, List.getD_cons_succ, List.getD_cons_succ, splice_getD_ge hi (by omega)]
  · have e : i + 1 + P.length + (l - j) + 1 = i + 1 + P.length + (l + 1 - j) := by omega
    rw [e, splice_getD_ge hi (by omega)]

lemma splice_tri_i {i j : ℕ} (hij : i < j) (hj : j < Q.length) :
    Tri (splice Q P i j) ω ((ω :: Q).getD i ω) (Q.getD i ω) ((P ++ [Q.getD j ω]).getD 0 ω) := by
  have hi : i < Q.length := by omega
  refine ⟨i, by rw [splice_length hij hj.le]; omega, ?_, splice_getD_le le_rfl hi, ?_⟩
  · cases i with
    | zero => rw [List.getD_cons_zero, List.getD_cons_zero]
    | succ i =>
      rw [List.getD_cons_succ, List.getD_cons_succ, splice_getD_le (by omega) (by omega)]
  · cases P with
    | nil =>
      have h := splice_getD_ge (P := []) (j := j) (m := j) (d := ω) hi le_rfl
      rw [List.length_nil, Nat.sub_self, Nat.add_zero, Nat.add_zero] at h
      rw [h, List.nil_append, List.getD_cons_zero]
    | cons p P =>
      have h := splice_getD_mid (P := p :: P) (j := j) (k := 0) (d := ω) hi
        (by simp only [List.length_cons]; omega)
      rw [Nat.add_zero] at h
      rw [h, List.cons_append, List.getD_cons_zero, List.getD_cons_zero]

lemma splice_tri_j {i j : ℕ} (hij : i < j) (hj : j < Q.length) :
    Tri (splice Q P i j) ω (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _)) (Q.getD j ω)
      (Q.getD (j + 1) ω) := by
  have hi : i < Q.length := by omega
  refine ⟨i + 1 + P.length + (j - j), by rw [splice_length hij hj.le]; omega, ?_,
    splice_getD_ge hi le_rfl, ?_⟩
  · have e : i + 1 + P.length + (j - j) = (i + P.length) + 1 := by omega
    rw [e, List.getD_cons_succ]
    obtain rfl | ⟨P', p, rfl⟩ : P = [] ∨ ∃ P' p, P = P' ++ [p] := by
      rcases List.eq_nil_or_concat P with h | ⟨P', p, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨P', p, by rw [h, List.concat_eq_append]⟩
    · rw [List.length_nil, Nat.add_zero, splice_getD_le le_rfl hi, List.getLast_singleton]
    · have h := splice_getD_mid (P := P' ++ [p]) (j := j) (k := P'.length) (d := ω) hi
        (by simp only [List.length_append, List.length_singleton]; omega)
      have e2 : i + (P' ++ [p]).length = i + 1 + P'.length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [e2, h]
      show _ = ((Q.getD i ω :: P') ++ [p]).getLast (by simp)
      rw [List.getLast_concat]
      all_goals simp
  · have e : i + 1 + P.length + (j - j) + 1 = i + 1 + P.length + (j + 1 - j) := by omega
    rw [e, splice_getD_ge hi (by omega)]

end list

section graph

variable (G : PGraph V) {Q P : List V} {ω a b : V}

lemma getD_zero_of_pathFT (hQ : G.IsPathFT Q a b) : Q.getD 0 ω = a := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hQ.2.1
  exact List.getD_cons_zero

lemma getD_last_of_pathFT (hQ : G.IsPathFT Q a b) : Q.getD (Q.length - 1) ω = b := by
  rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hQ.2.2, Option.getD_some]

lemma adj_getD_succ (hQ : G.IsPath Q) {l : ℕ} (hl : l + 1 < Q.length) :
    G.adj (Q.getD l ω) (Q.getD (l + 1) ω) := by
  rw [gd (by omega), gd hl]
  exact List.isChain_iff_getElem.1 hQ.2.1 l hl

 
lemma tri_props (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q) (hωa : G.adj ω a) (hωb : G.adj ω b)
    (hab : a ≠ b) {p v n : V} (h : Tri Q ω p v n) :
    G.adj v p ∧ G.adj v n ∧ p ≠ n ∧ v ≠ ω ∧ (p = ω ∨ p ∈ Q) ∧ (n = ω ∨ n ∈ Q) := by
  obtain ⟨j, hj, rfl, rfl, rfl⟩ := h
  have h2 := hQ.two_le_length hab
  have hv : Q.getD j ω ∈ Q := getD_mem hj
  have hvω : Q.getD j ω ≠ ω := fun e => hQω (e ▸ hv)
  have hp : G.adj (Q.getD j ω) ((ω :: Q).getD j ω) ∧
      ((ω :: Q).getD j ω = ω ∨ (ω :: Q).getD j ω ∈ Q) := by
    cases j with
    | zero =>
      rw [List.getD_cons_zero, getD_zero_of_pathFT G hQ]
      exact ⟨G.adj_symm hωa, Or.inl rfl⟩
    | succ j =>
      rw [List.getD_cons_succ]
      exact ⟨G.adj_symm (adj_getD_succ G hQ.1 hj), Or.inr (getD_mem (by omega))⟩
  have hn : G.adj (Q.getD j ω) (Q.getD (j + 1) ω) ∧
      (Q.getD (j + 1) ω = ω ∨ Q.getD (j + 1) ω ∈ Q) := by
    by_cases hj1 : j + 1 < Q.length
    · exact ⟨adj_getD_succ G hQ.1 hj1, Or.inr (getD_mem hj1)⟩
    · have e : j = Q.length - 1 := by omega
      rw [gd_none (l := Q) (n := j + 1) (by omega)]
      refine ⟨?_, Or.inl rfl⟩
      rw [e, getD_last_of_pathFT G hQ]
      exact G.adj_symm hωb
  refine ⟨hp.1, hn.1, ?_, hvω, hp.2, hn.2⟩
  cases j with
  | zero =>
    rw [List.getD_cons_zero]
    intro e
    exact hQω (by rw [e]; exact getD_mem (by omega))
  | succ j =>
    rw [List.getD_cons_succ]
    intro e
    by_cases hj1 : j + 1 + 1 < Q.length
    · have := index_inj hQ.1.nodup (by omega) hj1 e
      omega
    · rw [gd_none (l := Q) (n := j + 1 + 1) (by omega)] at e
      exact hQω (by rw [← e]; exact getD_mem (by omega))

 
lemma splice_isPathFT (hQ : G.IsPathFT Q a b) {i j : ℕ} (hij : i < j) (hj : j < Q.length)
    (hP : ∀ z ∈ P, z ∈ G.verts ∧ z ∉ Q) (hPnd : P.Nodup)
    (hch : ((Q.getD i ω) :: (P ++ [Q.getD j ω])).IsChain G.adj) :
    G.IsPathFT (splice Q P i j) a b := by
  have hi : i < Q.length := by omega
  have hQnd := hQ.1.nodup
  have htake : Q.take (i + 1) = Q.take i ++ [Q.getD i ω] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, gd hi]; rfl
  have hdrop : Q.drop j = Q.getD j ω :: Q.drop (j + 1) := by
    rw [gd hj]; exact List.drop_eq_getElem_cons hj
  have hsub : List.Sublist (Q.take (i + 1) ++ Q.drop j) Q := by
    have h1 : List.Sublist (Q.drop j) (Q.drop (i + 1)) := by
      have e : Q.drop j = (Q.drop (i + 1)).drop (j - (i + 1)) := by
        rw [List.drop_drop]; congr 1; omega
      rw [e]; exact List.drop_sublist _ _
    have h2 := h1.append_left (Q.take (i + 1))
    rwa [List.take_append_drop] at h2
  have hTD := hQnd.sublist hsub
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [splice_length hij hj.le, List.length_nil] at this
    omega
  · have e : splice Q P i j =
        Q.take i ++ [Q.getD i ω] ++ ((P ++ [Q.getD j ω]) ++ Q.drop (j + 1)) := by
      rw [splice, htake, hdrop]; simp
    have c1 : (Q.take i ++ [Q.getD i ω]).IsChain G.adj := by
      rw [← htake]; exact hQ.1.isChain.subsegment (List.take_prefix _ _).isInfix
    have c3 : ((Q.getD i ω :: P) ++ [Q.getD j ω]).IsChain G.adj := by
      rw [List.cons_append]; exact hch
    have c4 : ([Q.getD j ω] ++ Q.drop (j + 1)).IsChain G.adj := by
      rw [List.singleton_append, ← hdrop]
      exact hQ.1.isChain.subsegment (List.drop_suffix _ _).isInfix
    have e2 : [Q.getD i ω] ++ ((P ++ [Q.getD j ω]) ++ Q.drop (j + 1)) =
        (Q.getD i ω :: P) ++ [Q.getD j ω] ++ Q.drop (j + 1) := by simp
    have c2 : ([Q.getD i ω] ++ ((P ++ [Q.getD j ω]) ++ Q.drop (j + 1))).IsChain G.adj := by
      rw [e2]; exact c3.append_overlap c4 (List.cons_ne_nil _ _)
    rw [e]; exact c1.append_overlap c2 (List.cons_ne_nil _ _)
  · obtain ⟨hT, hD, hTDd⟩ := List.nodup_append.1 hTD
    rw [splice, List.nodup_append, List.nodup_append]
    refine ⟨⟨hT, hPnd, ?_⟩, hD, ?_⟩
    · intro x hx y hy e
      subst e
      exact (hP x hy).2 (List.mem_of_mem_take hx)
    · intro x hx y hy e
      subst e
      rcases List.mem_append.1 hx with hx | hx
      · exact hTDd x hx x hy rfl
      · exact (hP x hx).2 (List.mem_of_mem_drop hy)
  · intro z hz
    rcases mem_splice hz with hz | hz
    · exact hQ.mem_verts hz
    · exact (hP z hz).1
  · simp [splice, List.head?_take, hQ.2.1]
  · simp [splice, List.getLast?_drop, hQ.2.2, Nat.not_le.2 hj]

 

lemma reachIn_firstHit {A B : Set V} {x y : V} (h : G.ReachIn A x y) (hx : x ∉ B) :
    G.ReachIn {z | z ∈ A ∧ z ∉ B} x y ∨
      ∃ z w, G.ReachIn {z | z ∈ A ∧ z ∉ B} x z ∧ z ∉ B ∧ G.adj z w ∧ w ∈ A ∧ w ∈ B := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail c d _ hcd ih =>
    rcases ih with ih | ih
    · have hc : c ∉ B := by
        by_cases hxc : x = c
        · exact hxc ▸ hx
        · exact (show c ∈ A ∧ c ∉ B from (G.reachIn_mem_right ih hxc).1).2
      by_cases hd : d ∈ B
      · exact Or.inr ⟨c, d, ih, hc, hcd.1, hcd.2.2, hd⟩
      · exact Or.inl (Relation.ReflTransGen.tail ih ⟨hcd.1, ⟨hcd.2.1, hc⟩, ⟨hcd.2.2, hd⟩⟩)
    · exact Or.inr ih

 
lemma reachIn_restrict {A B : Set V} {x y : V} (h : G.ReachIn A x y) (hx : x ∈ B)
    (hB : ∀ z ∈ A, G.ReachIn A x z → z ∈ B) : G.ReachIn B x y := by
  unfold PGraph.ReachIn at h hB ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d hxc hcd ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨hcd.1, hB c hcd.2.1 hxc, hB d hcd.2.2 (Relation.ReflTransGen.tail hxc hcd)⟩

 
lemma iff_of_reachIn {A : Set V} (s : V → Prop)
    (hs : ∀ u w, G.adj u w → u ∈ A → w ∈ A → (s u ↔ s w)) {x y : V} (h : G.ReachIn A x y) :
    s x ↔ s y := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact Iff.rfl
  | @tail c d _ hcd ih => exact ih.trans (hs c d hcd.1 hcd.2.1 hcd.2.2)

end graph

end OuterP

end GNW
end Source_DiscOuterList

section Source_DiscLinkNonCross
namespace GNW

namespace PDisc

variable {V : Type*} {n : ℕ} {D : PDisc V n}

 
theorem Linkage.nonCrossing {P : Pairing n} (L : D.Linkage P) : P.NonCrossing := by
  intro i j hij hjπ hπ
  exact D.crossing hij hjπ hπ (L.isPath i) (L.isPath j) (L.avoid i) (L.avoid j)
    (L.disj i j (ne_of_gt hij) (ne_of_lt hjπ))

end PDisc

end GNW
end Source_DiscLinkNonCross

section Source_TorusFiveDiscWFlip
namespace GNW.FiveFlip

variable {V : Type*}

 
def flipR (E : V → V → Prop) (u v : ℕ → V) (t : ℕ) (a b : V) : Prop :=
  (E a b ∧ ∀ j < t, a ≠ u j) ∨ ∃ j < t, a = u (j + 1) ∧ b = v j ∧ u (j + 1) ≠ v j

variable {E : V → V → Prop} {u v : ℕ → V} {t : ℕ}
  (hout : ∀ a b c, E a b → E a c → b = c)
  (hin : ∀ a b c, E a c → E b c → a = b)
  (hE : ∀ j ≤ t, E (u j) (v j))
  (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)

include hin hE hu in
lemma v_inj {i j : ℕ} (hi : i ≤ t) (hj : j ≤ t) (h : v i = v j) : i = j :=
  hu i hi j hj (hin _ _ _ (hE i hi) (h ▸ hE j hj))

include hout hin hE hu in
 
lemma flip_in_iff (c : V) :
    (∃ x, flipR E u v t x c) ↔ (∃ x, E x c) ∧ ¬ ∃ j < t, c = v j ∧ u (j + 1) = v j := by
  constructor
  · rintro ⟨x, ⟨hxc, hx⟩ | ⟨j, hj, rfl, rfl, hne⟩⟩
    · refine ⟨⟨x, hxc⟩, ?_⟩
      rintro ⟨j, hj, rfl, -⟩
      exact hx j hj (hin _ _ _ hxc (hE j hj.le))
    · refine ⟨⟨u j, hE j hj.le⟩, ?_⟩
      rintro ⟨j', hj', he, hl⟩
      have := v_inj hin hE hu hj.le hj'.le he
      subst this
      exact hne hl
  · rintro ⟨⟨x, hxc⟩, hnl⟩
    by_cases hx : ∀ j < t, x ≠ u j
    · exact ⟨x, Or.inl ⟨hxc, hx⟩⟩
    · push Not at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hc : c = v j := hout _ _ _ hxc (hE j hj.le)
      subst hc
      exact ⟨u (j + 1), Or.inr ⟨j, hj, rfl, rfl, fun h => hnl ⟨j, hj, rfl, h⟩⟩⟩

include hE hu in
 
lemma flip_out_iff (ht : 1 ≤ t) (a : V) :
    (∃ w, flipR E u v t a w) ↔
      (∃ w, E a w) ∧ a ≠ u 0 ∧ ¬ ∃ j, j + 1 < t ∧ a = u (j + 1) ∧ u (j + 1) = v j := by
  constructor
  · rintro ⟨w, ⟨haw, ha⟩ | ⟨j, hj, rfl, rfl, hne⟩⟩
    · refine ⟨⟨w, haw⟩, ha 0 (by omega), ?_⟩
      rintro ⟨j, hj, rfl, -⟩
      exact ha (j + 1) hj rfl
    · refine ⟨⟨v (j + 1), hE (j + 1) (by omega)⟩, fun h => ?_, ?_⟩
      · have := hu (j + 1) (by omega) 0 (by omega) h
        omega
      · rintro ⟨j', hj', he, hl⟩
        have := hu (j + 1) (by omega) (j' + 1) (by omega) he
        have hjj : j = j' := by omega
        subst hjj
        exact hne hl
  · rintro ⟨⟨w, haw⟩, ha0, hnl⟩
    by_cases ha : ∀ j < t, a ≠ u j
    · exact ⟨w, Or.inl ⟨haw, ha⟩⟩
    · push Not at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have hi0 : i ≠ 0 := fun h => ha0 (by rw [h])
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact ⟨v j, Or.inr ⟨j, by omega, rfl, rfl, fun h => hnl ⟨j, hi, rfl, h⟩⟩⟩

include hout hin hE hu in
 
lemma flip_in_unique {a b c : V} (ha : flipR E u v t a c) (hb : flipR E u v t b c) : a = b := by
  rcases ha with ⟨hac, ha⟩ | ⟨j, hj, rfl, rfl, -⟩ <;>
    rcases hb with ⟨hbc, hb⟩ | ⟨j', hj', rfl, hc, -⟩
  · exact hin _ _ _ hac hbc
  · exact absurd (hin _ _ _ hac (hc ▸ hE j' hj'.le)) (ha j' hj')
  · exact absurd (hin _ _ _ hbc (hE j hj.le)) (hb j hj)
  · rw [v_inj hin hE hu hj.le hj'.le hc]

include hout hE hu in
 
lemma flip_out_unique {a b c : V} (hb : flipR E u v t a b) (hc : flipR E u v t a c) :
    b = c ∨ (a = u t ∧ ((b = v t ∧ c = v (t - 1)) ∨ (b = v (t - 1) ∧ c = v t))) := by
  rcases hb with ⟨hab, ha⟩ | ⟨j, hj, rfl, rfl, -⟩ <;>
    rcases hc with ⟨hac, ha'⟩ | ⟨j', hj', he, rfl, -⟩
  · exact Or.inl (hout _ _ _ hab hac)
  · have ht : j' + 1 = t := by
      by_contra hne
      exact ha (j' + 1) (by omega) he
    subst ht
    exact Or.inr ⟨he, Or.inl ⟨hout _ _ _ hab (he ▸ hE (j' + 1) le_rfl), by simp⟩⟩
  · have ht : j + 1 = t := by
      by_contra hne
      exact ha' (j + 1) (by omega) rfl
    subst ht
    exact Or.inr ⟨rfl, Or.inr ⟨by simp, hout _ _ _ hac (hE (j + 1) le_rfl)⟩⟩
  · have := hu (j + 1) (by omega) (j' + 1) (by omega) he
    have hjj : j = j' := by omega
    subst hjj
    exact Or.inl rfl

include hout hin hE hu in
 
lemma flip_bal (ht : 1 ≤ t) {a : V} (ha0 : a ≠ u 0) (hat : a ≠ u t)
    (hbal : (∃ x, E x a) ↔ ∃ w, E a w) :
    (∃ x, flipR E u v t x a) ↔ ∃ w, flipR E u v t a w := by
  rw [flip_in_iff hout hin hE hu, flip_out_iff hE hu ht, hbal]
  have hL : (∃ j < t, a = v j ∧ u (j + 1) = v j) ↔
      ∃ j, j + 1 < t ∧ a = u (j + 1) ∧ u (j + 1) = v j := by
    constructor
    · rintro ⟨j, hj, rfl, hl⟩
      refine ⟨j, ?_, hl.symm, hl⟩
      by_contra h
      have : j + 1 = t := by omega
      subst this
      exact hat hl.symm
    · rintro ⟨j, hj, rfl, hl⟩
      exact ⟨j, by omega, hl, hl⟩
  rw [hL]
  tauto

include hout hin hE hu in
 
lemma flip_end (ht : 1 ≤ t) {c : V} (hend : (∃ x, E x c) → ∀ w, ¬ E c w)
    (hc : ∃ x, flipR E u v t x c) (w : V) : ¬ flipR E u v t c w := by
  intro hcw
  have h1 := ((flip_in_iff hout hin hE hu c).1 hc).1
  have h2 := ((flip_out_iff hE hu ht c).1 ⟨w, hcw⟩).1
  obtain ⟨w', hw'⟩ := h2
  exact hend h1 w' hw'

include hout hin hE hu in
 
lemma flip_u0 (ht : 1 ≤ t) (hx : ∀ x, ¬ E x (u 0)) :
    (∀ w, ¬ flipR E u v t (u 0) w) ∧ ∀ x, ¬ flipR E u v t x (u 0) := by
  refine ⟨fun w hw => ((flip_out_iff hE hu ht (u 0)).1 ⟨w, hw⟩).2.1 rfl, fun x hx' => ?_⟩
  obtain ⟨⟨y, hy⟩, -⟩ := (flip_in_iff hout hin hE hu (u 0)).1 ⟨x, hx'⟩
  exact hx y hy

include hout hin hE hu in
 
lemma flip_ut (ht : 1 ≤ t) (hy : ∀ x, ¬ E x (u t)) :
    (∀ x, ¬ flipR E u v t x (u t)) ∧ flipR E u v t (u t) (v t) ∧
      flipR E u v t (u t) (v (t - 1)) ∧ v t ≠ v (t - 1) ∧
      ∀ w, flipR E u v t (u t) w → w = v t ∨ w = v (t - 1) := by
  have hne_u : ∀ j < t, u t ≠ u j := fun j hj h => by
    have := hu t le_rfl j hj.le h
    omega
  have hloop : u (t - 1 + 1) ≠ v (t - 1) := by
    rw [show t - 1 + 1 = t by omega]
    intro h
    exact hy (u (t - 1)) (h ▸ hE (t - 1) (by omega))
  have h1 : flipR E u v t (u t) (v t) := Or.inl ⟨hE t le_rfl, hne_u⟩
  have h2 : flipR E u v t (u t) (v (t - 1)) :=
    Or.inr ⟨t - 1, by omega, by rw [show t - 1 + 1 = t by omega], rfl, hloop⟩
  refine ⟨fun x hx => ?_, h1, h2, fun h => ?_, fun w hw => ?_⟩
  · obtain ⟨⟨y, hy'⟩, -⟩ := (flip_in_iff hout hin hE hu (u t)).1 ⟨x, hx⟩
    exact hy y hy'
  · have := v_inj hin hE hu le_rfl (by omega) h
    omega
  · rcases flip_out_unique hout hE hu hw h1 with h | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact Or.inl h
    · rcases flip_out_unique hout hE hu hw h2 with h' | ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩
      · exact Or.inr h'
      · exact Or.inl h'
      · exact Or.inr h'
    · exact Or.inr h

end GNW.FiveFlip
end Source_TorusFiveDiscWFlip
