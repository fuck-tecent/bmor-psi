import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace ChungLuFiveVertex

/-! ### Concrete 5-vertex model hypergraphs `P0` (7 edges) and `Q0` (6 edges) -/

def Q0 : Finset (Finset (Fin 5)) :=
  { {3, 0, 1}, {3, 0, 2}, {3, 1, 2}, {4, 0, 1}, {4, 0, 2}, {4, 1, 2} }

def P0 : Finset (Finset (Fin 5)) :=
  insert {3, 4, 0} Q0

lemma card_Q0 : Q0.card = 6 := by decide
lemma card_P0 : P0.card = 7 := by decide

def isT1_5 (H : Finset (Finset (Fin 5))) (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Prop :=
  let (u, v, a, k, c) := t
  u < v ∧ a ≠ u ∧ a ≠ v ∧ k ≠ u ∧ k ≠ v ∧ c ≠ u ∧ c ≠ v ∧
  a ≠ k ∧ c ≠ a ∧ c ≠ k ∧
  ({u, v, k} : Finset (Fin 5)) ∉ H ∧
  ({u, v, c} : Finset (Fin 5)) ∈ H ∧
  ({u, v, a} : Finset (Fin 5)) ∈ H ∧
  ({u, k, a} : Finset (Fin 5)) ∈ H ∧
  ({v, k, a} : Finset (Fin 5)) ∈ H

instance (H : Finset (Finset (Fin 5))) (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :
    Decidable (isT1_5 H t) := by
  unfold isT1_5
  infer_instance

def isT2_5 (H : Finset (Finset (Fin 5))) (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Prop :=
  let (u, v, k, c1, c2) := t
  u < v ∧ k ≠ u ∧ k ≠ v ∧ c1 ≠ u ∧ c1 ≠ v ∧ c2 ≠ u ∧ c2 ≠ v ∧
  c1 ≠ c2 ∧ k ≠ c1 ∧ k ≠ c2 ∧
  ({u, v, k} : Finset (Fin 5)) ∉ H ∧
  ({u, v, c1} : Finset (Fin 5)) ∈ H ∧
  ({u, v, c2} : Finset (Fin 5)) ∈ H

instance (H : Finset (Finset (Fin 5))) (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :
    Decidable (isT2_5 H t) := by
  unfold isT2_5
  infer_instance

def list1P : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [ (0, 1, 3, 2, 4), (0, 1, 4, 2, 3), (0, 2, 3, 1, 4), (0, 2, 4, 1, 3), (1, 2, 3, 0, 4),
    (1, 2, 4, 0, 3), (1, 3, 0, 4, 2), (1, 4, 0, 3, 2), (2, 3, 0, 4, 1), (2, 4, 0, 3, 1) ]

def list2P : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [ (0, 1, 2, 3, 4), (0, 1, 2, 4, 3), (0, 2, 1, 3, 4), (0, 2, 1, 4, 3), (1, 2, 0, 3, 4),
    (1, 2, 0, 4, 3), (1, 3, 4, 0, 2), (1, 3, 4, 2, 0), (1, 4, 3, 0, 2), (1, 4, 3, 2, 0),
    (2, 3, 4, 0, 1), (2, 3, 4, 1, 0), (2, 4, 3, 0, 1), (2, 4, 3, 1, 0) ]

def list1Q : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [ (0, 1, 3, 2, 4), (0, 1, 4, 2, 3), (0, 2, 3, 1, 4), (0, 2, 4, 1, 3), (1, 2, 3, 0, 4),
    (1, 2, 4, 0, 3) ]

def list2Q : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [ (0, 1, 2, 3, 4), (0, 1, 2, 4, 3), (0, 2, 1, 3, 4), (0, 2, 1, 4, 3), (0, 3, 4, 1, 2),
    (0, 3, 4, 2, 1), (0, 4, 3, 1, 2), (0, 4, 3, 2, 1), (1, 2, 0, 3, 4), (1, 2, 0, 4, 3),
    (1, 3, 4, 0, 2), (1, 3, 4, 2, 0), (1, 4, 3, 0, 2), (1, 4, 3, 2, 0), (2, 3, 4, 0, 1),
    (2, 3, 4, 1, 0), (2, 4, 3, 0, 1), (2, 4, 3, 1, 0) ]

lemma list1P_ok : list1P.Nodup ∧ list1P.length = 10 ∧ ∀ t ∈ list1P, isT1_5 P0 t := by decide
lemma list2P_ok : list2P.Nodup ∧ list2P.length = 14 ∧ ∀ t ∈ list2P, isT2_5 P0 t := by decide
lemma list1Q_ok : list1Q.Nodup ∧ list1Q.length = 6 ∧ ∀ t ∈ list1Q, isT1_5 Q0 t := by decide
lemma list2Q_ok : list2Q.Nodup ∧ list2Q.length = 18 ∧ ∀ t ∈ list2Q, isT2_5 Q0 t := by decide

lemma P0_subset_triples : P0 ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 3 := by decide
lemma Q0_subset_triples : Q0 ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 3 := by decide

lemma fin5_cover {u v x y z : Fin 5}
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (hzu : z ≠ u) (hzv : z ≠ v)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({u, v, x, y, z} : Finset (Fin 5)) = Finset.univ := by
  apply Finset.eq_univ_of_card
  have h1 : u ∉ ({v, x, y, z} : Finset (Fin 5)) := by simp [huv, hxu.symm, hyu.symm, hzu.symm]
  have h2 : v ∉ ({x, y, z} : Finset (Fin 5)) := by simp [hxv.symm, hyv.symm, hzv.symm]
  have h3 : x ∉ ({y, z} : Finset (Fin 5)) := by simp [hxy, hxz]
  have h4 : y ∉ ({z} : Finset (Fin 5)) := by simp [hyz]
  have hcard : ({u, v, x, y, z} : Finset (Fin 5)).card = 5 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_singleton]
  simpa using hcard

lemma erase_four_1 {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ({a, b, c, d} : Finset α).erase a = {b, c, d} :=
  Finset.erase_insert (by simp [hab, hac, had])

lemma erase_four_2 {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d) :
    ({a, b, c, d} : Finset α).erase b = {a, c, d} := by
  have heq : ({a, b, c, d} : Finset α) = insert b {a, c, d} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [heq]
  exact Finset.erase_insert (by simp [hab.symm, hbc, hbd])

lemma erase_four_3 {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).erase c = {a, b, d} := by
  have heq : ({a, b, c, d} : Finset α) = insert c {a, b, d} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [heq]
  exact Finset.erase_insert (by simp [hac.symm, hbc.symm, hcd])

lemma erase_four_4 {α : Type*} [DecidableEq α] {a b c d : α}
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).erase d = {a, b, c} := by
  have heq : ({a, b, c, d} : Finset α) = insert d {a, b, c} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [heq]
  exact Finset.erase_insert (by simp [had.symm, hbd.symm, hcd.symm])

lemma sq_sum_le_card_mul_sum_sq_rat {α : Type*} (s : Finset α) (f : α → ℚ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℚ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : (0 : ℚ) ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : (∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2) =
      2 * ((s.card : ℚ) * ∑ x ∈ s, (f x) ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have h1 : ∀ x ∈ s, (∑ y ∈ s, (f x - f y) ^ 2) =
        (s.card : ℚ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      have : ∀ y ∈ s, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 := fun y _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcross : (∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y) = 2 * (∑ x ∈ s, f x) ^ 2 := by
      rw [← Finset.sum_mul]
      have : (∑ x ∈ s, 2 * f x) = 2 * ∑ x ∈ s, f x := by rw [Finset.mul_sum]
      rw [this]; ring
    rw [hcross]; ring
  linarith

/-! ### Core definitions on `Fin N` -/

section Main

variable {N : ℕ}

def Pairs (N : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard 2

def Fives (N : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard 5

def NonEdges (F : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e => e ∉ F)

def Kedge (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)

def Kbar (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∉ F)

def deg (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) : ℕ :=
  (Kedge F p).card

def dbar (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) : ℕ :=
  (Kbar F p).card

def Apices (F : Finset (Finset (Fin N))) (e : Finset (Fin N)) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter (fun a =>
    a ∉ e ∧ ∀ e' ∈ (insert a e).powersetCard 3, e' ≠ e → e' ∈ F)

def alpha (F : Finset (Finset (Fin N))) (e : Finset (Fin N)) : ℕ :=
  (Apices F e).card

def Wset (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter (fun ak =>
    ak.1 ∉ p ∧ ak.2 ∉ p ∧ ak.1 ≠ ak.2 ∧ insert ak.2 p ∉ F ∧
    (∀ e ∈ (insert ak.1 (insert ak.2 p)).powersetCard 3, e ≠ insert ak.2 p → e ∈ F))

def W (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) : ℕ :=
  (Wset F p).card

def w (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) : ℚ :=
  (W F p : ℚ) / (dbar F p : ℚ)

lemma W_eq_sum_alpha (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) :
    W F p = ∑ k ∈ Kbar F p, alpha F (insert k p) := by
  classical
  unfold W Wset Kbar alpha Apices
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with hk
  · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    have hiff :
        (a ∉ p ∧ k ∉ p ∧ a ≠ k ∧ insert k p ∉ F ∧
          ∀ e ∈ (insert a (insert k p)).powersetCard 3, e ≠ insert k p → e ∈ F) ↔
        (a ∉ insert k p ∧
          ∀ e ∈ (insert a (insert k p)).powersetCard 3, e ≠ insert k p → e ∈ F) := by
      simp only [Finset.mem_insert, not_or, hk.1, hk.2]
      tauto
    exact if_congr hiff rfl rfl
  · apply Finset.sum_eq_zero
    intro a _
    split_ifs with h
    · exact absurd ⟨h.2.1, h.2.2.2.1⟩ hk
    · rfl

lemma W_eq_zero_of_dbar_eq_zero (F : Finset (Finset (Fin N))) (p : Finset (Fin N))
    (h0 : dbar F p = 0) : W F p = 0 := by
  rw [W_eq_sum_alpha]
  have hempty : Kbar F p = ∅ := Finset.card_eq_zero.mp h0
  simp [hempty]

lemma dbar_mul_w (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) :
    (dbar F p : ℚ) * w F p = (W F p : ℚ) := by
  unfold w
  by_cases h0 : dbar F p = 0
  · simp [h0, W_eq_zero_of_dbar_eq_zero F p h0]
  · have hne : (dbar F p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    field_simp [hne]

lemma mem_Kedge_of_mem_Wset (F : Finset (Finset (Fin N))) {p : Finset (Fin N)}
    (hp : p.card = 2) {ak : Fin N × Fin N} (hak : ak ∈ Wset F p) :
    ak.1 ∈ Kedge F p := by
  classical
  rcases Finset.mem_filter.mp hak with ⟨_, ha, hk, hne, _, hall⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ?_⟩
  apply hall (insert ak.1 p)
  · rw [Finset.mem_powersetCard]
    refine ⟨?_, by rw [Finset.card_insert_of_notMem ha, hp]⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxp
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxp)
  · intro heq
    have hmem : ak.1 ∈ insert ak.2 p := heq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h | hmemp
    · exact hne h
    · exact ha hmemp

lemma one_le_deg_of_W_pos (F : Finset (Finset (Fin N))) {p : Finset (Fin N)}
    (hp : p.card = 2) (hpos : 0 < W F p) : 1 ≤ deg F p := by
  obtain ⟨ak, hak⟩ := Finset.card_pos.mp hpos
  exact Finset.card_pos.mpr ⟨ak.1, mem_Kedge_of_mem_Wset F hp hak⟩

lemma cauchy_pair (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) :
    (dbar F p : ℚ) * (w F p) ^ 2 ≤
      ∑ k ∈ Kbar F p, (alpha F (insert k p) : ℚ) ^ 2 := by
  classical
  by_cases h0 : dbar F p = 0
  · have hempty : Kbar F p = ∅ := Finset.card_eq_zero.mp h0
    simp [h0, hempty]
  · have hpos : (0 : ℚ) < (dbar F p : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hcs := sq_sum_le_card_mul_sum_sq_rat (Kbar F p)
      (fun k => (alpha F (insert k p) : ℚ))
    have hsum : (∑ k ∈ Kbar F p, (alpha F (insert k p) : ℚ)) = (W F p : ℚ) := by
      rw [W_eq_sum_alpha]; push_cast; rfl
    rw [hsum] at hcs
    change (W F p : ℚ) ^ 2 ≤ (dbar F p : ℚ) * ∑ k ∈ Kbar F p, (alpha F (insert k p) : ℚ) ^ 2 at hcs
    unfold w
    have hne : (dbar F p : ℚ) ≠ 0 := ne_of_gt hpos
    have hrew : (dbar F p : ℚ) * ((W F p : ℚ) / (dbar F p : ℚ)) ^ 2 =
        (W F p : ℚ) ^ 2 / (dbar F p : ℚ) := by
      field_simp [hne]
    rw [hrew, div_le_iff₀ hpos]
    linarith

lemma pair_lhs_bound (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) :
    (dbar F p : ℚ) * w F p * ((4 : ℚ) * w F p - 3) ≤
      (4 : ℚ) * ((∑ k ∈ Kbar F p, alpha F (insert k p) * (alpha F (insert k p) - 1) : ℕ) : ℚ) +
        (W F p : ℚ) := by
  have hdw := dbar_mul_w F p
  have hcs := cauchy_pair F p
  have hsum : (∑ k ∈ Kbar F p, (alpha F (insert k p) : ℚ)) = (W F p : ℚ) := by
    rw [W_eq_sum_alpha]; push_cast; rfl
  have hsub : ((∑ k ∈ Kbar F p, alpha F (insert k p) * (alpha F (insert k p) - 1) : ℕ) : ℚ) =
      (∑ k ∈ Kbar F p, (alpha F (insert k p) : ℚ) ^ 2) - (W F p : ℚ) := by
    rw [← hsum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    cases h : alpha F (insert k p) with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have hrew : (dbar F p : ℚ) * w F p * ((4 : ℚ) * w F p - 3) =
      4 * ((dbar F p : ℚ) * (w F p) ^ 2 - (W F p : ℚ)) + (W F p : ℚ) := by
    calc (dbar F p : ℚ) * w F p * ((4 : ℚ) * w F p - 3)
        = 4 * (dbar F p : ℚ) * (w F p) ^ 2 - 3 * ((dbar F p : ℚ) * w F p) := by ring
      _ = 4 * (dbar F p : ℚ) * (w F p) ^ 2 - 3 * (W F p : ℚ) := by rw [hdw]
      _ = 4 * ((dbar F p : ℚ) * (w F p) ^ 2 - (W F p : ℚ)) + (W F p : ℚ) := by ring
  rw [hrew, hsub]
  linarith

lemma pair_rhs_rewrite (F : Finset (Finset (Fin N))) {p : Finset (Fin N)} (hp : p.card = 2) :
    (deg F p : ℚ) * (dbar F p : ℚ) * ((deg F p : ℚ) + w F p - 1) =
      (W F p : ℚ) + (((deg F p - 1) * W F p : ℕ) : ℚ) +
        ((dbar F p * (deg F p * (deg F p - 1)) : ℕ) : ℚ) := by
  have hdw := dbar_mul_w F p
  have hdegW : (deg F p : ℚ) * (W F p : ℚ) = (W F p : ℚ) + (((deg F p - 1) * W F p : ℕ) : ℚ) := by
    rcases Nat.eq_zero_or_pos (W F p) with hW0 | hWpos
    · simp [hW0]
    · have h1 : 1 ≤ deg F p := one_le_deg_of_W_pos F hp hWpos
      have hnat : deg F p * W F p = W F p + (deg F p - 1) * W F p := by
        calc deg F p * W F p = (1 + (deg F p - 1)) * W F p := by rw [Nat.add_sub_of_le h1]
          _ = W F p + (deg F p - 1) * W F p := by ring
      exact_mod_cast hnat
  have hdeg2 : (deg F p : ℚ) * ((deg F p : ℚ) - 1) = ((deg F p * (deg F p - 1) : ℕ) : ℚ) := by
    cases h : deg F p with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  calc (deg F p : ℚ) * (dbar F p : ℚ) * ((deg F p : ℚ) + w F p - 1)
      = (deg F p : ℚ) * ((dbar F p : ℚ) * w F p) +
          (dbar F p : ℚ) * ((deg F p : ℚ) * ((deg F p : ℚ) - 1)) := by ring
    _ = (deg F p : ℚ) * (W F p : ℚ) +
          (dbar F p : ℚ) * ((deg F p * (deg F p - 1) : ℕ) : ℚ) := by rw [hdw, hdeg2]
    _ = (W F p : ℚ) + (((deg F p - 1) * W F p : ℕ) : ℚ) +
          ((dbar F p * (deg F p * (deg F p - 1)) : ℕ) : ℚ) := by
        rw [hdegW]; push_cast; ring

/-! ### Double-counting non-edges over pairs -/

lemma sum_Kbar_eq_sum_NonEdges_filter (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → ℕ) {p : Finset (Fin N)} (hp : p.card = 2) :
    (∑ k ∈ Kbar F p, g (insert k p)) =
      ∑ e ∈ (NonEdges F).filter (fun e => p ⊆ e), g e := by
  classical
  refine Finset.sum_bij (fun k _ => insert k p) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hkp, hnotF⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hkp, hp]⟩, hnotF⟩,
      Finset.subset_insert _ _⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hmem : k₁ ∈ insert k₂ p := heq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with rfl | hmemp
    · rfl
    · exact absurd hmemp (Finset.mem_filter.mp hk₁).2.1
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heNE, hpe⟩
    rcases Finset.mem_filter.mp heNE with ⟨he3, hnotF⟩
    have hecard : e.card = 3 := (Finset.mem_powersetCard.mp he3).2
    have hdiff : (e \ p).card = 1 := by
      rw [Finset.card_sdiff_of_subset hpe, hecard, hp]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hdiff
    have hkm : k ∈ e \ p := hk.symm ▸ Finset.mem_singleton_self _
    rcases Finset.mem_sdiff.mp hkm with ⟨hke, hkp⟩
    have hins : insert k p = e := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hke hpe) (by rw [hecard, Finset.card_insert_of_notMem hkp, hp])
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkp, hins ▸ hnotF⟩, hins⟩
  · intro _ _; rfl

lemma sum_pairs_Kbar (F : Finset (Finset (Fin N))) (g : Finset (Fin N) → ℕ) :
    (∑ p ∈ Pairs N, ∑ k ∈ Kbar F p, g (insert k p)) =
      3 * ∑ e ∈ NonEdges F, g e := by
  classical
  calc
    (∑ p ∈ Pairs N, ∑ k ∈ Kbar F p, g (insert k p))
      = ∑ p ∈ Pairs N, ∑ e ∈ (NonEdges F).filter (fun e => p ⊆ e), g e := by
          apply Finset.sum_congr rfl
          intro p hp
          exact sum_Kbar_eq_sum_NonEdges_filter F g (Finset.mem_powersetCard.mp hp).2
    _ = ∑ p ∈ Pairs N, ∑ e ∈ NonEdges F, if p ⊆ e then g e else 0 := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_filter]
    _ = ∑ e ∈ NonEdges F, ∑ p ∈ Pairs N, if p ⊆ e then g e else 0 := Finset.sum_comm
    _ = ∑ e ∈ NonEdges F, 3 * g e := by
          apply Finset.sum_congr rfl
          intro e he
          have he3 : e.card = 3 :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
          rw [← Finset.sum_filter, Finset.sum_const]
          have hfilt : (Pairs N).filter (fun p => p ⊆ e) = e.powersetCard 2 := by
            ext p
            simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and]
            tauto
          rw [hfilt, Finset.card_powersetCard, he3]
          simp [Nat.choose]
    _ = 3 * ∑ e ∈ NonEdges F, g e := by rw [← Finset.mul_sum]

/-! ### 5-vertex double-apex classification into Types P and Q -/

def HasDoubleApex (F : Finset (Finset (Fin N))) (U : Finset (Fin N)) : Prop :=
  ∃ e ∈ U.powersetCard 3, e ∉ F ∧ ∀ a ∈ U \ e, a ∈ Apices F e

instance instDecidableHasDoubleApex (F : Finset (Finset (Fin N))) :
    DecidablePred (HasDoubleApex F) := fun U => by
  unfold HasDoubleApex
  infer_instance

lemma at_most_one_bridge (F : Finset (Finset (Fin N)))
    (hfree : ∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F)
    {e : Finset (Fin N)} (_he : e.card = 3)
    {a b : Fin N} (ha : a ∈ Apices F e) (hb : b ∈ Apices F e) (hab : a ≠ b) :
    (e.filter (fun x => ({a, b, x} : Finset (Fin N)) ∈ F)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  rcases Finset.mem_filter.mp hx with ⟨hxe, habx⟩
  rcases Finset.mem_filter.mp hy with ⟨hye, haby⟩
  rcases Finset.mem_filter.mp ha with ⟨_, hae, haall⟩
  rcases Finset.mem_filter.mp hb with ⟨_, hbe, hball⟩
  have hax : a ≠ x := fun h => hae (h ▸ hxe)
  have hay : a ≠ y := fun h => hae (h ▸ hye)
  have hbx : b ≠ x := fun h => hbe (h ▸ hxe)
  have hby : b ≠ y := fun h => hbe (h ▸ hye)
  let S : Finset (Fin N) := {a, b, x, y}
  have hScard : S.card = 4 := by
    have h1 : a ∉ ({b, x, y} : Finset (Fin N)) := by simp [hab, hax, hay]
    have h2 : b ∉ ({x, y} : Finset (Fin N)) := by simp [hbx, hby]
    have h3 : x ∉ ({y} : Finset (Fin N)) := by simp [hxy]
    simp only [S, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  apply hfree S hScard
  intro t ht
  rcases Finset.mem_powersetCard.mp ht with ⟨htS, ht3⟩
  have hdiff : (S \ t).card = 1 := by rw [Finset.card_sdiff_of_subset htS, hScard, ht3]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
  have hwS : w ∈ S := (Finset.mem_sdiff.mp (hw.symm ▸ Finset.mem_singleton_self w)).1
  have ht_eq : t = S.erase w := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      refine Finset.mem_erase.mpr ⟨?_, htS hz⟩
      intro hzw
      have : w ∉ t := (Finset.mem_sdiff.mp (hw.symm ▸ Finset.mem_singleton_self w)).2
      exact this (hzw ▸ hz)
    · rw [Finset.card_erase_of_mem hwS, hScard, ht3]
  have hSmem : w = a ∨ w = b ∨ w = x ∨ w = y := by simpa [S] using hwS
  rcases hSmem with rfl | rfl | rfl | rfl
  · have hteq : t = {b, x, y} := ht_eq.trans (erase_four_1 hab hax hay)
    rw [hteq]
    apply hball
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hxe
        · exact Finset.mem_insert_of_mem hye
      · have h1 : b ∉ ({x, y} : Finset (Fin N)) := by simp [hbx, hby]
        have h2 : x ∉ ({y} : Finset (Fin N)) := by simp [hxy]
        simp [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
    · intro heq; exact hbe (heq ▸ Finset.mem_insert_self _ _)
  · have hteq : t = {a, x, y} := ht_eq.trans (erase_four_2 hab hbx hby)
    rw [hteq]
    apply haall
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hxe
        · exact Finset.mem_insert_of_mem hye
      · have h1 : a ∉ ({x, y} : Finset (Fin N)) := by simp [hax, hay]
        have h2 : x ∉ ({y} : Finset (Fin N)) := by simp [hxy]
        simp [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
    · intro heq; exact hae (heq ▸ Finset.mem_insert_self _ _)
  · have hteq : t = {a, b, y} := ht_eq.trans (erase_four_3 hax hbx hxy)
    rw [hteq]; exact haby
  · have hteq : t = {a, b, x} := ht_eq.trans (erase_four_4 hay hby hxy)
    rw [hteq]; exact habx

lemma unique_double_apex_nonedge (F : Finset (Finset (Fin N)))
    (hfree : ∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F)
    {U : Finset (Fin N)} (hU : U.card = 5)
    {e1 e2 : Finset (Fin N)}
    (he1 : e1 ∈ U.powersetCard 3) (_he1n : e1 ∉ F) (ha1 : ∀ a ∈ U \ e1, a ∈ Apices F e1)
    (he2 : e2 ∈ U.powersetCard 3) (he2n : e2 ∉ F) (ha2 : ∀ a ∈ U \ e2, a ∈ Apices F e2) :
    e1 = e2 := by
  classical
  by_contra hne
  rcases Finset.mem_powersetCard.mp he1 with ⟨he1U, he1c⟩
  rcases Finset.mem_powersetCard.mp he2 with ⟨he2U, he2c⟩
  have hdiff1 : (U \ e1).card = 2 := by rw [Finset.card_sdiff_of_subset he1U, hU, he1c]
  obtain ⟨a, b, hab, hU1⟩ := Finset.card_eq_two.mp hdiff1
  have ha : a ∈ Apices F e1 := ha1 a (hU1.symm ▸ Finset.mem_insert_self _ _)
  have hb : b ∈ Apices F e1 := ha1 b (hU1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have haU : a ∈ U := (Finset.mem_sdiff.mp (hU1.symm ▸ Finset.mem_insert_self _ _)).1
  have hbU : b ∈ U := (Finset.mem_sdiff.mp (hU1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  have hae1 : a ∉ e1 := (Finset.mem_filter.mp ha).2.1
  have hbe1 : b ∉ e1 := (Finset.mem_filter.mp hb).2.1
  -- Show both a ∈ e2 and b ∈ e2
  have hab_in_e2 : a ∈ e2 ∧ b ∈ e2 := by
    have he2_not_sub : ¬ e2 ⊆ e1 := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [he1c, he2c])).symm
    obtain ⟨w, hwe2, hwne1⟩ := Finset.not_subset.mp he2_not_sub
    have hwab : w = a ∨ w = b := by
      have : w ∈ U \ e1 := Finset.mem_sdiff.mpr ⟨he2U hwe2, hwne1⟩
      simpa [hU1] using this
    constructor
    · by_contra hae2
      have hsub : e2 ⊆ insert b e1 := by
        intro z hz
        by_cases hze1 : z ∈ e1
        · exact Finset.mem_insert_of_mem hze1
        · have hzU : z ∈ U \ e1 := Finset.mem_sdiff.mpr ⟨he2U hz, hze1⟩
          rcases (by simpa [hU1] using hzU : z = a ∨ z = b) with rfl | rfl
          · exact absurd hz hae2
          · exact Finset.mem_insert_self _ _
      have he2F : e2 ∈ F := (Finset.mem_filter.mp hb).2.2 e2
        (Finset.mem_powersetCard.mpr ⟨hsub, he2c⟩) (Ne.symm hne)
      exact he2n he2F
    · by_contra hbe2
      have hsub : e2 ⊆ insert a e1 := by
        intro z hz
        by_cases hze1 : z ∈ e1
        · exact Finset.mem_insert_of_mem hze1
        · have hzU : z ∈ U \ e1 := Finset.mem_sdiff.mpr ⟨he2U hz, hze1⟩
          rcases (by simpa [hU1] using hzU : z = a ∨ z = b) with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact absurd hz hbe2
      have he2F : e2 ∈ F := (Finset.mem_filter.mp ha).2.2 e2
        (Finset.mem_powersetCard.mpr ⟨hsub, he2c⟩) (Ne.symm hne)
      exact he2n he2F
  -- Now U \ e2 has card 2 and is contained in e1
  have hdiff2 : (U \ e2).card = 2 := by rw [Finset.card_sdiff_of_subset he2U, hU, he2c]
  obtain ⟨x, z, hxz, hU2⟩ := Finset.card_eq_two.mp hdiff2
  have hbridge : ∀ v ∈ U \ e2, v ∈ e1 ∧ ({a, b, v} : Finset (Fin N)) ∈ F := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvU, hvne2⟩
    have hva : v ≠ a := fun h => hvne2 (h ▸ hab_in_e2.1)
    have hvb : v ≠ b := fun h => hvne2 (h ▸ hab_in_e2.2)
    have hve1 : v ∈ e1 := by
      by_contra hvne1
      have : v ∈ U \ e1 := Finset.mem_sdiff.mpr ⟨hvU, hvne1⟩
      rcases (by simpa [hU1] using this : v = a ∨ v = b) with rfl | rfl
      · exact hva rfl
      · exact hvb rfl
    have hvap : v ∈ Apices F e2 := ha2 v hv
    have habvF : ({a, b, v} : Finset (Fin N)) ∈ F := by
      apply (Finset.mem_filter.mp hvap).2.2
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_insert_of_mem hab_in_e2.1
          · exact Finset.mem_insert_of_mem hab_in_e2.2
          · exact Finset.mem_insert_self _ _
        · have h1 : a ∉ ({b, v} : Finset (Fin N)) := by simp [hab, hva.symm]
          have h2 : b ∉ ({v} : Finset (Fin N)) := by simp [hvb.symm]
          simp [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
      · intro heq
        have : v ∈ e2 := heq ▸ by simp
        exact hvne2 this
    exact ⟨hve1, habvF⟩
  have hx := hbridge x (hU2.symm ▸ Finset.mem_insert_self _ _)
  have hz := hbridge z (hU2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hle1 := at_most_one_bridge F hfree he1c ha hb hab
  have h2le : 2 ≤ (e1.filter (fun w => ({a, b, w} : Finset (Fin N)) ∈ F)).card := by
    have hsub : ({x, z} : Finset (Fin N)) ⊆ e1.filter (fun w => ({a, b, w} : Finset (Fin N)) ∈ F) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr hx
      · exact Finset.mem_filter.mpr hz
    calc 2 = ({x, z} : Finset (Fin N)).card := by rw [Finset.card_pair hxz]
      _ ≤ _ := Finset.card_le_card hsub
  omega

lemma sum_choose_two_alpha_eq_card_double_apex (F : Finset (Finset (Fin N)))
    (hfree : ∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) :
    (∑ e ∈ NonEdges F, (alpha F e).choose 2) =
      ((Fives N).filter (HasDoubleApex F)).card := by
  classical
  have hsigma : (∑ e ∈ NonEdges F, (alpha F e).choose 2) =
      ((NonEdges F).sigma (fun e => (Apices F e).powersetCard 2)).card := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.card_powersetCard]; rfl
  rw [hsigma]
  refine Finset.card_bij (fun (eq : Σ _ : Finset (Fin N), Finset (Fin N)) _ => eq.1 ∪ eq.2) ?_ ?_ ?_
  · rintro ⟨e, q⟩ hmem
    rcases Finset.mem_sigma.mp hmem with ⟨heNE, hq⟩
    rcases Finset.mem_filter.mp heNE with ⟨he3, henF⟩
    rcases Finset.mem_powersetCard.mp hq with ⟨hqA, hq2⟩
    have hdisj : Disjoint e q := by
      rw [Finset.disjoint_left]
      intro x hxe hxq
      exact (Finset.mem_filter.mp (hqA hxq)).2.1 hxe
    have hcard : (e ∪ q).card = 5 := by
      rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.mp he3).2, hq2]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
    refine ⟨e, Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left,
      (Finset.mem_powersetCard.mp he3).2⟩, henF, ?_⟩
    intro a ha
    have haq : a ∈ q := by
      rcases Finset.mem_sdiff.mp ha with ⟨haU, hae⟩
      exact (Finset.mem_union.mp haU).resolve_left hae
    exact hqA haq
  · rintro ⟨e1, q1⟩ h1 ⟨e2, q2⟩ h2 heq
    rcases Finset.mem_sigma.mp h1 with ⟨he1NE, hq1⟩
    rcases Finset.mem_sigma.mp h2 with ⟨he2NE, hq2⟩
    rcases Finset.mem_filter.mp he1NE with ⟨he13, he1nF⟩
    rcases Finset.mem_filter.mp he2NE with ⟨he23, he2nF⟩
    rcases Finset.mem_powersetCard.mp hq1 with ⟨hq1A, hq12⟩
    rcases Finset.mem_powersetCard.mp hq2 with ⟨hq2A, hq22⟩
    have hdisj1 : Disjoint e1 q1 := Finset.disjoint_left.mpr fun x hx1 hxq1 =>
      (Finset.mem_filter.mp (hq1A hxq1)).2.1 hx1
    have hdisj2 : Disjoint e2 q2 := Finset.disjoint_left.mpr fun x hx2 hxq2 =>
      (Finset.mem_filter.mp (hq2A hxq2)).2.1 hx2
    have hUcard : (e1 ∪ q1).card = 5 := by
      rw [Finset.card_union_of_disjoint hdisj1, (Finset.mem_powersetCard.mp he13).2, hq12]
    have he1_eq_e2 : e1 = e2 := by
      apply unique_double_apex_nonedge F hfree hUcard
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left,
          (Finset.mem_powersetCard.mp he13).2⟩
      · exact he1nF
      · intro a ha
        exact hq1A ((Finset.mem_union.mp (Finset.mem_sdiff.mp ha).1).resolve_left
          (Finset.mem_sdiff.mp ha).2)
      · exact Finset.mem_powersetCard.mpr ⟨heq ▸ Finset.subset_union_left,
          (Finset.mem_powersetCard.mp he23).2⟩
      · exact he2nF
      · intro a ha
        have ha' : a ∈ (e2 ∪ q2) \ e2 := heq ▸ ha
        exact hq2A ((Finset.mem_union.mp (Finset.mem_sdiff.mp ha').1).resolve_left
          (Finset.mem_sdiff.mp ha').2)
    subst he1_eq_e2
    have hqeq : q1 = q2 := by
      calc q1 = (e1 ∪ q1) \ e1 := (Finset.union_sdiff_cancel_left hdisj1).symm
        _ = (e1 ∪ q2) \ e1 := by rw [heq]
        _ = q2 := Finset.union_sdiff_cancel_left hdisj2
    subst hqeq; rfl
  · intro U hU
    rcases Finset.mem_filter.mp hU with ⟨hU5, e, heU3, henF, hap⟩
    rcases Finset.mem_powersetCard.mp heU3 with ⟨heU, he3⟩
    have hUcard : U.card = 5 := (Finset.mem_powersetCard.mp hU5).2
    refine ⟨⟨e, U \ e⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he3⟩, henF⟩,
      Finset.mem_powersetCard.mpr ⟨hap, by rw [Finset.card_sdiff_of_subset heU, hUcard, he3]⟩⟩,
      Finset.union_sdiff_of_subset heU⟩

/-! ### Explicit isomorphism of double-apex 5-sets with `P0` or `Q0` -/

lemma fin5_embedding_of_five {x0 x1 x2 a b : Fin N}
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (ha0 : a ≠ x0) (ha1 : a ≠ x1) (ha2 : a ≠ x2)
    (hb0 : b ≠ x0) (hb1 : b ≠ x1) (hb2 : b ≠ x2) (hab : a ≠ b) :
    ∃ φ : Fin 5 ↪ Fin N,
      φ 0 = x0 ∧ φ 1 = x1 ∧ φ 2 = x2 ∧ φ 3 = a ∧ φ 4 = b ∧
      (Finset.univ : Finset (Fin 5)).map φ = {x0, x1, x2, a, b} := by
  let f : Fin 5 → Fin N := ![x0, x1, x2, a, b]
  have hinj : Function.Injective f := by
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
    | 0, 1 => exact absurd hij h01
    | 0, 2 => exact absurd hij h02
    | 0, 3 => exact absurd hij.symm ha0
    | 0, 4 => exact absurd hij.symm hb0
    | 1, 0 => exact absurd hij.symm h01
    | 1, 2 => exact absurd hij h12
    | 1, 3 => exact absurd hij.symm ha1
    | 1, 4 => exact absurd hij.symm hb1
    | 2, 0 => exact absurd hij.symm h02
    | 2, 1 => exact absurd hij.symm h12
    | 2, 3 => exact absurd hij.symm ha2
    | 2, 4 => exact absurd hij.symm hb2
    | 3, 0 => exact absurd hij ha0
    | 3, 1 => exact absurd hij ha1
    | 3, 2 => exact absurd hij ha2
    | 3, 4 => exact absurd hij hab
    | 4, 0 => exact absurd hij hb0
    | 4, 1 => exact absurd hij hb1
    | 4, 2 => exact absurd hij hb2
    | 4, 3 => exact absurd hij.symm hab
  refine ⟨⟨f, hinj⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
  ext w
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    match i with
    | 0 => simp [f]
    | 1 => simp [f]
    | 2 => simp [f]
    | 3 => simp [f]
    | 4 => simp [f]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩

lemma double_apex_classify (F : Finset (Finset (Fin N)))
    (hfree : ∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F)
    {U : Finset (Fin N)} (hU : U ∈ (Fives N).filter (HasDoubleApex F)) :
    ((U.powersetCard 3 ∩ F).card = 7 ∧
      ∃ φ : Fin 5 ↪ Fin N, (Finset.univ : Finset (Fin 5)).map φ = U ∧
        ∀ t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, t.map φ ∈ F ↔ t ∈ P0) ∨
    ((U.powersetCard 3 ∩ F).card = 6 ∧
      ∃ φ : Fin 5 ↪ Fin N, (Finset.univ : Finset (Fin 5)).map φ = U ∧
        ∀ t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, t.map φ ∈ F ↔ t ∈ Q0) := by
  classical
  rcases Finset.mem_filter.mp hU with ⟨hU5, e, heU3, henF, hap⟩
  rcases Finset.mem_powersetCard.mp heU3 with ⟨heU, he3⟩
  have hUcard : U.card = 5 := (Finset.mem_powersetCard.mp hU5).2
  have hdiff : (U \ e).card = 2 := by rw [Finset.card_sdiff_of_subset heU, hUcard, he3]
  obtain ⟨a, b, hab, hUe⟩ := Finset.card_eq_two.mp hdiff
  have ha : a ∈ Apices F e := hap a (hUe.symm ▸ Finset.mem_insert_self _ _)
  have hb : b ∈ Apices F e := hap b (hUe.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hae : a ∉ e := (Finset.mem_filter.mp ha).2.1
  have hbe : b ∉ e := (Finset.mem_filter.mp hb).2.1
  let B := e.filter (fun x => ({a, b, x} : Finset (Fin N)) ∈ F)
  have hBle : B.card ≤ 1 := at_most_one_bridge F hfree he3 ha hb hab
  -- Helper to extract 3 elements of e with optional first element
  have card_inter_of_iso : ∀ (H0 : Finset (Finset (Fin 5)))
      (_hH0 : H0 ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 3)
      (φ : Fin 5 ↪ Fin N),
      (Finset.univ : Finset (Fin 5)).map φ = U →
      (∀ t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, t.map φ ∈ F ↔ t ∈ H0) →
      (U.powersetCard 3 ∩ F).card = H0.card := by
    intro H0 hH0 φ hφU hiso
    symm
    refine Finset.card_bij (fun t _ => t.map φ) ?_ ?_ ?_
    · intro t ht
      have ht3 := hH0 ht
      refine Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, (hiso t ht3).mpr ht⟩
      · intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        rw [← hφU]; exact Finset.mem_map_of_mem φ (Finset.mem_univ i)
      · rw [Finset.card_map, (Finset.mem_powersetCard.mp ht3).2]
    · intro t1 _ t2 _ heq
      ext i
      have := Finset.ext_iff.mp heq (φ i)
      simpa using this
    · intro s hs
      rcases Finset.mem_inter.mp hs with ⟨hsU3, hsF⟩
      rcases Finset.mem_powersetCard.mp hsU3 with ⟨hsU, hs3⟩
      let t : Finset (Fin 5) := (Finset.univ : Finset (Fin 5)).filter (fun i => φ i ∈ s)
      have htmap : t.map φ = s := by
        ext x
        simp only [t, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hxs
          have hxU : x ∈ (Finset.univ : Finset (Fin 5)).map φ := hφU.symm ▸ hsU hxs
          rcases Finset.mem_map.mp hxU with ⟨i, _, rfl⟩
          exact ⟨i, hxs, rfl⟩
      have ht3 : t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3 := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [← Finset.card_map φ, htmap, hs3]⟩
      exact ⟨t, (hiso t ht3).mp (htmap.symm ▸ hsF), htmap⟩
  -- Helper: check membership of t.map φ in F for any ordering x0, x1, x2 of e
  have check_common : ∀ (x0 x1 x2 : Fin N) (φ : Fin 5 ↪ Fin N),
      e = {x0, x1, x2} →
      φ 0 = x0 → φ 1 = x1 → φ 2 = x2 → φ 3 = a → φ 4 = b →
      ∀ t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
        (t = {0, 1, 2} → t.map φ ∉ F) ∧
        (t ∈ Q0 → t.map φ ∈ F) ∧
        (t = {3, 4, 0} → (t.map φ ∈ F ↔ ({a, b, x0} : Finset (Fin N)) ∈ F)) ∧
        (t = {3, 4, 1} → (t.map φ ∈ F ↔ ({a, b, x1} : Finset (Fin N)) ∈ F)) ∧
        (t = {3, 4, 2} → (t.map φ ∈ F ↔ ({a, b, x2} : Finset (Fin N)) ∈ F)) := by
    intro x0 x1 x2 φ heq h0 h1 h2 h3 h4 t ht
    have hmap_triple : ∀ i j k : Fin 5, ({i, j, k} : Finset (Fin 5)).map φ = {φ i, φ j, φ k} := by
      intro i j k; ext w; simp
    have hQ_in : ∀ t0 ∈ Q0, t0.map φ ∈ F := by
      intro t0 ht0
      have hcases : t0 = {3, 0, 1} ∨ t0 = {3, 0, 2} ∨ t0 = {3, 1, 2} ∨
          t0 = {4, 0, 1} ∨ t0 = {4, 0, 2} ∨ t0 = {4, 1, 2} := by
        simpa [Q0] using ht0
      have hcard3 : (t0.map φ).card = 3 := by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp (Q0_subset_triples ht0)).2]
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · apply (Finset.mem_filter.mp ha).2.2
        · rw [Finset.mem_powersetCard]; refine ⟨?_, hcard3⟩
          rw [hmap_triple, h3, h0, h1, heq]; intro w hw; simp at hw ⊢; tauto
        · intro he; rw [hmap_triple, h3] at he; exact hae (he ▸ Finset.mem_insert_self _ _)
      · apply (Finset.mem_filter.mp ha).2.2
        · rw [Finset.mem_powersetCard]; refine ⟨?_, hcard3⟩
          rw [hmap_triple, h3, h0, h2, heq]; intro w hw; simp at hw ⊢; tauto
        · intro he; rw [hmap_triple, h3] at he; exact hae (he ▸ Finset.mem_insert_self _ _)
      · apply (Finset.mem_filter.mp ha).2.2
        · rw [Finset.mem_powersetCard]; refine ⟨?_, hcard3⟩
          rw [hmap_triple, h3, h1, h2, heq]; intro w hw; simp at hw ⊢; tauto
        · intro he; rw [hmap_triple, h3] at he; exact hae (he ▸ Finset.mem_insert_self _ _)
      · apply (Finset.mem_filter.mp hb).2.2
        · rw [Finset.mem_powersetCard]; refine ⟨?_, hcard3⟩
          rw [hmap_triple, h4, h0, h1, heq]; intro w hw; simp at hw ⊢; tauto
        · intro he; rw [hmap_triple, h4] at he; exact hbe (he ▸ Finset.mem_insert_self _ _)
      · apply (Finset.mem_filter.mp hb).2.2
        · rw [Finset.mem_powersetCard]; refine ⟨?_, hcard3⟩
          rw [hmap_triple, h4, h0, h2, heq]; intro w hw; simp at hw ⊢; tauto
        · intro he; rw [hmap_triple, h4] at he; exact hbe (he ▸ Finset.mem_insert_self _ _)
      · apply (Finset.mem_filter.mp hb).2.2
        · rw [Finset.mem_powersetCard]; refine ⟨?_, hcard3⟩
          rw [hmap_triple, h4, h1, h2, heq]; intro w hw; simp at hw ⊢; tauto
        · intro he; rw [hmap_triple, h4] at he; exact hbe (he ▸ Finset.mem_insert_self _ _)
    refine ⟨?_, hQ_in t, ?_, ?_, ?_⟩
    · rintro rfl; rw [hmap_triple, h0, h1, h2, ← heq]; exact henF
    · rintro rfl; rw [hmap_triple, h3, h4, h0]
    · rintro rfl; rw [hmap_triple, h3, h4, h1]
    · rintro rfl; rw [hmap_triple, h3, h4, h2]
  have all_triples_fin5 : ∀ t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
      t = {0, 1, 2} ∨ t ∈ Q0 ∨ t = {3, 4, 0} ∨ t = {3, 4, 1} ∨ t = {3, 4, 2} := by decide
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hBle with hB0 | hB1
  · -- Type Q: B is empty
    right
    obtain ⟨x0, x1, x2, h01, h02, h12, heq⟩ := Finset.card_eq_three.mp he3
    have ha0 : a ≠ x0 := fun h => hae (heq.symm ▸ h ▸ by simp)
    have ha1 : a ≠ x1 := fun h => hae (heq.symm ▸ h ▸ by simp)
    have ha2 : a ≠ x2 := fun h => hae (heq.symm ▸ h ▸ by simp)
    have hb0 : b ≠ x0 := fun h => hbe (heq.symm ▸ h ▸ by simp)
    have hb1 : b ≠ x1 := fun h => hbe (heq.symm ▸ h ▸ by simp)
    have hb2 : b ≠ x2 := fun h => hbe (heq.symm ▸ h ▸ by simp)
    obtain ⟨φ, h0, h1, h2, h3, h4, hφ⟩ :=
      fin5_embedding_of_five h01 h02 h12 ha0 ha1 ha2 hb0 hb1 hb2 hab
    have hφU : (Finset.univ : Finset (Fin 5)).map φ = U := by
      rw [hφ]
      calc ({x0, x1, x2, a, b} : Finset (Fin N)) = e ∪ (U \ e) := by
            rw [hUe, heq]; ext w; simp; tauto
        _ = U := Finset.union_sdiff_of_subset heU
    have hBempty : B = ∅ := Finset.card_eq_zero.mp hB0
    have hnotB : ∀ x ∈ e, ({a, b, x} : Finset (Fin N)) ∉ F := by
      intro x hxe hF
      have : x ∈ B := Finset.mem_filter.mpr ⟨hxe, hF⟩
      simp [hBempty] at this
    have hiso : ∀ t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, t.map φ ∈ F ↔ t ∈ Q0 := by
      intro t ht
      have hc := check_common x0 x1 x2 φ heq h0 h1 h2 h3 h4 t ht
      rcases all_triples_fin5 t ht with rfl | htQ | rfl | rfl | rfl
      · constructor
        · intro hF; exact absurd hF (hc.1 rfl)
        · intro hQ; exact absurd hQ (by decide)
      · exact ⟨fun _ => htQ, fun _ => hc.2.1 htQ⟩
      · constructor
        · intro hF; exact absurd ((hc.2.2.1 rfl).mp hF) (hnotB x0 (heq.symm ▸ by simp))
        · intro hQ; exact absurd hQ (by decide)
      · constructor
        · intro hF; exact absurd ((hc.2.2.2.1 rfl).mp hF) (hnotB x1 (heq.symm ▸ by simp))
        · intro hQ; exact absurd hQ (by decide)
      · constructor
        · intro hF; exact absurd ((hc.2.2.2.2 rfl).mp hF) (hnotB x2 (heq.symm ▸ by simp))
        · intro hQ; exact absurd hQ (by decide)
    exact ⟨by rw [card_inter_of_iso Q0 Q0_subset_triples φ hφU hiso, card_Q0], φ, hφU, hiso⟩
  · -- Type P: B = {x0}
    left
    obtain ⟨x0, hBx0⟩ := Finset.card_eq_one.mp hB1
    have hx0B : x0 ∈ B := hBx0.symm ▸ Finset.mem_singleton_self x0
    rcases Finset.mem_filter.mp hx0B with ⟨hx0e, habx0⟩
    have hrest : (e.erase x0).card = 2 := by rw [Finset.card_erase_of_mem hx0e, he3]
    obtain ⟨x1, x2, h12, hrest_eq⟩ := Finset.card_eq_two.mp hrest
    have hx1m : x1 ∈ e.erase x0 := hrest_eq.symm ▸ Finset.mem_insert_self _ _
    have hx2m : x2 ∈ e.erase x0 := hrest_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h01 : x0 ≠ x1 := (Finset.mem_erase.mp hx1m).1.symm
    have h02 : x0 ≠ x2 := (Finset.mem_erase.mp hx2m).1.symm
    have hx1e : x1 ∈ e := (Finset.mem_erase.mp hx1m).2
    have hx2e : x2 ∈ e := (Finset.mem_erase.mp hx2m).2
    have heq : e = {x0, x1, x2} := by
      rw [← Finset.insert_erase hx0e, hrest_eq]
    have ha0 : a ≠ x0 := fun h => hae (h ▸ hx0e)
    have ha1 : a ≠ x1 := fun h => hae (h ▸ hx1e)
    have ha2 : a ≠ x2 := fun h => hae (h ▸ hx2e)
    have hb0 : b ≠ x0 := fun h => hbe (h ▸ hx0e)
    have hb1 : b ≠ x1 := fun h => hbe (h ▸ hx1e)
    have hb2 : b ≠ x2 := fun h => hbe (h ▸ hx2e)
    obtain ⟨φ, h0, h1, h2, h3, h4, hφ⟩ :=
      fin5_embedding_of_five h01 h02 h12 ha0 ha1 ha2 hb0 hb1 hb2 hab
    have hφU : (Finset.univ : Finset (Fin 5)).map φ = U := by
      rw [hφ]
      calc ({x0, x1, x2, a, b} : Finset (Fin N)) = e ∪ (U \ e) := by
            rw [hUe, heq]; ext w; simp; tauto
        _ = U := Finset.union_sdiff_of_subset heU
    have hnotx1 : ({a, b, x1} : Finset (Fin N)) ∉ F := by
      intro hF
      have : x1 ∈ B := Finset.mem_filter.mpr ⟨hx1e, hF⟩
      rw [hBx0, Finset.mem_singleton] at this
      exact h01 this.symm
    have hnotx2 : ({a, b, x2} : Finset (Fin N)) ∉ F := by
      intro hF
      have : x2 ∈ B := Finset.mem_filter.mpr ⟨hx2e, hF⟩
      rw [hBx0, Finset.mem_singleton] at this
      exact h02 this.symm
    have hiso : ∀ t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, t.map φ ∈ F ↔ t ∈ P0 := by
      intro t ht
      have hc := check_common x0 x1 x2 φ heq h0 h1 h2 h3 h4 t ht
      rcases all_triples_fin5 t ht with rfl | htQ | rfl | rfl | rfl
      · constructor
        · intro hF; exact absurd hF (hc.1 rfl)
        · intro hP; exact absurd hP (by decide)
      · exact ⟨fun _ => Finset.mem_insert_of_mem htQ, fun _ => hc.2.1 htQ⟩
      · exact ⟨fun _ => Finset.mem_insert_self _ _, fun _ => (hc.2.2.1 rfl).mpr habx0⟩
      · constructor
        · intro hF; exact absurd ((hc.2.2.2.1 rfl).mp hF) hnotx1
        · intro hP; exact absurd hP (by decide)
      · constructor
        · intro hF; exact absurd ((hc.2.2.2.2 rfl).mp hF) hnotx2
        · intro hP; exact absurd hP (by decide)
    exact ⟨by rw [card_inter_of_iso P0 P0_subset_triples φ hφU hiso, card_P0], φ, hφU, hiso⟩

/-! ### Five-vertex incidence families `T1` and `T2` -/

def T1 (F : Finset (Finset (Fin N))) :
    Finset (Finset (Fin N) × Fin N × Fin N × Fin N) :=
  (Pairs N ×ˢ (Finset.univ : Finset (Fin N)) ×ˢ
    (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter (fun t =>
      let (p, a, k, c) := t
      a ∉ p ∧ k ∉ p ∧ c ∉ p ∧ a ≠ k ∧ c ≠ a ∧ c ≠ k ∧
      insert k p ∉ F ∧ insert c p ∈ F ∧
      (∀ e ∈ (insert a (insert k p)).powersetCard 3, e ≠ insert k p → e ∈ F))

def T2 (F : Finset (Finset (Fin N))) :
    Finset (Finset (Fin N) × Fin N × Fin N × Fin N) :=
  (Pairs N ×ˢ (Finset.univ : Finset (Fin N)) ×ˢ
    (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter (fun t =>
      let (p, k, c1, c2) := t
      k ∉ p ∧ c1 ∉ p ∧ c2 ∉ p ∧ c1 ≠ c2 ∧
      insert k p ∉ F ∧ insert c1 p ∈ F ∧ insert c2 p ∈ F)

def span5 (t : Finset (Fin N) × Fin N × Fin N × Fin N) : Finset (Fin N) :=
  insert t.2.2.2 (insert t.2.2.1 (insert t.2.1 t.1))

lemma card_T1 (F : Finset (Finset (Fin N))) :
    (T1 F).card = ∑ p ∈ Pairs N, (deg F p - 1) * W F p := by
  classical
  unfold T1
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
  trans (∑ ak ∈ Wset F p, (deg F p - 1))
  · simp_rw [Finset.sum_product]
    unfold Wset
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with hak
    · have haK : a ∈ Kedge F p :=
        mem_Kedge_of_mem_Wset F hp2
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hak⟩)
      have hcard : ((Kedge F p).erase a).card = deg F p - 1 :=
        Finset.card_erase_of_mem haK
      rw [← hcard]
      trans (∑ c : Fin N, if c ∈ (Kedge F p).erase a then 1 else 0)
      · apply Finset.sum_congr rfl
        intro c _
        have hiff :
            (a ∉ p ∧ k ∉ p ∧ c ∉ p ∧ a ≠ k ∧ c ≠ a ∧ c ≠ k ∧ insert k p ∉ F ∧ insert c p ∈ F ∧
              ∀ e ∈ (insert a (insert k p)).powersetCard 3, e ≠ insert k p → e ∈ F) ↔
            c ∈ (Kedge F p).erase a := by
          simp only [Finset.mem_erase, Kedge, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact ⟨h.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2.2.1⟩
          · intro ⟨hca, hcp, hcF⟩
            have hck : c ≠ k := fun h => hak.2.2.2.1 (h ▸ hcF)
            exact ⟨hak.1, hak.2.1, hcp, hak.2.2.1, hca, hck, hak.2.2.2.1, hcF, hak.2.2.2.2⟩
        exact if_congr hiff rfl rfl
      · rw [← Finset.sum_filter]
        have hf : (Finset.univ.filter (fun c => c ∈ (Kedge F p).erase a)) = (Kedge F p).erase a := by
          ext c; simp
        rw [hf, Finset.card_eq_sum_ones]
    · apply Finset.sum_eq_zero
      intro c _
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩ hak
      · rfl
  · rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl

lemma card_T2 (F : Finset (Finset (Fin N))) :
    (T2 F).card = ∑ p ∈ Pairs N, dbar F p * (deg F p * (deg F p - 1)) := by
  classical
  unfold T2
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [Finset.sum_product]
  trans (∑ k ∈ Kbar F p, deg F p * (deg F p - 1))
  · unfold Kbar
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with hk
    · trans (∑ c1 ∈ Kedge F p, (deg F p - 1))
      · unfold Kedge
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro c1 _
        split_ifs with hc1
        · have hc1K : c1 ∈ Kedge F p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
          have hcard : ((Kedge F p).erase c1).card = deg F p - 1 :=
            Finset.card_erase_of_mem hc1K
          rw [← hcard]
          trans (∑ c2 : Fin N, if c2 ∈ (Kedge F p).erase c1 then 1 else 0)
          · apply Finset.sum_congr rfl
            intro c2 _
            have hiff :
                (k ∉ p ∧ c1 ∉ p ∧ c2 ∉ p ∧ c1 ≠ c2 ∧
                  insert k p ∉ F ∧ insert c1 p ∈ F ∧ insert c2 p ∈ F) ↔
                c2 ∈ (Kedge F p).erase c1 := by
              simp only [Finset.mem_erase, Kedge, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro h; exact ⟨h.2.2.2.1.symm, h.2.2.1, h.2.2.2.2.2.2⟩
              · intro ⟨h21, h2p, h2F⟩
                exact ⟨hk.1, hc1.1, h2p, h21.symm, hk.2, hc1.2, h2F⟩
            exact if_congr hiff rfl rfl
          · rw [← Finset.sum_filter]
            have hf : (Finset.univ.filter (fun c2 => c2 ∈ (Kedge F p).erase c1)) =
                (Kedge F p).erase c1 := by ext c2; simp
            rw [hf, Finset.card_eq_sum_ones]
        · apply Finset.sum_eq_zero
          intro c2 _
          split_ifs with h
          · exact absurd ⟨h.2.1, h.2.2.2.2.2.1⟩ hc1
          · rfl
      · rw [Finset.sum_const, smul_eq_mul]; rfl
    · apply Finset.sum_eq_zero
      intro c1 _
      apply Finset.sum_eq_zero
      intro c2 _
      split_ifs with h
      · exact absurd ⟨h.1, h.2.2.2.2.1⟩ hk
      · rfl
  · rw [Finset.sum_const, smul_eq_mul]; rfl

lemma span5_mem_Fives_of_mem_T1 {F : Finset (Finset (Fin N))}
    {t : Finset (Fin N) × Fin N × Fin N × Fin N} (ht : t ∈ T1 F) :
    span5 t ∈ Fives N := by
  classical
  rcases t with ⟨p, a, k, c⟩
  rcases Finset.mem_filter.mp ht with ⟨htprod, ha, hk, hc, hak, hca, hck, _⟩
  have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp htprod).1).2
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  simp only [span5]
  have h1 : c ∉ insert k (insert a p) := by simp [hck, hca, hc]
  have h2 : k ∉ insert a p := by simp [hak.symm, hk]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem ha, hp2]

lemma span5_mem_Fives_of_mem_T2 {F : Finset (Finset (Fin N))}
    {t : Finset (Fin N) × Fin N × Fin N × Fin N} (ht : t ∈ T2 F) :
    span5 t ∈ Fives N := by
  classical
  rcases t with ⟨p, k, c1, c2⟩
  rcases Finset.mem_filter.mp ht with ⟨htprod, hk, hc1, hc2, h12, hknF, hc1F, hc2F⟩
  have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp htprod).1).2
  have hkc1 : k ≠ c1 := fun h => hknF (h ▸ hc1F)
  have hkc2 : k ≠ c2 := fun h => hknF (h ▸ hc2F)
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  simp only [span5]
  have h1 : c2 ∉ insert c1 (insert k p) := by simp [h12.symm, hkc2.symm, hc2]
  have h2 : c1 ∉ insert k p := by simp [hkc1.symm, hc1]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem hk, hp2]

/-! ### Lifting concrete `Fin 5` witness lists to fiber lower bounds -/

def liftTuple (φ : Fin 5 ↪ Fin N) (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :
    Finset (Fin N) × Fin N × Fin N × Fin N :=
  let (u, v, x, y, z) := t
  ({φ u, φ v}, φ x, φ y, φ z)

lemma liftTuple_inj (φ : Fin 5 ↪ Fin N)
    {t1 t2 : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5}
    (h1 : t1.1 < t1.2.1) (h2 : t2.1 < t2.2.1)
    (heq : liftTuple φ t1 = liftTuple φ t2) : t1 = t2 := by
  rcases t1 with ⟨u1, v1, x1, y1, z1⟩
  rcases t2 with ⟨u2, v2, x2, y2, z2⟩
  simp only [liftTuple, Prod.mk.injEq] at heq
  rcases heq with ⟨hp, hx, hy, hz⟩
  have hx' := φ.injective hx
  have hy' := φ.injective hy
  have hz' := φ.injective hz
  have hu1 : φ u1 ∈ ({φ u2, φ v2} : Finset (Fin N)) := hp ▸ Finset.mem_insert_self _ _
  have hv1 : φ v1 ∈ ({φ u2, φ v2} : Finset (Fin N)) := hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
  have hu1' : u1 = u2 ∨ u1 = v2 := hu1.imp (fun h => φ.injective h) (fun h => φ.injective h)
  have hv1' : v1 = u2 ∨ v1 = v2 := hv1.imp (fun h => φ.injective h) (fun h => φ.injective h)
  have huv : u1 = u2 ∧ v1 = v2 := by
    rcases hu1' with rfl | rfl <;> rcases hv1' with rfl | rfl
    · exact absurd h1 (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd h1 (lt_irrefl _)
  subst hx'; subst hy'; subst hz'; rcases huv with ⟨rfl, rfl⟩; rfl

lemma lift_triple_eq (φ : Fin 5 ↪ Fin N) (i j k : Fin 5) :
    ({i, j, k} : Finset (Fin 5)).map φ = {φ i, φ j, φ k} := by
  ext w; simp

lemma card_triple_fin5 {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ({i, j, k} : Finset (Fin 5)) ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3 := by
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  have h1 : i ∉ ({j, k} : Finset (Fin 5)) := by simp [hij, hik]
  have h2 : j ∉ ({k} : Finset (Fin 5)) := by simp [hjk]
  simp [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]

lemma fiber_T1_lower (F : Finset (Finset (Fin N))) (H0 : Finset (Finset (Fin 5)))
    (L : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5))
    (hLnodup : L.Nodup) (hLprop : ∀ t ∈ L, isT1_5 H0 t)
    {U : Finset (Fin N)} (φ : Fin 5 ↪ Fin N)
    (hφU : (Finset.univ : Finset (Fin 5)).map φ = U)
    (hiso : ∀ t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, t.map φ ∈ F ↔ t ∈ H0) :
    L.length ≤ ((T1 F).filter (fun s => span5 s = U)).card := by
  classical
  have hcardL : L.toFinset.card = L.length := List.toFinset_card_of_nodup hLnodup
  rw [← hcardL]
  refine Finset.card_le_card_of_injOn (liftTuple φ) ?_ ?_
  · intro t ht
    have htL : t ∈ L := List.mem_toFinset.mp ht
    have hprop := hLprop t htL
    rcases t with ⟨u, v, a, k, c⟩
    rcases hprop with ⟨huv, hau, hav, hku, hkv, hcu, hcv, hak, hca, hck, hknH, hcH, ha1H, ha2H, ha3H⟩
    have huv_ne : u ≠ v := ne_of_lt huv
    have hmem_triple : ∀ i j l : Fin 5, i ≠ j → i ≠ l → j ≠ l →
        (insert (φ l) ({φ i, φ j} : Finset (Fin N)) ∈ F ↔ ({i, j, l} : Finset (Fin 5)) ∈ H0) := by
      intro i j l hij hil hjl
      have heq : insert (φ l) ({φ i, φ j} : Finset (Fin N)) = ({i, j, l} : Finset (Fin 5)).map φ := by
        rw [lift_triple_eq]; ext w; simp [or_comm, or_assoc]
      rw [heq]
      exact hiso _ (card_triple_fin5 hij hil hjl)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
      exact Finset.card_pair (φ.injective.ne huv_ne)
    · refine ⟨?_, ?_, ?_, φ.injective.ne hak, φ.injective.ne hca, φ.injective.ne hck, ?_, ?_, ?_⟩
      · simp [φ.injective.eq_iff, hau, hav]
      · simp [φ.injective.eq_iff, hku, hkv]
      · simp [φ.injective.eq_iff, hcu, hcv]
      · rw [hmem_triple u v k huv_ne hku.symm hkv.symm]; exact hknH
      · rw [hmem_triple u v c huv_ne hcu.symm hcv.symm]; exact hcH
      · intro e he hne
        rcases Finset.mem_powersetCard.mp he with ⟨heQ, he3⟩
        have hQcard : (insert (φ a) (insert (φ k) ({φ u, φ v} : Finset (Fin N)))).card = 4 := by
          have h1 : φ a ∉ insert (φ k) ({φ u, φ v} : Finset (Fin N)) := by
            simp [φ.injective.eq_iff, hak, hau, hav]
          have h2 : φ k ∉ ({φ u, φ v} : Finset (Fin N)) := by
            simp [φ.injective.eq_iff, hku, hkv]
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
            Finset.card_pair (φ.injective.ne huv_ne)]
        have hdiff : ((insert (φ a) (insert (φ k) ({φ u, φ v} : Finset (Fin N)))) \ e).card = 1 := by
          rw [Finset.card_sdiff_of_subset heQ, hQcard, he3]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
        have hwQ := (Finset.mem_sdiff.mp (hw.symm ▸ Finset.mem_singleton_self w)).1
        have hwn := (Finset.mem_sdiff.mp (hw.symm ▸ Finset.mem_singleton_self w)).2
        have he_eq : e = (insert (φ a) (insert (φ k) ({φ u, φ v} : Finset (Fin N)))).erase w := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz; exact Finset.mem_erase.mpr ⟨fun h => hwn (h ▸ hz), heQ hz⟩
          · rw [Finset.card_erase_of_mem hwQ, hQcard, he3]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwQ
        rcases hwQ with rfl | rfl | rfl | rfl
        · exfalso; apply hne
          exact he_eq.trans (erase_four_1 (φ.injective.ne hak) (φ.injective.ne hau) (φ.injective.ne hav))
        · have : e = insert (φ a) ({φ u, φ v} : Finset (Fin N)) :=
            he_eq.trans (erase_four_2 (φ.injective.ne hak) (φ.injective.ne hku) (φ.injective.ne hkv))
          rw [this, hmem_triple u v a huv_ne hau.symm hav.symm]; exact ha1H
        · have : e = insert (φ a) ({φ v, φ k} : Finset (Fin N)) := by
            have h1 := he_eq.trans (erase_four_3 (φ.injective.ne hau) (φ.injective.ne hku) (φ.injective.ne huv_ne))
            rw [h1]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [this, hmem_triple v k a hkv.symm hav.symm hak.symm]; exact ha3H
        · have : e = insert (φ a) ({φ u, φ k} : Finset (Fin N)) := by
            have h1 := he_eq.trans (erase_four_4 (φ.injective.ne hav) (φ.injective.ne hkv) (φ.injective.ne huv_ne))
            rw [h1]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [this, hmem_triple u k a hku.symm hau.symm hak.symm]; exact ha2H
    · simp only [span5, liftTuple]
      rw [← hφU, ← fin5_cover huv_ne hau hav hku hkv hcu hcv hak hca.symm hck.symm]
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨c, by simp, rfl⟩
        · exact ⟨k, by simp, rfl⟩
        · exact ⟨a, by simp, rfl⟩
        · exact ⟨u, by simp, rfl⟩
        · exact ⟨v, by simp, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro t1 ht1 t2 ht2 heq
    exact liftTuple_inj φ (hLprop t1 (List.mem_toFinset.mp ht1)).1
      (hLprop t2 (List.mem_toFinset.mp ht2)).1 heq

lemma fiber_T2_lower (F : Finset (Finset (Fin N))) (H0 : Finset (Finset (Fin 5)))
    (L : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5))
    (hLnodup : L.Nodup) (hLprop : ∀ t ∈ L, isT2_5 H0 t)
    {U : Finset (Fin N)} (φ : Fin 5 ↪ Fin N)
    (hφU : (Finset.univ : Finset (Fin 5)).map φ = U)
    (hiso : ∀ t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, t.map φ ∈ F ↔ t ∈ H0) :
    L.length ≤ ((T2 F).filter (fun s => span5 s = U)).card := by
  classical
  have hcardL : L.toFinset.card = L.length := List.toFinset_card_of_nodup hLnodup
  rw [← hcardL]
  refine Finset.card_le_card_of_injOn (liftTuple φ) ?_ ?_
  · intro t ht
    have htL : t ∈ L := List.mem_toFinset.mp ht
    have hprop := hLprop t htL
    rcases t with ⟨u, v, k, c1, c2⟩
    rcases hprop with ⟨huv, hku, hkv, hc1u, hc1v, hc2u, hc2v, hc12, hkc1, hkc2, hknH, hc1H, hc2H⟩
    have huv_ne : u ≠ v := ne_of_lt huv
    have hmem_triple : ∀ i j l : Fin 5, i ≠ j → i ≠ l → j ≠ l →
        (insert (φ l) ({φ i, φ j} : Finset (Fin N)) ∈ F ↔ ({i, j, l} : Finset (Fin 5)) ∈ H0) := by
      intro i j l hij hil hjl
      have heq : insert (φ l) ({φ i, φ j} : Finset (Fin N)) = ({i, j, l} : Finset (Fin 5)).map φ := by
        rw [lift_triple_eq]; ext w; simp [or_comm, or_assoc]
      rw [heq]
      exact hiso _ (card_triple_fin5 hij hil hjl)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
      exact Finset.card_pair (φ.injective.ne huv_ne)
    · refine ⟨?_, ?_, ?_, φ.injective.ne hc12, ?_, ?_, ?_⟩
      · simp [φ.injective.eq_iff, hku, hkv]
      · simp [φ.injective.eq_iff, hc1u, hc1v]
      · simp [φ.injective.eq_iff, hc2u, hc2v]
      · rw [hmem_triple u v k huv_ne hku.symm hkv.symm]; exact hknH
      · rw [hmem_triple u v c1 huv_ne hc1u.symm hc1v.symm]; exact hc1H
      · rw [hmem_triple u v c2 huv_ne hc2u.symm hc2v.symm]; exact hc2H
    · simp only [span5, liftTuple]
      rw [← hφU, ← fin5_cover huv_ne hku hkv hc1u hc1v hc2u hc2v hkc1 hkc2 hc12]
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨c2, by simp, rfl⟩
        · exact ⟨c1, by simp, rfl⟩
        · exact ⟨k, by simp, rfl⟩
        · exact ⟨u, by simp, rfl⟩
        · exact ⟨v, by simp, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro t1 ht1 t2 ht2 heq
    exact liftTuple_inj φ (hLprop t1 (List.mem_toFinset.mp ht1)).1
      (hLprop t2 (List.mem_toFinset.mp ht2)).1 heq

/-! ### Putting everything together -/

lemma nat_core_inequality (F : Finset (Finset (Fin N)))
    (hfree : ∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) :
    4 * (∑ p ∈ Pairs N, ∑ k ∈ Kbar F p, alpha F (insert k p) * (alpha F (insert k p) - 1)) ≤
      (∑ p ∈ Pairs N, (deg F p - 1) * W F p) +
        (∑ p ∈ Pairs N, dbar F p * (deg F p * (deg F p - 1))) := by
  classical
  let Uset := (Fives N).filter (HasDoubleApex F)
  let Pset := Uset.filter (fun U => (U.powersetCard 3 ∩ F).card = 7)
  let Qset := Uset.filter (fun U => (U.powersetCard 3 ∩ F).card = 6)
  have hdisjPQ : Disjoint Pset Qset := by
    rw [Finset.disjoint_left]
    intro U hP hQ
    have h7 := (Finset.mem_filter.mp hP).2
    have h6 := (Finset.mem_filter.mp hQ).2
    omega
  have hU_eq : Uset = Pset ∪ Qset := by
    ext U
    simp only [Finset.mem_union, Pset, Qset, Finset.mem_filter]
    constructor
    · intro hU
      rcases double_apex_classify F hfree hU with ⟨h7, _⟩ | ⟨h6, _⟩
      · exact Or.inl ⟨hU, h7⟩
      · exact Or.inr ⟨hU, h6⟩
    · rintro (⟨hU, _⟩ | ⟨hU, _⟩) <;> exact hU
  have hUcard : Uset.card = Pset.card + Qset.card := by
    rw [hU_eq, Finset.card_union_of_disjoint hdisjPQ]
  have hPsub : Pset ⊆ Fives N := fun U hU =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).1
  have hQsub : Qset ⊆ Fives N := fun U hU =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).1
  have hPQsub : Pset ∪ Qset ⊆ Fives N := Finset.union_subset hPsub hQsub
  have hLHS : 4 * (∑ p ∈ Pairs N, ∑ k ∈ Kbar F p,
      alpha F (insert k p) * (alpha F (insert k p) - 1)) = 24 * (Pset.card + Qset.card) := by
    rw [sum_pairs_Kbar F (fun e => alpha F e * (alpha F e - 1))]
    have h2 : (∑ e ∈ NonEdges F, alpha F e * (alpha F e - 1)) =
        2 * ∑ e ∈ NonEdges F, (alpha F e).choose 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      have hch := Nat.choose_two_right (alpha F e)
      have heven : Even (alpha F e * (alpha F e - 1)) := Nat.even_mul_pred_self (alpha F e)
      rcases heven with ⟨m, hm⟩
      omega
    rw [h2, sum_choose_two_alpha_eq_card_double_apex F hfree]
    change 4 * (3 * (2 * Uset.card)) = 24 * (Pset.card + Qset.card)
    rw [hUcard]; ring
  have hT1_lb : 10 * Pset.card + 6 * Qset.card ≤ (T1 F).card := by
    have hpart : (T1 F).card = ∑ U ∈ Fives N, ((T1 F).filter (fun s => span5 s = U)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext s
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hs => ⟨span5 s, span5_mem_Fives_of_mem_T1 hs, hs, rfl⟩, fun ⟨_, _, hs, _⟩ => hs⟩
      · intro U1 _ U2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc 10 * Pset.card + 6 * Qset.card
        = (∑ _U ∈ Pset, 10) + (∑ _U ∈ Qset, 6) := by simp [mul_comm]
      _ ≤ (∑ U ∈ Pset, ((T1 F).filter (fun s => span5 s = U)).card) +
            (∑ U ∈ Qset, ((T1 F).filter (fun s => span5 s = U)).card) := by
          apply Nat.add_le_add
          · apply Finset.sum_le_sum
            intro U hUP
            have hU := (Finset.mem_filter.mp hUP).1
            have h7 := (Finset.mem_filter.mp hUP).2
            rcases double_apex_classify F hfree hU with ⟨_, φ, hφU, hiso⟩ | ⟨h6, _⟩
            · exact list1P_ok.2.1 ▸ fiber_T1_lower F P0 list1P list1P_ok.1 list1P_ok.2.2 φ hφU hiso
            · omega
          · apply Finset.sum_le_sum
            intro U hUQ
            have hU := (Finset.mem_filter.mp hUQ).1
            have h6 := (Finset.mem_filter.mp hUQ).2
            rcases double_apex_classify F hfree hU with ⟨h7, _⟩ | ⟨_, φ, hφU, hiso⟩
            · omega
            · exact list1Q_ok.2.1 ▸ fiber_T1_lower F Q0 list1Q list1Q_ok.1 list1Q_ok.2.2 φ hφU hiso
      _ = ∑ U ∈ Pset ∪ Qset, ((T1 F).filter (fun s => span5 s = U)).card := by
          rw [Finset.sum_union hdisjPQ]
      _ ≤ ∑ U ∈ Fives N, ((T1 F).filter (fun s => span5 s = U)).card :=
          Finset.sum_le_sum_of_subset hPQsub
  have hT2_lb : 14 * Pset.card + 18 * Qset.card ≤ (T2 F).card := by
    have hpart : (T2 F).card = ∑ U ∈ Fives N, ((T2 F).filter (fun s => span5 s = U)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext s
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hs => ⟨span5 s, span5_mem_Fives_of_mem_T2 hs, hs, rfl⟩, fun ⟨_, _, hs, _⟩ => hs⟩
      · intro U1 _ U2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc 14 * Pset.card + 18 * Qset.card
        = (∑ _U ∈ Pset, 14) + (∑ _U ∈ Qset, 18) := by simp [mul_comm]
      _ ≤ (∑ U ∈ Pset, ((T2 F).filter (fun s => span5 s = U)).card) +
            (∑ U ∈ Qset, ((T2 F).filter (fun s => span5 s = U)).card) := by
          apply Nat.add_le_add
          · apply Finset.sum_le_sum
            intro U hUP
            have hU := (Finset.mem_filter.mp hUP).1
            have h7 := (Finset.mem_filter.mp hUP).2
            rcases double_apex_classify F hfree hU with ⟨_, φ, hφU, hiso⟩ | ⟨h6, _⟩
            · exact list2P_ok.2.1 ▸ fiber_T2_lower F P0 list2P list2P_ok.1 list2P_ok.2.2 φ hφU hiso
            · omega
          · apply Finset.sum_le_sum
            intro U hUQ
            have hU := (Finset.mem_filter.mp hUQ).1
            have h6 := (Finset.mem_filter.mp hUQ).2
            rcases double_apex_classify F hfree hU with ⟨h7, _⟩ | ⟨_, φ, hφU, hiso⟩
            · omega
            · exact list2Q_ok.2.1 ▸ fiber_T2_lower F Q0 list2Q list2Q_ok.1 list2Q_ok.2.2 φ hφU hiso
      _ = ∑ U ∈ Pset ∪ Qset, ((T2 F).filter (fun s => span5 s = U)).card := by
          rw [Finset.sum_union hdisjPQ]
      _ ≤ ∑ U ∈ Fives N, ((T2 F).filter (fun s => span5 s = U)).card :=
          Finset.sum_le_sum_of_subset hPQsub
  rw [hLHS, ← card_T1, ← card_T2]
  omega

theorem main (N : ℕ) (F : Finset (Finset (Fin N)))
    (_hF : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) :
    (∑ p ∈ Pairs N, (dbar F p : ℚ) * w F p * ((4 : ℚ) * w F p - 3)) ≤
      (∑ p ∈ Pairs N, (deg F p : ℚ) * (dbar F p : ℚ) * ((deg F p : ℚ) + w F p - 1)) := by
  have hnat : (4 * (∑ p ∈ Pairs N, ∑ k ∈ Kbar F p,
      alpha F (insert k p) * (alpha F (insert k p) - 1)) : ℚ) ≤
      ((∑ p ∈ Pairs N, (deg F p - 1) * W F p : ℕ) : ℚ) +
        ((∑ p ∈ Pairs N, dbar F p * (deg F p * (deg F p - 1)) : ℕ) : ℚ) := by
    exact_mod_cast nat_core_inequality F hfree
  calc
    (∑ p ∈ Pairs N, (dbar F p : ℚ) * w F p * ((4 : ℚ) * w F p - 3))
      ≤ ∑ p ∈ Pairs N,
          ((4 : ℚ) * ((∑ k ∈ Kbar F p, alpha F (insert k p) * (alpha F (insert k p) - 1) : ℕ) : ℚ) +
            (W F p : ℚ)) := by
          apply Finset.sum_le_sum
          intro p _; exact pair_lhs_bound F p
    _ = (4 : ℚ) * ((∑ p ∈ Pairs N, ∑ k ∈ Kbar F p,
            alpha F (insert k p) * (alpha F (insert k p) - 1) : ℕ) : ℚ) +
          (∑ p ∈ Pairs N, (W F p : ℚ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; rfl
    _ ≤ ((∑ p ∈ Pairs N, (deg F p - 1) * W F p : ℕ) : ℚ) +
          ((∑ p ∈ Pairs N, dbar F p * (deg F p * (deg F p - 1)) : ℕ) : ℚ) +
          (∑ p ∈ Pairs N, (W F p : ℚ)) := by
          have hnat' : (4 : ℚ) * ((∑ p ∈ Pairs N, ∑ k ∈ Kbar F p,
              alpha F (insert k p) * (alpha F (insert k p) - 1) : ℕ) : ℚ) ≤
            ((∑ p ∈ Pairs N, (deg F p - 1) * W F p : ℕ) : ℚ) +
              ((∑ p ∈ Pairs N, dbar F p * (deg F p * (deg F p - 1)) : ℕ) : ℚ) := by
            exact_mod_cast nat_core_inequality F hfree
          linarith
    _ = ∑ p ∈ Pairs N, ((W F p : ℚ) + (((deg F p - 1) * W F p : ℕ) : ℚ) +
          ((dbar F p * (deg F p * (deg F p - 1)) : ℕ) : ℚ)) := by
          push_cast
          simp only [Finset.sum_add_distrib]
          ring
    _ = ∑ p ∈ Pairs N, (deg F p : ℚ) * (dbar F p : ℚ) * ((deg F p : ℚ) + w F p - 1) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact (pair_rhs_rewrite F (Finset.mem_powersetCard.mp hp).2).symm

end Main

end ChungLuFiveVertex

theorem Conjectures.TuranHypergraphs.ChungLuFiveVertexInequality : by
  classical
  exact ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ e ∈ F, e.card = 3) →
    (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
    let Pairs : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 2
    let d : Finset (Fin N) → ℕ := fun p =>
      ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)).card
    let dbar : Finset (Fin N) → ℕ := fun p =>
      ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∉ F)).card
    let W : Finset (Fin N) → ℕ := fun p =>
      (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter (fun ak =>
        ak.1 ∉ p ∧ ak.2 ∉ p ∧ ak.1 ≠ ak.2 ∧ insert ak.2 p ∉ F ∧
        (∀ e ∈ (insert ak.1 (insert ak.2 p)).powersetCard 3, e ≠ insert ak.2 p → e ∈ F))).card
    let w : Finset (Fin N) → ℚ := fun p => (W p : ℚ) / (dbar p : ℚ)
    (∑ p ∈ Pairs, (dbar p : ℚ) * w p * ((4 : ℚ) * w p - 3)) ≤
      (∑ p ∈ Pairs, (d p : ℚ) * (dbar p : ℚ) * ((d p : ℚ) + w p - 1))
  := fun N F hF hfree => ChungLuFiveVertex.main N F hF hfree
