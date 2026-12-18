import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part003
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part007
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part008
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part009
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveDiscGlueRows
open Classical

namespace GNW.FiveGlue

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

 
def EndsAt {π : Type} (dst den : π → V) (c : π) (a b : V) : Prop :=
  (dst c = a ∧ den c = b) ∨ (dst c = b ∧ den c = a)

 


lemma hcount_of_bij {π σ : Type} [Fintype π] [Fintype σ] (A : Equiv.Perm V) (sst : σ → V)
    (slen : σ → ℕ) (dst den : π → V) (hne : ∀ c, dst c ≠ den c) (f : π × Bool → σ × Bool)
    (hf : Function.Bijective f)
    (hcomp : ∀ cb : π × Bool, (if cb.2 then den cb.1 else dst cb.1) =
      (if (f cb).2 then (A ^ slen (f cb).1) (sst (f cb).1) else sst (f cb).1)) (v : V) :
    (Finset.univ.filter fun c => v = dst c ∨ v = den c).card =
      (Finset.univ.filter fun s => sst s = v).card +
        (Finset.univ.filter fun s => (A ^ slen s) (sst s) = v).card := by
  classical
  simp only [Finset.card_filter]
  have h1 : ∀ c, (if v = dst c ∨ v = den c then 1 else 0 : ℕ) =
      (if (if false then den c else dst c) = v then 1 else 0) +
        (if (if true then den c else dst c) = v then 1 else 0) := by
    intro c
    simp only [Bool.false_eq_true, if_false, if_true]
    by_cases ha : dst c = v <;> by_cases hb : den c = v
    · exact absurd (ha.trans hb.symm) (hne c)
    · rw [if_pos (Or.inl ha.symm), if_pos ha, if_neg hb]
    · rw [if_pos (Or.inr hb.symm), if_neg ha, if_pos hb]
    · rw [if_neg (by rintro (h | h) <;> [exact ha h.symm; exact hb h.symm]), if_neg ha, if_neg hb]
  have h2 := Fintype.sum_bijective f hf
    (fun cb : π × Bool => (if (if cb.2 then den cb.1 else dst cb.1) = v then 1 else 0 : ℕ))
    (fun sb : σ × Bool => (if (if sb.2 then (A ^ slen sb.1) (sst sb.1) else sst sb.1) = v
      then 1 else 0 : ℕ)) (fun cb => by rw [hcomp cb])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h2
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton] at h2
  rw [Finset.sum_congr rfl (fun c _ => h1 c), ← Finset.sum_add_distrib]
  simp only [Bool.false_eq_true, if_false, if_true] at h2 ⊢
  rw [show (∑ x, ((if den x = v then 1 else 0) + (if dst x = v then 1 else 0)) : ℕ) =
      ∑ x, ((if dst x = v then 1 else 0) + (if den x = v then 1 else 0)) from
      Finset.sum_congr rfl (fun x _ => add_comm _ _)] at h2
  rw [h2]
  first
    | exact Finset.sum_congr rfl (fun x _ => add_comm _ _)
    | (rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun x _ => add_comm _ _))

 
structure GlueData (G : SimpleGraph V) where
  A : Equiv.Perm V
  hA : ∀ v, G.Adj v (A v)
  σ : Type
  [fσ : Fintype σ]
  sst : σ → V
  slen : σ → ℕ
  slen_pos : ∀ s, 0 < slen s
  edge_inj : ∀ s s' j j', j < slen s → j' < slen s' → (A ^ j) (sst s) = (A ^ j') (sst s') →
    s = s' ∧ j = j'
  π : Type
  [fπ : Fintype π]
  dp : π → List V
  dst : π → V
  den : π → V
  hdp : ∀ c, (dp c).IsChain G.Adj ∧ (dp c).Nodup ∧ (dp c).head? = some (dst c) ∧
    (dp c).getLast? = some (den c) ∧ dst c ≠ den c
  hint : ∀ c v, v ∈ dp c → v ≠ dst c → v ≠ den c →
    ∃ s j, 0 < j ∧ j < slen s ∧ (A ^ j) (sst s) = v
  hexcl : ∀ c c' v, c ≠ c' → v ∈ dp c → v ∈ dp c' → v = dst c ∨ v = den c
  hcov : ∀ s j, 0 < j → j < slen s → ∃ c, (A ^ j) (sst s) ∈ dp c
  hcount : ∀ v, (Finset.univ.filter fun c => v = dst c ∨ v = den c).card =
    (Finset.univ.filter fun s => sst s = v).card +
      (Finset.univ.filter fun s => (A ^ slen s) (sst s) = v).card
  m : ℕ
  Dp : ℕ → σ
  Dm : ℕ → σ
  hDne : ∀ i ≤ m, Dp i ≠ Dm i
  horb : ∀ i ≤ m, ∃ n : ℕ, (A ^ n) (sst (Dp i)) = sst (Dm i)
  hsep : ∀ i ≤ m, ∀ i' ≤ m, i ≠ i' → ∀ n : ℕ,
    (A ^ n) (sst (Dp i)) ≠ sst (Dp i') ∧ (A ^ n) (sst (Dp i)) ≠ sst (Dm i')
  hall : ∀ v, ∃ i ≤ m, ∃ n : ℕ, (A ^ n) v = sst (Dp i)
  hplus : ∀ i < m, ∃ c, EndsAt dst den c (sst (Dp (i + 1))) ((A ^ slen (Dp i)) (sst (Dp i)))
  hminus : ∀ i < m, ∃ c, EndsAt dst den c (sst (Dm (i + 1))) ((A ^ slen (Dm i)) (sst (Dm i)))
  hzero : ∃ c, EndsAt dst den c (sst (Dm 0)) ((A ^ slen (Dm 0)) (sst (Dm 0)))
  hextra : ∀ s, (∀ i ≤ m, s ≠ Dp i ∧ s ≠ Dm i) →
    ∃ c, EndsAt dst den c (sst s) ((A ^ slen s) (sst s))

namespace GlueData

variable {G : SimpleGraph V} (D : GlueData G)

instance : Fintype D.σ := D.fσ
instance : Fintype D.π := D.fπ

 
def send (s : D.σ) : V := (D.A ^ D.slen s) (D.sst s)

 
def Ret (v : V) : Prop := ∀ s j, j < D.slen s → (D.A ^ j) (D.sst s) ≠ v

 
def Int (v : V) : Prop := ∃ s j, 0 < j ∧ j < D.slen s ∧ (D.A ^ j) (D.sst s) = v

 

lemma pow_succ_apply (j : ℕ) (v : V) : (D.A ^ (j + 1)) v = D.A ((D.A ^ j) v) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

lemma pow_add_apply (a b : ℕ) (v : V) : (D.A ^ (a + b)) v = (D.A ^ a) ((D.A ^ b) v) := by
  rw [pow_add, Equiv.Perm.mul_apply]

lemma A_ne (v : V) : D.A v ≠ v := (G.ne_of_adj (D.hA v)).symm

lemma symm_ne (v : V) : D.A.symm v ≠ v := by
  intro h
  have := D.A.apply_symm_apply v
  rw [h] at this
  exact D.A_ne v this

lemma send_eq (s : D.σ) : D.send s = D.A ((D.A ^ (D.slen s - 1)) (D.sst s)) := by
  unfold send
  rw [← pow_succ_apply, Nat.sub_add_cancel (D.slen_pos s)]

lemma sst_inj {s s' : D.σ} (h : D.sst s = D.sst s') : s = s' :=
  (D.edge_inj s s' 0 0 (D.slen_pos s) (D.slen_pos s') (by simpa using h)).1

lemma send_inj {s s' : D.σ} (h : D.send s = D.send s') : s = s' := by
  rw [send_eq, send_eq] at h
  exact (D.edge_inj s s' _ _ (by have := D.slen_pos s; omega) (by have := D.slen_pos s'; omega)
    (D.A.injective h)).1

lemma int_ne_sst {v : V} (hv : D.Int v) (s : D.σ) : D.sst s ≠ v := by
  obtain ⟨S, j, hj0, hj, rfl⟩ := hv
  intro h
  have := D.edge_inj s S 0 j (D.slen_pos s) hj (by rw [pow_zero, Equiv.Perm.one_apply]; exact h)
  omega

lemma int_ne_send {v : V} (hv : D.Int v) (s : D.σ) : D.send s ≠ v := by
  obtain ⟨S, j, hj0, hj, rfl⟩ := hv
  intro h
  have h2 : (D.A ^ j) (D.sst S) = D.A ((D.A ^ (j - 1)) (D.sst S)) := by
    rw [← pow_succ_apply, Nat.sub_add_cancel hj0]
  rw [send_eq, h2] at h
  obtain ⟨rfl, h3⟩ := D.edge_inj s S _ _ (by have := D.slen_pos s; omega) (by omega)
    (D.A.injective h)
  omega

lemma int_not_ret {v : V} (hv : D.Int v) : ¬ D.Ret v := by
  obtain ⟨S, j, -, hj, rfl⟩ := hv
  exact fun h => h S j hj rfl

lemma int_not_ret_symm {v : V} (hv : D.Int v) : ¬ D.Ret (D.A.symm v) := by
  obtain ⟨S, j, hj0, hj, rfl⟩ := hv
  intro h
  apply h S (j - 1) (by omega)
  rw [show (D.A ^ j) (D.sst S) = D.A ((D.A ^ (j - 1)) (D.sst S)) by
    rw [← pow_succ_apply, Nat.sub_add_cancel hj0], Equiv.symm_apply_apply]

 
lemma not_ret_iff {v : V} (hv : ¬ D.Int v) : ¬ D.Ret v ↔ ∃ s, D.sst s = v := by
  constructor
  · intro h
    unfold Ret at h
    push Not at h
    obtain ⟨s, j, hj, hjv⟩ := h
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨s, by simpa using hjv⟩
    · exact absurd ⟨s, j, hj0, hj, hjv⟩ hv
  · rintro ⟨s, rfl⟩ h
    exact h s 0 (D.slen_pos s) (by simp)

 
lemma not_ret_symm_iff {v : V} (hv : ¬ D.Int v) : ¬ D.Ret (D.A.symm v) ↔ ∃ s, D.send s = v := by
  constructor
  · intro h
    unfold Ret at h
    push Not at h
    obtain ⟨s, j, hj, hjv⟩ := h
    have hv' : (D.A ^ (j + 1)) (D.sst s) = v := by
      rw [pow_succ_apply, hjv, Equiv.apply_symm_apply]
    by_cases hjs : j + 1 < D.slen s
    · exact absurd ⟨s, j + 1, by omega, hjs, hv'⟩ hv
    · exact ⟨s, by unfold send; rw [show D.slen s = j + 1 by omega]; exact hv'⟩
  · rintro ⟨s, rfl⟩ h
    apply h s (D.slen s - 1) (by have := D.slen_pos s; omega)
    rw [send_eq, Equiv.symm_apply_apply]

 

 
abbrev ι := D.π ⊕ {u : V // D.Ret u}

 
def pc : D.ι → List V
  | .inl c => D.dp c
  | .inr u => [u.1, D.A u.1]

 
def st : D.ι → V
  | .inl c => D.dst c
  | .inr u => u.1

 
def en : D.ι → V
  | .inl c => D.den c
  | .inr u => D.A u.1

lemma hpc (c : D.ι) : (D.pc c).IsChain G.Adj ∧ (D.pc c).Nodup ∧ (D.pc c).head? = some (D.st c) ∧
    (D.pc c).getLast? = some (D.en c) ∧ D.st c ≠ D.en c := by
  rcases c with c | u
  · exact D.hdp c
  · refine ⟨?_, ?_, rfl, rfl, (D.A_ne u.1).symm⟩
    · simp only [pc, List.isChain_pair]
      exact D.hA u.1
    · simp only [pc, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact (D.A_ne u.1).symm

lemma dst_mem (c : D.π) : D.dst c ∈ D.dp c := List.mem_of_mem_head? (D.hdp c).2.2.1

lemma den_mem (c : D.π) : D.den c ∈ D.dp c := List.mem_of_mem_getLast? (D.hdp c).2.2.2.1

 
lemma end_not_int {c : D.π} {v : V} (hv : v = D.dst c ∨ v = D.den c) : ¬ D.Int v := by
  intro hint
  have hpos : 0 < (Finset.univ.filter fun c => v = D.dst c ∨ v = D.den c).card :=
    Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
  rw [D.hcount] at hpos
  rcases Nat.eq_zero_or_pos (Finset.univ.filter fun s => D.sst s = v).card with h0 | h0
  · rw [h0, zero_add] at hpos
    obtain ⟨s, hs⟩ := Finset.card_pos.1 hpos
    exact D.int_ne_send hint s (Finset.mem_filter.1 hs).2
  · obtain ⟨s, hs⟩ := Finset.card_pos.1 h0
    exact D.int_ne_sst hint s (Finset.mem_filter.1 hs).2

 
lemma blockEnd_not_int {c : D.ι} {v : V} (hv : v = D.st c ∨ v = D.en c) : ¬ D.Int v := by
  rcases c with c | u
  · exact D.end_not_int hv
  · intro hint
    rcases hv with h | h
    · rw [h] at hint
      exact D.int_not_ret hint u.2
    · rw [h] at hint
      apply D.int_not_ret_symm hint
      show D.Ret (D.A.symm (D.A u.1))
      rw [Equiv.symm_apply_apply]
      exact u.2

 

lemma card_sst_le (v : V) : (Finset.univ.filter fun s => D.sst s = v).card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb =>
    D.sst_inj ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)

lemma card_send_le (v : V) : (Finset.univ.filter fun s => D.send s = v).card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb =>
    D.send_inj ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)

lemma card_sst_eq (v : V) :
    (Finset.univ.filter fun s => D.sst s = v).card = if ∃ s, D.sst s = v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    have := D.card_sst_le v
    have : 0 < (Finset.univ.filter fun s => D.sst s = v).card :=
      Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    exact h ⟨s, hs⟩

lemma card_send_eq (v : V) :
    (Finset.univ.filter fun s => D.send s = v).card = if ∃ s, D.send s = v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    have := D.card_send_le v
    have : 0 < (Finset.univ.filter fun s => D.send s = v).card :=
      Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    exact h ⟨s, hs⟩

 
lemma card_dp (v : V) : (Finset.univ.filter fun c => v = D.dst c ∨ v = D.den c).card =
    (if ∃ s, D.sst s = v then 1 else 0) + (if ∃ s, D.send s = v then 1 else 0) := by
  rw [D.hcount, ← D.card_sst_eq, ← D.card_send_eq]
  rfl

lemma inr_end_iff {v : V} (u : {u : V // D.Ret u}) :
    (v = D.st (.inr u) ∨ v = D.en (.inr u)) ↔ (u.1 = v ∨ u.1 = D.A.symm v) := by
  show (v = u.1 ∨ v = D.A u.1) ↔ _
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; rw [h, Equiv.symm_apply_apply]
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; rw [h, Equiv.apply_symm_apply]

 
lemma ends_pair {v : V} (hv : ¬ D.Int v) :
    ∃ e₁ e₂ : D.ι, e₁ ≠ e₂ ∧ ∀ c, (v = D.st c ∨ v = D.en c) ↔ c = e₁ ∨ c = e₂ := by
  have hcard := D.card_dp v
  have hS := D.not_ret_iff hv
  have hE := D.not_ret_symm_iff hv
  have hne : v ≠ D.A.symm v := (D.symm_ne v).symm
  by_cases h1 : ∃ s, D.sst s = v <;> by_cases h2 : ∃ s, D.send s = v
  · 
    rw [if_pos h1, if_pos h2] at hcard
    obtain ⟨c₁, c₂, hc, hset⟩ := Finset.card_eq_two.1 hcard
    have hR1 : ¬ D.Ret v := hS.2 h1
    have hR2 : ¬ D.Ret (D.A.symm v) := hE.2 h2
    refine ⟨.inl c₁, .inl c₂, fun e => hc (Sum.inl_injective e), fun c => ?_⟩
    rcases c with c | u
    · have := congrArg (fun F => c ∈ F) hset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at this
      show (v = D.dst c ∨ v = D.den c) ↔ _
      rw [this]
      simp
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · exact absurd (h ▸ u.2) hR1
        · exact absurd (h ▸ u.2) hR2
      · rintro (h | h) <;> cases h
  · 
    rw [if_pos h1, if_neg h2] at hcard
    obtain ⟨c₁, hset⟩ := Finset.card_eq_one.1 hcard
    have hR1 : ¬ D.Ret v := hS.2 h1
    have hR2 : D.Ret (D.A.symm v) := by by_contra h; exact h2 (hE.1 h)
    refine ⟨.inl c₁, .inr ⟨D.A.symm v, hR2⟩, Sum.inl_ne_inr, fun c => ?_⟩
    rcases c with c | u
    · have := congrArg (fun F => c ∈ F) hset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
      show (v = D.dst c ∨ v = D.den c) ↔ _
      rw [this]
      simp
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · exact absurd (h ▸ u.2) hR1
        · right; exact congrArg Sum.inr (Subtype.ext h)
      · rintro (h | h)
        · cases h
        · right; cases h; rfl
  · 
    rw [if_neg h1, if_pos h2] at hcard
    obtain ⟨c₁, hset⟩ := Finset.card_eq_one.1 hcard
    have hR1 : D.Ret v := by by_contra h; exact h1 (hS.1 h)
    have hR2 : ¬ D.Ret (D.A.symm v) := hE.2 h2
    refine ⟨.inl c₁, .inr ⟨v, hR1⟩, Sum.inl_ne_inr, fun c => ?_⟩
    rcases c with c | u
    · have := congrArg (fun F => c ∈ F) hset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
      show (v = D.dst c ∨ v = D.den c) ↔ _
      rw [this]
      simp
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · right; exact congrArg Sum.inr (Subtype.ext h)
        · exact absurd (h ▸ u.2) hR2
      · rintro (h | h)
        · cases h
        · left; cases h; rfl
  · 
    rw [if_neg h1, if_neg h2] at hcard
    have hR1 : D.Ret v := by by_contra h; exact h1 (hS.1 h)
    have hR2 : D.Ret (D.A.symm v) := by by_contra h; exact h2 (hE.1 h)
    refine ⟨.inr ⟨v, hR1⟩, .inr ⟨D.A.symm v, hR2⟩,
      fun e => hne (congrArg Subtype.val (Sum.inr_injective e)), fun c => ?_⟩
    rcases c with c | u
    · have hnot : ¬ (v = D.dst c ∨ v = D.den c) := by
        intro h
        have : 0 < (Finset.univ.filter fun c => v = D.dst c ∨ v = D.den c).card :=
          Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
        omega
      constructor
      · intro h; exact absurd h hnot
      · rintro (h | h) <;> cases h
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · left; exact congrArg Sum.inr (Subtype.ext h)
        · right; exact congrArg Sum.inr (Subtype.ext h)
      · rintro (h | h)
        · left; cases h; rfl
        · right; cases h; rfl

lemma hend (c : D.ι) (v : V) (hv : v = D.st c ∨ v = D.en c) :
    ∃ c', c' ≠ c ∧ (v = D.st c' ∨ v = D.en c') ∧
      ∀ c'', (v = D.st c'' ∨ v = D.en c'') → c'' = c ∨ c'' = c' := by
  obtain ⟨e₁, e₂, hne, hiff⟩ := D.ends_pair (D.blockEnd_not_int hv)
  rcases (hiff c).1 hv with rfl | rfl
  · refine ⟨e₂, hne.symm, (hiff e₂).2 (Or.inr rfl), fun c'' h => (hiff c'').1 h⟩
  · refine ⟨e₁, hne, (hiff e₁).2 (Or.inl rfl), fun c'' h => ?_⟩
    rcases (hiff c'').1 h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'

lemma hinner (c c' : D.ι) (v : V) (hcc : c' ≠ c) (hv : v ∈ D.pc c) (hv' : v ∈ D.pc c') :
    v = D.st c ∨ v = D.en c := by
  rcases c with d | u
  · by_cases hd : v = D.dst d ∨ v = D.den d
    · exact hd
    push Not at hd
    have hint : D.Int v := by
      obtain ⟨s, j, h0, hj, hjv⟩ := D.hint d v hv hd.1 hd.2
      exact ⟨s, j, h0, hj, hjv⟩
    rcases c' with d' | u'
    · exact D.hexcl d d' v (fun e => hcc (congrArg Sum.inl e.symm)) hv hv'
    · exfalso
      simp only [pc, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl
      · exact D.int_not_ret hint u'.2
      · apply D.int_not_ret_symm hint
        rw [Equiv.symm_apply_apply]
        exact u'.2
  · simp only [pc, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
    exact hv

 

 
def SameP (a b : V) : Prop := ∃ c, a ∈ D.pc c ∧ b ∈ D.pc c

 
def DS (v : V) : Prop := ∃ i ≤ D.m, v = D.sst (D.Dp i) ∨ v = D.sst (D.Dm i)

lemma ds_not_int {v : V} (h : D.DS v) : ¬ D.Int v := by
  obtain ⟨i, -, rfl | rfl⟩ := h
  · intro hi; exact D.int_ne_sst hi _ rfl
  · intro hi; exact D.int_ne_sst hi _ rfl

lemma sameP_of_ends {c : D.π} {a b : V} (h : EndsAt D.dst D.den c a b) : D.SameP a b := by
  refine ⟨.inl c, ?_, ?_⟩ <;> simp only [pc] <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact D.dst_mem c
  · exact D.den_mem c
  · exact D.den_mem c
  · exact D.dst_mem c

 
lemma walk (v₀ : V) (n : ℕ) (h0 : ¬ D.Int v₀) (hn : ¬ D.Int ((D.A ^ n) v₀))
    (hpre : ∀ s < n, ¬ D.DS ((D.A ^ s) v₀)) :
    Relation.ReflTransGen D.SameP v₀ ((D.A ^ n) v₀) := by
  have key := fg_walk (R := D.SameP) (fun s => (D.A ^ s) v₀) (fun s => ¬ D.Int ((D.A ^ s) v₀))
    (b := n) (fun s hs hsb => ?_) 0 (by simpa using h0) (Nat.zero_le _)
  · simpa using key
  set u := (D.A ^ s) v₀ with hu
  by_cases hr : D.Ret u
  · refine ⟨s + 1, by omega, by omega, ?_, ?_⟩
    · show ¬ D.Int ((D.A ^ (s + 1)) v₀)
      rw [pow_succ_apply, ← hu]
      intro hi
      apply D.int_not_ret_symm hi
      rw [Equiv.symm_apply_apply]
      exact hr
    · show Relation.ReflTransGen D.SameP ((D.A ^ s) v₀) ((D.A ^ (s + 1)) v₀)
      rw [pow_succ_apply, ← hu]
      refine Relation.ReflTransGen.single ⟨.inr ⟨u, hr⟩, ?_, ?_⟩ <;> simp [pc]
  · obtain ⟨S, hS⟩ := (D.not_ret_iff hs).1 hr
    have hnd : ∀ i ≤ D.m, S ≠ D.Dp i ∧ S ≠ D.Dm i := by
      intro i hi
      refine ⟨fun e => hpre s hsb ⟨i, hi, Or.inl ?_⟩, fun e => hpre s hsb ⟨i, hi, Or.inr ?_⟩⟩
      · rw [← hu, ← hS, e]
      · rw [← hu, ← hS, e]
    obtain ⟨c, hc⟩ := D.hextra S hnd
    have hle : s + D.slen S ≤ n := by
      by_contra hlt
      push Not at hlt
      apply hn
      refine ⟨S, n - s, by omega, by omega, ?_⟩
      rw [hS, hu, ← pow_add_apply, Nat.sub_add_cancel hsb.le]
    have hend : (D.A ^ (s + D.slen S)) v₀ = D.send S := by
      rw [add_comm, pow_add_apply, ← hu, ← hS]; rfl
    refine ⟨s + D.slen S, by have := D.slen_pos S; omega, hle, ?_, ?_⟩
    · show ¬ D.Int ((D.A ^ (s + D.slen S)) v₀)
      rw [hend]
      intro hi; exact D.int_ne_send hi S rfl
    · show Relation.ReflTransGen D.SameP ((D.A ^ s) v₀) ((D.A ^ (s + D.slen S)) v₀)
      rw [hend, ← hu, ← hS]
      exact Relation.ReflTransGen.single (D.sameP_of_ends hc)

 
lemma exists_period (v : V) : ∃ N, 0 < N ∧ (D.A ^ N) v = v :=
  ⟨orderOf D.A, orderOf_pos D.A, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩

 
lemma orbit_symm {a b : V} {n : ℕ} (h : (D.A ^ n) a = b) : ∃ n' : ℕ, (D.A ^ n') b = a := by
  refine ⟨orderOf D.A * n - n, ?_⟩
  have hO := orderOf_pos D.A
  rw [← h, ← pow_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hO), pow_mul,
    pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]

 

lemma first_hit {D₁ D₂ : D.σ} (hne : D₁ ≠ D₂) (horb : ∃ n : ℕ, (D.A ^ n) (D.sst D₁) = D.sst D₂)
    (honly : ∀ n : ℕ, D.DS ((D.A ^ n) (D.sst D₁)) →
      (D.A ^ n) (D.sst D₁) = D.sst D₁ ∨ (D.A ^ n) (D.sst D₁) = D.sst D₂) :
    Relation.ReflTransGen D.SameP (D.send D₁) (D.sst D₂) := by
  set a := D.sst D₁ with ha
  set ℓ := D.slen D₁ with hℓ
  have hper : ∃ N, 0 < N ∧ (D.A ^ N) a = a := D.exists_period a
  set N := Nat.find hper with hN
  obtain ⟨hN0, hNa⟩ := Nat.find_spec hper
  set β := Nat.find horb with hβ
  have hβb : (D.A ^ β) a = D.sst D₂ := Nat.find_spec horb
  
  have hℓβ : ℓ ≤ β := by
    by_contra hlt
    push Not at hlt
    have := D.edge_inj D₁ D₂ β 0 hlt (D.slen_pos D₂) (by rw [hβb]; simp)
    exact hne this.1
  
  have hβN : β < N := by
    by_contra hge
    push Not at hge
    have e : (D.A ^ β) a = (D.A ^ (β - N)) a := by
      conv_lhs => rw [show β = (β - N) + N by omega]
      rw [pow_add_apply, hNa]
    have h' : (D.A ^ (β - N)) a = D.sst D₂ := e ▸ hβb
    have := Nat.find_min horb (show β - N < β by omega)
    exact this h'
  have hsend : D.send D₁ = (D.A ^ ℓ) a := rfl
  have htgt : (D.A ^ (β - ℓ)) (D.send D₁) = D.sst D₂ := by
    rw [hsend, ← pow_add_apply, Nat.sub_add_cancel hℓβ, hβb]
  have := D.walk (D.send D₁) (β - ℓ) (fun hi => D.int_ne_send hi D₁ rfl)
    (by rw [htgt]; intro hi; exact D.int_ne_sst hi D₂ rfl) (fun s hs hds => ?_)
  · rwa [htgt] at this
  have e : (D.A ^ s) (D.send D₁) = (D.A ^ (s + ℓ)) a := by rw [hsend, pow_add_apply]
  rw [e] at hds
  rcases honly _ hds with h | h
  · 
    have := Nat.find_min hper (show s + ℓ < N by omega)
    exact this ⟨by have := D.slen_pos D₁; omega, h⟩
  · have := Nat.find_min horb (show s + ℓ < β by omega)
    exact this h

 
lemma only_i {i : ℕ} (hi : i ≤ D.m) (n : ℕ) (h : D.DS ((D.A ^ n) (D.sst (D.Dp i)))) :
    (D.A ^ n) (D.sst (D.Dp i)) = D.sst (D.Dp i) ∨ (D.A ^ n) (D.sst (D.Dp i)) = D.sst (D.Dm i) := by
  obtain ⟨i', hi', h'⟩ := h
  by_cases hii : i = i'
  · subst hii; exact h'
  · obtain ⟨h1, h2⟩ := D.hsep i hi i' hi' hii n
    rcases h' with h' | h'
    · exact absurd h' h1
    · exact absurd h' h2

lemma harcA (i : ℕ) (hi : i ≤ D.m) :
    Relation.ReflTransGen D.SameP (D.send (D.Dp i)) (D.sst (D.Dm i)) :=
  D.first_hit (D.hDne i hi) (D.horb i hi) (D.only_i hi)

lemma harcB (i : ℕ) (hi : i ≤ D.m) :
    Relation.ReflTransGen D.SameP (D.send (D.Dm i)) (D.sst (D.Dp i)) := by
  obtain ⟨β, hβ⟩ := D.horb i hi
  refine D.first_hit (D.hDne i hi).symm (D.orbit_symm hβ) (fun n h => ?_)
  have e : (D.A ^ n) (D.sst (D.Dm i)) = (D.A ^ (n + β)) (D.sst (D.Dp i)) := by
    rw [pow_add_apply, hβ]
  rw [e] at h ⊢
  rcases D.only_i hi _ h with h' | h'
  · exact Or.inr h'
  · exact Or.inl h'

 
lemma reach_ds (v : V) : ∃ i ≤ D.m, Relation.ReflTransGen D.SameP v (D.sst (D.Dp i)) ∨
    Relation.ReflTransGen D.SameP v (D.sst (D.Dm i)) := by
  
  obtain ⟨u, hvu, hu⟩ : ∃ u, Relation.ReflTransGen D.SameP v u ∧ ¬ D.Int u := by
    by_cases hv : D.Int v
    · obtain ⟨s, j, hj0, hj, rfl⟩ := hv
      obtain ⟨c, hc⟩ := D.hcov s j hj0 hj
      exact ⟨D.dst c, Relation.ReflTransGen.single ⟨.inl c, hc, D.dst_mem c⟩,
        D.end_not_int (Or.inl rfl)⟩
    · exact ⟨v, .refl, hv⟩
  obtain ⟨i, hi, n, hn⟩ := D.hall u
  have hex : ∃ n, D.DS ((D.A ^ n) u) := ⟨n, i, hi, Or.inl hn⟩
  set n₀ := Nat.find hex
  obtain ⟨i', hi', h'⟩ := Nat.find_spec hex
  have hw := D.walk u n₀ hu (D.ds_not_int (Nat.find_spec hex)) (fun s hs => Nat.find_min hex hs)
  refine ⟨i', hi', ?_⟩
  rcases h' with h' | h'
  · exact Or.inl (hvu.trans (h' ▸ hw))
  · exact Or.inr (hvu.trans (h' ▸ hw))

include D in
 
theorem isHamiltonian (hV : 2 < Fintype.card V) : G.IsHamiltonian := by
  refine fg_isHamiltonian_of_rows G hV D.pc D.st D.en D.hpc (fun c c' v h h1 h2 => D.hinner c c' v h h1 h2)
    D.hend (m := D.m) (fun i => D.sst (D.Dp i)) (fun i => D.send (D.Dp i))
    (fun i => D.sst (D.Dm i)) (fun i => D.send (D.Dm i))
    (fun i hi => D.harcA i hi) (fun i hi => D.harcB i hi) (fun i hi => ?_) (fun i hi => ?_) ?_
    (fun v => ?_)
  · obtain ⟨c, hc⟩ := D.hplus i hi
    exact Relation.ReflTransGen.single (D.sameP_of_ends hc)
  · obtain ⟨c, hc⟩ := D.hminus i hi
    exact Relation.ReflTransGen.single (D.sameP_of_ends hc)
  · obtain ⟨c, hc⟩ := D.hzero
    exact Relation.ReflTransGen.single (D.sameP_of_ends hc)
  · obtain ⟨i, hi, h | h⟩ := D.reach_ds v
    · exact ⟨i, hi, Or.inl h⟩
    · exact ⟨i, hi, Or.inr (Or.inr (Or.inl h))⟩

end GlueData

end GNW.FiveGlue
end Source_TorusFiveDiscGlueRows

section Source_TorusHomologyTreeBFS
open Equiv Function


namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (N : CMap D)

 

 
lemma edge_eq_edge_iff_or (d d' : D) : N.edge d' = N.edge d ↔ d' = d ∨ d' = N.α d := by
  rw [edge_eq_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have key : ∀ k : ℕ, (N.α ^ k) d' = d' ∨ (N.α ^ k) d' = N.α d' := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · right; rfl
        · left; exact N.α_α d'
    rcases key k with h | h
    · left; rw [← hk, h]
    · right; rw [← hk, h, N.α_α]
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩

 
def chainBd (n : D → ℤ) (v : N.Vertex) : ℤ :=
  ∑ d ∈ Finset.univ.filter (fun d => N.vert d = v), N.flowN n d

lemma balancedN_iff_chainBd (n : D → ℤ) : N.BalancedN n ↔ ∀ v, N.chainBd n v = 0 := Iff.rfl

lemma chainBd_add (n m : D → ℤ) (v : N.Vertex) :
    N.chainBd (n + m) v = N.chainBd n v + N.chainBd m v := by
  simp only [chainBd, flowN, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

lemma chainBd_sub (n m : D → ℤ) (v : N.Vertex) :
    N.chainBd (n - m) v = N.chainBd n v - N.chainBd m v := by
  simp only [chainBd, flowN, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

lemma chainBd_zero (v : N.Vertex) : N.chainBd 0 v = 0 := by
  simp [chainBd, flowN]

lemma chainBd_single (d₀ : D) (v : N.Vertex) :
    N.chainBd (Pi.single d₀ 1) v =
      (if N.vert d₀ = v then 1 else 0) - (if N.head d₀ = v then 1 else 0) := by
  have e1 : ∀ d, (Pi.single d₀ (1 : ℤ) : D → ℤ) d = if d = d₀ then 1 else 0 :=
    fun d => Pi.single_apply d₀ 1 d
  have e2 : ∀ d, (Pi.single d₀ (1 : ℤ) : D → ℤ) (N.α d) = if d = N.α d₀ then 1 else 0 := by
    intro d
    rw [Pi.single_apply]
    have : N.α d = d₀ ↔ d = N.α d₀ :=
      ⟨fun h => by rw [← h, N.α_α'], fun h => by rw [h, N.α_α']⟩
    simp only [this]
  simp only [chainBd, flowN, Finset.sum_sub_distrib]
  simp only [e2]
  simp only [e1, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

 
lemma sum_face_coboundary (a : N.Vertex → ℤ) (F : N.Face) :
    ∑ d ∈ Finset.univ.filter (fun d => N.face d = F), (a (N.head d) - a (N.vert d)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp N.φ (fun x => if N.face x = F then a (N.vert x) else 0)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [N.face_φ]
  simp only [N.φ_apply, N.vert_σ]
  rfl

 
lemma balancedN_face (b : N.Face → ℤ) : N.BalancedN (fun d => b (N.face d)) := by
  intro v
  simp only [flowN]
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp N.σ (fun x => if N.vert x = v then b (N.face x) else 0)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [N.vert_σ, N.face_α_eq_face_σ]

 
lemma sum_mul_flowN_comm (a b : D → ℤ) :
    ∑ d, a d * N.flowN b d = ∑ d, b d * N.flowN a d := by
  have e : ∑ d, a d * b (N.α d) = ∑ d, b d * a (N.α d) := by
    rw [← Equiv.sum_comp N.α]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [N.α_α']; ring
  simp only [flowN, mul_sub, Finset.sum_sub_distrib, e]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by ring

 

 
def AStep (A : D → Prop) (v w : N.Vertex) : Prop := ∃ d, A d ∧ N.vert d = v ∧ N.head d = w

 
structure BFSTree (A : D → Prop) (r : N.Vertex) where
   
  dist : N.Vertex → ℕ
   
  par : N.Vertex → D
  par_A : ∀ v, v ≠ r → A (par v)
  head_par : ∀ v, v ≠ r → N.head (par v) = v
  dist_lt : ∀ v, v ≠ r → dist (N.vert (par v)) < dist v

 
def BFSReach (A : D → Prop) (r : N.Vertex) : ℕ → N.Vertex → Prop
  | 0, v => v = r
  | k + 1, v => BFSReach A r k v ∨ ∃ d, A d ∧ BFSReach A r k (N.vert d) ∧ N.head d = v

 
theorem exists_bfsTree (A : D → Prop) (r : N.Vertex)
    (hreach : ∀ v, Relation.ReflTransGen (N.AStep A) r v) : Nonempty (N.BFSTree A r) := by
  classical
  have hex : ∀ v, ∃ k, N.BFSReach A r k v := by
    intro v
    induction hreach v with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨d, hA, hv, hh⟩ := hbc
      refine ⟨k + 1, Or.inr ⟨d, hA, ?_, hh⟩⟩
      rw [hv]; exact hk
  have hpar : ∀ v, v ≠ r → ∃ d, A d ∧ N.head d = v ∧
      Nat.find (hex (N.vert d)) < Nat.find (hex v) := by
    intro v hv
    have hs := Nat.find_spec (hex v)
    have hpos : Nat.find (hex v) ≠ 0 := by
      intro h0
      rw [h0] at hs
      exact hv hs
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [hj] at hs
    simp only [BFSReach] at hs
    rcases hs with hs | ⟨d, hA, hd, hh⟩
    · exact absurd hs (Nat.find_min (hex v) (by omega))
    · refine ⟨d, hA, hh, ?_⟩
      have : Nat.find (hex (N.vert d)) ≤ j := Nat.find_min' _ hd
      omega
  obtain ⟨d0, -⟩ := N.vert_surjective r
  let par : N.Vertex → D := fun v => if h : v = r then d0 else Classical.choose (hpar v h)
  have hspec : ∀ v (h : v ≠ r), par v = Classical.choose (hpar v h) := fun v h => by
    simp only [par, dif_neg h]
  refine ⟨⟨fun v => Nat.find (hex v), par, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩⟩
  · rw [hspec v hv]; exact (Classical.choose_spec (hpar v hv)).1
  · rw [hspec v hv]; exact (Classical.choose_spec (hpar v hv)).2.1
  · rw [hspec v hv]; exact (Classical.choose_spec (hpar v hv)).2.2

namespace BFSTree

variable {N} {A : D → Prop} {r : N.Vertex} (T : N.BFSTree A r)

 
theorem ind (P : N.Vertex → Prop) (h0 : P r) (hs : ∀ v, v ≠ r → P (N.vert (T.par v)) → P v)
    (v : N.Vertex) : P v := by
  suffices h : ∀ k v, T.dist v ≤ k → P v from h _ v le_rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    by_cases h : v = r
    · rw [h]; exact h0
    · have := T.dist_lt v h; omega
  | succ k ih =>
    intro v hv
    by_cases h : v = r
    · rw [h]; exact h0
    · exact hs v h (ih _ (by have := T.dist_lt v h; omega))

 
def IsTreeDart (d : D) : Prop := ∃ u, u ≠ r ∧ (d = T.par u ∨ d = N.α (T.par u))

lemma isTreeDart_α {d : D} : T.IsTreeDart (N.α d) ↔ T.IsTreeDart d := by
  constructor
  · rintro ⟨u, hu, h | h⟩
    · exact ⟨u, hu, Or.inr (by rw [← h, N.α_α'])⟩
    · exact ⟨u, hu, Or.inl (N.α.injective h)⟩
  · rintro ⟨u, hu, h | h⟩
    · exact ⟨u, hu, Or.inr (by rw [h])⟩
    · exact ⟨u, hu, Or.inl (by rw [h, N.α_α'])⟩

lemma isTreeDart_par {u : N.Vertex} (hu : u ≠ r) : T.IsTreeDart (T.par u) := ⟨u, hu, Or.inl rfl⟩

lemma isTreeDart_α_par {u : N.Vertex} (hu : u ≠ r) : T.IsTreeDart (N.α (T.par u)) :=
  ⟨u, hu, Or.inr rfl⟩

lemma head_α_par (u : N.Vertex) : N.head (N.α (T.par u)) = N.vert (T.par u) := by
  simp [head]

lemma vert_α_par {u : N.Vertex} (hu : u ≠ r) : N.vert (N.α (T.par u)) = u := T.head_par u hu

 

 
noncomputable def pot (η : D → ℤ) (v : N.Vertex) : ℤ :=
  if h : v = r then 0 else η (T.par v) + pot η (N.vert (T.par v))
termination_by T.dist v
decreasing_by exact T.dist_lt v h

lemma pot_root (η : D → ℤ) : T.pot η r = 0 := by
  rw [pot]; simp

lemma pot_of_ne (η : D → ℤ) {v : N.Vertex} (hv : v ≠ r) :
    T.pot η v = η (T.par v) + T.pot η (N.vert (T.par v)) := by
  rw [pot, dif_neg hv]

lemma pot_spec (η : D → ℤ) {v : N.Vertex} (hv : v ≠ r) :
    η (T.par v) = T.pot η v - T.pot η (N.vert (T.par v)) := by
  rw [T.pot_of_ne η hv]; ring

 
lemma eq_coboundary_of_isTreeDart (η : D → ℤ) (hα : ∀ d, η (N.α d) = -η d) {d : D}
    (hd : T.IsTreeDart d) : η d = T.pot η (N.head d) - T.pot η (N.vert d) := by
  obtain ⟨u, hu, rfl | rfl⟩ := hd
  · rw [T.pot_spec η hu, T.head_par u hu]
  · rw [hα, T.pot_spec η hu, T.head_α_par u, T.vert_α_par hu]
    ring

 

 
noncomputable def up (v : N.Vertex) : D → ℤ :=
  if h : v = r then 0 else Pi.single (N.α (T.par v)) 1 + up (N.vert (T.par v))
termination_by T.dist v
decreasing_by exact T.dist_lt v h

lemma up_root : T.up r = 0 := by
  rw [up]; simp

lemma up_of_ne {v : N.Vertex} (hv : v ≠ r) :
    T.up v = Pi.single (N.α (T.par v)) 1 + T.up (N.vert (T.par v)) := by
  rw [up, dif_neg hv]

lemma up_supp {v : N.Vertex} {d : D} (h : T.up v d ≠ 0) : ∃ u, u ≠ r ∧ d = N.α (T.par u) := by
  revert h
  refine T.ind (fun v => T.up v d ≠ 0 → ∃ u, u ≠ r ∧ d = N.α (T.par u)) ?_ ?_ v
  · intro h
    rw [T.up_root] at h
    exact absurd rfl h
  · intro v hv ih h
    rw [T.up_of_ne hv, Pi.add_apply, Pi.single_apply] at h
    by_cases hd : d = N.α (T.par v)
    · exact ⟨v, hv, hd⟩
    · rw [if_neg hd, zero_add] at h
      exact ih h

lemma chainBd_up (v w : N.Vertex) :
    N.chainBd (T.up v) w = (if v = w then 1 else 0) - (if r = w then 1 else 0) := by
  refine T.ind (fun v => N.chainBd (T.up v) w = (if v = w then 1 else 0) - (if r = w then 1 else 0))
    ?_ ?_ v
  · rw [T.up_root, N.chainBd_zero, sub_self]
  · intro v hv ih
    rw [T.up_of_ne hv, N.chainBd_add, N.chainBd_single, ih, T.vert_α_par hv, T.head_α_par v]
    ring

 
noncomputable def loop (x : D) : D → ℤ := Pi.single x 1 + T.up (N.head x) - T.up (N.vert x)

lemma loop_balanced (x : D) : N.BalancedN (T.loop x) := by
  intro w
  show N.chainBd (T.loop x) w = 0
  unfold loop
  rw [N.chainBd_sub, N.chainBd_add, N.chainBd_single, T.chainBd_up, T.chainBd_up]
  ring

lemma up_eq_zero_of_not_isTreeDart {d : D} (hd : ¬ T.IsTreeDart d) (v : N.Vertex) :
    T.up v d = 0 := by
  by_contra h
  obtain ⟨u, hu, rfl⟩ := T.up_supp h
  exact hd (T.isTreeDart_α_par hu)

lemma loop_supp (x : D) {d : D} (h : T.loop x d ≠ 0) : d = x ∨ T.IsTreeDart d := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hdx, hd⟩ := hcon
  apply h
  simp only [loop, Pi.sub_apply, Pi.add_apply, Pi.single_apply, if_neg hdx,
    T.up_eq_zero_of_not_isTreeDart hd]
  ring

lemma loop_self (x : D) (hx : ¬ T.IsTreeDart x) : T.loop x x = 1 := by
  simp only [loop, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same,
    T.up_eq_zero_of_not_isTreeDart hx]
  ring

lemma loop_eq_zero (x : D) {d : D} (hd : ¬ T.IsTreeDart d) (hdx : d ≠ x) : T.loop x d = 0 := by
  by_contra h
  rcases T.loop_supp x h with h' | h'
  · exact hdx h'
  · exact hd h'

 

 
theorem eq_zero_of_balanced (f : D → ℤ) (hα : ∀ d, f (N.α d) = -f d)
    (hsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => N.vert d = v), f d = 0)
    (hsupp : ∀ d, f d ≠ 0 → T.IsTreeDart d) : f = 0 := by
  classical
  have hpar : ∀ v, v ≠ r → f (T.par v) = 0 := by
    by_contra hcon
    push_neg at hcon
    let S := Finset.univ.filter (fun v => v ≠ r ∧ f (T.par v) ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨v, hv, hf⟩ := hcon
      exact ⟨v, by simp [S, hv, hf]⟩
    obtain ⟨v, hvS, hmax⟩ := S.exists_max_image T.dist hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
    obtain ⟨hvr, hfv⟩ := hvS
    have hsv := hsum v
    rw [Finset.sum_eq_single (N.α (T.par v))] at hsv
    · rw [hα] at hsv
      exact hfv (neg_eq_zero.1 hsv)
    · intro d hd hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      by_contra hfd
      obtain ⟨u, hu, hdu | hdu⟩ := hsupp d hfd
      · subst hdu
        have hlt : T.dist v < T.dist u := by rw [← hd]; exact T.dist_lt u hu
        have huS : u ∈ S := by simp [S, hu, hfd]
        have := hmax u huS
        omega
      · apply hne
        have huv : u = v := by rw [← T.vert_α_par hu, ← hdu]; exact hd
        rw [hdu, huv]
    · intro h
      exfalso
      apply h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact T.vert_α_par hvr
  funext d
  by_contra hfd
  obtain ⟨u, hu, hdu | hdu⟩ := hsupp d hfd
  · exact hfd (by rw [hdu]; exact hpar u hu)
  · apply hfd
    rw [hdu, hα, hpar u hu, neg_zero]
    rfl

 

 
def edges : Finset N.Edge :=
  (Finset.univ.filter (fun v => v ≠ r)).image (fun v => N.edge (T.par v))

lemma mem_edges_edge (d : D) : N.edge d ∈ T.edges ↔ T.IsTreeDart d := by
  unfold edges IsTreeDart
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, (N.edge_eq_edge_iff_or _ _).1 he.symm⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, ((N.edge_eq_edge_iff_or _ _).2 h).symm⟩

theorem card_edges : T.edges.card = Fintype.card N.Vertex - 1 := by
  classical
  unfold edges
  rw [Finset.card_image_of_injOn]
  · rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  · intro v hv w hw hvw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv hw
    rcases (N.edge_eq_edge_iff_or _ _).1 hvw with h | h
    · rw [← T.head_par v hv, ← T.head_par w hw, h]
    · exfalso
      have h1 : N.vert (T.par v) = w := by rw [h]; exact T.head_par w hw
      have h2 : N.vert (T.par w) = v := by
        have := T.head_par v hv
        rw [h, T.head_α_par] at this
        exact this
      have a1 := T.dist_lt v hv
      have a2 := T.dist_lt w hw
      rw [h1] at a1
      rw [h2] at a2
      omega

 

 
lemma sigma_ne_of_not_isTreeDart {d : D} (hd : ¬ T.IsTreeDart d) : N.σ d ≠ d := by
  classical
  intro hσ
  have honly : ∀ e, N.vert e = N.vert d → e = d := by
    intro e he
    rw [vert_eq_iff] at he
    exact (he.symm.eq_of_left hσ).symm
  by_cases hv : N.vert d = r
  · have hne : N.head d ≠ r := by
      intro h
      have := honly (N.α d) (by rw [hv]; exact h)
      exact N.α_ne d this
    let S := Finset.univ.filter (fun u => u ≠ r)
    obtain ⟨u, huS, hmin⟩ := S.exists_min_image T.dist ⟨N.head d, by simp [S, hne]⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS
    have hw : N.vert (T.par u) = r := by
      by_contra hw
      have := hmin (N.vert (T.par u)) (by simp [S, hw])
      have := T.dist_lt u huS
      omega
    apply hd
    exact ⟨u, huS, Or.inl (honly _ (by rw [hw, hv])).symm⟩
  · apply hd
    exact ⟨N.vert d, hv, Or.inr (honly _ (T.head_par _ hv)).symm⟩

 

 
noncomputable def upList (v : N.Vertex) : List D :=
  if h : v = r then [] else N.α (T.par v) :: upList (N.vert (T.par v))
termination_by T.dist v
decreasing_by exact T.dist_lt v h

lemma upList_root : T.upList r = [] := by
  rw [upList]; simp

lemma upList_of_ne {v : N.Vertex} (hv : v ≠ r) :
    T.upList v = N.α (T.par v) :: T.upList (N.vert (T.par v)) := by
  rw [upList, dif_neg hv]

lemma isVWalk_upList (v : N.Vertex) : N.IsVWalk v (T.upList v) r := by
  refine T.ind (fun v => N.IsVWalk v (T.upList v) r) ?_ ?_ v
  · rw [T.upList_root]; rfl
  · intro v hv ih
    rw [T.upList_of_ne hv, isVWalk_cons, T.head_α_par]
    exact ⟨T.vert_α_par hv, ih⟩

lemma mem_upList {v : N.Vertex} {d : D} (h : d ∈ T.upList v) : T.IsTreeDart d := by
  revert h
  refine T.ind (fun v => d ∈ T.upList v → T.IsTreeDart d) ?_ ?_ v
  · intro h
    rw [T.upList_root] at h
    simp at h
  · intro v hv ih h
    rw [T.upList_of_ne hv, List.mem_cons] at h
    rcases h with h | h
    · rw [h]; exact T.isTreeDart_α_par hv
    · exact ih h

lemma sum_up_mul (g : D → ℤ) (v : N.Vertex) :
    ∑ d, T.up v d * g d = ((T.upList v).map g).sum := by
  refine T.ind (fun v => ∑ d, T.up v d * g d = ((T.upList v).map g).sum) ?_ ?_ v
  · rw [T.up_root, T.upList_root]; simp
  · intro v hv ih
    rw [T.up_of_ne hv, T.upList_of_ne hv, List.map_cons, List.sum_cons, ← ih]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

 
noncomputable def loopList (x : D) : List D :=
  (T.upList (N.vert x)).reverse.map N.α ++ x :: T.upList (N.head x)

lemma isVWalk_loopList (x : D) : N.IsVWalk r (T.loopList x) r := by
  unfold loopList
  refine (T.isVWalk_upList _).reverse.append ?_
  rw [isVWalk_cons]
  exact ⟨rfl, T.isVWalk_upList _⟩

lemma mem_loopList {x d : D} (h : d ∈ T.loopList x) : d = x ∨ T.IsTreeDart d := by
  unfold loopList at h
  simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_cons] at h
  rcases h with ⟨e, he, rfl⟩ | h | h
  · exact Or.inr ((T.isTreeDart_α).2 (T.mem_upList he))
  · exact Or.inl h
  · exact Or.inr (T.mem_upList h)

lemma loopList_ne_nil (x : D) : T.loopList x ≠ [] := by
  simp [loopList]

 
lemma sum_loopList (x : D) (g : D → ℤ) (hg : ∀ d, g (N.α d) = -g d) :
    ((T.loopList x).map g).sum = ∑ d, T.loop x d * g d := by
  have hrev : ∀ L : List D, ((L.reverse.map N.α).map g).sum = -(L.map g).sum := by
    intro L
    rw [List.map_map, List.map_reverse, List.sum_reverse]
    induction L with
    | nil => simp
    | cons d L ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, hg, ih]
      ring
  unfold loopList loop
  rw [List.map_append, List.sum_append, hrev, ← T.sum_up_mul, List.map_cons, List.sum_cons,
    ← T.sum_up_mul]
  simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

end BFSTree

end CMap

end GNW
end Source_TorusHomologyTreeBFS

section Source_TorusFiveDiscFrame
open Classical

namespace GNW.Five

open GNW

universe u

namespace RowGraph

variable {Rg : RowGraph.{u}}

 
def prv (Rg : RowGraph.{u}) (g : Rg.X) : Rg.X := Rg.next.symm g

@[simp] lemma next_prv (g : Rg.X) : Rg.next (Rg.prv g) = g := Equiv.apply_symm_apply _ _

@[simp] lemma prv_next (g : Rg.X) : Rg.prv (Rg.next g) = g := Equiv.symm_apply_apply _ _

lemma row_prv (g : Rg.X) : Rg.row (Rg.prv g) = Rg.row g := by
  rw [← Rg.row_next (Rg.prv g), next_prv]

lemma prv_eq_zpow (g : Rg.X) : Rg.prv g = (Rg.next ^ (-1 : ℤ)) g := by
  rw [zpow_neg, zpow_one]; rfl

lemma next_eq_zpow (g : Rg.X) : Rg.next g = (Rg.next ^ (1 : ℤ)) g := by
  rw [zpow_one]

 

lemma zpow_add_apply (a b : ℤ) (g : Rg.X) :
    (Rg.next ^ (a + b)) g = (Rg.next ^ a) ((Rg.next ^ b) g) := by
  rw [zpow_add, Equiv.Perm.mul_apply]

lemma row_zpow' (j : ℤ) (g : Rg.X) : Rg.row ((Rg.next ^ j) g) = Rg.row g := GNW.Five.Rew.row_zpow j g

lemma zpow_inj {g : Rg.X} {a b : ℤ} (h : (Rg.next ^ a) g = (Rg.next ^ b) g) : a = b := by
  by_contra hne
  apply Rg.next_pow_ne g (-b + a) (by omega)
  rw [zpow_add_apply, h, ← zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

lemma zpow_add_shift (k : ℤ) (g : Rg.X) (w : ℤ × ℤ) :
    (Rg.next ^ k) (Rg.add g w) = Rg.add ((Rg.next ^ k) g) w := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact GNW.Five.Rew.pow_shift n g w
  · set x := (Rg.next ^ (-(n : ℤ))) g with hx
    have h1 : (Rg.next ^ (n : ℤ)) x = g := by
      rw [hx, ← zpow_add_apply, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
    have h2 : (Rg.next ^ (n : ℤ)) (Rg.add x w) = Rg.add g w := by
      rw [zpow_natCast, GNW.Five.Rew.pow_shift, ← zpow_natCast, h1]
    rw [← h2, ← zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

 
noncomputable def dist (g h : Rg.X) : ℤ :=
  if hh : ∃ k : ℤ, (Rg.next ^ k) g = h then Classical.choose hh else 0

lemma dist_spec {g h : Rg.X} (hr : Rg.row g = Rg.row h) : (Rg.next ^ Rg.dist g h) g = h := by
  have hh := Rg.same_row g h hr
  unfold dist
  rw [dif_pos hh]
  exact Classical.choose_spec hh

lemma dist_eq {g h : Rg.X} {k : ℤ} (hk : (Rg.next ^ k) g = h) : Rg.dist g h = k := by
  have hr : Rg.row g = Rg.row h := by rw [← hk, row_zpow']
  exact zpow_inj ((dist_spec hr).trans hk.symm)

lemma dist_self (g : Rg.X) : Rg.dist g g = 0 := dist_eq (by simp)

lemma dist_zpow (g : Rg.X) (k : ℤ) : Rg.dist g ((Rg.next ^ k) g) = k := dist_eq rfl

lemma dist_next (g : Rg.X) : Rg.dist g (Rg.next g) = 1 := dist_eq (by rw [zpow_one])

lemma dist_prv (g : Rg.X) : Rg.dist g (Rg.prv g) = -1 := dist_eq (by rw [prv_eq_zpow])

lemma dist_add {g h h' : Rg.X} (h1 : Rg.row g = Rg.row h) (h2 : Rg.row h = Rg.row h') :
    Rg.dist g h' = Rg.dist g h + Rg.dist h h' := by
  apply dist_eq
  rw [add_comm, zpow_add_apply, dist_spec h1, dist_spec h2]

lemma dist_antisymm {g h : Rg.X} (hr : Rg.row g = Rg.row h) : Rg.dist h g = -Rg.dist g h := by
  have := dist_add hr hr.symm
  rw [dist_self] at this
  omega

lemma eq_of_dist {g h : Rg.X} (hr : Rg.row g = Rg.row h) (hd : Rg.dist g h = 0) : g = h := by
  rw [← dist_spec hr, hd, zpow_zero, Equiv.Perm.one_apply]

lemma reach_of_dist {g h : Rg.X} (hr : Rg.row g = Rg.row h) (hd : 0 ≤ Rg.dist g h) :
    Rg.Reach g h := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hd
  apply GNW.Five.Rew.reach_of_pow (n := n)
  rw [← zpow_natCast, ← hn, dist_spec hr]

lemma dist_shift {g h : Rg.X} (w : ℤ × ℤ) (hr : Rg.row g = Rg.row h) :
    Rg.dist (Rg.add g w) (Rg.add h w) = Rg.dist g h := by
  apply dist_eq
  rw [zpow_add_shift, dist_spec hr]

end RowGraph

 
structure CoverFrame (Rg : RowGraph.{u}) {V0 : Type*} (G : SimpleGraph V0) where
   
  adj : Rg.X → Rg.X → Prop
  adj_iff : ∀ u w, adj u w ↔ u ≠ w ∧ Rg.arc (Rg.prv u) w
  adj_symm : ∀ u w, adj u w → adj w u
  adj_next : ∀ u, adj u (Rg.next u)
   
  planar : ∀ (S : Finset Rg.X) (E : Rg.X → Rg.X → Prop), (∀ u w, E u w → adj u w) →
    (∀ u w, E u w → E w u) → (∀ u w, E u w → u ∈ S) →
    (∀ u ∈ S, ∀ w ∈ S, Relation.ReflTransGen E u w) → (∃ u w, E u w) →
    ∃ Q : PGraph Rg.X, Q.verts = S ∧ ∀ u w, Q.adj u w ↔ E u w
   
  w₀ : ℤ × ℤ
  shift : ∀ g, ∃ L : ℕ, 0 < L ∧ (Rg.next ^ L) g = Rg.add g w₀
   
  proj : Rg.X → V0
  proj_add : ∀ g w, proj (Rg.add g w) = proj g
  proj_eq : ∀ g h, proj g = proj h → ∃ w, h = Rg.add g w
  proj_adj : ∀ u w, adj u w → G.Adj (proj u) (proj w)
  lift_adj : ∀ u y, G.Adj (proj u) y → ∃ w, adj u w ∧ proj w = y
  lift_inj : ∀ u w w', adj u w → adj u w' → proj w = proj w' → w = w'
  proj_surj : ∀ y, ∃ u, proj u = y
   
  Acls_dvd : ∀ w, (Rg.k : ℤ) ∣ det Rg.Acls w
  shiftk : ∃ w, det Rg.Acls w = Rg.k

end GNW.Five
end Source_TorusFiveDiscFrame
