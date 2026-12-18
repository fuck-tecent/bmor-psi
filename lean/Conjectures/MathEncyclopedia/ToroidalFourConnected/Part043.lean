import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part038
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part039
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveDiscSpoke
open Classical

namespace GNW.Five

open GNW GNW.FiveDisc

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

namespace CoverFrame

variable (Fr : CoverFrame Rg G)

lemma rp_adj {a b : Rg.X} {o : ℕ} (ho : o < Rg.rlen a b) :
    Fr.adj (Rg.rp a b o) (Rg.rp a b (o + 1)) := by
  rw [RowGraph.rp_succ]
  have hd : Rg.dist a b ≠ 0 := by unfold RowGraph.rlen at ho; omega
  rcases lt_or_gt_of_ne hd with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, ← RowGraph.prv_eq_zpow]; exact Fr.adj_prv _
  · rw [Int.sign_eq_one_of_pos h, zpow_one]; exact Fr.adj_next _

lemma rpList_chain (a b : Rg.X) : (Rg.rpList a b).IsChain Fr.adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [RowGraph.rpList_getElem, RowGraph.rpList_getElem]
  rw [RowGraph.rpList_length] at hi
  exact Fr.rp_adj (by omega)

end CoverFrame

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

 

 
def bN : ℕ := if Sh.be then 1 else 0

 
def tN : ℕ := if Sh.te then 1 else 0

lemma bN_le : Sh.bN ≤ 1 := by unfold bN; split_ifs <;> omega

lemma tN_le : Sh.tN ≤ 1 := by unfold tN; split_ifs <;> omega

 
def nL : ℕ := Sh.bN + Sh.h + Sh.tN

 
def nT : ℕ := Sh.nL + Sh.h

 
def eIdx (j : ℕ) : ℕ := if j < Sh.nL then j + 1 - Sh.bN else Sh.nT - j

 
noncomputable def term (j : ℕ) : Rg.X :=
  if j < Sh.nL then Sh.refL (Sh.mid (Sh.eIdx j)) else Sh.refR (Sh.mid (Sh.eIdx j))

 
noncomputable def spEnd (j : ℕ) : Rg.X :=
  if j < Sh.nL then (Sh.leftE (Sh.eIdx j)).2 else (Sh.rightE (Sh.eIdx j)).2

 
noncomputable def sp (j o : ℕ) : Rg.X := Rg.rp (Sh.term j) (Sh.spEnd j) o

 
noncomputable def len (j : ℕ) : ℕ := Rg.rlen (Sh.term j) (Sh.spEnd j)

lemma eIdx_left {j : ℕ} (hj : j < Sh.nL) : Sh.eIdx j = j + 1 - Sh.bN ∧ Sh.eIdx j ≤ Sh.h + 1 := by
  have := Sh.bN_le; have := Sh.tN_le
  unfold eIdx; rw [if_pos hj]; unfold nL at hj; omega

lemma eIdx_right {j : ℕ} (hj1 : Sh.nL ≤ j) (hj2 : j < Sh.nT) :
    Sh.eIdx j = Sh.nT - j ∧ 1 ≤ Sh.eIdx j ∧ Sh.eIdx j ≤ Sh.h := by
  unfold eIdx; rw [if_neg (by omega)]; unfold nT at hj2 ⊢; omega

lemma row_term (j : ℕ) : Rg.row (Sh.term j) = Sh.mid (Sh.eIdx j) := by
  unfold term; split_ifs
  · exact Sh.row_refL _
  · exact Sh.row_refR _

lemma row_spEnd (j : ℕ) : Rg.row (Sh.spEnd j) = Sh.mid (Sh.eIdx j) := by
  unfold spEnd mid; split_ifs
  · exact (Sh.leftE_spec _).2.1
  · exact (Sh.rightE_spec _).2.1

lemma row_sp (j o : ℕ) : Rg.row (Sh.sp j o) = Sh.mid (Sh.eIdx j) := by
  unfold sp; rw [RowGraph.row_rp, row_term]

 
lemma sp_left {j : ℕ} (hj : j < Sh.nL) :
    Sh.term j = Sh.refL (Sh.mid (Sh.eIdx j)) ∧
    (Sh.len j : ℤ) = Rg.dist (Sh.leftE (Sh.eIdx j)).2 (Sh.refL (Sh.mid (Sh.eIdx j))) ∧
    ∀ o, Rg.dist (Sh.refL (Sh.mid (Sh.eIdx j))) (Sh.sp j o) = -o := by
  set e := Sh.eIdx j
  have ht : Sh.term j = Sh.refL (Sh.mid e) := by unfold term; rw [if_pos hj]
  have he : Sh.spEnd j = (Sh.leftE e).2 := by unfold spEnd; rw [if_pos hj]
  have hr : Rg.row (Sh.leftE e).2 = Rg.row (Sh.refL (Sh.mid e)) := by
    rw [(Sh.leftE_spec e).2.1, Sh.row_refL]; rfl
  have hpos := Sh.hi_lt e
  have hneg : Rg.dist (Sh.refL (Sh.mid e)) (Sh.leftE e).2 < 0 := by
    rw [RowGraph.dist_antisymm hr]; omega
  refine ⟨ht, ?_, fun o => ?_⟩
  · unfold len; rw [ht, he]; unfold RowGraph.rlen; rw [RowGraph.dist_antisymm hr]; omega
  · unfold sp; rw [ht, he, RowGraph.dist_rp, Int.sign_eq_neg_one_of_neg hneg]; ring

 
lemma sp_right {j : ℕ} (hj1 : Sh.nL ≤ j) :
    Sh.term j = Sh.refR (Sh.mid (Sh.eIdx j)) ∧
    (Sh.len j : ℤ) = Rg.dist (Sh.refR (Sh.mid (Sh.eIdx j))) (Sh.rightE (Sh.eIdx j)).2 ∧
    ∀ o, Rg.dist (Sh.refR (Sh.mid (Sh.eIdx j))) (Sh.sp j o) = o := by
  set e := Sh.eIdx j
  have ht : Sh.term j = Sh.refR (Sh.mid e) := by unfold term; rw [if_neg (by omega)]
  have he : Sh.spEnd j = (Sh.rightE e).2 := by unfold spEnd; rw [if_neg (by omega)]
  have hpos := Sh.refR_lt e
  refine ⟨ht, ?_, fun o => ?_⟩
  · unfold len; rw [ht, he]; unfold RowGraph.rlen; omega
  · unfold sp; rw [ht, he, RowGraph.dist_rp, Int.sign_eq_one_of_pos hpos]; ring

lemma len_pos (j : ℕ) : 1 ≤ Sh.len j := by
  by_cases hj : j < Sh.nL
  · have := (Sh.sp_left hj).2.1
    have := Sh.hi_lt (Sh.eIdx j)
    omega
  · have := (Sh.sp_right (j := j) (by omega)).2.1
    have := Sh.refR_lt (Sh.eIdx j)
    omega

lemma sp_zero (j : ℕ) : Sh.sp j 0 = Sh.term j := RowGraph.rp_zero _ _

lemma sp_len (j : ℕ) : Sh.sp j (Sh.len j) = Sh.spEnd j := by
  unfold sp len
  exact RowGraph.rp_rlen (by rw [row_term, row_spEnd])

lemma term_mem_R {j : ℕ} (hj : j < Sh.nT) : Sh.term j ∈ Sh.R := by
  have hh := Sh.hh
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  rw [Sh.hR]
  by_cases hl : j < Sh.nL
  · obtain ⟨he, hle⟩ := Sh.eIdx_left hl
    unfold term; rw [if_pos hl]
    unfold mid
    rcases Nat.eq_zero_or_pos (Sh.eIdx j) with h0 | h0
    · left
      rw [h0, show Sh.r₁ - 1 + ((0 : ℕ) : ℤ) = Sh.r₁ - 1 by simp, Sh.refL_eb]
      refine ⟨?_, rfl⟩
      unfold bN at he; split_ifs at he with hbe
      · exact hbe
      · omega
    · by_cases h2 : Sh.eIdx j ≤ Sh.h
      · right; right
        rw [Sh.refL_p (by omega) (by omega), Sh.hp _ (by omega) (by omega)]
        refine ⟨by omega, by omega, by rw [RowGraph.dist_self], ?_⟩
        exact (Sh.hpq _ (by omega) (by omega)).le
      · right; left
        rw [show Sh.r₁ - 1 + (Sh.eIdx j : ℤ) = Sh.r₁ + Sh.h by omega, Sh.refL_et]
        refine ⟨?_, rfl⟩
        have htN : 1 ≤ Sh.tN := by unfold nL at hl; omega
        unfold tN at htN
        split_ifs at htN with hte
        · exact hte
        · omega
  · obtain ⟨he, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    unfold term; rw [if_neg hl]
    right; right
    unfold mid
    rw [Sh.refR_q (by omega) (by omega), Sh.hq _ (by omega) (by omega)]
    exact ⟨by omega, by omega, (Sh.hpq _ (by omega) (by omega)).le, by rw [RowGraph.dist_self]⟩

 
lemma R_pos {u : Rg.X} (hu : u ∈ Sh.R) {e : ℕ} (hr : Rg.row u = Sh.mid e) :
    e ≤ Sh.h + 1 ∧ 0 ≤ Rg.dist (Sh.refL (Sh.mid e)) u ∧
      Rg.dist (Sh.refL (Sh.mid e)) u ≤ Rg.dist (Sh.refL (Sh.mid e)) (Sh.refR (Sh.mid e)) := by
  obtain ⟨e', he', hr', h1, h2⟩ := Sh.mem_R hu
  have : e' = e := by unfold mid at hr hr'; omega
  subst this
  have := RowGraph.dist_add (g := Sh.refL (Sh.mid e')) (h := u) (h' := Sh.refR (Sh.mid e'))
    (by rw [Sh.row_refL, hr]) (by rw [hr, Sh.row_refR])
  exact ⟨he', h1, by omega⟩

 
lemma refL_lt_refR {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ Sh.h) :
    0 < Rg.dist (Sh.refL (Sh.mid e)) (Sh.refR (Sh.mid e)) := by
  unfold mid
  rw [Sh.refL_p (by omega) (by omega), Sh.refR_q (by omega) (by omega)]
  exact Sh.hpq _ (by omega) (by omega)

 

lemma sp_mem_R_iff {j o : ℕ} (hj : j < Sh.nT) : Sh.sp j o ∈ Sh.R ↔ o = 0 := by
  constructor
  · intro hR
    by_cases hl : j < Sh.nL
    · obtain ⟨-, -, hpos⟩ := Sh.sp_left hl
      have := (Sh.R_pos hR (row_sp _ _ _)).2.1
      rw [hpos] at this; omega
    · obtain ⟨-, -, hpos⟩ := Sh.sp_right (j := j) (by omega)
      have h3 := (Sh.R_pos hR (row_sp _ _ _)).2.2
      have := RowGraph.dist_add (g := Sh.refL (Sh.mid (Sh.eIdx j)))
        (h := Sh.refR (Sh.mid (Sh.eIdx j))) (h' := Sh.sp j o)
        (by rw [Sh.row_refL, Sh.row_refR]) (by rw [Sh.row_refR, row_sp])
      rw [hpos] at this; omega
  · rintro rfl; rw [sp_zero]; exact Sh.term_mem_R hj

lemma spEnd_mem_ringL_aux {j : ℕ} (hj : j < Sh.nT) :
    ∃ k, k < 2 * Sh.h + 6 ∧ Sh.spEnd j ∈ Sh.piece k := by
  by_cases hl : j < Sh.nL
  · obtain ⟨-, hle⟩ := Sh.eIdx_left hl
    refine ⟨Sh.eIdx j, by omega, ?_⟩
    unfold spEnd piece; rw [if_pos hl, if_pos hle]
    rw [RowGraph.mem_rpList]; exact ⟨0, Nat.zero_le _, RowGraph.rp_zero _ _⟩
  · obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    set e := Sh.eIdx j
    refine ⟨2 * Sh.h + 4 - e, by omega, ?_⟩
    unfold spEnd piece
    rw [if_neg hl, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show 2 * Sh.h + 5 - (2 * Sh.h + 4 - e) = e + 1 by omega,
      show 2 * Sh.h + 4 - (2 * Sh.h + 4 - e) = e by omega, RowGraph.mem_rpList]
    refine ⟨_, le_refl _, RowGraph.rp_rlen ?_⟩
    rw [(Sh.rightE_spec _).1, (Sh.rightE_spec _).2.1]; push_cast; ring

lemma spEnd_mem_ringL {j : ℕ} (hj : j < Sh.nT) : Sh.spEnd j ∈ Sh.ringL := by
  obtain ⟨k, hk, hm⟩ := Sh.spEnd_mem_ringL_aux hj
  exact (mem_catUpTo Sh.piece).2 ⟨k, hk, hm⟩

lemma sp_mem_ringL_iff {j o : ℕ} (hj : j < Sh.nT) (ho : o ≤ Sh.len j) :
    Sh.sp j o ∈ Sh.ringL ↔ o = Sh.len j := by
  constructor
  · intro hx
    set e := Sh.eIdx j with hedef
    have hr : Rg.row (Sh.sp j o) = Sh.mid e := row_sp _ _ _
    by_cases hl : j < Sh.nL
    · obtain ⟨-, hlen, hpos⟩ := Sh.sp_left hl
      obtain ⟨-, hel⟩ := Sh.eIdx_left hl
      rw [← hedef] at hlen hpos hel
      have hrL := Sh.row_refL (Sh.mid e)
      rcases Sh.mem_ringL_mid hx hel hr with hd | hd
      · have := RowGraph.dist_add (g := Sh.refL (Sh.mid e)) (h := Sh.sp j o)
          (h' := (Sh.leftE e).2) (by rw [hrL, hr]) (by rw [hr, (Sh.leftE_spec e).2.1]; rfl)
        have h2 := RowGraph.dist_antisymm (g := (Sh.leftE e).2) (h := Sh.refL (Sh.mid e))
          (by rw [(Sh.leftE_spec e).2.1, hrL]; rfl)
        rw [hpos] at this; omega
      · have h1 := Sh.refR_lt e
        have h2 := Sh.refL_refR e hel
        have := RowGraph.dist_add (g := Sh.refL (Sh.mid e)) (h := Sh.refR (Sh.mid e))
          (h' := Sh.sp j o) (by rw [hrL, Sh.row_refR]) (by rw [Sh.row_refR, hr])
        have h3 := RowGraph.dist_add (g := Sh.refR (Sh.mid e)) (h := (Sh.rightE e).2)
          (h' := Sh.sp j o) (by rw [Sh.row_refR, (Sh.rightE_spec e).2.1]; rfl)
          (by rw [(Sh.rightE_spec e).2.1, hr]; rfl)
        rw [hpos] at this; omega
    · obtain ⟨-, hlen, hpos⟩ := Sh.sp_right (j := j) (by omega)
      obtain ⟨-, he1, he2⟩ := Sh.eIdx_right (j := j) (by omega) hj
      rw [← hedef] at hlen hpos he1 he2
      have hel : e ≤ Sh.h + 1 := by omega
      have hrR := Sh.row_refR (Sh.mid e)
      rcases Sh.mem_ringL_mid hx hel hr with hd | hd
      · have h1 := Sh.hi_lt e
        have h2 := Sh.refL_refR e hel
        have := RowGraph.dist_add (g := Sh.refL (Sh.mid e)) (h := Sh.refR (Sh.mid e))
          (h' := Sh.sp j o) (by rw [Sh.row_refL, hrR]) (by rw [hrR, hr])
        have h3 := RowGraph.dist_add (g := (Sh.leftE e).2) (h := Sh.sp j o)
          (h' := Sh.refL (Sh.mid e)) (by rw [(Sh.leftE_spec e).2.1, hr]; rfl)
          (by rw [hr, Sh.row_refL])
        have h4 := RowGraph.dist_antisymm (g := (Sh.leftE e).2) (h := Sh.sp j o)
          (by rw [(Sh.leftE_spec e).2.1, hr]; rfl)
        have h5 := RowGraph.dist_antisymm (g := Sh.refL (Sh.mid e)) (h := Sh.sp j o)
          (by rw [Sh.row_refL, hr])
        rw [hpos] at this; omega
      · have := RowGraph.dist_add (g := Sh.refR (Sh.mid e)) (h := (Sh.rightE e).2)
          (h' := Sh.sp j o) (by rw [hrR, (Sh.rightE_spec e).2.1]; rfl)
          (by rw [(Sh.rightE_spec e).2.1, hr]; rfl)
        rw [hpos] at this; omega
  · rintro rfl; rw [sp_len]; exact Sh.spEnd_mem_ringL hj

 
lemma sp_inj {j j' o o' : ℕ} (hj : j < Sh.nT) (hj' : j' < Sh.nT) (ho : o ≤ Sh.len j)
    (ho' : o' ≤ Sh.len j') (h : Sh.sp j o = Sh.sp j' o') : j = j' ∧ o = o' := by
  have hrow := congrArg Rg.row h
  rw [row_sp, row_sp] at hrow
  have he : Sh.eIdx j = Sh.eIdx j' := by unfold mid at hrow; omega
  have hjj : j = j' := by
    by_cases hl : j < Sh.nL <;> by_cases hl' : j' < Sh.nL
    · have h1 := Sh.eIdx_left hl; have h2 := Sh.eIdx_left hl'; have := Sh.bN_le; omega
    · exfalso
      obtain ⟨-, -, hpos⟩ := Sh.sp_left hl
      obtain ⟨-, -, hpos'⟩ := Sh.sp_right (j := j') (by omega)
      obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j') (by omega) hj'
      have hlt := Sh.refL_lt_refR h1 h2
      rw [← he] at hpos' hlt
      have := RowGraph.dist_add (g := Sh.refL (Sh.mid (Sh.eIdx j))) (h := Sh.refR (Sh.mid (Sh.eIdx j)))
        (h' := Sh.sp j' o') (by rw [Sh.row_refL, Sh.row_refR])
        (by rw [Sh.row_refR, row_sp, he])
      rw [hpos' o', ← h, hpos o] at this
      omega
    · exfalso
      obtain ⟨-, -, hpos⟩ := Sh.sp_left hl'
      obtain ⟨-, -, hpos'⟩ := Sh.sp_right (j := j) (by omega)
      obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
      have hlt := Sh.refL_lt_refR h1 h2
      rw [he] at hpos' hlt
      have := RowGraph.dist_add (g := Sh.refL (Sh.mid (Sh.eIdx j'))) (h := Sh.refR (Sh.mid (Sh.eIdx j')))
        (h' := Sh.sp j o) (by rw [Sh.row_refL, Sh.row_refR])
        (by rw [Sh.row_refR, row_sp, he])
      rw [hpos' o, h, hpos o'] at this
      omega
    · have h1 := Sh.eIdx_right (j := j) (by omega) hj
      have h2 := Sh.eIdx_right (j := j') (by omega) hj'
      omega
  subst hjj
  refine ⟨rfl, ?_⟩
  have hd : Rg.dist (Sh.term j) (Sh.spEnd j) ≠ 0 := by
    have := Sh.len_pos j; unfold len RowGraph.rlen at this; omega
  exact RowGraph.rp_inj hd h

lemma term_inj {j j' : ℕ} (hj : j < Sh.nT) (hj' : j' < Sh.nT) (h : Sh.term j = Sh.term j') :
    j = j' := by
  rw [← sp_zero, ← sp_zero] at h
  exact (Sh.sp_inj hj hj' (Nat.zero_le _) (Nat.zero_le _) h).1

 

 
def pieceRow (k : ℕ) : ℤ :=
  if k ≤ Sh.h + 1 then Sh.mid k else if k = Sh.h + 2 then Sh.r₁ + Sh.h + 1
  else if k ≤ 2 * Sh.h + 4 then Sh.mid (2 * Sh.h + 4 - k) else Sh.r₁ - 2

lemma mem_piece_row {k : ℕ} (hk : k < 2 * Sh.h + 6) {x : Rg.X} (hx : x ∈ Sh.piece k) :
    Rg.row x = Sh.pieceRow k := by
  unfold pieceRow
  split_ifs with h1 h2 h3
  · exact (Sh.mem_piece_left h1 hx).1
  · subst h2; exact Sh.mem_piece_top hx
  · exact (Sh.mem_piece_right (by omega) h3 hx).1
  · have : k = 2 * Sh.h + 5 := by omega
    subst this; exact Sh.mem_piece_bot hx

lemma piece_nodup (k : ℕ) : (Sh.piece k).Nodup := by
  unfold piece; split_ifs <;> exact RowGraph.rpList_nodup _ _

lemma piece_disj {k k' : ℕ} (hkk : k < k') (hk' : k' < 2 * Sh.h + 6) :
    List.Disjoint (Sh.piece k) (Sh.piece k') := by
  intro x hx hx'
  have hr := (Sh.mem_piece_row (by omega) hx).symm.trans (Sh.mem_piece_row hk' hx')
  unfold pieceRow mid at hr
  
  by_cases h1 : k ≤ Sh.h + 1
  · rw [if_pos h1] at hr
    by_cases h1' : k' ≤ Sh.h + 1
    · rw [if_pos h1'] at hr; omega
    · rw [if_neg h1'] at hr
      by_cases h2' : k' = Sh.h + 2
      · rw [if_pos h2'] at hr; omega
      · rw [if_neg h2'] at hr
        by_cases h3' : k' ≤ 2 * Sh.h + 4
        · rw [if_pos h3'] at hr
          have hkk' : 2 * Sh.h + 4 - k' = k := by omega
          have hl := (Sh.mem_piece_left h1 hx)
          have hrt := (Sh.mem_piece_right (by omega) h3' hx')
          rw [hkk'] at hrt
          have hA := Sh.hi_lt k
          have hB := Sh.refR_lt k
          have hC := Sh.refL_refR k h1
          have hrx := hl.1
          have e1 := RowGraph.dist_add (g := x) (h := (Sh.leftE k).2) (h' := Sh.refL (Sh.mid k))
            (by rw [hrx, (Sh.leftE_spec k).2.1]; rfl) (by rw [(Sh.leftE_spec k).2.1, Sh.row_refL]; rfl)
          have e2 := RowGraph.dist_add (g := Sh.refL (Sh.mid k)) (h := Sh.refR (Sh.mid k))
            (h' := (Sh.rightE k).2) (by rw [Sh.row_refL, Sh.row_refR])
            (by rw [Sh.row_refR, (Sh.rightE_spec k).2.1]; rfl)
          have e3 := RowGraph.dist_add (g := x) (h := Sh.refL (Sh.mid k)) (h' := (Sh.rightE k).2)
            (by rw [hrx, Sh.row_refL]) (by rw [Sh.row_refL, (Sh.rightE_spec k).2.1]; rfl)
          have e4 := RowGraph.dist_antisymm (g := x) (h := (Sh.rightE k).2)
            (by rw [hrx, (Sh.rightE_spec k).2.1]; rfl)
          omega
        · rw [if_neg h3'] at hr; omega
  · rw [if_neg h1] at hr
    have hh := Sh.hh
    by_cases h2 : k = Sh.h + 2
    · rw [if_pos h2] at hr
      rw [if_neg (by omega), if_neg (by omega)] at hr
      split_ifs at hr <;> omega
    · rw [if_neg h2] at hr
      by_cases h3 : k ≤ 2 * Sh.h + 4
      · rw [if_pos h3] at hr
        rw [if_neg (by omega), if_neg (by omega)] at hr
        split_ifs at hr <;> omega
      · omega

lemma ringL_nodup : Sh.ringL.Nodup :=
  nodup_catUpTo Sh.piece (fun k _ => Sh.piece_nodup k) (fun _ _ h h' => Sh.piece_disj h h')

lemma piece_head (k : ℕ) : (Sh.piece k).head? = some (if k ≤ Sh.h + 1 then (Sh.leftE k).2
    else if k = Sh.h + 2 then (Sh.leftE (Sh.h + 2)).2
    else if k ≤ 2 * Sh.h + 4 then (Sh.rightE (2 * Sh.h + 5 - k)).1 else (Sh.rightE 0).1) := by
  unfold piece
  split_ifs <;> rw [List.head?_eq_some_head (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_head]

lemma piece_last (k : ℕ) : (Sh.piece k).getLast? = some (if k ≤ Sh.h + 1 then (Sh.leftE (k + 1)).1
    else if k = Sh.h + 2 then (Sh.rightE (Sh.h + 2)).2
    else if k ≤ 2 * Sh.h + 4 then (Sh.rightE (2 * Sh.h + 4 - k)).2 else (Sh.leftE 0).1) := by
  unfold piece
  split_ifs with h1 h2 h3
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.leftE_spec _).2.1, (Sh.leftE_spec _).1]; push_cast; ring
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.leftE_spec _).2.1, (Sh.rightE_spec _).2.1]
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.rightE_spec _).1, (Sh.rightE_spec _).2.1]
    have : 2 * Sh.h + 5 - k = (2 * Sh.h + 4 - k) + 1 := by omega
    rw [this]; push_cast; ring
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.leftE_spec _).1, (Sh.rightE_spec _).1]

lemma ringL_chain : Sh.ringL.IsChain Fr.adj := by
  apply isChain_catUpTo Sh.piece Sh.piece_ne_nil
  · intro k _
    unfold piece; split_ifs <;> exact Fr.rpList_chain _ _
  · intro k hk x hx y hy
    rw [Sh.piece_last] at hx
    rw [Sh.piece_head] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    by_cases h1 : k ≤ Sh.h
    · rw [if_pos (by omega), if_pos (by omega)]
      exact (Sh.leftE_spec (k + 1)).2.2.1
    · by_cases h2 : k = Sh.h + 1
      · subst h2
        rw [if_pos (le_refl _), if_neg (by omega), if_pos rfl]
        exact (Sh.leftE_spec _).2.2.1
      · by_cases h3 : k = Sh.h + 2
        · subst h3
          rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega),
            if_pos (by omega), show 2 * Sh.h + 5 - (Sh.h + 2 + 1) = Sh.h + 2 by omega]
          exact Fr.adj_symm _ _ (Sh.rightE_spec _).2.2.1
        · by_cases h4 : k ≤ 2 * Sh.h + 3
          · rw [if_neg (by omega), if_neg h3, if_pos (by omega), if_neg (by omega),
              if_neg (by omega), if_pos (by omega),
              show 2 * Sh.h + 5 - (k + 1) = 2 * Sh.h + 4 - k by omega]
            exact Fr.adj_symm _ _ (Sh.rightE_spec _).2.2.1
          · have : k = 2 * Sh.h + 4 := by omega
            subst this
            rw [if_neg (by omega), if_neg (by omega), if_pos (le_refl _), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), Nat.sub_self]
            exact Fr.adj_symm _ _ (Sh.rightE_spec 0).2.2.1

lemma ringL_wrap : ∀ x ∈ Sh.ringL.getLast?, ∀ y ∈ Sh.ringL.head?, Fr.adj x y := by
  intro x hx y hy
  unfold ringL at hx hy
  rw [show 2 * Sh.h + 6 = (2 * Sh.h + 5) + 1 by ring, catUpTo_getLast? Sh.piece Sh.piece_ne_nil,
    Sh.piece_last] at hx
  rw [catUpTo_head? Sh.piece Sh.piece_ne_nil (by omega), Sh.piece_head] at hy
  simp only [Option.mem_def, Option.some.injEq] at hx hy
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hx
  rw [if_pos (by omega)] at hy
  subst hx hy
  exact (Sh.leftE_spec 0).2.2.1

lemma ringL_length : 2 * Sh.h + 6 ≤ Sh.ringL.length := by
  unfold ringL
  rw [catUpTo_length]
  calc 2 * Sh.h + 6 = ∑ _k ∈ Finset.range (2 * Sh.h + 6), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
        have := Sh.piece_ne_nil k
        rw [← List.length_pos_iff] at this; omega

end Shape

end GNW.Five
end Source_TorusFiveDiscSpoke

section Source_TorusFiveDiscJShape
open Classical

namespace GNW.Five

open GNW

universe u

namespace RowGraph.JRows

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0} (Fr : CoverFrame Rg G)
  {gs ge : Rg.X} (JR : Rg.JRows gs ge)

 
lemma seg_mem_fin (hfin : (Rg.Jset gs ge).Finite) {u : Rg.X} (hu : JR.Seg u) :
    u ∈ hfin.toFinset ∪ hfin.toFinset.image Rg.next := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  rw [Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
  rcases lt_or_eq_of_le h4 with h | h
  · exact Or.inl ((JR.mem u).2 ⟨h1, h2, h3, h⟩)
  · right
    refine ⟨Rg.prv u, ?_, next_prv u⟩
    rw [Set.Finite.mem_toFinset, JR.mem, row_prv]
    have hp := JR.hp _ h1 h2
    have hq := JR.hq _ h1 h2
    have hpq := JR.hpq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := Rg.prv u) hp (row_prv u).symm
    have e2 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := JR.q (Rg.row u)) hp hq.symm
    have e3 := dist_add (g := Rg.prv u) (h := u) (h' := JR.q (Rg.row u)) (row_prv u) hq.symm
    have e4 := dist_antisymm (g := u) (h := Rg.prv u) (row_prv u).symm
    rw [dist_prv] at e1 e4
    exact ⟨h1, h2, by omega, by omega⟩

 
lemma seg_mem_or {u : Rg.X} (hu : JR.Seg u) : u ∈ Rg.Jset gs ge ∨ Rg.prv u ∈ Rg.Jset gs ge := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  rcases lt_or_eq_of_le h4 with h | h
  · exact Or.inl ((JR.mem u).2 ⟨h1, h2, h3, h⟩)
  · right
    rw [JR.mem, row_prv]
    have hp := JR.hp _ h1 h2
    have hq := JR.hq _ h1 h2
    have hpq := JR.hpq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := Rg.prv u) hp (row_prv u).symm
    have e2 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := JR.q (Rg.row u)) hp hq.symm
    have e3 := dist_add (g := Rg.prv u) (h := u) (h' := JR.q (Rg.row u)) (row_prv u) hq.symm
    have e4 := dist_antisymm (g := u) (h := Rg.prv u) (row_prv u).symm
    rw [dist_prv] at e1 e4
    exact ⟨h1, h2, by omega, by omega⟩

 
noncomputable def segR (hfin : (Rg.Jset gs ge).Finite) (eb et : Rg.X) (be te : Bool) :
    Finset Rg.X :=
  (if be then {eb} else ∅) ∪ (if te then {et} else ∅) ∪
    ((hfin.toFinset ∪ hfin.toFinset.image Rg.next).filter JR.Seg)

lemma mem_segR (hfin : (Rg.Jset gs ge).Finite) (eb et : Rg.X) (be te : Bool) (u : Rg.X) :
    u ∈ JR.segR hfin eb et be te ↔ (be = true ∧ u = eb) ∨ (te = true ∧ u = et) ∨ JR.Seg u := by
  unfold segR
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((h | h) | ⟨-, h⟩)
    · cases be
      · simp at h
      · exact Or.inl ⟨rfl, by simpa using h⟩
    · cases te
      · simp at h
      · exact Or.inr (Or.inl ⟨rfl, by simpa using h⟩)
    · exact Or.inr (Or.inr h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
    · exact Or.inl (Or.inl (by simp))
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inr ⟨Finset.mem_union.1 (JR.seg_mem_fin hfin h), h⟩

lemma conn_segR (hfin : (Rg.Jset gs ge).Finite) {eb et : Rg.X} {be te : Bool}
    (heb : be = true → ∃ s, JR.Seg s ∧ Fr.adj eb s) (het : te = true → ∃ s, JR.Seg s ∧ Fr.adj et s) :
    ∀ u ∈ JR.segR hfin eb et be te, ∀ w ∈ JR.segR hfin eb et be te,
      Relation.ReflTransGen (fun a b => a ∈ JR.segR hfin eb et be te ∧
        b ∈ JR.segR hfin eb et be te ∧ Fr.adj a b) u w := by
  set Rs := JR.segR hfin eb et be te with hRs
  have hseg : ∀ {a}, JR.Seg a → a ∈ Rs := fun h =>
    (JR.mem_segR hfin eb et be te _).2 (Or.inr (Or.inr h))
  have hmono : ∀ a b, Relation.ReflTransGen (JR.SAdj Fr) a b →
      Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b) a b := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ⟨hseg hbc.1, hseg hbc.2.1, hbc.2.2⟩
  have hsymm : ∀ {a b}, Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b) a b →
      Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b) b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, Fr.adj_symm _ _ hbc.2.2⟩ ih
  have hp0 : JR.Seg (JR.p JR.r₁) := JR.seg_p le_rfl (by have := JR.hh; omega)
  have hto : ∀ u ∈ Rs, Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b)
      (JR.p JR.r₁) u := by
    intro u hu
    rcases (JR.mem_segR hfin eb et be te u).1 hu with ⟨hb, rfl⟩ | ⟨ht, rfl⟩ | h
    · obtain ⟨s, hs, hadj⟩ := heb hb
      exact (hmono _ _ (JR.conn Fr hp0 hs)).tail ⟨hseg hs, hu, Fr.adj_symm _ _ hadj⟩
    · obtain ⟨s, hs, hadj⟩ := het ht
      exact (hmono _ _ (JR.conn Fr hp0 hs)).tail ⟨hseg hs, hu, Fr.adj_symm _ _ hadj⟩
    · exact hmono _ _ (JR.conn Fr hp0 h)
  intro u hu w hw
  exact (hsymm (hto u hu)).trans (hto w hw)

 
noncomputable def toShape (hfin : (Rg.Jset gs ge).Finite) (eb et : Rg.X) (be te : Bool)
    (heb : Rg.row eb = JR.r₁ - 1) (het : Rg.row et = JR.r₁ + JR.h)
    (heb' : be = true → ∃ s, JR.Seg s ∧ Fr.adj eb s)
    (het' : te = true → ∃ s, JR.Seg s ∧ Fr.adj et s) : Shape Fr where
  r₁ := JR.r₁
  h := JR.h
  hh := JR.hh
  p := JR.p
  q := JR.q
  eb := eb
  et := et
  be := be
  te := te
  R := JR.segR hfin eb et be te
  hp := JR.hp
  hq := JR.hq
  hpq := JR.hpq
  heb := heb
  het := het
  hR := fun u => JR.mem_segR hfin eb et be te u
  conn := JR.conn_segR Fr hfin heb' het'

 
lemma seg_of_inner {z : Rg.X} (hz : JR.Inner z) : JR.Seg z :=
  ⟨hz.1, hz.2.1, hz.2.2.1.le, hz.2.2.2.le⟩

 
lemma bot_cases :
    (∃ eb, Rg.row eb = JR.r₁ - 1 ∧ (∃ z, JR.Inner z ∧ Fr.adj z eb) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ - 1 → w = eb) ∨
    (∀ z w, JR.Inner z → Fr.adj z w → Rg.row w ≠ JR.r₁ - 1) := by
  by_cases hex : ∃ z w, JR.Inner z ∧ Fr.adj z w ∧ Rg.row w = JR.r₁ - 1
  · obtain ⟨z, w, hz, hzw, hw⟩ := hex
    left
    have ht := Fr.Jset_touch (JR.inner_mem hz).1 (JR.inner_mem hz).2 hzw
    refine ⟨w, hw, ⟨z, hz, hzw⟩, fun z' w' hz' hzw' hw' => ?_⟩
    have ht' := Fr.Jset_touch (JR.inner_mem hz').1 (JR.inner_mem hz').2 hzw'
    exact JR.touch_unique_bot ht' ht hw' hw
  · right
    intro z w hz hzw hw
    exact hex ⟨z, w, hz, hzw, hw⟩

 
lemma top_cases :
    (∃ et, Rg.row et = JR.r₁ + JR.h ∧ (∃ z, JR.Inner z ∧ Fr.adj z et) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ + JR.h → w = et) ∨
    (∀ z w, JR.Inner z → Fr.adj z w → Rg.row w ≠ JR.r₁ + JR.h) := by
  by_cases hex : ∃ z w, JR.Inner z ∧ Fr.adj z w ∧ Rg.row w = JR.r₁ + JR.h
  · obtain ⟨z, w, hz, hzw, hw⟩ := hex
    left
    have ht := Fr.Jset_touch (JR.inner_mem hz).1 (JR.inner_mem hz).2 hzw
    refine ⟨w, hw, ⟨z, hz, hzw⟩, fun z' w' hz' hzw' hw' => ?_⟩
    have ht' := Fr.Jset_touch (JR.inner_mem hz').1 (JR.inner_mem hz').2 hzw'
    exact JR.touch_unique_top ht' ht hw' hw
  · right
    intro z w hz hzw hw
    exact hex ⟨z, w, hz, hzw, hw⟩

 

theorem exists_shape (hfin : (Rg.Jset gs ge).Finite) :
    ∃ Sh : Shape Fr, Sh.r₁ = JR.r₁ ∧ Sh.h = JR.h ∧ Sh.p = JR.p ∧ Sh.q = JR.q ∧
      (∀ u, u ∈ Sh.R ↔ (Sh.be = true ∧ u = Sh.eb) ∨ (Sh.te = true ∧ u = Sh.et) ∨ JR.Seg u) ∧
      (Sh.be = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.eb) ∧
      (Sh.te = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.et) ∧
      (∀ z w, JR.Inner z → Fr.adj z w → w ∈ Sh.R) := by
  obtain ⟨eb, be, heb, hbe', hbw⟩ : ∃ (eb : Rg.X) (be : Bool), Rg.row eb = JR.r₁ - 1 ∧
      (be = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z eb) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ - 1 → be = true ∧ w = eb := by
    rcases JR.bot_cases Fr with ⟨eb, hr, hs, hu⟩ | hno
    · exact ⟨eb, true, hr, ⟨fun _ => hs, fun _ => rfl⟩,
        fun z w hz hzw hw => ⟨rfl, hu z w hz hzw hw⟩⟩
    · refine ⟨Fr.base (JR.r₁ - 1), false, Fr.row_base _,
        ⟨fun h => absurd h (by simp), fun ⟨z, hz, hzw⟩ => absurd (Fr.row_base _) (hno z _ hz hzw)⟩,
        fun z w hz hzw hw => absurd hw (hno z w hz hzw)⟩
  obtain ⟨et, te, het, hte', htw⟩ : ∃ (et : Rg.X) (te : Bool), Rg.row et = JR.r₁ + JR.h ∧
      (te = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z et) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ + JR.h → te = true ∧ w = et := by
    rcases JR.top_cases Fr with ⟨et, hr, hs, hu⟩ | hno
    · exact ⟨et, true, hr, ⟨fun _ => hs, fun _ => rfl⟩,
        fun z w hz hzw hw => ⟨rfl, hu z w hz hzw hw⟩⟩
    · refine ⟨Fr.base (JR.r₁ + JR.h), false, Fr.row_base _,
        ⟨fun h => absurd h (by simp), fun ⟨z, hz, hzw⟩ => absurd (Fr.row_base _) (hno z _ hz hzw)⟩,
        fun z w hz hzw hw => absurd hw (hno z w hz hzw)⟩
  have hbe : be = true → ∃ s, JR.Seg s ∧ Fr.adj eb s := fun h => by
    obtain ⟨z, hz, hzw⟩ := hbe'.1 h
    exact ⟨z, JR.seg_of_inner hz, Fr.adj_symm _ _ hzw⟩
  have hte : te = true → ∃ s, JR.Seg s ∧ Fr.adj et s := fun h => by
    obtain ⟨z, hz, hzw⟩ := hte'.1 h
    exact ⟨z, JR.seg_of_inner hz, Fr.adj_symm _ _ hzw⟩
  refine ⟨JR.toShape Fr hfin eb et be te heb het hbe hte, rfl, rfl, rfl, rfl,
    JR.mem_segR hfin eb et be te, hbe', hte', fun z w hz hzw => ?_⟩
  show w ∈ JR.segR hfin eb et be te
  rw [JR.mem_segR]
  rcases JR.inner_adj Fr hz hzw with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inl (hbw z w hz hzw h)
  · exact Or.inr (Or.inl (htw z w hz hzw h))

end RowGraph.JRows

 

namespace RowGraph

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

 

theorem exists_JRows_rewiring [Finite V0] (Fr : CoverFrame Rg G) {Pm Qm : Rg.X}
    (hRP : Rg.RewiringPoints Pm Qm) :
    ∃ (hfp : (Rg.Jset (Rg.next Pm) (Rg.next Qm)).Finite) (hfm : (Rg.Jset Pm Qm).Finite)
      (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm),
      JRp.p (Rg.row Pm) = Rg.next Pm ∧ JRp.p (Rg.row Qm) = Rg.next Qm ∧
      JRm.q (Rg.row Pm) = Rg.next Pm ∧ JRm.q (Rg.row Qm) = Rg.next Qm ∧
      JRp.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRp.r₁ + JRp.h ∧
      JRm.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRm.r₁ + JRm.h := by
  obtain ⟨hrow, hPQm, hPQ, hPQm', -, -, hdisj, -⟩ := hRP
  set P := Rg.next Pm with hP
  set Q := Rg.next Qm with hQ
  have hfp : (Rg.Jset P Q).Finite := Fr.Jset_finite fun w hw g hg hg' =>
    hdisj w hw g (Or.inl hg) (Or.inl hg')
  have hfm : (Rg.Jset Pm Qm).Finite := Fr.Jset_finite fun w hw g hg hg' =>
    hdisj w hw g (Or.inr hg) (Or.inr hg')
  obtain ⟨JRp⟩ := exists_JRows hPQ hfp
  obtain ⟨JRm⟩ := exists_JRows hPQm hfm
  have hPmem : P ∈ Rg.Jset P Q := gs_mem_Jset hPQ
  have hQmem : Q ∈ Rg.Jset P Q := ⟨hPQ, Rew.reach_refl _⟩
  have hPmm : Pm ∈ Rg.Jset Pm Qm := gs_mem_Jset hPQm
  have hQmm : Qm ∈ Rg.Jset Pm Qm := ⟨hPQm, Rew.reach_refl _⟩
  have hrP : Rg.row P = Rg.row Pm := Rg.row_next _
  have hrQ : Rg.row Q = Rg.row Qm := Rg.row_next _
  refine ⟨hfp, hfm, JRp, JRm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hrP]
    refine JRp.p_eq hPmem fun h => hPQm' ?_
    rw [hP, prv_next] at h
    exact Rew.reach_trans h hPQm
  · rw [← hrQ]
    refine JRp.p_eq hQmem fun h => hPQm' ?_
    rwa [hQ, prv_next] at h
  · rw [← hrP]
    refine JRm.q_eq (by rw [hP, prv_next]; exact hPmm) fun h => hPQm' h
  · rw [← hrQ]
    refine JRm.q_eq (by rw [hQ, prv_next]; exact hQmm) fun h => hPQm' (Rew.reach_trans hPQ h)
  · rw [← hrP]; exact (JRp.row_mem hPmem).1
  · rw [← hrQ]; exact (JRp.row_mem hQmem).2
  · exact (JRm.row_mem hPmm).1
  · exact (JRm.row_mem hQmm).2

 
lemma Jset_pm_disj {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) {g : Rg.X}
    (hp : g ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm)) (hm : g ∈ Rg.Jset Pm Qm) : False :=
  hRP.2.2.2.1 (Rew.reach_trans hp.1 hm.2)

 

theorem proj_inner_eq (Fr : CoverFrame Rg G) {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm)
    {z u : Rg.X}
    (hz : (z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∧ Rg.prv z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm)) ∨
      (z ∈ Rg.Jset Pm Qm ∧ Rg.prv z ∈ Rg.Jset Pm Qm))
    (hu : u ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ Rg.prv u ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨
      u ∈ Rg.Jset Pm Qm ∨ Rg.prv u ∈ Rg.Jset Pm Qm)
    (h : Fr.proj u = Fr.proj z) : u = z := by
  obtain ⟨w, rfl⟩ := Fr.proj_eq z u h.symm
  by_contra hne
  have hw : w ≠ 0 := by
    rintro rfl
    exact hne (Rg.action_zero z)
  have hdisj := hRP.2.2.2.2.2.2.1 w hw
  have hpa : Rg.prv (Rg.add z w) = Rg.add (Rg.prv z) w := CoverFrame.prv_add z w
  have hU : ∀ g, (g ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ g ∈ Rg.Jset Pm Qm) →
      Rg.add g w ∉ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∧ Rg.add g w ∉ Rg.Jset Pm Qm := by
    intro g hg
    have := hdisj g (by rcases hg with hg | hg; exact Or.inl ⟨hg.1, hg.2⟩; exact Or.inr ⟨hg.1, hg.2⟩)
    exact ⟨fun h' => this (Or.inl ⟨h'.1, h'.2⟩), fun h' => this (Or.inr ⟨h'.1, h'.2⟩)⟩
  have hz1 : z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ z ∈ Rg.Jset Pm Qm := by
    rcases hz with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hz2 : Rg.prv z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ Rg.prv z ∈ Rg.Jset Pm Qm := by
    rcases hz with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inl h1
    · exact Or.inr h1
  rw [hpa] at hu
  rcases hu with h' | h' | h' | h'
  · exact (hU z hz1).1 h'
  · exact (hU _ hz2).1 h'
  · exact (hU z hz1).2 h'
  · exact (hU _ hz2).2 h'

 

theorem proj_inner_seg (Fr : CoverFrame Rg G) {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm)
    (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm) {z u : Rg.X} :
    ((JRp.Inner z ∨ JRm.Inner z) → (JRp.Seg u ∨ JRm.Seg u) → Fr.proj u = Fr.proj z → u = z) ∧
    (JRp.Inner z → JRm.Seg u → Fr.proj u ≠ Fr.proj z) ∧
    (JRm.Inner z → JRp.Seg u → Fr.proj u ≠ Fr.proj z) := by
  have key : (JRp.Inner z ∨ JRm.Inner z) → (JRp.Seg u ∨ JRm.Seg u) → Fr.proj u = Fr.proj z →
      u = z := by
    intro hz hu h
    refine proj_inner_eq Fr hRP ?_ ?_ h
    · rcases hz with hz | hz
      · exact Or.inl (JRp.inner_mem hz)
      · exact Or.inr (JRm.inner_mem hz)
    · rcases hu with hu | hu
      · rcases JRp.seg_mem_or hu with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases JRm.seg_mem_or hu with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
  refine ⟨key, fun hz hu h => ?_, fun hz hu h => ?_⟩
  · obtain rfl := key (Or.inl hz) (Or.inr hu) h
    obtain ⟨h1, h2⟩ := JRp.inner_mem hz
    rcases JRm.seg_mem_or hu with h' | h'
    · exact Jset_pm_disj hRP h1 h'
    · exact Jset_pm_disj hRP h2 h'
  · obtain rfl := key (Or.inr hz) (Or.inl hu) h
    obtain ⟨h1, h2⟩ := JRm.inner_mem hz
    rcases JRp.seg_mem_or hu with h' | h'
    · exact Jset_pm_disj hRP h' h1
    · exact Jset_pm_disj hRP h' h2

end RowGraph

end GNW.Five
end Source_TorusFiveDiscJShape

section Source_TorusTightRowsPf
open Equiv Function


namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

 

lemma rowsPf_iter_mem {d : D} (hd : d ∈ T.A) (j : ℕ) : (M.rowNext T.A)^[j] d ∈ T.A := by
  induction j with
  | zero => simpa using hd
  | succ j ih => rw [Function.iterate_succ_apply']; exact T.hA.rowNext_mem ih

lemma rowsPf_periodic {d : D} (hd : d ∈ T.A) : d ∈ periodicPts (M.rowNext T.A) := by
  let σA : Equiv.Perm {x // x ∈ T.A} :=
    { toFun := fun x => ⟨M.rowNext T.A x, T.hA.rowNext_mem x.2⟩
      invFun := fun x => ⟨M.rowPrev T.A x, T.hA.rowPrev_mem x.2⟩
      left_inv := fun x => Subtype.ext (T.hA.rowPrev_rowNext x.2)
      right_inv := fun x => Subtype.ext (T.hA.rowNext_rowPrev x.2) }
  have hpow : ∀ n : ℕ, ∀ x : {x // x ∈ T.A}, ((σA ^ n) x : D) = (M.rowNext T.A)^[n] x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  refine ⟨orderOf σA, orderOf_pos σA, ?_⟩
  have h := hpow (orderOf σA) ⟨d, hd⟩
  rw [pow_orderOf_eq_one] at h
  exact h.symm

lemma rowsPf_L_pos {d : D} (hd : d ∈ T.A) : 0 < minimalPeriod (M.rowNext T.A) d :=
  minimalPeriod_pos_of_mem_periodicPts (T.rowsPf_periodic hd)

lemma rowsPf_iter_eq_of_mod (d : D) {m n : ℕ}
    (h : m % minimalPeriod (M.rowNext T.A) d = n % minimalPeriod (M.rowNext T.A) d) :
    (M.rowNext T.A)^[m] d = (M.rowNext T.A)^[n] d := by
  rw [← iterate_mod_minimalPeriod_eq (n := m), h, iterate_mod_minimalPeriod_eq]

lemma rowsPf_mem_orb {d e : D} :
    e ∈ M.orb T.A d ↔ e ∈ T.A ∧ ∃ k : ℕ, (M.rowNext T.A)^[k] d = e := by
  classical
  simp only [orb, Finset.mem_filter]

lemma rowsPf_self_mem {d : D} (hd : d ∈ T.A) : d ∈ M.orb T.A d :=
  T.rowsPf_mem_orb.2 ⟨hd, 0, rfl⟩

lemma rowsPf_orb_eq {d : D} (hd : d ∈ T.A) :
    M.orb T.A d = (Finset.range (minimalPeriod (M.rowNext T.A) d)).image
      (fun j => (M.rowNext T.A)^[j] d) := by
  ext e
  rw [T.rowsPf_mem_orb, Finset.mem_image]
  constructor
  · rintro ⟨_, k, rfl⟩
    exact ⟨k % _, Finset.mem_range.2 (Nat.mod_lt _ (T.rowsPf_L_pos hd)),
      iterate_mod_minimalPeriod_eq⟩
  · rintro ⟨j, _, rfl⟩
    exact ⟨T.rowsPf_iter_mem hd j, j, rfl⟩

lemma rowsPf_sum_period {d : D} (hd : d ∈ T.A) :
    ∑ j ∈ Finset.range (minimalPeriod (M.rowNext T.A) d), τ.ω ((M.rowNext T.A)^[j] d) = T.p := by
  rw [← T.hcyc d hd, T.rowsPf_orb_eq hd, Finset.sum_image]
  intro i hi j hj hij
  exact iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) hij

 
lemma rowsPf_orb_eq_of_mem {c x : D} (hc : c ∈ T.A) (hx : x ∈ M.orb T.A c) :
    M.orb T.A x = M.orb T.A c := by
  rw [T.rowsPf_mem_orb] at hx
  obtain ⟨_, k, hk⟩ := hx
  ext e
  rw [T.rowsPf_mem_orb, T.rowsPf_mem_orb]
  constructor
  · rintro ⟨he, m, rfl⟩
    exact ⟨he, m + k, by rw [Function.iterate_add_apply, hk]⟩
  · rintro ⟨he, m, rfl⟩
    refine ⟨he, m + (k + 1) * minimalPeriod (M.rowNext T.A) c - k, ?_⟩
    have hL := T.rowsPf_L_pos hc
    rw [← hk, ← Function.iterate_add_apply]
    apply T.rowsPf_iter_eq_of_mod
    have e1 : m + (k + 1) * minimalPeriod (M.rowNext T.A) c - k + k =
        m + (k + 1) * minimalPeriod (M.rowNext T.A) c := by
      have : k + 1 ≤ (k + 1) * minimalPeriod (M.rowNext T.A) c :=
        Nat.le_mul_of_pos_right _ hL
      omega
    rw [e1, Nat.add_mul_mod_self_right]

 

 
noncomputable def rowsPf_nx (q : D × ℤ × ℤ) : D × ℤ × ℤ := (M.rowNext T.A q.1, q.2 + τ.ω q.1)

 
noncomputable def rowsPf_S (o : D) (j : ℕ) : ℤ × ℤ :=
  ∑ i ∈ Finset.range j, τ.ω ((M.rowNext T.A)^[i] o)

lemma rowsPf_nx_iter (j : ℕ) (q : D × ℤ × ℤ) :
    T.rowsPf_nx^[j] q = ((M.rowNext T.A)^[j] q.1, q.2 + T.rowsPf_S q.1 j) := by
  induction j with
  | zero => simp [rowsPf_S]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [rowsPf_nx, rowsPf_S, Function.iterate_succ_apply', Finset.sum_range_succ, add_assoc]

lemma rowsPf_nx_iter_mem {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    (T.rowsPf_nx^[j] q).1 ∈ T.A := by
  rw [rowsPf_nx_iter]
  exact T.rowsPf_iter_mem hq j

lemma rowsPf_nx_period {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.rowsPf_nx^[minimalPeriod (M.rowNext T.A) o] (o, z) = (o, z + T.p) := by
  rw [rowsPf_nx_iter]
  simp only [rowsPf_S]
  rw [iterate_minimalPeriod, T.rowsPf_sum_period ho]

lemma rowsPf_nx_period_mul {o : D} (ho : o ∈ T.A) (c : ℕ) (z : ℤ × ℤ) :
    T.rowsPf_nx^[c * minimalPeriod (M.rowNext T.A) o] (o, z) = (o, z + (c : ℤ) • T.p) := by
  induction c generalizing z with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, T.rowsPf_nx_period ho, ih]
    congr 1
    push_cast
    rw [add_smul, one_smul]
    abel

lemma rowsPf_lev_iter {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    T.lev (T.rowsPf_nx^[j] q).1 (T.rowsPf_nx^[j] q).2 = T.lev q.1 q.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (T.lev_rowNext (T.rowsPf_nx_iter_mem hq j) _).trans ih

lemma rowsPf_lo_nx {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) : T.lo (T.rowsPf_nx q) = T.hi q := by
  obtain ⟨o, z⟩ := q
  simp only [rowsPf_nx]
  rw [T.lo_of_mem (T.hA.rowNext_mem hq), T.hA.rowPrev_rowNext hq, T.hi_of_mem hq, add_sub_cancel_right]

lemma rowsPf_hi_mono {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    T.hi q ≤ T.hi (T.rowsPf_nx^[j] q) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    calc T.hi q ≤ T.hi (T.rowsPf_nx^[j] q) := ih
      _ = T.lo (T.rowsPf_nx (T.rowsPf_nx^[j] q)) := (T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq j)).symm
      _ ≤ _ := T.lo_le_hi _

lemma rowsPf_lo_ge {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) {m : ℕ} (hm : 1 ≤ m) :
    T.hi q ≤ T.lo (T.rowsPf_nx^[m] q) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply', T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq m')]
  exact T.rowsPf_hi_mono hq m'

 
lemma rowsPf_eq_of_common {q₀ : D × ℤ × ℤ} (h₀ : q₀.1 ∈ T.A) {a b : ℕ}
    (h₁ : T.IsX (T.rowsPf_nx^[a] q₀).1 (T.rowsPf_nx^[a] q₀).2)
    (h₂ : T.IsX (T.rowsPf_nx^[b] q₀).1 (T.rowsPf_nx^[b] q₀).2) :
    T.rowsPf_nx^[a] q₀ = T.rowsPf_nx^[b] q₀ := by
  wlog hab : a ≤ b generalizing a b with H
  · exact (H h₂ h₁ (by omega)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rfl
  · exfalso
    have hge := T.rowsPf_lo_ge (T.rowsPf_nx_iter_mem h₀ a) (m := c) hc
    rw [← Function.iterate_add_apply, add_comm c a] at hge
    have hx1 : 0 < T.hi (T.rowsPf_nx^[a] q₀) := h₁.2.2
    have hx2 : T.lo (T.rowsPf_nx^[a + c] q₀) ≤ 0 := h₂.2.1
    omega

 

 
noncomputable def rowsPf_k : ℕ := (T.A.image (M.orb T.A)).card

lemma rowsPf_filter_orb {c : D} (hc : c ∈ T.A) :
    T.A.filter (fun x => M.orb T.A x = M.orb T.A c) = M.orb T.A c := by
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    rw [← h]
    exact T.rowsPf_self_mem hx
  · intro hx
    exact ⟨(T.rowsPf_mem_orb.1 hx).1, T.rowsPf_orb_eq_of_mem hc hx⟩

lemma rowsPf_cls : τ.cls T.A = T.rowsPf_k • T.p := by
  unfold rowsPf_k TorusCoords.cls
  rw [← Finset.sum_const]
  symm
  apply Finset.sum_image'
  intro c hc
  rw [T.rowsPf_filter_orb hc, T.hcyc c hc]

lemma rowsPf_det_smul (c : ℤ) (x y : ℤ × ℤ) : det (c • x) y = c * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma rowsPf_det_cls (w : ℤ × ℤ) : det (τ.cls T.A) w = (T.rowsPf_k : ℤ) * det T.p w := by
  rw [T.rowsPf_cls, ← natCast_zsmul, rowsPf_det_smul]

lemma rowsPf_k_pos : 0 < (T.rowsPf_k : ℤ) := by
  have h := T.hN
  rw [rowsPf_det_cls] at h
  have := T.hpY
  rcases Nat.eq_zero_or_pos T.rowsPf_k with h0 | h0
  · rw [h0] at h
    simp at h
  · exact_mod_cast h0

 
noncomputable def rowsPf_res (o : D) : ℤ := T.lev o 0 % (T.rowsPf_k : ℤ)

lemma rowsPf_lev_mod (o : D) (z : ℤ × ℤ) : T.lev o z % (T.rowsPf_k : ℤ) = T.rowsPf_res o := by
  have h := T.lev_shift o 0 z
  rw [zero_add, rowsPf_det_cls] at h
  rw [h, rowsPf_res, Int.add_mul_emod_self_left]

lemma rowsPf_res_rowNext {o : D} (ho : o ∈ T.A) :
    T.rowsPf_res (M.rowNext T.A o) = T.rowsPf_res o := by
  rw [← T.rowsPf_lev_mod (M.rowNext T.A o) (0 + τ.ω o), T.lev_rowNext ho, rowsPf_lev_mod]

lemma rowsPf_res_iter {o : D} (ho : o ∈ T.A) (j : ℕ) :
    T.rowsPf_res ((M.rowNext T.A)^[j] o) = T.rowsPf_res o := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', T.rowsPf_res_rowNext (T.rowsPf_iter_mem ho j), ih]

lemma rowsPf_res_orb {o e : D} (ho : o ∈ T.A) (he : e ∈ M.orb T.A o) :
    T.rowsPf_res e = T.rowsPf_res o := by
  obtain ⟨_, k, rfl⟩ := T.rowsPf_mem_orb.1 he
  exact T.rowsPf_res_iter ho k

 
noncomputable def rowsPf_lab (C : Finset D) : ℤ :=
  open Classical in
  if h : ∃ d ∈ T.A, M.orb T.A d = C then T.rowsPf_res (Classical.choose h) else 0

lemma rowsPf_lab_orb {d : D} (hd : d ∈ T.A) : T.rowsPf_lab (M.orb T.A d) = T.rowsPf_res d := by
  have h : ∃ d' ∈ T.A, M.orb T.A d' = M.orb T.A d := ⟨d, hd, rfl⟩
  unfold rowsPf_lab
  rw [dif_pos h]
  obtain ⟨hc, hco⟩ := Classical.choose_spec h
  generalize Classical.choose h = c at hc hco ⊢
  have hmem : c ∈ M.orb T.A d := by
    rw [← hco]
    exact T.rowsPf_self_mem hc
  exact T.rowsPf_res_orb hd hmem

lemma rowsPf_injOn : Set.InjOn T.rowsPf_lab (T.A.image (M.orb T.A) : Set (Finset D)) := by
  apply Finset.card_image_iff.mp
  apply le_antisymm Finset.card_image_le
  have hsub : Finset.Ico (0 : ℤ) T.rowsPf_k ⊆ (T.A.image (M.orb T.A)).image T.rowsPf_lab := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    obtain ⟨o, ho, z, hz⟩ := T.exists_lev r
    rw [Finset.mem_image]
    refine ⟨M.orb T.A o, Finset.mem_image_of_mem _ ho, ?_⟩
    rw [T.rowsPf_lab_orb ho, ← T.rowsPf_lev_mod o z, hz, Int.emod_eq_of_lt hr.1 hr.2]
  have h := Finset.card_le_card hsub
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at h
  exact h

 
lemma rowsPf_same_orb {o₁ o₂ : D} (h₁ : o₁ ∈ T.A) (h₂ : o₂ ∈ T.A) {z₁ z₂ : ℤ × ℤ}
    (h : T.lev o₁ z₁ = T.lev o₂ z₂) : ∃ j, (M.rowNext T.A)^[j] o₁ = o₂ := by
  have hres : T.rowsPf_res o₁ = T.rowsPf_res o₂ := by
    rw [← T.rowsPf_lev_mod o₁ z₁, ← T.rowsPf_lev_mod o₂ z₂, h]
  have hlab : T.rowsPf_lab (M.orb T.A o₁) = T.rowsPf_lab (M.orb T.A o₂) := by
    rw [T.rowsPf_lab_orb h₁, T.rowsPf_lab_orb h₂, hres]
  have horb := T.rowsPf_injOn (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h₁))
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h₂)) hlab
  have hmem : o₂ ∈ M.orb T.A o₁ := by
    rw [horb]
    exact T.rowsPf_self_mem h₂
  exact (T.rowsPf_mem_orb.1 hmem).2

 

lemma rowsPf_unique {o₁ o₂ : D} {z₁ z₂ : ℤ × ℤ} (h₁ : T.IsX o₁ z₁) (h₂ : T.IsX o₂ z₂)
    (hl : T.lev o₁ z₁ = T.lev o₂ z₂) : (o₁, z₁) = (o₂, z₂) := by
  have ho₁ : o₁ ∈ T.A := h₁.1
  have ho₂ : o₂ ∈ T.A := h₂.1
  obtain ⟨j, hj⟩ := T.rowsPf_same_orb ho₁ ho₂ hl
  have hiter : T.rowsPf_nx^[j] (o₁, z₁) = (o₂, z₁ + T.rowsPf_S o₁ j) := by
    rw [rowsPf_nx_iter, hj]
  have hlev : T.lev o₂ (z₁ + T.rowsPf_S o₁ j) = T.lev o₁ z₁ := by
    have h := T.rowsPf_lev_iter (q := (o₁, z₁)) ho₁ j
    rw [hiter] at h
    exact h
  have hw : det T.p (z₂ - (z₁ + T.rowsPf_S o₁ j)) = 0 := by
    have h := T.lev_shift o₂ (z₁ + T.rowsPf_S o₁ j) (z₂ - (z₁ + T.rowsPf_S o₁ j))
    rw [add_sub_cancel, rowsPf_det_cls, hlev, hl] at h
    have hk := T.rowsPf_k_pos
    have h0 : (T.rowsPf_k : ℤ) * det T.p (z₂ - (z₁ + T.rowsPf_S o₁ j)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · exact h'
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero T.hp (V := z₂ - (z₁ + T.rowsPf_S o₁ j)) (by
    simp only [det] at hw
    simp only [Lattice.det]
    linarith)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, s = a - b := ⟨s.toNat, (-s).toNat, (Int.toNat_sub_toNat_neg s).symm⟩
  have e1 : T.rowsPf_nx^[b * minimalPeriod (M.rowNext T.A) o₁] (o₁, z₁ - (b : ℤ) • T.p) =
      (o₁, z₁) := by
    rw [T.rowsPf_nx_period_mul ho₁, sub_add_cancel]
  have e2 : T.rowsPf_nx^[j + a * minimalPeriod (M.rowNext T.A) o₁] (o₁, z₁ - (b : ℤ) • T.p) =
      (o₂, z₂) := by
    rw [Function.iterate_add_apply, T.rowsPf_nx_period_mul ho₁, rowsPf_nx_iter]
    simp only
    rw [hj]
    congr 1
    have hz : z₂ = (z₂ - (z₁ + T.rowsPf_S o₁ j)) + (z₁ + T.rowsPf_S o₁ j) := by abel
    rw [hz, hs, hab, sub_smul]
    abel
  rw [← e1, ← e2]
  exact T.rowsPf_eq_of_common ho₁ (by rw [e1]; exact h₁) (by rw [e2]; exact h₂)

lemma rowsPf_exists (v : ℤ) : ∃ q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v := by
  obtain ⟨o, ho, z, hz⟩ := T.exists_lev v
  have hpY := T.hpY
  have hhi0 : T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p) ≤ 0 := by
    rw [sub_eq_add_neg, T.hi_shift, det_neg_left, rowsPf_det_smul]
    have h3 : T.hi (o, z) ≤ ((T.hi (o, z)).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (0 : ℤ) ≤ ((T.hi (o, z)).toNat : ℤ) := Int.natCast_nonneg _
    nlinarith
  have hlev0 : T.lev o (z - ((T.hi (o, z)).toNat : ℤ) • T.p) = v := by
    have hd : det T.p (-(((T.hi (o, z)).toNat : ℤ) • T.p)) = 0 := by
      simp only [det, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [sub_eq_add_neg, T.lev_shift, rowsPf_det_cls, hz, hd, mul_zero, add_zero]
  have hq0 : (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p).1 ∈ T.A := ho
  have hex : ∃ j, 0 < T.hi (T.rowsPf_nx^[j] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) := by
    refine ⟨(1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat *
      minimalPeriod (M.rowNext T.A) o, ?_⟩
    rw [T.rowsPf_nx_period_mul ho, T.hi_shift, rowsPf_det_smul]
    have h3 : 1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p) ≤
        ((1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (0 : ℤ) ≤ ((1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat : ℤ) :=
      Int.natCast_nonneg _
    nlinarith
  obtain ⟨j₀, hj₀, hmin⟩ : ∃ j₀, 0 < T.hi (T.rowsPf_nx^[j₀] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) ∧
      ∀ m < j₀, ¬ 0 < T.hi (T.rowsPf_nx^[m] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hj₀ne : j₀ ≠ 0 := by
    rintro rfl
    exact absurd hhi0 (not_le.2 hj₀)
  obtain ⟨j, rfl⟩ : ∃ j, j₀ = j + 1 := ⟨j₀ - 1, by omega⟩
  refine ⟨T.rowsPf_nx^[j + 1] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p),
    ⟨T.rowsPf_nx_iter_mem hq0 (j + 1), ?_, hj₀⟩, ?_⟩
  · show T.lo (T.rowsPf_nx^[j + 1] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) ≤ 0
    rw [Function.iterate_succ_apply', T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq0 j)]
    exact not_lt.1 (hmin j (by omega))
  · rw [T.rowsPf_lev_iter hq0 (j + 1)]
    exact hlev0

 
theorem existsUnique_X_pf (v : ℤ) : ∃! q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v := by
  obtain ⟨q, hq⟩ := T.rowsPf_exists v
  exact ⟨q, hq, fun q' hq' => T.rowsPf_unique hq'.1 hq.1 (hq'.2.trans hq.2.symm)⟩

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusTightRowsPf
