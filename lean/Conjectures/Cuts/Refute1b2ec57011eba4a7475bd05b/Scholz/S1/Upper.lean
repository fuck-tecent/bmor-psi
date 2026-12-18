import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S1.AddProg
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S1.Plane

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

namespace Scholz

open Finset

theorem Pt.rank_lt (P : Pt) : P.rank < v := by
  rw [← card_Pt, ← card_univ]
  unfold Pt.rank
  apply card_lt_card
  rw [ssubset_iff_of_subset (subset_univ _)]
  exact ⟨P, mem_univ _, by simp⟩

theorem Ln.rank_lt (L : Ln) : L.rank < v := by
  rw [← card_Ln, ← card_univ]
  unfold Ln.rank
  apply card_lt_card
  rw [ssubset_iff_of_subset (subset_univ _)]
  exact ⟨L, mem_univ _, by simp⟩

theorem one_le_pIdx (a : PLab) : 1 ≤ pIdx a := by simp [pIdx]

theorem pIdx_le (a : PLab) : pIdx a ≤ m := by
  have h1 : a.1.rank + 1 ≤ v := a.1.rank_lt
  have h2 := Nat.mul_le_mul_right (q ^ 2) h1
  have h3 := a.2.isLt
  simp only [pIdx, m]
  nlinarith

theorem one_le_lIdx (b : LLab) : 1 ≤ lIdx b := by simp [lIdx]

theorem lIdx_le (b : LLab) : lIdx b ≤ m := by
  have h1 : b.1.rank + 1 ≤ v := b.1.rank_lt
  have h2 := Nat.mul_le_mul_right (q ^ 2) h1
  have h3 := b.2.isLt
  simp only [lIdx, m]
  nlinarith

theorem card_PLab : Fintype.card PLab = m := by
  simp [PLab, card_Pt, m]

theorem card_LLab : Fintype.card LLab = m := by
  simp [LLab, card_Ln, m]

theorem one_le_E (x : ℕ) : 1 ≤ E x := Nat.one_le_two_pow

theorem two_le_E {x : ℕ} (hx : 1 ≤ x) : 2 ≤ E x := by
  unfold E
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (x ^ 20) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ hx)

theorem two_le_E20 (x : ℕ) : 2 ≤ E^[20] x := by
  rw [Function.iterate_succ_apply']
  exact two_le_E (by rw [Function.iterate_succ_apply']; exact one_le_E _)

theorem two_le_T : 2 ≤ T := by
  rw [T_def, show D0 + 20 = (D0 + 19) + 1 by omega, D_succ]
  exact two_le_E20 _

theorem T_pos : 0 < T := by have := two_le_T; omega

theorem alpha_le_sub (a : PLab) : alpha a ≤ c - T ^ (2 * m) := by
  have hT := two_le_T
  have h1 : alpha a ≤ T ^ m := Nat.pow_le_pow_right T_pos (pIdx_le a)
  have h2 : T ^ m ≤ T ^ (2 * m) := Nat.pow_le_pow_right T_pos (by omega)
  have h3 : c - T ^ (2 * m) = T ^ (2 * m) * (T - 1) := by
    rw [c, pow_succ, Nat.mul_sub_one]
  have h4 : T ^ (2 * m) ≤ T ^ (2 * m) * (T - 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem beta_le (b : LLab) : beta b ≤ T ^ (2 * m) :=
  Nat.pow_le_pow_right T_pos (by have := lIdx_le b; omega)

theorem pow_le_c : T ^ (2 * m) ≤ c := Nat.pow_le_pow_right T_pos (by omega)

def PS (P : Pt) : ℕ := ∑ t : Fin (q ^ 2), 2 ^ alpha (P, t)

def ptsOn (L : Ln) : Finset Pt := univ.filter (fun P : Pt => Inc P L)

def LS (L : Ln) : ℕ := ∑ P ∈ ptsOn L, PS P

theorem LS_mul (b : LLab) : LS b.1 * 2 ^ beta b =
    ∑ P : Pt, ∑ t : Fin (q ^ 2), if Inc P b.1 then 2 ^ (alpha (P, t) + beta b) else 0 := by
  rw [LS, ptsOn, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ => ?_
  split_ifs with h
  · rw [PS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pow_add]
  · simp

theorem sum_rearrange :
    ∑ b : LLab, LS b.1 * 2 ^ beta b = ∑ p ∈ IncPairs, 2 ^ (alpha p.1 + beta p.2) := by
  have h1 : ∑ p ∈ IncPairs, 2 ^ (alpha p.1 + beta p.2) =
      ∑ p : PLab × LLab, if Inc p.1.1 p.2.1 then 2 ^ (alpha p.1 + beta p.2) else 0 := by
    unfold IncPairs; rw [Finset.sum_filter]
  have h2 : (∑ p : PLab × LLab, if Inc p.1.1 p.2.1 then 2 ^ (alpha p.1 + beta p.2) else 0) =
      ∑ b : LLab, ∑ a : PLab, if Inc a.1 b.1 then 2 ^ (alpha a + beta b) else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h3 : ∀ b : LLab, (∑ a : PLab, if Inc a.1 b.1 then 2 ^ (alpha a + beta b) else 0) =
      ∑ P : Pt, ∑ t : Fin (q ^ 2), if Inc P b.1 then 2 ^ (alpha (P, t) + beta b) else 0 :=
    fun b => Fintype.sum_prod_type _
  rw [h1, h2]
  exact Finset.sum_congr rfl fun b _ => (LS_mul b).trans (h3 b).symm

theorem n_eq : n = 2 ^ (c - T ^ (2 * m)) * 2 ^ (T ^ (2 * m)) + ∑ b : LLab, LS b.1 * 2 ^ beta b := by
  rw [← pow_add, Nat.sub_add_cancel pow_le_c, sum_rearrange, n]

theorem additionChainLength_n_le : additionChainLength n ≤ c + K := by
  classical
  set e0 := c - T ^ (2 * m) with he0
  set B := T ^ (2 * m) with hB
  
  set A1 : Finset ℕ := (range (e0 + 1)).image (fun i => 2 ^ i) with hA1
  have s1 : Rd e0 A1 := by
    simpa using Rd.one.pow2_all (Finset.mem_singleton_self 1) e0
  have hpow : ∀ i ≤ e0, 2 ^ i ∈ A1 := fun i hi =>
    mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
  
  set A2 := A1 ∪ (univ : Finset Pt).image PS with hA2
  have s2 : Rd (e0 + v * (q ^ 2 - 1)) A2 := by
    have := s1.batch (univ : Finset Pt) PS (fun _ => q ^ 2 - 1) (by
      intro P _ k' Bs hsub hk'
      have := hk'.sum (univ : Finset (Fin (q ^ 2))) (by
        rw [univ_nonempty_iff]; exact ⟨⟨0, by have := q_prime.pos; positivity⟩⟩)
        (fun t => 2 ^ alpha (P, t)) (fun t _ => hsub (hpow _ (alpha_le_sub _)))
      simpa [PS] using this)
    simpa [card_Pt, mul_comm] using this
  
  set A3 := A2 ∪ (univ : Finset Ln).image LS with hA3
  have s3 : Rd (e0 + v * (q ^ 2 - 1) + v * q) A3 := by
    have := s2.batch (univ : Finset Ln) LS (fun _ => q) (by
      intro L _ k' Bs hsub hk'
      have hne : (ptsOn L).Nonempty := by
        rw [← card_pos, ptsOn, card_pts_on]; omega
      have := hk'.sum (ptsOn L) hne PS
        (fun P _ => hsub (mem_union_right _ (mem_image_of_mem _ (mem_univ P))))
      rw [ptsOn, card_pts_on, Nat.add_sub_cancel] at this
      simpa [LS, ptsOn] using this)
    simpa [card_Ln, mul_comm] using this
  
  have hx : 2 ^ e0 ∈ A3 := mem_union_left _ (mem_union_left _ (hpow e0 le_rfl))
  have hy : ∀ b ∈ (univ : Finset LLab), LS b.1 ∈ A3 := fun b _ =>
    mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have s4 := Rd.horner (univ : Finset LLab) (fun b => LS b.1) beta _ A3 (2 ^ e0) B s3 hx hy
    (fun b _ => beta_le b)
  rw [card_univ, card_LLab, ← n_eq] at s4
  have hcost : e0 + v * (q ^ 2 - 1) + v * q + B + m = c + K := by
    have := pow_le_c
    simp only [K]; omega
  rw [hcost] at s4
  exact (s4.mono (by simp)).length_le

end Scholz
