import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators Classical

namespace TuranSimplex

private theorem short_moments {ι : Type*} (S : Finset ι) (x : ι → ℚ) (hS : S.card ≤ 3) :
    ∃ a b c : ℚ, ∀ k : ℕ, k ≠ 0 →
      (∑ i ∈ S, x i ^ k) = a^k+b^k+c^k := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨i, hi⟩ := h
    let T := S.erase i
    have hT : T.card ≤ 2 := by dsimp [T]; rw [card_erase_of_mem hi]; omega
    by_cases h' : T.Nonempty
    · obtain ⟨j,hj⟩ := h'
      let U := T.erase j
      have hU : U.card ≤ 1 := by dsimp [U]; rw [card_erase_of_mem hj]; omega
      by_cases h'' : U.Nonempty
      · obtain ⟨l,hl⟩ := h''
        have he : U.erase l = ∅ := by
          apply card_eq_zero.mp
          rw [card_erase_of_mem hl]
          omega
        refine ⟨x i,x j,x l,fun k _ => ?_⟩
        rw [← sum_erase_add S _ hi, show S.erase i = T from rfl,
          ← sum_erase_add T _ hj, show T.erase j = U from rfl, ← sum_erase_add U _ hl, he, sum_empty]
        ring
      · have he := not_nonempty_iff_eq_empty.mp h''
        refine ⟨x i,x j,0,fun k hk => ?_⟩
        rw [← sum_erase_add S _ hi, show S.erase i = T from rfl,
          ← sum_erase_add T _ hj, show T.erase j = U from rfl, he, sum_empty, zero_pow hk]
        ring
    · have he := not_nonempty_iff_eq_empty.mp h'
      refine ⟨x i,0,0,fun k hk => ?_⟩
      rw [← sum_erase_add S _ hi, show S.erase i = T from rfl, he, sum_empty, zero_pow hk]
      ring
  · have he := not_nonempty_iff_eq_empty.mp h
    refine ⟨0,0,0,fun k hk => ?_⟩
    simp [he,zero_pow hk]

private theorem three_moments (a b c : ℚ) (hs : a+b+c=1) :
    (7:ℚ) ≤ 12*(1-(a^2+b^2+c^2))^2+16*(a^3+b^3+c^3) := by
  have he : c = 1-a-b := by linarith
  rw [he]
  have hid :
      12*(1-(a^2+b^2+(1-a-b)^2))^2+16*(a^3+b^3+(1-a-b)^3)-7 =
      3*(((1-2*a)*(1-2*b))^2 + ((1-2*a)*(1-2*(1-a-b)))^2 +
        ((1-2*b)*(1-2*(1-a-b)))^2) := by ring
  linarith [show (0:ℚ) ≤
    3*(((1-2*a)*(1-2*b))^2 + ((1-2*a)*(1-2*(1-a-b)))^2 +
      ((1-2*b)*(1-2*(1-a-b)))^2) by positivity]

theorem all_moments {ι : Type*} (S : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ S, 0 ≤ x i) (hs : (∑ i ∈ S, x i) = 1) :
    (7:ℚ) ≤ 12*(1-(∑ i ∈ S, x i^2))^2+16*(∑ i ∈ S, x i^3) := by
  classical
  induction S using Finset.strongInduction generalizing x with
  | H S ih =>
    by_cases hS : S.card ≤ 3
    · obtain ⟨a,b,c,h⟩ := short_moments S x hS
      have ht := h 1 (by decide)
      simp only [pow_one] at ht
      rw [h 2 (by decide), h 3 (by decide)]
      exact three_moments a b c (ht.symm.trans hs)
    have hSN : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hi,hmin⟩ := exists_min_image S x hSN
    let T := S.erase i
    have hTc : T.card = S.card-1 := card_erase_of_mem hi
    obtain ⟨j,hj,hmin'⟩ := exists_min_image T x (card_pos.mp (by omega))
    let U := T.erase j
    have hUc : U.card = T.card-1 := card_erase_of_mem hj
    have hjS : j ∈ S := mem_of_mem_erase hj
    let a := x i
    let b := x j
    let R := ∑ l ∈ U, x l
    have ha : 0 ≤ a := hx i hi
    have hab : a ≤ b := hmin j hjS
    have hb : 0 ≤ b := ha.trans hab
    have hU (k : ι) (hk : k ∈ U) : b ≤ x k := hmin' _ (mem_of_mem_erase hk)
    have splitPow (e : ℕ) : (∑ k ∈ S, x k^e) = (∑ k ∈ U, x k^e)+b^e+a^e := by
      rw [← sum_erase_add S _ hi, show S.erase i = T from rfl,
        ← sum_erase_add T _ hj, show T.erase j = U from rfl]
    have hR : R+b+a = 1 := by
      have ht := splitPow 1
      simp only [pow_one] at ht
      exact ht.symm.trans hs
    have hR2 : 2*b ≤ R := by
      have he : (U.card : ℚ)*b ≤ R := by
        simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hU)
      have hcl : (2:ℚ) ≤ U.card := by exact_mod_cast (show 2 ≤ U.card by omega)
      exact (mul_le_mul_of_nonneg_right hcl hb).trans he
    have hUpper (k : ι) (hk : k ∈ U) : x k ≤ R-b := by
      have hc : (U.erase k).Nonempty := card_pos.mp (by rw [card_erase_of_mem hk]; omega)
      obtain ⟨l,hl⟩ := hc
      have hsum : x l ≤ ∑ p ∈ U.erase k, x p :=
        single_le_sum (fun p hp => hx p (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hp)))) hl
      have h := (hU l (mem_of_mem_erase hl)).trans hsum
      have hid := sum_erase_add U x hk
      change (∑ p ∈ U.erase k, x p)+x k = R at hid
      linarith
    have hSquares : (∑ k ∈ U, x k^2) ≤ (R-b)*R := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hUpper k hk) (hb.trans (hU k hk))
    have hComp : a^2+b^2+a*b ≤ R*(a+2*b) := by
      have hl : a+b ≤ R := by linarith
      exact le_trans (by nlinarith [mul_nonneg ha hb,sq_nonneg b] :
        a^2+b^2+a*b ≤ (a+b)*(a+2*b))
        (mul_le_mul_of_nonneg_right hl (by positivity))
    let s2 := ∑ k ∈ S, x k^2
    let s3 := ∑ k ∈ S, x k^3
    have hBracket : s2+a*b+a+b-1 ≤ 0 := by
      change (∑ k ∈ S, x k^2)+a*b+a+b-1 ≤ 0
      rw [splitPow]
      nlinarith [show R*R+R*b+R*a=R by nlinarith [congrArg (R*·) hR]]
    let y := Function.update x j (a+b)
    have hY (k : ι) (hk : k ∈ T) : 0 ≤ y k := by
      by_cases e : k=j
      · subst k
        simpa [y] using add_nonneg ha hb
      · simpa [y, e] using hx k (mem_of_mem_erase hk)
    have mergePow (e : ℕ) :
        (∑ k ∈ T, y k^e) = (∑ k ∈ U, x k^e)+(a+b)^e := by
      rw [← sum_erase_add T _ hj, show T.erase j = U from rfl]
      congr 1
      · exact sum_congr rfl fun k hk => by simp [y,ne_of_mem_erase hk]
      · simp [y]
    have hYsum : (∑ k ∈ T, y k) = 1 := by
      have h := mergePow 1
      simp only [pow_one] at h
      rw [h]
      change R+(a+b) = 1
      linarith
    have hs2 : (∑ k ∈ T, y k^2) = s2+2*a*b := by
      rw [mergePow]
      change _ = (∑ k ∈ S, x k^2)+2*a*b
      rw [splitPow]
      ring
    have hs3 : (∑ k ∈ T, y k^3) = s3+3*a*b*(a+b) := by
      rw [mergePow]
      change _ = (∑ k ∈ S, x k^3)+3*a*b*(a+b)
      rw [splitPow]
      ring
    have hbnd := ih T (erase_ssubset hi) y hY hYsum
    rw [hs2, hs3] at hbnd
    change (7:ℚ) ≤ 12*(1-s2)^2+16*s3
    calc
      _ ≤ 12*(1-(s2+2*a*b))^2+16*(s3+3*a*b*(a+b)) := hbnd
      _ = 12*(1-s2)^2+16*s3+48*a*b*(s2+a*b+a+b-1) := by ring
      _ ≤ _ := add_le_of_nonpos_right <|
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hBracket

end TuranSimplex

theorem Conjectures.TuranHypergraphs.SimplexCubicQuadraticBound : by
  classical
  exact ∀ (N : ℕ) (x : Fin N → ℚ),
    (∀ i : Fin N, 0 ≤ x i) →
    (∑ i : Fin N, x i) = 1 →
    let s2 : ℚ := ∑ i : Fin N, x i ^ 2
    let s3 : ℚ := ∑ i : Fin N, x i ^ 3
    (7 : ℚ) ≤ 12 * (1 - s2) ^ 2 + 16 * s3 := by
  intro N x hx hs
  exact TuranSimplex.all_moments Finset.univ x (fun i _ => hx i) hs
