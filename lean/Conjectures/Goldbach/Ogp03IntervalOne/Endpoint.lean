import Mathlib
import Conjectures.Goldbach.Ogp03IntervalOne.Natural

open Finset Filter Topology ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp

/-- Represent any endpoint convention exactly by the first and last included integers. -/
lemma interval_eq {a H : ℝ} (ha : 1 ≤ a) (hH : 4 ≤ H) (S : Finset ℕ)
    (hi : ∀ n : ℕ, (a < n ∧ (n:ℝ) < a+H) → n ∈ S)
    (ho : ∀ n ∈ S, a ≤ n ∧ (n:ℝ) ≤ a+H) :
    ∃ d T : ℕ, S = Ico d (d+T) ∧ a ≤ d ∧ ((d+T:ℕ):ℝ) ≤ a+H+1 ∧
      H/2 ≤ (T:ℝ) ∧ (T:ℝ) ≤ 2*H := by
  have ha0 := zero_le_one.trans ha
  have h1 : ⌊a⌋₊ + 1 ∈ S := by
    apply hi
    push_cast
    exact ⟨Nat.lt_floor_add_one a,by linarith only [Nat.floor_le ha0,hH]⟩
  have hc : 1 ≤ ⌊a+H⌋₊ := Nat.le_floor (by push_cast;linarith)
  have h2 : ⌊a+H⌋₊ - 1 ∈ S := by
    apply hi
    rw [Nat.cast_sub hc,Nat.cast_one]
    constructor
    · linarith only [Nat.lt_floor_add_one (a+H),hH]
    · linarith only [Nat.floor_le (show 0 ≤ a+H by linarith)]
  have hs : S.Nonempty := ⟨_,h1⟩
  let d := S.min' hs
  let m := S.max' hs
  have hd : d ∈ S := min'_mem S hs
  have hm : m ∈ S := max'_mem S hs
  have hdm : d ≤ m := min'_le _ _ hm
  have hd1 := (ho d hd).1
  have hm2 := (ho m hm).2
  have hd2 : (d:ℝ) ≤ a+1 := by
    have hw : d ≤ ⌊a⌋₊ + 1 := min'_le _ _ h1
    exact (Nat.cast_le.mpr hw).trans (by push_cast;linarith only [Nat.floor_le ha0])
  have hm1 : a+H-2 ≤ (m:ℝ) := by
    have hw : ⌊a+H⌋₊ - 1 ≤ m := le_max' _ _ h2
    apply le_trans _ (Nat.cast_le.mpr hw)
    rw [Nat.cast_sub hc,Nat.cast_one]
    linarith only [Nat.lt_floor_add_one (a+H)]
  refine ⟨d,m+1-d,?_,hd1,?_,?_,?_⟩
  · rw [Nat.add_sub_of_le (by omega : d ≤ m+1)]
    ext n
    rw [mem_Ico]
    constructor
    · intro hn
      exact ⟨min'_le _ _ hn,Nat.lt_succ_of_le (le_max' _ _ hn)⟩
    · rintro ⟨hn,hn'⟩
      rcases hn.eq_or_lt with he|he
      · exact he ▸ hd
      rcases (Nat.le_of_lt_succ hn').eq_or_lt with hf|hf
      · exact hf.symm ▸ hm
      exact hi n ⟨hd1.trans_lt (Nat.cast_lt.mpr he),(Nat.cast_lt.mpr hf).trans_le hm2⟩
  · rw [Nat.add_sub_of_le (by omega : d ≤ m+1)]
    push_cast
    linarith
  · rw [Nat.cast_sub (by omega : d ≤ m+1)]
    push_cast
    linarith
  · rw [Nat.cast_sub (by omega : d ≤ m+1)]
    push_cast
    linarith

lemma polylog_small {K D : ℝ} :
    ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ 1 ≤ Real.log X ∧
      4 ≤ X/(Real.log X)^D ∧ (Real.log X)^K * 4 ≤ X := by
  obtain ⟨A,_,ha⟩ := exp_rpow_beats_poly (C:=4) (α:=D) (c:=1) (β:=1)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B,_,hb⟩ := exp_rpow_beats_poly (C:=4) (α:=K) (c:=1) (β:=1)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop A,
    Real.tendsto_log_atTop.eventually_ge_atTop B,Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hx h1 h2 hl
  refine ⟨hx,hl,?_,?_⟩
  · rw [le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) _)]
    simpa only [one_mul,Real.rpow_one,Real.exp_log (zero_lt_one.trans_le hx)] using ha _ h1
  · rw [mul_comm]
    simpa only [one_mul,Real.rpow_one,Real.exp_log (zero_lt_one.trans_le hx)] using hb _ h2

end Ogp
end
