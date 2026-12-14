import Mathlib
import Conjectures.Goldbach.Stadlmann2023SmoothModuli21over40AndMeanSquareGaps.Moments

open Finset

namespace StadlmannGaps

lemma total_windows (hGRH : SingleN2sSelberg.GRHProp) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ range N, weight n ≤ D * N * scale N ^ 3 := by
  obtain ⟨D, hD, block⟩ := blocks hGRH
  have hd : 0 < D := by linarith
  refine ⟨D, hd, fun N => ?_⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN
    have hs := scale_one hN
    by_cases hsmall : N < 2000
    · have hweight (n) (hn : n ∈ range N) : weight n ≤ D := by
        have hn' := mem_range.mp hn
        have hb (h) (_ : h ∈ Icc 1 (n / 200)) : blank n h ≤ 1 := by
          unfold blank
          split <;> norm_num
        refine (add_le_add (le_refl (1 : ℝ)) (sum_le_sum hb)).trans ?_
        rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
        have : ((n / 200 + 1 - 1 : ℕ) : ℝ) ≤ 10 := by
          exact_mod_cast (show n / 200 + 1 - 1 ≤ 10 by omega)
        linarith
      refine (sum_le_sum hweight).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul, mul_comm (N : ℝ)]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs)
    let X := N / 2
    have hx : 1000 ≤ X := by unfold X; omega
    have hxn : X < N := by unfold X; omega
    have hsub : Ico X N ⊆ Icc X (2 * X) := by
      intro n hn
      have := mem_Ico.mp hn
      apply mem_Icc.mpr
      unfold X at *
      omega
    rw [← sum_range_add_sum_Ico weight hxn.le]
    refine (add_le_add (ih X hxn (by omega)) ((sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => weight_nonneg n)).trans (block X hx))).trans ?_
    have hsc : scale X ≤ scale N := by
      have hp : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
      unfold scale
      gcongr
    have hpos : 0 ≤ scale X := zero_le_one.trans (scale_one (by omega))
    rw [← add_mul, ← mul_add]
    have : (X : ℝ) + X ≤ N := by exact_mod_cast (show X + X ≤ N by unfold X; omega)
    gcongr

lemma count_lower {x : ℝ} (hx : 2 ≤ x) :
    x ≤ 14 * (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have hl : 1 / 2 ≤ Real.log x := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  have hf := Nat.lt_floor_add_one x
  by_cases hn : 7 ≤ ⌊x⌋₊
  · have hlower := (Chebyshev.psi_ge_of_seven_le hn).trans
      (Chebyshev.psi_le_primeCounting_mul_log ⌊x⌋₊)
    have hp : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
    have hlog := Real.log_le_log hp (Nat.floor_le hx0.le)
    have hlo := hlower.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    have hn' : (7 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
    nlinarith [Real.log_two_gt_d9]
  · have hpi : (1 : ℝ) ≤ Nat.primeCounting ⌊x⌋₊ := by
      exact_mod_cast (show 1 ≤ Nat.primeCounting ⌊x⌋₊ from
        le_trans (by decide : 1 ≤ Nat.primeCounting 2) (Nat.monotone_primeCounting hx2))
    have hn' : (⌊x⌋₊ : ℝ) ≤ 6 := by exact_mod_cast (show ⌊x⌋₊ ≤ 6 by omega)
    nlinarith

lemma scale_bound {x : ℝ} (hx : 2 ≤ x) : scale (2 * ⌊x⌋₊) ≤ 6 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlo : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hp : (0 : ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr (by linarith))
  unfold scale
  push_cast
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 3 using 1 <;> norm_num
  calc
    _ ≤ 1 + Real.log (8 * x) := by
      apply add_le_add le_rfl
      exact Real.log_le_log (by positivity) (by linarith [Nat.floor_le hx0.le])
    _ ≤ _ := by rw [Real.log_mul (by norm_num) hx0.ne', h8]; linarith [Real.log_two_gt_d9]

lemma four_logs {x ε : ℝ} (hx : 2 ≤ x) (he : 0 < ε) :
    Real.log x ^ 4 ≤ 20 ^ 4 * x ^ (23 / 100 + ε) := by
  have hx0 : 0 ≤ x := by linarith
  have hlog := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 20)
  have hlog0 := Real.log_nonneg (show 1 ≤ x by linarith)
  calc
    _ ≤ (x ^ ((1 : ℝ) / 20) / (1 / 20)) ^ 4 := by gcongr
    _ = 20 ^ 4 * x ^ ((1 : ℝ) / 20 * (4 : ℕ)) := by
      rw [Real.rpow_mul_natCast hx0]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      norm_num
      linarith

theorem gaps (hGRH : SingleN2sSelberg.GRHProp) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,
        ∑ q ∈ nextPrimes ⌊x⌋₊ p, ((q - p : ℕ) : ℝ) ^ 2 ≤
      C * (((Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ) * x ^ (23 / 100 + ε) := by
  obtain ⟨D, hD, bound⟩ := total_windows hGRH
  refine ⟨4000 * D * 2 * 14 * 6 ^ 3 * 20 ^ 4, by positivity, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hN : 1 ≤ 2 * ⌊x⌋₊ := by have := Nat.floor_pos.mpr (show 1 ≤ x by linarith); omega
  have hs := scale_bound hx
  have hs0 : 0 ≤ scale (2 * ⌊x⌋₊) := zero_le_one.trans (scale_one hN)
  have hl := Real.log_nonneg (show 1 ≤ x by linarith)
  have hsize : ((2 * ⌊x⌋₊ : ℕ) : ℝ) ≤ 2 * (14 * (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x) := by
    push_cast
    linarith [Nat.floor_le hx0, count_lower hx]
  rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
  refine (gaps_le_windows _).trans ((mul_le_mul_of_nonneg_left (bound _ hN)
    (by norm_num : (0 : ℝ) ≤ 4000)).trans ?_)
  calc
    _ ≤ 4000 * (D * (2 * (14 * (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x)) *
          (6 * Real.log x) ^ 3) := by gcongr
    _ = 4000 * D * 2 * 14 * 6 ^ 3 * (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x ^ 4 := by ring
    _ ≤ 4000 * D * 2 * 14 * 6 ^ 3 * (Nat.primeCounting ⌊x⌋₊ : ℝ) *
        (20 ^ 4 * x ^ (23 / 100 + ε)) := mul_le_mul_of_nonneg_left (four_logs hx he) (by positivity)
    _ = _ := by ring

end StadlmannGaps
