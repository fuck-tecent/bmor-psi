import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset Real

theorem Conjectures.TriangleLogSaving.F03c : (∀ (N : ℕ) (θ : ℝ),
  3 ≤ N → 1 / (N : ℝ) ≤ θ → θ ≤ 1 / 8 →
  let K : ℕ := ⌊3 * Real.logb 2 (N : ℝ)⌋₊ + 1
  let blockSum : ℝ :=
    ∑ j ∈ (Finset.range K).filter
      (fun j : ℕ => 1 / (6 * θ) ≤ (2 : ℝ) ^ j),
      ((N : ℝ) / ((2 : ℝ) ^ j) ^ 2 + 1) * (θ + 1 / (N : ℝ) + 1 / (2 : ℝ) ^ j)
  blockSum ≤ 400 * ((N : ℝ) * θ ^ 3 + θ * Real.log (N : ℝ)) ∧
  ((K : ℝ) * blockSum ≤ 2500 * Real.log (N : ℝ) * ((N : ℝ) * θ ^ 3 + θ * Real.log (N : ℝ)))) := by
  intro N θ hN ht _ K blockSum
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by linarith
  have ht0 : 0 < θ := lt_of_lt_of_le (by positivity) ht
  have hl : 1 ≤ log N := (Real.le_log_iff_exp_le hn0).mpr (Real.exp_one_lt_three.le.trans hn)
  have hl0 : 0 < log N := by linarith
  have h2 : 3 / 5 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have h20 : 0 < log 2 := by linarith
  have hk : (K : ℝ) ≤ 6 * log N := by
    dsimp only [K, Real.logb]
    rw [Nat.cast_add, Nat.cast_one]
    have hf := Nat.floor_le (show 0 ≤ 3 * (log N / log 2) by positivity)
    have hd : log N / log 2 ≤ 5 / 3 * log N := by
      rw [div_le_iff₀ h20]
      nlinarith
    linarith
  let s := (range K).filter (fun j : ℕ => 1 / (6 * θ) ≤ (2 : ℝ) ^ j)
  have inv (j : ℕ) (hj : j ∈ s) : 1 / (2 : ℝ) ^ j ≤ 6 * θ := by
    rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ j), mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 6 * θ)).mp (mem_filter.mp hj).2
  have geo : ∑ j ∈ s, 1 / ((2 : ℝ) ^ j) ^ 2 ≤ 48 * θ ^ 2 := by
    rcases s.eq_empty_or_nonempty with he | he
    · rw [he, sum_empty]; positivity
    let m := s.min' he
    have hm : 1 / (2 : ℝ) ^ m ≤ 6 * θ := inv m (s.min'_mem he)
    have inj : Set.InjOn (fun j : ℕ => j - m) ↑s := by
      intro i hi j hj eq
      have hu : m ≤ i := s.min'_le i hi
      have hv : m ≤ j := s.min'_le j hj
      dsimp at eq
      omega
    have sum : ∑ j ∈ s, (1 / 4 : ℝ) ^ (j - m) ≤ 4 / 3 := by
      rw [← sum_image (f := fun i => (1 / 4 : ℝ) ^ i) inj]
      have g := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      refine (g.summable.sum_le_tsum _ (fun i _ => by positivity)).trans ?_
      rw [g.tsum_eq]
      norm_num
    calc
      _ = (1 / (2 : ℝ) ^ m) ^ 2 * ∑ j ∈ s, (1 / 4 : ℝ) ^ (j - m) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        have e : (2 : ℝ) ^ j = 2 ^ m * 2 ^ (j - m) := by
          rw [← pow_add, Nat.add_sub_of_le (show m ≤ j from s.min'_le j hj)]
        rw [e, div_pow, one_pow, mul_pow, div_pow, one_pow, ← pow_mul (2 : ℝ) (j - m) 2,
          mul_comm (j - m) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
        ring
      _ ≤ (6 * θ) ^ 2 * (4 / 3) := by gcongr
      _ = _ := by ring
  have card : (s.card : ℝ) ≤ 6 * log N := by
    have h : s.card ≤ K := (card_filter_le _ _).trans (card_range K).le
    exact le_trans (by exact_mod_cast h : (s.card : ℝ) ≤ K) hk
  have main : blockSum ≤ 400 * ((N : ℝ) * θ ^ 3 + θ * log N) := by
    calc
      _ ≤ ∑ j ∈ s, ((N : ℝ) * (1 / ((2 : ℝ) ^ j) ^ 2) + 1) * (8 * θ) := by
        apply sum_le_sum
        intro j hj
        rw [mul_one_div]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [inv j hj]
      _ = ((N : ℝ) * (∑ j ∈ s, 1 / ((2 : ℝ) ^ j) ^ 2) + s.card) * (8 * θ) := by
        rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((N : ℝ) * (48 * θ ^ 2) + 6 * log N) * (8 * θ) := by gcongr
      _ ≤ _ := by
        linarith only [show 0 ≤ (N : ℝ) * θ ^ 3 by positivity, show 0 ≤ θ * log N by positivity]
  refine ⟨main, ?_⟩
  calc
    _ ≤ (K : ℝ) * (400 * ((N : ℝ) * θ ^ 3 + θ * log N)) :=
      mul_le_mul_of_nonneg_left main (by positivity)
    _ ≤ (6 * log N) * (400 * ((N : ℝ) * θ ^ 3 + θ * log N)) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc, mul_right_comm (6 : ℝ)]
      gcongr
      norm_num
