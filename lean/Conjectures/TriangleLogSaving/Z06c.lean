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

namespace TriangleZ06c

private lemma tent (a b x : ℝ) (ha : 0 < a) (hb : b ≤ 16384 * a) (hx : 0 < x) (K : ℕ) :
    (∑ i ∈ range K, min (1 : ℝ) (min (√((x / 2 ^ i) / a)) (b / (x / 2 ^ i)))) ≤ 25 := by
  let y := fun i : ℕ => x / 2 ^ i
  let P := fun i => min 1 (√(y i / a))
  let Q := fun i => min 1 (8192 * a / y i)
  have yp (i : ℕ) : 0 < y i := by dsimp [y]; positivity
  have point (i : ℕ) :
      min (1 : ℝ) (min (√(y i / a)) (b / y i)) ≤
        23 / 20 * (P i - P (20 + i)) + 2 * (Q (i + 1) - Q i) := by
    have h := yp i
    have next : y (i + 1) = y i / 2 := by dsimp [y]; rw [pow_succ, div_div]
    have shift : y (20 + i) = y i / 1048576 := by
      dsimp [y]
      rw [pow_add, div_div, mul_comm ((2 : ℝ) ^ i)]
      norm_num
    have qeq : Q (i + 1) = min 1 (16384 * a / y i) := by
      dsimp only [Q]
      rw [next, div_div_eq_mul_div]
      ring_nf
    have qle : Q i ≤ Q (i + 1) := by
      rw [qeq]
      exact min_le_min_left _ (div_le_div_of_nonneg_right (by linarith) h.le)
    by_cases hy : y i ≤ 16384 * a
    · have ratio : P (20 + i) ≤ P i / 8 := by
        apply le_trans (min_le_right _ _)
        rw [shift, Real.sqrt_le_iff]
        constructor
        · dsimp only [P]; positivity
        by_cases u : y i ≤ a
        · have v : √(y i / a) ≤ 1 := by
            rw [Real.sqrt_le_iff, one_pow]
            exact ⟨zero_le_one, (div_le_one ha).mpr u⟩
          dsimp only [P]
          rw [min_eq_right v, div_pow, Real.sq_sqrt (by positivity)]
          field_simp
          linarith
        · have v : 1 ≤ √(y i / a) :=
            Real.le_sqrt_of_sq_le (by rw [one_pow]; exact (one_le_div ha).mpr (le_of_not_ge u))
          dsimp only [P]
          rw [min_eq_left v]
          field_simp
          linarith
      have pn : 0 ≤ P i := by dsimp [P]; positivity
      have ple : min (1 : ℝ) (min (√(y i / a)) (b / y i)) ≤ P i :=
        min_le_min_left _ (min_le_left _ _)
      linarith only [ple, ratio, pn, qle]
    · have pq : P (20 + i) ≤ P i := by
        apply min_le_min_left
        apply Real.sqrt_le_sqrt
        rw [shift]
        exact div_le_div_of_nonneg_right (by linarith) ha.le
      have hy' : 16384 * a / y i ≤ 1 := (div_le_one h).mpr (le_of_not_ge hy)
      have q1 : Q (i + 1) = 16384 * a / y i := qeq.trans (min_eq_right hy')
      have q0 : Q i = 8192 * a / y i :=
        min_eq_right ((div_le_one h).mpr (by linarith))
      rw [q1, q0]
      refine (min_le_of_right_le (min_le_of_right_le
        (div_le_div_of_nonneg_right hb h.le))).trans ?_
      linarith only [pq, show 16384 * a / y i = 2 * (8192 * a / y i) by ring]
  have ps : ∑ i ∈ range K, (P i - P (20 + i)) ≤ 20 := by
    have h := sum_range_add P K 20
    rw [add_comm K 20, sum_range_add P 20 K] at h
    have a1 : ∑ i ∈ range 20, P i ≤ 20 := by
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) (fun i _ => min_le_left _ _)).trans ?_
      norm_num
    have a2 : 0 ≤ ∑ i ∈ range 20, P (K + i) := by
      apply sum_nonneg
      intro i _
      dsimp only [P]
      positivity
    rw [sum_sub_distrib]
    linarith only [h, a1, a2]
  have qs : Q K - Q 0 ≤ 1 := by
    have q0 : 0 ≤ Q 0 := by dsimp [Q, y]; positivity
    linarith only [q0, show Q K ≤ 1 from min_le_left _ _]
  refine (sum_le_sum (s := range K) (fun i _ => point i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub Q]
  linarith only [ps, qs]

private lemma square_sum (M : ℕ) : ∑ m ∈ Ico 2 M, 1 / (m : ℝ) ^ 2 ≤ 1 := by
  by_cases hM : 2 ≤ M
  · let f := fun m : ℕ => -(1 / ((m : ℝ) - 1))
    have step (m : ℕ) (hm : m ∈ Ico 2 M) :
        1 / (m : ℝ) ^ 2 ≤ f (m + 1) - f m := by
      have h : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp hm).1
      have h0 : 0 < (m : ℝ) := by linarith
      have h1 : 0 < (m : ℝ) - 1 := by linarith
      dsimp only [f]
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      linarith
    refine (sum_le_sum step).trans ?_
    rw [sum_Ico_sub f hM]
    have h : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have h0 : 0 < (M : ℝ) - 1 := by linarith
    have hf : f M ≤ 0 := neg_nonpos.mpr (by positivity)
    linarith [show f 2 = -1 by norm_num [f]]
  · rw [Ico_eq_empty_of_le (le_of_not_ge hM), sum_empty]
    norm_num

private lemma half_sum (s : Finset ℕ) : (∑ i ∈ s, (1 / 2 : ℝ) ^ i) ≤ 2 := by
  have H := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine (H.summable.sum_le_tsum s (fun i _ => by positivity)).trans ?_
  rw [H.tsum_eq]
  norm_num

end TriangleZ06c

open TriangleZ06c

theorem Conjectures.TriangleLogSaving.Z06c : (∀ (N : ℝ) (K M R Kshell : ℕ) (TmLo TmHi : ℕ → ℝ),
  2 ≤ N →
  (∀ m : ℕ, 2 ≤ m → m < M → 0 < TmLo m ∧ TmLo m ≤ TmHi m ∧ TmHi m ≤ 16384 * TmLo m) →
  let beta : ℕ → ℝ → ℝ := fun m T0 =>
    min (1 : ℝ) (min (Real.sqrt (T0 / TmLo m)) (TmHi m / T0))
  let Xr : ℕ → ℝ := fun r => N / (2 : ℝ) ^ r
  (∑ m ∈ Finset.Ico 2 M,
    ∑ r ∈ (Finset.range R).filter (fun r : ℕ => (2 : ℝ) ^ r ≤ N),
      Xr r * (Real.log (2 * Xr r) / (m : ℝ)) ^ 2 *
        ∑ k ∈ Finset.range Kshell,
          (2 : ℝ) ^ (-(k : ℤ) + 1) *
            ∑ i ∈ Finset.range K,
              beta m ((2 : ℝ) ^ ((k : ℤ) + 1 - (i : ℤ)) * Xr r))
    ≤ 200 * N * (Real.log (2 * N)) ^ 2) := by
  intro N K M R Kshell TmLo TmHi hN hT beta Xr
  have hn : 0 < N := by linarith
  let S := (range R).filter (fun r : ℕ => (2 : ℝ) ^ r ≤ N)
  have xp (r : ℕ) : 0 < Xr r := by dsimp [Xr]; positivity
  have sx : ∑ r ∈ S, Xr r ≤ 2 * N := by
    have e (i : ℕ) : Xr i = (1 / 2 : ℝ) ^ i * N := by
      rw [div_pow, one_pow]
      dsimp only [Xr]
      ring
    simp_rw [e]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (half_sum S) hn.le
  have shell (m : ℕ) (hm : m ∈ Ico 2 M) (r : ℕ) :
      (∑ k ∈ range Kshell, (2 : ℝ) ^ (-(k : ℤ) + 1) *
        ∑ i ∈ range K, beta m ((2 : ℝ) ^ ((k : ℤ) + 1 - (i : ℤ)) * Xr r)) ≤ 100 := by
    obtain ⟨ha, _, hb⟩ := hT m (mem_Ico.mp hm).1 (mem_Ico.mp hm).2
    calc
      _ ≤ ∑ k ∈ range Kshell, (1 / 2 : ℝ) ^ k * 50 := by
        apply sum_le_sum
        intro k _
        have p := xp r
        have bound := tent _ _ ((2 : ℝ) ^ ((k : ℤ) + 1) * Xr r) ha hb (by positivity) K
        have eq (i : ℕ) : (2 : ℝ) ^ ((k : ℤ) + 1 - (i : ℤ)) * Xr r =
            ((2 : ℝ) ^ ((k : ℤ) + 1) * Xr r) / (2 : ℝ) ^ i := by
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_mul_eq_mul_div]
        simp_rw [eq]
        refine (mul_le_mul_of_nonneg_left bound
          (by positivity : 0 ≤ (2 : ℝ) ^ (-(k : ℤ) + 1))).trans ?_
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg,
          zpow_natCast, div_pow, one_pow]
        exact le_of_eq (by ring)
      _ ≤ 100 := by
        rw [← sum_mul]
        linarith only [half_sum (range Kshell)]
  calc
    _ ≤ ∑ m ∈ Ico 2 M, (1 / (m : ℝ) ^ 2) * (200 * N * log (2 * N) ^ 2) := by
      apply sum_le_sum
      intro m hm
      calc
        _ ≤ ∑ r ∈ S, Xr r * ((log (2 * N) / (m : ℝ)) ^ 2 * 100) := by
          apply sum_le_sum
          intro r hr
          have hx := xp r
          have lo : 1 ≤ Xr r :=
            (one_le_div (by positivity : 0 < (2 : ℝ) ^ r)).mpr (mem_filter.mp hr).2
          have hi : Xr r ≤ N :=
            div_le_self hn.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          have l0 := Real.log_nonneg (show 1 ≤ 2 * Xr r by linarith)
          have l1 := Real.log_le_log (by positivity : 0 < 2 * Xr r)
            (show 2 * Xr r ≤ 2 * N by linarith)
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hx.le
          refine (mul_le_mul_of_nonneg_left (shell m hm r) (sq_nonneg _)).trans ?_
          gcongr
        _ ≤ _ := by
          rw [← sum_mul]
          refine (mul_le_mul_of_nonneg_right sx (by positivity :
            0 ≤ (log (2 * N) / (m : ℝ)) ^ 2 * 100)).trans ?_
          exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) (square_sum M)
