import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace D03bAux

private lemma sum_inv_two_pow_le (R : ℕ) :
    ∑ r ∈ Finset.range R, ((1 : ℝ) / 2) ^ r ≤ 2 := by
  have heq : ∑ r ∈ Finset.range R, ((1 : ℝ) / 2) ^ r = 2 - 2 * ((1 : ℝ) / 2) ^ R := by
    induction R with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [heq]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ R := by positivity
  linarith

private lemma sum_inv_Icc_le_log (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc a b, (1 : ℝ) / (m : ℝ) ≤
      Real.log (b : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hka : k < a
    · have heq : k + 1 = a := by omega
      rw [heq, Finset.Icc_self, Finset.sum_singleton]
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
      have h1 : Real.log (((a - 1 : ℕ) : ℝ) / (a : ℝ)) ≤ ((a - 1 : ℕ) : ℝ) / (a : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos ha1_pos ha_pos)
      rw [Real.log_div ha1_pos.ne' ha_pos.ne'] at h1
      have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := Nat.cast_sub (by omega)
      have h2 : ((a - 1 : ℕ) : ℝ) / (a : ℝ) - 1 = -((1 : ℝ) / (a : ℝ)) := by
        rw [hcast]; field_simp [ha_pos.ne']; ring
      linarith
    · push Not at hka
      have hih := ih hka
      have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc a k := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith

end D03bAux

theorem Conjectures.TriangleLogSaving.D03b : (∀ (φ : ℝ → ℝ) (Sabs : ℕ → ℝ) (Savg : ℝ → ℝ) (Y C1 C2 : ℝ),
  2 ≤ Y → 0 ≤ C1 → 0 ≤ C2 →
  (∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1) →
  (∀ x : ℝ, x < 1 ∨ 2 < x → φ x = 0) →
  (∀ N : ℕ, 0 ≤ Sabs N) →
  (∀ x : ℝ, 0 ≤ Savg x) →
  (∀ N : ℕ, 2 ≤ N →
    Sabs N ≤ C1 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
      C1 * ∑ r ∈ Finset.range (⌊Real.logb 2 (N : ℝ)⌋₊ + 1),
        ((N : ℝ) / (2 : ℝ) ^ r) *
          (Savg ((N : ℝ) / (2 : ℝ) ^ r) + Savg (2 * (N : ℝ) / (2 : ℝ) ^ r))) →
  (∀ c : ℝ, 0 < c → c ≤ 2 →
    (∑' n : ℕ,
      φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
        Savg (c * ((n + 1 : ℕ) : ℝ)) /
        (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2))
      ≤ C2 * Real.log Y) →
  (∑' n : ℕ,
    φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
      Sabs (n + 1) /
      (((n + 1 : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2))
    ≤ (4 * C1 + 4 * C1 * C2) * Real.log Y) := by
  intro φ Sabs Savg Y C1 C2 hY hC1 hC2 hφ01 hφ0 hSabs_nn hSavg_nn hSabs hSavg
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  let S : Finset ℕ := (Finset.range (⌈Y ^ 2⌉₊ + 1)).filter
    (fun n => Y ≤ ((n + 1 : ℕ) : ℝ) ∧ ((n + 1 : ℕ) : ℝ) ≤ Y ^ 2)
  have hφ_zero_out : ∀ n : ℕ, n ∉ S → φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) = 0 := by
    intro n hn
    apply hφ0
    by_cases hlt : ((n + 1 : ℕ) : ℝ) < Y
    · left
      rw [div_lt_one hlogY_pos]
      exact Real.log_lt_log (by positivity) hlt
    · push Not at hlt
      right
      have hgt : Y ^ 2 < ((n + 1 : ℕ) : ℝ) := by
        by_contra hle
        push Not at hle
        apply hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hlt, hle⟩
        have hceil : ((n + 1 : ℕ) : ℝ) ≤ (⌈Y ^ 2⌉₊ : ℝ) := le_trans hle (Nat.le_ceil _)
        have hnat : n + 1 ≤ ⌈Y ^ 2⌉₊ := by exact_mod_cast hceil
        omega
      rw [lt_div_iff₀ hlogY_pos]
      have hlog := Real.log_lt_log (by positivity : 0 < Y ^ 2) hgt
      rw [Real.log_pow] at hlog
      have h2 : ((2 : ℕ) : ℝ) * Real.log Y = 2 * Real.log Y := by norm_num
      linarith
  -- Rewrite LHS tsum as a finite sum over S
  have hLHS_fin : (∑' n : ℕ,
      φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) * Sabs (n + 1) /
        (((n + 1 : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2)) =
      ∑ n ∈ S, φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) * Sabs (n + 1) /
        (((n + 1 : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) :=
    tsum_eq_sum fun n hn => by rw [hφ_zero_out n hn, zero_mul, zero_div]
  rw [hLHS_fin]
  let R : ℕ := ⌊Real.logb 2 (Y ^ 2)⌋₊ + 1
  -- Pointwise upper bound on S
  have hpt : ∀ n ∈ S,
      φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) * Sabs (n + 1) /
        (((n + 1 : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
      C1 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) +
      C1 * ∑ r ∈ Finset.range R, ((1 : ℝ) / 2) ^ r *
        (φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
          Savg ((1 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) +
         φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
          Savg ((2 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2)) := by
    intro n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨hnY, hnY2⟩
    have hn2_R : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith
    have hn2 : 2 ≤ n + 1 := by exact_mod_cast hn2_R
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlogn_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by positivity
    have hR_ge : ⌊Real.logb 2 ((n + 1 : ℕ) : ℝ)⌋₊ + 1 ≤ R := by
      dsimp only [R]
      have hlb : Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ Real.logb 2 (Y ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) hn_pos hnY2
      exact Nat.add_le_add_right (Nat.floor_mono hlb) 1
    have hsum_enlarge :
        ∑ r ∈ Finset.range (⌊Real.logb 2 ((n + 1 : ℕ) : ℝ)⌋₊ + 1),
          (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r) *
            (Savg (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r) + Savg (2 * ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r)) ≤
        ∑ r ∈ Finset.range R,
          (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r) *
            (Savg (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r) + Savg (2 * ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR_ge)
      intro r _ _
      exact mul_nonneg (by positivity) (add_nonneg (hSavg_nn _) (hSavg_nn _))
    have hSabs_n := le_trans (hSabs (n + 1) hn2)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_enlarge hC1))
    have hmul_φ := mul_le_mul_of_nonneg_left hSabs_n (hφ01 (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y)).1
    have hdiv := div_le_div_of_nonneg_right hmul_φ hden_pos.le
    have hterm1 : φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
          (C1 * ((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) /
          (((n + 1 : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
        C1 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      have hsimp : φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            (C1 * ((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) /
            (((n + 1 : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) =
          φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) * (C1 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
        field_simp [hn_pos.ne', hlogn_pos.ne']
      rw [hsimp]
      have hle1 : φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) ≤ 1 := (hφ01 _).2
      have hnn : 0 ≤ C1 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by positivity
      nlinarith
    have hterm2 : φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
          (C1 * ∑ r ∈ Finset.range R,
            (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r) *
              (Savg (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r) + Savg (2 * ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r))) /
          (((n + 1 : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) =
        C1 * ∑ r ∈ Finset.range R, ((1 : ℝ) / 2) ^ r *
          (φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            Savg ((1 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) +
           φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            Savg ((2 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2)) := by
      rw [← mul_assoc, mul_comm (φ _) C1, mul_assoc, mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have harg1 : ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r = (1 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ) := by ring
      have harg2 : 2 * ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r = (2 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ) := by ring
      rw [harg1, harg2, one_div_pow]
      have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
      field_simp [hn_pos.ne', hlogn_pos.ne', h2r]
    rw [mul_add, add_div] at hdiv
    linarith
  have hsum_all := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  -- Bound Part A: ∑ n ∈ S, 1 / (n + 1) ≤ 4 * log Y
  have hPartA : ∑ n ∈ S, ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ 4 * Real.log Y := by
    let a : ℕ := ⌈Y⌉₊
    let b : ℕ := ⌊Y ^ 2⌋₊
    have ha2 : 2 ≤ a := by
      dsimp only [a]
      have h1 : (2 : ℝ) ≤ (⌈Y⌉₊ : ℝ) := le_trans hY (Nat.le_ceil Y)
      exact_mod_cast h1
    by_cases hab : a ≤ b
    · have hbij : ∑ n ∈ S, ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
          ∑ m ∈ S.image (fun n : ℕ => n + 1), (1 : ℝ) / (m : ℝ) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy; dsimp only at hxy; omega
      have hsub : S.image (fun n : ℕ => n + 1) ⊆ Finset.Icc a b := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hnS, rfl⟩
        rcases (Finset.mem_filter.mp hnS).2 with ⟨hnY, hnY2⟩
        exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hnY, Nat.le_floor hnY2⟩
      rw [hbij]
      have hle_Icc : ∑ m ∈ S.image (fun n : ℕ => n + 1), (1 : ℝ) / (m : ℝ) ≤
          ∑ m ∈ Finset.Icc a b, (1 : ℝ) / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
      have hlog_bd := D03bAux.sum_inv_Icc_le_log a b ha2 hab
      have hb_le : (b : ℝ) ≤ Y ^ 2 := Nat.floor_le (by positivity)
      have ha1_ge : Y / 2 ≤ ((a - 1 : ℕ) : ℝ) := by
        have hY_le_a : Y ≤ (a : ℝ) := Nat.le_ceil Y
        have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := Nat.cast_sub (by omega)
        rw [hcast]; linarith
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hlog_b : Real.log (b : ℝ) ≤ 2 * Real.log Y := by
        have h1 : Real.log (b : ℝ) ≤ Real.log (Y ^ 2) := Real.log_le_log hb_pos hb_le
        rw [Real.log_pow] at h1; push_cast at h1; exact h1
      have hlog_a1 : Real.log Y - Real.log 2 ≤ Real.log ((a - 1 : ℕ) : ℝ) := by
        have h1 : Real.log (Y / 2) ≤ Real.log ((a - 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) ha1_ge
        rw [Real.log_div hY_pos.ne' (by norm_num)] at h1; exact h1
      have hlog2_le : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
      linarith
    · push Not at hab
      have hempty : S = ∅ := by
        ext n
        simp only [Finset.notMem_empty, iff_false]
        intro hn
        rcases (Finset.mem_filter.mp hn).2 with ⟨hnY, hnY2⟩
        have h1 : a ≤ n + 1 := Nat.ceil_le.mpr hnY
        have h2 : n + 1 ≤ b := Nat.le_floor hnY2
        omega
      rw [hempty, Finset.sum_empty]
      linarith
  -- Bound Part B: swap sum over n ∈ S and r ∈ range R, apply hSavg
  have hPartB : ∑ n ∈ S, ∑ r ∈ Finset.range R, ((1 : ℝ) / 2) ^ r *
      (φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
        Savg ((1 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
        (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) +
       φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
        Savg ((2 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
        (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2)) ≤
      4 * C2 * Real.log Y := by
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range R,
        (∑ n ∈ S, ((1 : ℝ) / 2) ^ r *
          (φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            Savg ((1 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) +
           φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            Savg ((2 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2))) ≤
        ((1 : ℝ) / 2) ^ r * (2 * C2 * Real.log Y) := by
      intro r _
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hc1_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ r := by positivity
      have hc1_le : 1 / (2 : ℝ) ^ r ≤ 2 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        rw [div_le_iff₀ (by positivity)]; linarith
      have hc2_pos : (0 : ℝ) < 2 / (2 : ℝ) ^ r := by positivity
      have hc2_le : 2 / (2 : ℝ) ^ r ≤ 2 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        rw [div_le_iff₀ (by positivity)]; linarith
      have hs1 : ∑ n ∈ S, φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            Savg ((1 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) ≤ C2 * Real.log Y := by
        have hfin : (∑' n : ℕ, φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            Savg ((1 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2)) =
            ∑ n ∈ S, φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            Savg ((1 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) :=
          tsum_eq_sum fun n hn => by rw [hφ_zero_out n hn, zero_mul, zero_div]
        rw [← hfin]
        exact hSavg (1 / (2 : ℝ) ^ r) hc1_pos hc1_le
      have hs2 : ∑ n ∈ S, φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            Savg ((2 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) ≤ C2 * Real.log Y := by
        have hfin : (∑' n : ℕ, φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            Savg ((2 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2)) =
            ∑ n ∈ S, φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            Savg ((2 / (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) :=
          tsum_eq_sum fun n hn => by rw [hφ_zero_out n hn, zero_mul, zero_div]
        rw [← hfin]
        exact hSavg (2 / (2 : ℝ) ^ r) hc2_pos hc2_le
      linarith
    have h1 := Finset.sum_le_sum hinner
    rw [← Finset.sum_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right (D03bAux.sum_inv_two_pow_le R)
      (by positivity : 0 ≤ 2 * C2 * Real.log Y)
    linarith
  have hmA := mul_le_mul_of_nonneg_left hPartA hC1
  have hmB := mul_le_mul_of_nonneg_left hPartB hC1
  linarith
