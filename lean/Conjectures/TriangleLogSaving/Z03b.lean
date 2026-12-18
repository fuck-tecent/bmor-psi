import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace Z03bAux

private lemma sum_two_pow_succ_le (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ m := by
  have heq : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ m - 1 := by
    induction m with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  linarith

end Z03bAux

theorem Conjectures.TriangleLogSaving.Z03b : (∃ C : ℝ, 0 < C ∧
  ∀ (N h U C1 : ℝ) (M : ℕ) (J : ℝ → ℝ),
    16 ≤ N → 1 ≤ U → U ≤ h → h ≤ N / 2 → 0 ≤ C1 →
    Real.rpow (Real.log (4 * N)) (2 / 3 : ℝ) + Real.log (Real.log N) <
      Real.log (2 * N / h) →
    (∀ m : ℕ, m < M →
      2 * U ≤ (2 : ℝ) ^ m → (2 : ℝ) ^ m ≤ 2 * N →
      (2 : ℝ) ^ m / U < Real.exp (Real.rpow (Real.log (2 * (2 : ℝ) ^ m)) (2 / 3 : ℝ)) →
      0 ≤ J ((2 : ℝ) ^ m) ∧
      J ((2 : ℝ) ^ m) ≤ C1 * U * (2 : ℝ) ^ m * (Real.log (2 * (2 : ℝ) ^ m / U)) ^ 2) →
    (∑ m ∈ (Finset.range M).filter
        (fun m : ℕ =>
          2 * U ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ 2 * N ∧
          (2 : ℝ) ^ m / U < Real.exp (Real.rpow (Real.log (2 * (2 : ℝ) ^ m)) (2 / 3 : ℝ))),
      J ((2 : ℝ) ^ m))
      ≤ C * C1 * U * N * Real.log N) := by
  refine ⟨16, by norm_num, ?_⟩
  intro N h U C1 M J hN hU hUh hhN hC1 hgap hJ
  have hN_pos : 0 < N := by linarith
  have hU_pos : 0 < U := by linarith
  have hh_pos : 0 < h := by linarith
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h1; linarith
  have hlog2_hi : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogN_ge2 : 2 ≤ Real.log N := by
    have h1 : Real.log ((2 : ℝ) ^ 4) ≤ Real.log N :=
      Real.log_le_log (by norm_num) (by norm_num; linarith)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlogN_pos : 0 < Real.log N := by linarith
  have hlog4N_le : Real.log (4 * N) ≤ 2 * Real.log N := by
    rw [Real.log_mul (by norm_num) hN_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith
  -- Exponentiate hgap to get h * exp((log(4N))^(2/3)) < 2 * N / log N
  have hexp_gap : h * Real.exp (Real.rpow (Real.log (4 * N)) (2 / 3 : ℝ)) < 2 * N / Real.log N := by
    have h1 := Real.exp_lt_exp.mpr hgap
    rw [Real.exp_add, Real.exp_log hlogN_pos, Real.exp_log (div_pos (by positivity) hh_pos)] at h1
    have hmul := mul_lt_mul_of_pos_left h1 hh_pos
    rw [mul_div_cancel₀ _ hh_pos.ne'] at hmul
    rw [lt_div_iff₀ hlogN_pos]
    linarith
  set S := (Finset.range M).filter
    (fun m : ℕ =>
      2 * U ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ 2 * N ∧
      (2 : ℝ) ^ m / U < Real.exp (Real.rpow (Real.log (2 * (2 : ℝ) ^ m)) (2 / 3 : ℝ)))
  by_cases hE : S = ∅
  · rw [hE, Finset.sum_empty]; positivity
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
    let mmax := S.max' hne
    have hmmax_mem : mmax ∈ S := Finset.max'_mem S hne
    have h2mmax_lt : (2 : ℝ) ^ mmax < 2 * N / Real.log N := by
      rcases (Finset.mem_filter.mp hmmax_mem).2 with ⟨hlo, hhi, hexp⟩
      have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) ^ mmax) :=
        Real.log_nonneg (by linarith)
      have hlog_le : Real.log (2 * (2 : ℝ) ^ mmax) ≤ Real.log (4 * N) :=
        Real.log_le_log (by positivity) (by linarith)
      have hrpow_le : Real.rpow (Real.log (2 * (2 : ℝ) ^ mmax)) (2 / 3 : ℝ) ≤
          Real.rpow (Real.log (4 * N)) (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hlog_nn hlog_le (by norm_num)
      have h1 : (2 : ℝ) ^ mmax / U < Real.exp (Real.rpow (Real.log (4 * N)) (2 / 3 : ℝ)) :=
        lt_of_lt_of_le hexp (Real.exp_le_exp.mpr hrpow_le)
      have h2 : (2 : ℝ) ^ mmax < U * Real.exp (Real.rpow (Real.log (4 * N)) (2 / 3 : ℝ)) :=
        (div_lt_iff₀ hU_pos).mp h1 |>.trans_eq (mul_comm _ _)
      have h3 : U * Real.exp (Real.rpow (Real.log (4 * N)) (2 / 3 : ℝ)) ≤
          h * Real.exp (Real.rpow (Real.log (4 * N)) (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hUh (Real.exp_pos _).le
      linarith
    have hterm : ∀ m ∈ S,
        J ((2 : ℝ) ^ m) ≤ (C1 * U * (4 * (Real.log N) ^ 2)) * (2 : ℝ) ^ m := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmr, hlo, hhi, hexp⟩
      have hJm := (hJ m (Finset.mem_range.mp hmr) hlo hhi hexp).2
      have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) ^ m / U) :=
        Real.log_nonneg ((one_le_div hU_pos).mpr (by linarith))
      have hlog_le : Real.log (2 * (2 : ℝ) ^ m / U) ≤ 2 * Real.log N := by
        have h1 : 2 * (2 : ℝ) ^ m / U ≤ 4 * N := by
          rw [div_le_iff₀ hU_pos]; nlinarith
        exact le_trans (Real.log_le_log (by positivity) h1) hlog4N_le
      have hsq : (Real.log (2 * (2 : ℝ) ^ m / U)) ^ 2 ≤ 4 * (Real.log N) ^ 2 := by
        nlinarith only [hlog_nn, hlog_le]
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ C1 * U * (2 : ℝ) ^ m)
      linarith
    have hsum1 : ∑ m ∈ S, J ((2 : ℝ) ^ m) ≤
        (C1 * U * (4 * (Real.log N) ^ 2)) * ∑ m ∈ S, (2 : ℝ) ^ m := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have hsub : S ⊆ Finset.range (mmax + 1) := fun m hm =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S m hm))
    have hsum2 : ∑ m ∈ S, (2 : ℝ) ^ m ≤ 4 * N / Real.log N := by
      have h1 : ∑ m ∈ S, (2 : ℝ) ^ m ≤ ∑ m ∈ Finset.range (mmax + 1), (2 : ℝ) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have h2 := Z03bAux.sum_two_pow_succ_le mmax
      have h2eq : 2 * (2 * N / Real.log N) = 4 * N / Real.log N := by ring
      have h3 : 2 * (2 : ℝ) ^ mmax ≤ 4 * N / Real.log N := by linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ C1 * U * (4 * (Real.log N) ^ 2))
    have hsimp : C1 * U * (4 * (Real.log N) ^ 2) * (4 * N / Real.log N) =
        16 * C1 * U * N * Real.log N := by
      field_simp [hlogN_pos.ne']; ring
    linarith
