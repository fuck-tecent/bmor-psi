import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem Conjectures.TriangleLogSaving.D02b : (∀ (X : ℝ) (m : ℤ) (I J : ℕ), 0 < X →
 let P := fun i j : ℕ => X / (2 : ℝ)^(m+1) < (2 : ℝ)^((i : ℤ) - j - 1) ∧
   (2 : ℝ)^((i : ℤ) - j - 1) ≤ X / (2 : ℝ)^m
 (∀ i r j : ℕ, P i j → P r j → i = r) ∧
 (∑ j ∈ Finset.range J, ∑ _i ∈ (Finset.range I).filter (fun i => P i j), 2 / (2 : ℝ)^j) ≤ 4) := by
  intro X m I J _ P
  have hle (i r j : ℕ) (hi : P i j) (hr : P r j) : r ≤ i := by
    by_contra! h
    have hx := hi.1
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, div_mul_eq_div_div] at hx
    have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (i : ℤ) - j - 1 + 1 ≤ (r : ℤ) - j - 1 by omega)
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hpow
    exact (not_lt_of_ge (hpow.trans hr.2)) ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hx)
  have uniq (i r j : ℕ) (hi : P i j) (hr : P r j) : i = r :=
    le_antisymm (hle r i j hr hi) (hle i r j hi hr)
  refine ⟨uniq, ?_⟩
  have geom (n : ℕ) : (∑ j ∈ Finset.range n, 2 / (2 : ℝ)^j) = 4 - 4 / 2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      linarith
  refine le_trans (b := ∑ j ∈ Finset.range J, 2 / (2 : ℝ)^j) ?_ ?_
  · apply Finset.sum_le_sum
    intro j _
    have hc : ((Finset.range I).filter (fun i => P i j)).card ≤ 1 :=
      Finset.card_le_one_iff.mpr (fun {i r} hi hr =>
        uniq i r j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hr).2)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc)
  · rw [geom]
    exact sub_le_self _ (by positivity)
