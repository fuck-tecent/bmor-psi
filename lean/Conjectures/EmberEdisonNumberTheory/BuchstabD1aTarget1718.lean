import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching (Apache-2.0).
Upstream https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9/1+a/OnePlusA/Certificates/Soundness.lean
Source OnePlusA.Certificates.Soundness (bd6b2eeb802459cd7be6f2c1a357faed43134ae9).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabD1aTarget1718 :
    (let d12 : ℚ := (2265176 / 1000000 : ℚ)
      let k_hi : ℚ := (6812694 / 1000000 : ℚ)
      let a : ℚ := (1718 / 1000 : ℚ)
      let eps : ℚ := (1 / 100000 : ℚ)
      let log_hi : ℚ := (165663409 / 500000000 : ℚ)
      let margin : ℚ := (7917 / 1000000 : ℚ)
      let astar_hi : ℚ := (1717134 / 1000000 : ℚ)
      let tau : ℚ := (a - 1) / a - eps
      let expPoly12 : ℚ → ℚ := fun x => ∑ k ∈ Finset.range 13, x ^ k / ((k.factorial : ℕ) : ℚ)
      (0 : ℚ) < k_hi ∧
      (3 / 2 : ℚ) < a ∧
      a < 2 ∧
      0 < eps ∧
      eps < 1 / 10 ∧
      eps < (a - 1) / (3 * a) ∧
      (1 / 3 : ℚ) < tau ∧
      tau < 1 / 2 ∧
      0 ≤ log_hi ∧
      (1 - tau) / tau ≤ expPoly12 log_hi ∧
      0 < margin ∧
      margin + (k_hi + 9 * eps) * log_hi < d12 ∧
      0 ≤ d12 / k_hi ∧
      1 < astar_hi ∧
      1 / (astar_hi - 1) ≤ expPoly12 (d12 / k_hi) ∧
      ((margin : ℝ) < (d12 : ℝ) - ((k_hi : ℝ) + 9 * (eps : ℝ)) * Real.log (((1 - tau) / tau : ℚ) : ℝ)) ∧
      (1 + Real.exp (-((d12 : ℝ) / (k_hi : ℝ))) ≤ (astar_hi : ℝ))) := by
  dsimp only
  have hvalid :
      (0 : ℚ) < (6812694 / 1000000 : ℚ) ∧
(3 / 2 : ℚ) < (1718 / 1000 : ℚ) ∧
(1718 / 1000 : ℚ) < 2 ∧
(0 : ℚ) < (1 / 100000 : ℚ) ∧
(1 / 100000 : ℚ) < 1 / 10 ∧
(1 / 100000 : ℚ) < ((1718 / 1000 : ℚ) - 1) / (3 * (1718 / 1000 : ℚ)) ∧
(1 / 3 : ℚ) < (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ)) ∧
(((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ)) < 1 / 2 ∧
(0 : ℚ) ≤ (165663409 / 500000000 : ℚ) ∧
(1 - (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ))) / (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ)) ≤ ∑ k ∈ Finset.range 13, (165663409 / 500000000 : ℚ) ^ k / ((k.factorial : ℕ) : ℚ) ∧
(0 : ℚ) < (7917 / 1000000 : ℚ) ∧
(7917 / 1000000 : ℚ) + ((6812694 / 1000000 : ℚ) + 9 * (1 / 100000 : ℚ)) * (165663409 / 500000000 : ℚ) < (2265176 / 1000000 : ℚ) ∧
(0 : ℚ) ≤ (2265176 / 1000000 : ℚ) / (6812694 / 1000000 : ℚ) ∧
1 < (1717134 / 1000000 : ℚ) ∧
1 / ((1717134 / 1000000 : ℚ) - 1) ≤ ∑ k ∈ Finset.range 13, ((2265176 / 1000000 : ℚ) / (6812694 / 1000000 : ℚ)) ^ k / ((k.factorial : ℕ) : ℚ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    repeat' constructor
    all_goals norm_num
  rcases hvalid with ⟨hk_pos, haLo, haHi, heps_pos, heHi, heA, hτ1, hτ2, hL0, hlog, hmargin, hm, hx0, has, ha_poly⟩
  refine ⟨hk_pos, haLo, haHi, heps_pos, heHi, heA, hτ1, hτ2, hL0, hlog, hmargin, hm, hx0, has, ha_poly, ?_, ?_⟩
  · have hu_pos : (0 : ℚ) < (1 - (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ))) / (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ)) := div_pos (by linarith) (by linarith)
    have hexp_le : ∀ {{x : ℚ}}, 0 ≤ x →
        ((∑ k ∈ Finset.range 13, x ^ k / ((k.factorial : ℕ) : ℚ) : ℚ) : ℝ) ≤ Real.exp (x : ℝ) := by
      intro x hx
      have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have h := Real.sum_le_exp_of_nonneg hxR 13
      push_cast
      exact h
    have hlog_le : Real.log (((1 - (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ))) / (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ)) : ℚ) : ℝ) ≤ ((165663409 / 500000000 : ℚ) : ℝ) := by
      have huR : (0 : ℝ) < (((1 - (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ))) / (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ)) : ℚ) : ℝ) := by exact_mod_cast hu_pos
      rw [Real.log_le_iff_le_exp huR]
      have h1 : (((1 - (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ))) / (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ)) : ℚ) : ℝ) ≤
          ((∑ k ∈ Finset.range 13, (165663409 / 500000000 : ℚ) ^ k / ((k.factorial : ℕ) : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hlog
      exact le_trans h1 (hexp_le hL0)
    have hk_nonneg : 0 ≤ ((6812694 / 1000000 : ℚ) : ℝ) + 9 * ((1 / 100000 : ℚ) : ℝ) := by
      have hkR : (0 : ℝ) < ((6812694 / 1000000 : ℚ) : ℝ) := by exact_mod_cast hk_pos
      have heR : (0 : ℝ) < ((1 / 100000 : ℚ) : ℝ) := by exact_mod_cast heps_pos
      linarith
    have hmR : ((7917 / 1000000 : ℚ) : ℝ) + (((6812694 / 1000000 : ℚ) : ℝ) + 9 * ((1 / 100000 : ℚ) : ℝ)) * ((165663409 / 500000000 : ℚ) : ℝ) < ((2265176 / 1000000 : ℚ) : ℝ) := by
      exact_mod_cast hm
    have hmul : (((6812694 / 1000000 : ℚ) : ℝ) + 9 * ((1 / 100000 : ℚ) : ℝ)) * Real.log (((1 - (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ))) / (((1718 / 1000 : ℚ) - 1) / (1718 / 1000 : ℚ) - (1 / 100000 : ℚ)) : ℚ) : ℝ) ≤
        (((6812694 / 1000000 : ℚ) : ℝ) + 9 * ((1 / 100000 : ℚ) : ℝ)) * ((165663409 / 500000000 : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le hk_nonneg
    linarith
  · have hexp_le : ∀ {{x : ℚ}}, 0 ≤ x →
        ((∑ k ∈ Finset.range 13, x ^ k / ((k.factorial : ℕ) : ℚ) : ℚ) : ℝ) ≤ Real.exp (x : ℝ) := by
      intro x hx
      have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have h := Real.sum_le_exp_of_nonneg hxR 13
      push_cast
      exact h
    have h1 : 1 + Real.exp (-(((2265176 / 1000000 : ℚ) : ℝ) / ((6812694 / 1000000 : ℚ) : ℝ))) ≤ ((1717134 / 1000000 : ℚ) : ℝ) := by
      have haR : (0 : ℝ) < ((1717134 / 1000000 : ℚ) : ℝ) - 1 := by exact_mod_cast (sub_pos.mpr has)
      have hrexp1 : ((1 / ((1717134 / 1000000 : ℚ) - 1) : ℚ) : ℝ) ≤
          ((∑ k ∈ Finset.range 13, ((2265176 / 1000000 : ℚ) / (6812694 / 1000000 : ℚ)) ^ k / ((k.factorial : ℕ) : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast ha_poly
      have hrexp : ((1 / ((1717134 / 1000000 : ℚ) - 1) : ℚ) : ℝ) ≤ Real.exp (((2265176 / 1000000 : ℚ) / (6812694 / 1000000 : ℚ) : ℚ) : ℝ) :=
        le_trans hrexp1 (hexp_le hx0)
      push_cast at hrexp
      push_cast at haR
      have hInv := (inv_le_comm₀ haR (Real.exp_pos _)).mp (by simpa only [one_div] using hrexp)
      rw [← Real.exp_neg] at hInv
      push_cast
      linarith only [hInv]
    exact h1
