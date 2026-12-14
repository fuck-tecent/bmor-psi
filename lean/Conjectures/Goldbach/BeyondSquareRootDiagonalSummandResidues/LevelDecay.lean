import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

namespace GBDiag

open Filter GreenTao
open scoped Topology

theorem level_le (m : ℕ) : level m ≤ m := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    have h : (1 : ℝ) / (gtExpo 6 : ℝ) ≠ 0 := by norm_num [gtExpo]
    rw [level, gtR, Nat.cast_zero, Real.zero_rpow h, Nat.floor_zero]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hm1
    (show (1 : ℝ) / (gtExpo 6 : ℝ) ≤ 1 by norm_num [gtExpo])).trans_eq (Real.rpow_one _)

/-- The total cost of 240 powers of the sieve level vanishes after division by m. -/
theorem level_decay {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ level m ∧ (level m : ℝ)^240 / (m : ℝ) ≤ η := by
  let a := (1 : ℝ) / (gtExpo 6 : ℝ)
  have ha : 0 < 1 - a * (240 : ℕ) := by norm_num [a, gtExpo]
  have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ (-(1 - a * (240 : ℕ)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds hη)] with m hm h
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hm1
  refine ⟨Nat.floor_pos.mpr (Real.one_le_rpow hm1 (by positivity)), ?_⟩
  have hf : (level m : ℝ) ≤ (m : ℝ) ^ a := Nat.floor_le (by positivity)
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hf 240) hm0.le).trans ?_
  rw [← Real.rpow_mul_natCast hm0.le, ← Real.rpow_sub_one hm0.ne', ← neg_sub]
  exact le_of_lt h

end GBDiag
