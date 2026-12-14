import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Core

open Filter

namespace Slim

/-- Choose an integer power scale that stays between the two prescribed roots of N. -/
theorem power_scale (J y₀ : ℕ) (hJ : 2 ≤ J) :
    ∀ᶠ N : ℝ in atTop, ∃ y : ℕ, y₀ ≤ y ∧
      let Z := y^J
      2 ≤ (Z:ℝ) ∧ (Z:ℝ)^16 ≤ N ∧ N ≤ (Z:ℝ)^32 ∧ (Z:ℝ) ≤ N ∧
        N ^ ((16:ℝ)⁻¹) ≤ (Z:ℝ)^2 := by
  have hj : 0 < J := by omega
  have hK : 0 < J * 16 := by positivity
  let r := ((J * 16 : ℕ) : ℝ)⁻¹
  have ht := tendsto_rpow_atTop (by unfold r; positivity : 0 < r)
  filter_upwards [eventually_ge_atTop (0 : ℝ), ht.eventually_ge_atTop y₀,
    ht.eventually_ge_atTop 2] with N hN hy₀ h2
  let y := ⌊N ^ r⌋₊
  let Z := y ^ J
  have hy : 2 ≤ (y:ℝ) := by
    have h : 2 ≤ y := Nat.le_floor (by norm_num; exact h2)
    exact_mod_cast h
  have hz : 2 ≤ (Z:ℝ) := by
    rw [show Z = y ^ J from rfl, Nat.cast_pow]
    exact hy.trans (le_self_pow₀ (by linarith) hj.ne')
  have hr : (N ^ r) ^ (J * 16) = N := Real.rpow_inv_natCast_pow hN hK.ne'
  have hlow : (Z:ℝ) ^ 16 ≤ N := by
    rw [show Z = y ^ J from rfl, Nat.cast_pow, ← pow_mul]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity : 0 ≤ N^r))
      (J * 16)).trans_eq hr
  have hhigh : N ≤ (Z:ℝ) ^ 32 := by
    have hfloor : N ^ r ≤ (y:ℝ)^2 :=
      (Nat.lt_floor_add_one (N^r)).le.trans (by nlinarith)
    calc
      N = (N ^ r) ^ (J * 16) := hr.symm
      _ ≤ ((y:ℝ)^2) ^ (J * 16) := pow_le_pow_left₀ (by positivity) hfloor _
      _ = (Z:ℝ)^32 := by
        rw [show Z = y ^ J from rfl, Nat.cast_pow, ← pow_mul, ← pow_mul,
          show 2 * (J * 16) = J * 32 by ring]
  refine ⟨y, Nat.le_floor hy₀, hz, hlow, hhigh,
    (le_self_pow₀ (by linarith : 1 ≤ (Z:ℝ)) (by decide : (16:ℕ) ≠ 0)).trans hlow, ?_⟩
  calc
    N ^ ((16:ℝ)⁻¹) ≤ ((Z:ℝ)^32) ^ ((16:ℝ)⁻¹) :=
      Real.rpow_le_rpow hN hhigh (by positivity)
    _ = (Z:ℝ)^2 := by
      rw [show (Z:ℝ)^32 = ((Z:ℝ)^2)^16 by ring,
        show (16:ℝ)⁻¹ = ((16:ℕ):ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (by positivity) (by decide)]

end Slim
