import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchGrid
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenLowGeometry

/-!
SPDX-License-Identifier: Apache-2.0

Length and short-side exponent bounds for two products of primes.
Modified from Goldbach-Proofs, DuetLowGeometry and
WeakChenUnrestrictedComplementMass/ChenLowGeometry.lean.
-/
noncomputable section
namespace WuChen.Switch.Box
open ChenBox (radius radius_pos log_pos_of_k)
variable {k L : ℕ} (B : WuChen.Switch.Box k L)

theorem short_sq :
    ((min B.D₂ B.D₃ : ℕ):ℝ) * min B.D₂ B.D₃ ≤ radius k := by
  have hhigh : min B.D₂ B.D₃ * min B.D₂ B.D₃ ≤ 2^k :=
    (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans
      ((Nat.mul_le_mul B.ord₂ B.ord₃).trans (B.inside.le.trans B.upper))
  unfold radius
  exact_mod_cast hhigh

theorem short_le :
    ((min B.D₂ B.D₃ : ℕ):ℝ) ≤ ((2^k:ℕ):ℝ)^(1/2:ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by rw [sq]; exact B.short_sq)

theorem nu_eq : B.ν = Real.log ((min B.D₂ B.D₃ : ℕ):ℝ) /
    Real.log ((2^k:ℕ):ℝ) := by
  simp only [ν, Nat.cast_min]

theorem nu_bounds (hk : 0 < k) : 333/1000 ≤ B.ν ∧ B.ν ≤ 1/2 := by
  let S := min B.D₂ B.D₃
  have hx := radius_pos k
  have hl := log_pos_of_k hk
  have hlow : radius k ^ (333/1000:ℝ) ≤ (S:ℝ) := by
    rw [show (S:ℝ) = min (B.D₂:ℝ) B.D₃ by simp only [S, Nat.cast_min]]
    exact le_min B.size₂ B.size₃
  have hp : 0 < (S:ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) hlow
  have hhi : (S:ℝ) * S ≤ radius k := B.short_sq
  rw [B.nu_eq]
  change 333/1000 ≤ Real.log (S:ℝ) / Real.log (radius k) ∧
    Real.log (S:ℝ) / Real.log (radius k) ≤ 1/2
  rw [le_div_iff₀ hl, div_le_iff₀ hl]
  constructor
  · simpa only [Real.log_rpow hx] using Real.log_le_log (by positivity) hlow
  · have h := Real.log_le_log (mul_pos hp hp) hhi
    rw [Real.log_mul hp.ne' hp.ne'] at h
    linarith

theorem volume : (B.X₂:ℝ) * B.X₃ ≤ radius k := by
  unfold radius
  exact_mod_cast B.inside.le.trans B.upper

theorem sqrt_volume : Real.sqrt B.X₂ * Real.sqrt B.X₃ ≤ radius k ^ (1/2:ℝ) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt B.volume

end WuChen.Switch.Box
end
