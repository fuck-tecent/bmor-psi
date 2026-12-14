import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

/- A fixed denominator costs only a constant in the square of the short scale. -/
namespace GBDiag
open Filter

theorem scale_error (w B U : ℕ) (hU : 0 < U) :
    ∀ᶠ m : ℕ in Filter.atTop, (H w m : ℝ) * (m : ℝ)^(1/2 : ℝ) * B ≤
      ((R m / U : ℕ):ℝ)^2 := by
  filter_upwards [eventually_ge_atTop U,
    eventually_ge_atTop ((8 * B * U^2)^2)] with m hm hB
  have hu : U ≤ R m := hm.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  have hq : R m ≤ 2 * U * (R m / U) := by
    have hd := (Nat.le_div_iff_mul_le hU).mpr (show 1 * U ≤ R m by simpa using hu)
    have he := Nat.mul_le_mul_left U hd
    have hr := Nat.mod_lt (R m) hU
    have ha := Nat.mod_add_div (R m) U
    rw [mul_assoc]
    omega
  have hx : (H w m : ℝ) ≤ 2 * (m:ℝ)^5 := by
    have h : H w m ≤ 2 * m^5 := Nat.div_le_self _ _
    exact_mod_cast h
  have hs : 8 * (B:ℝ) * (U:ℝ)^2 ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hB
  have hr : (m:ℝ)^3 ≤ 2 * U * ((R m / U : ℕ):ℝ) := by
    exact_mod_cast hq
  rw [← Real.sqrt_eq_rpow]
  refine (mul_le_mul_iff_left₀ (show 0 < 4 * (U:ℝ)^2 by positivity)).mp ?_
  calc
    _ ≤ (2 * (m:ℝ)^5 * Real.sqrt m * B) * (4 * (U:ℝ)^2) := by gcongr
    _ = (m:ℝ)^5 * Real.sqrt m * (8 * B * (U:ℝ)^2) := by ring
    _ ≤ (m:ℝ)^5 * Real.sqrt m * Real.sqrt m :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ((m:ℝ)^3)^2 := by
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
      ring
    _ ≤ (2 * (U:ℝ) * ((R m / U : ℕ):ℝ))^2 := pow_le_pow_left₀ (by positivity) hr 2
    _ = _ := by ring

end GBDiag
