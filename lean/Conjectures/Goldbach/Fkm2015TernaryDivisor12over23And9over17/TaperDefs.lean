import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauFourier

/-! A trapezoid used on both sides of the finite Fourier transform. -/
noncomputable section
open Finset

namespace Dwork.Tau

def expo (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x:ℂ))

theorem expo_add (x y : ℝ) : expo (x+y) = expo x * expo y := by
  rw [expo, Complex.ofReal_add, mul_add, Complex.exp_add]; rfl

theorem expo_zero : expo 0 = 1 := by simp [expo]

theorem norm_expo (x : ℝ) : ‖expo x‖ = 1 := by
  rw [expo, show 2 * (Real.pi:ℂ) * Complex.I * x =
    ((↑(2 * Real.pi * x) : ℂ)) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem expo_int (n : ℤ) : expo n = 1 := by
  rw [expo, Complex.ofReal_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem expo_add_int (x : ℝ) (n : ℤ) : expo (x+n) = expo x := by
  rw [expo_add, expo_int, mul_one]

theorem expo_phase {q : ℕ} [NeZero q] (x : ℤ) :
    expo ((x:ℝ)/q) = phase (x : ZMod q) := by
  rw [expo, phase, ZMod.stdAddChar_coe]
  push_cast
  rw [mul_div_assoc]

end Dwork.Tau

namespace Dwork.FKM
open Dwork.Tau

def chi (T : ℝ) (x : ℤ) : ℝ :=
  (max (2*T - |(x:ℝ)|) 0 - max (T - |(x:ℝ)|) 0) / T

def band (T : ℝ) : Finset ℤ :=
  Icc (-⌊2*T⌋₊ : ℤ) ⌊2*T⌋₊

def hat (T ξ : ℝ) : ℂ :=
  ∑ x ∈ band T, (chi T x : ℂ) * expo (ξ*x)

def twHat (Q T α : ℝ) (u : ℤ) : ℂ :=
  (chi (Q/3) u : ℂ) * hat T (α + u/Q)

theorem chi_neg (T : ℝ) (x : ℤ) : chi T (-x) = chi T x := by
  simp [chi]

theorem chi_one {T : ℝ} (hT : 0 < T) {x : ℤ} (hx : |(x:ℝ)| ≤ T) :
    chi T x = 1 := by
  rw [chi, max_eq_left (by linarith : 0 ≤ 2*T - |(x:ℝ)|),
    max_eq_left (by linarith : 0 ≤ T - |(x:ℝ)|), div_eq_iff hT.ne']
  ring

theorem chi_zero {T : ℝ} (hT : 0 < T) : chi T 0 = 1 :=
  chi_one hT (by simpa using hT.le)

theorem chi_vanish {T : ℝ} {x : ℤ} (hx : 2*T ≤ |(x:ℝ)|) : chi T x = 0 := by
  rw [chi, max_eq_right (by linarith : 2*T - |(x:ℝ)| ≤ 0),
    max_eq_right (by linarith [abs_nonneg (x:ℝ)] : T - |(x:ℝ)| ≤ 0), sub_self, zero_div]

theorem chi_nonneg {T : ℝ} (hT : 0 < T) (x : ℤ) : 0 ≤ chi T x :=
  div_nonneg (sub_nonneg.mpr (max_le_max (by linarith) le_rfl)) hT.le

theorem chi_le_one {T : ℝ} (hT : 0 < T) (x : ℤ) : chi T x ≤ 1 := by
  rw [chi, div_le_iff₀ hT, sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left (T - |(x:ℝ)|) (0:ℝ)])
    (by linarith [le_max_right (T - |(x:ℝ)|) (0:ℝ)])

theorem chi_abs_le_one {T : ℝ} (hT : 0 < T) (x : ℤ) : |chi T x| ≤ 1 := by
  rw [abs_of_nonneg (chi_nonneg hT x)]
  exact chi_le_one hT x

theorem mem_band {T : ℝ} (hT : 0 < T) {x : ℤ} :
    x ∈ band T ↔ |(x:ℝ)| ≤ 2*T := by
  rw [band, mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le,
    Nat.le_floor_iff (by positivity : 0 ≤ 2*T), Nat.cast_natAbs, Int.cast_abs]

end Dwork.FKM
