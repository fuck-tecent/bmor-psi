import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.FrameW

/-! Section 10, Proposition A.11 (owner KTa3): the geometry of an exact linked move in which all
the arriving primes are born.

For a move `(w, c) → (w', c')` with `det(w, w') = c' - c` and `p = u₁(w)/c · u₂(w') ∈ [P_a, P_a + l]`,
put `m = u₁(w)/c`, `s = u₂(w)`, `ρ = ρ₂(w)`. Then `c' ρ + P_a/(m s)` lies modulo one in the arc
`c ρ - [0, l/(m s)]` (`geo_arc`). The proof writes `w' = det(w, w') ŵ + j₀ w`, `ŵ = (-gcdB, gcdA)`,
and uses `u₂(ŵ) = -ρ u₂(w)`. -/

namespace KcSec10.MW

open ChowlaRUON

noncomputable section

/-- `w' = det(w, w') ŵ + j₀ w` for a primitive `w` (first coordinate). -/
theorem decomp_fst (w w' : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1) :
    (w'.1 : ℝ) = ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) * (-(Int.gcdB w.1 w.2 : ℝ)) +
      ((Int.gcdA w.1 w.2 * w'.1 + Int.gcdB w.1 w.2 * w'.2 : ℤ) : ℝ) * (w.1 : ℝ) := by
  have hb := Int.gcd_eq_gcd_ab w.1 w.2
  rw [hw] at hb
  have hbr : (1 : ℝ) = (w.1 : ℝ) * (Int.gcdA w.1 w.2 : ℝ) + (w.2 : ℝ) * (Int.gcdB w.1 w.2 : ℝ) := by
    exact_mod_cast hb
  push_cast
  linear_combination (w'.1 : ℝ) * hbr

/-- `w' = det(w, w') ŵ + j₀ w` for a primitive `w` (second coordinate). -/
theorem decomp_snd (w w' : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1) :
    (w'.2 : ℝ) = ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) * (Int.gcdA w.1 w.2 : ℝ) +
      ((Int.gcdA w.1 w.2 * w'.1 + Int.gcdB w.1 w.2 * w'.2 : ℤ) : ℝ) * (w.2 : ℝ) := by
  have hb := Int.gcd_eq_gcd_ab w.1 w.2
  rw [hw] at hb
  have hbr : (1 : ℝ) = (w.1 : ℝ) * (Int.gcdA w.1 w.2 : ℝ) + (w.2 : ℝ) * (Int.gcdB w.1 w.2 : ℝ) := by
    exact_mod_cast hb
  push_cast
  linear_combination (w'.2 : ℝ) * hbr

/-- The core identity: `u₂(w') / u₂(w) = j₀ - det(w, w') ρ₂(w)`. -/
theorem u2_ratio (x y Nr r : ℝ) (w w' : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1) (hx : x ≠ 0)
    (hτ : (w.1 : ℝ) + r * (w.2 : ℝ) ≠ 0)
    (hs : y * ((w.1 : ℝ) + r * (w.2 : ℝ)) - Nr * (w.2 : ℝ) / x ≠ 0) :
    y * ((w'.1 : ℝ) + r * (w'.2 : ℝ)) - Nr * (w'.2 : ℝ) / x =
      (((Int.gcdA w.1 w.2 * w'.1 + Int.gcdB w.1 w.2 * w'.2 : ℤ) : ℝ) -
        ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) *
          (-rrel r w + Nr / ((x * ((w.1 : ℝ) + r * (w.2 : ℝ))) *
            (y * ((w.1 : ℝ) + r * (w.2 : ℝ)) - Nr * (w.2 : ℝ) / x)))) *
        (y * ((w.1 : ℝ) + r * (w.2 : ℝ)) - Nr * (w.2 : ℝ) / x) := by
  have hb := Int.gcd_eq_gcd_ab w.1 w.2
  rw [hw] at hb
  have hbr : (1 : ℝ) = (w.1 : ℝ) * (Int.gcdA w.1 w.2 : ℝ) + (w.2 : ℝ) * (Int.gcdB w.1 w.2 : ℝ) := by
    exact_mod_cast hb
  rw [decomp_fst w w' hw, decomp_snd w w' hw]
  set J : ℝ := ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ)
  set j : ℝ := ((Int.gcdA w.1 w.2 * w'.1 + Int.gcdB w.1 w.2 * w'.2 : ℤ) : ℝ)
  set A : ℝ := (Int.gcdA w.1 w.2 : ℝ)
  set B : ℝ := (Int.gcdB w.1 w.2 : ℝ)
  set t : ℝ := (w.1 : ℝ) + r * (w.2 : ℝ) with ht
  set S : ℝ := y * t - Nr * (w.2 : ℝ) / x with hS
  have hrrel : rrel r w = (-B + r * A) / t := rfl
  rw [hrrel]
  have key : y * (-B + r * A) - Nr * A / x =
      -((-(-B + r * A) / t + Nr / (x * t * S)) * S) := by
    field_simp
    rw [hS]
    field_simp
    linear_combination Nr * hbr
  calc y * (J * -B + j * (w.1 : ℝ) + r * (J * A + j * (w.2 : ℝ))) - Nr * (J * A + j * (w.2 : ℝ)) / x
      = J * (y * (-B + r * A) - Nr * A / x) + j * S := by rw [hS, ht]; field_simp; ring
    _ = _ := by rw [key]; ring

/-- The arc of a born move: `fract(c' ρ + P/(m s) - (c ρ - λ)) ≤ λ`, `λ = l/(m s)`. -/
theorem geo_arc (x y Nr r : ℝ) (w w' : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1) (hx : 0 < x)
    (hτ : 0 < (w.1 : ℝ) + r * (w.2 : ℝ))
    (hs : 0 < y * ((w.1 : ℝ) + r * (w.2 : ℝ)) - Nr * (w.2 : ℝ) / x)
    (c c' : ℕ) (hc : 0 < c) (hdet : w.1 * w'.2 - w.2 * w'.1 = (c' : ℤ) - c)
    (Pa l : ℝ)
    (hp1 : Pa ≤ (x * ((w.1 : ℝ) + r * (w.2 : ℝ))) / (c : ℝ) *
      (y * ((w'.1 : ℝ) + r * (w'.2 : ℝ)) - Nr * (w'.2 : ℝ) / x))
    (hp2 : (x * ((w.1 : ℝ) + r * (w.2 : ℝ))) / (c : ℝ) *
      (y * ((w'.1 : ℝ) + r * (w'.2 : ℝ)) - Nr * (w'.2 : ℝ) / x) ≤ Pa + l) :
    let m := (x * ((w.1 : ℝ) + r * (w.2 : ℝ))) / (c : ℝ)
    let S := y * ((w.1 : ℝ) + r * (w.2 : ℝ)) - Nr * (w.2 : ℝ) / x
    let ρ := -rrel r w + Nr / ((x * ((w.1 : ℝ) + r * (w.2 : ℝ))) * S)
    Int.fract ((c' : ℝ) * ρ + Pa / (m * S) - ((c : ℝ) * ρ - l / (m * S))) ≤ l / (m * S) := by
  intro m S ρ
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hm : 0 < m := div_pos (mul_pos hx hτ) hcr
  have hmS : 0 < m * S := mul_pos hm hs
  have hrat := u2_ratio x y Nr r w w' hw hx.ne' hτ.ne' hs.ne'
  set J : ℝ := ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) with hJ
  set j : ℤ := Int.gcdA w.1 w.2 * w'.1 + Int.gcdB w.1 w.2 * w'.2
  set n := y * ((w'.1 : ℝ) + r * (w'.2 : ℝ)) - Nr * (w'.2 : ℝ) / x with hn
  have hJc : J = (c' : ℝ) - c := by rw [hJ, hdet]; push_cast; ring
  -- `n = (j - J ρ) S`
  have hn' : n = ((j : ℝ) - J * ρ) * S := hrat
  set z := l / (m * S) - (m * n - Pa) / (m * S) with hz
  have he : (c' : ℝ) * ρ + Pa / (m * S) - ((c : ℝ) * ρ - l / (m * S)) = (j : ℝ) + z := by
    rw [hz]
    have : (m * n) / (m * S) = (j : ℝ) - J * ρ := by
      rw [hn', mul_div_mul_left _ _ hm.ne', mul_div_cancel_right₀ _ hs.ne']
    rw [show l / (m * S) - (m * n - Pa) / (m * S) = l / (m * S) - (m * n) / (m * S) + Pa / (m * S)
      by ring, this, hJc]
    ring
  rw [he, Int.fract_intCast_add]
  have hz0 : 0 ≤ z := by
    rw [hz, ← sub_div]
    apply div_nonneg _ hmS.le
    have : m * n ≤ Pa + l := hp2
    linarith
  have hzl : z ≤ l / (m * S) := by
    rw [hz]
    have : 0 ≤ (m * n - Pa) / (m * S) := div_nonneg (by have : Pa ≤ m * n := hp1; linarith) hmS.le
    linarith
  have hf : Int.fract z ≤ z := by
    unfold Int.fract
    have := Int.floor_nonneg.mpr hz0
    have : (0 : ℝ) ≤ (⌊z⌋ : ℝ) := by exact_mod_cast this
    linarith
  exact hf.trans hzl

/-- Compatibility of a born move: `b (N - p) = a (N - p')`. -/
theorem compat_real (xr yr Nr r : ℝ) (w w' : ℤ × ℤ) (hx : xr ≠ 0) (b a d : ℝ) (hb : b ≠ 0)
    (ha : a ≠ 0) (hd : d ≠ 0)
    (hdet : ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) = a * d - b * d) :
    b * (Nr - (xr * ((w.1 : ℝ) + r * (w.2 : ℝ))) / (b * d) *
        (yr * ((w'.1 : ℝ) + r * (w'.2 : ℝ)) - Nr * (w'.2 : ℝ) / xr)) =
      a * (Nr - (xr * ((w'.1 : ℝ) + r * (w'.2 : ℝ))) / (a * d) *
        (yr * ((w.1 : ℝ) + r * (w.2 : ℝ)) - Nr * (w.2 : ℝ) / xr)) := by
  push_cast at hdet
  field_simp
  linear_combination Nr * hdet

end

end KcSec10.MW
