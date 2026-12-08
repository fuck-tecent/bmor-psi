import Conjectures.Goldbach.KcOmegaSliceBound.Cover
import Conjectures.Goldbach.KcOmegaSliceBound.Geometric

open Finset
open KcSieve

namespace KcSlice

theorem common_lower (P Q u L L2 w x : ℝ) (hP : 0 < P) (hu : 0 < u)
    (hL : 0 < L) (hL2 : 0 ≤ L2) (hx : 0 ≤ x)
    (hPQ : P ≤ Q) (huQ : u ≤ Q) (hw : 1 ≤ w) (h i : ℕ) :
    (x / L ^ 2) * (Q ^ (h + i))⁻¹ ≤
      (w * x / (P ^ h * L ^ 2)) * Real.exp (u * L2) * u ^ (-(i : ℝ)) := by
  have hQ : 0 < Q := hP.trans_le hPQ
  have hden : P ^ h * u ^ i ≤ Q ^ (h + i) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hP.le hPQ h) (pow_le_pow_left₀ hu.le huQ i)
      (pow_nonneg hu.le _) (pow_nonneg hQ.le _)
  have hinv : (Q ^ (h + i))⁻¹ ≤ (P ^ h * u ^ i)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr hden
  have hE : 1 ≤ Real.exp (u * L2) := Real.one_le_exp (mul_nonneg hu.le hL2)
  have hwE : 1 ≤ w * Real.exp (u * L2) := by nlinarith
  rw [Real.rpow_neg hu.le, Real.rpow_natCast]
  calc
    _ ≤ (x / L ^ 2) * (P ^ h * u ^ i)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ ≤ ((x / L ^ 2) * (P ^ h * u ^ i)⁻¹) * (w * Real.exp (u * L2)) :=
      le_mul_of_one_le_right (by positivity) hwE
    _ = _ := by field_simp <;> ring

theorem tS_bound (P : ℕ) (hP : 3 ≤ P) (u L2 : ℝ) (hu : 0 < u) (hL2 : 0 ≤ L2)
    (h i s : ℕ) (hs : 2 * s ≤ i) :
    tS P L2 (h + i - 2 * s) h ≤
      (if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) * ((P : ℝ) ^ h)⁻¹ *
        Real.exp (u * L2) * u ^ (-(i : ℝ)) * u ^ (2 * s) := by
  have he : h + i - 2 * s - h = i - 2 * s := by omega
  unfold tS
  rw [he]
  have hw : 0 ≤ (if h = 0 then (1 : ℝ) else ((P : ℝ) - 1) / ((P : ℝ) - 2)) := by
    have hg := g_ge_one P hP
    split_ifs <;> linarith
  have hh := mul_le_mul_of_nonneg_left
    (KcOmegaSliceAux.factorial_exponential_bound u L2 hu hL2 i s hs)
    (mul_nonneg hw (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg P) h)))
  convert hh using 1 <;> ring

end KcSlice
