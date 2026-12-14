import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ExpDefs

/-! Rounding and stability of the double-angle recurrence on a bounded interval. -/

noncomputable section
namespace CesOsc.ExpEval
open Fixed

private theorem double_estimate {s z w y : ℝ} (hs : 0 < s)
    (hz : 0 ≤ z) (hz' : z ≤ s+s) (hy : -1 ≤ y) (hy' : y ≤ 1)
    (hw : 0 ≤ 2*z*(s+s-z)/s - w) (hw' : 2*z*(s+s-z)/s - w < 1) :
    w ≤ s+s ∧ |w-s*(1-(2*y^2-1))| + 1 ≤ 4 * (|z-s*(1-y)| + 1) := by
  have hmul : |2 * (s*(1+y)-z) / s| ≤ 4 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
    constructor <;> nlinarith
  have hest : |2*z*(s+s-z)/s - s*(1-(2*y^2-1))| ≤ |z-s*(1-y)| * 4 := by
    rw [show 2*z*(s+s-z)/s - s*(1-(2*y^2-1)) =
      (z-s*(1-y)) * (2 * (s*(1+y)-z) / s) by field_simp; ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
  constructor
  · have : 2*z*(s+s-z)/s ≤ s+s :=
      (div_le_iff₀ hs).mpr (by nlinarith [sq_nonneg (s-z)])
    linarith
  · rw [abs_le] at hest
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith

private theorem double_bounds (k z : ℕ) (y : ℝ) (hz : z ≤ S k + S k) :
    cosDouble k (S k) z ≤ S k + S k ∧
    |(cosDouble k (S k) z : ℝ) - S k * (1 - Real.cos (2*y))| + 1 ≤
      4 * (|(z : ℝ) - S k * (1 - Real.cos y)| + 1) := by
  have hw := floor_bounds k (2*z*(S k + S k - z))
  change 0 ≤ ((2*z*(S k + S k - z) : ℕ) : ℝ) / S k - cosDouble k (S k) z ∧
    ((2*z*(S k + S k - z) : ℕ) : ℝ) / S k - cosDouble k (S k) z < 1 at hw
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hz, Nat.cast_add, Nat.cast_ofNat] at hw
  have b := double_estimate (cast_S_pos k) (Nat.cast_nonneg z)
    (by exact_mod_cast hz) (Real.neg_one_le_cos y) (Real.cos_le_one y) hw.1 hw.2
  rw [Real.cos_two_mul]
  exact ⟨by exact_mod_cast b.1, b.2⟩

theorem iter_bounds (k z n : ℕ) (y : ℝ) (hz : z ≤ S k + S k) :
    cosIter k (S k) z n ≤ S k + S k ∧
    |(cosIter k (S k) z n : ℝ) - S k * (1 - Real.cos (2^n*y))| + 1 ≤
      4^n * (|(z : ℝ) - S k * (1 - Real.cos y)| + 1) := by
  induction n with
  | zero => simpa [cosIter] using hz
  | succ n ih =>
    have b := double_bounds k _ (2^n*y) ih.1
    rw [pow_succ' (2:ℝ), mul_assoc, pow_succ' (4:ℝ), mul_assoc]
    exact ⟨b.1, b.2.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))⟩

end CesOsc.ExpEval
