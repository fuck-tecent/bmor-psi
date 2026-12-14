import Mathlib

namespace TijdemanApproximation
open Real Height

noncomputable def logHeightCutoff (a : ℚ) : ℝ := max 1 (logHeight₁ a)

def ThreeLogBound (K : ℝ) : Prop :=
  ∀ (a b c : ℚ) (i j k : ℤ) (B : ℕ), a ≠ 0 → b ≠ 0 → c ≠ 0 →
    i.natAbs ≤ B → j.natAbs ≤ B → k.natAbs ≤ B → 1 ≤ B →
    a^i * b^j * c^k ≠ 1 →
    -log |((a^i * b^j * c^k : ℚ) : ℝ)-1| ≤
      K * (1 + log B) * logHeightCutoff a * logHeightCutoff b * logHeightCutoff c

theorem log_cutoff_nat (n : ℕ) (hn : 1 ≤ n) :
    logHeightCutoff (n : ℚ) = max 1 (log n) := by
  letI : NeZero n := ⟨by omega⟩
  exact congrArg (max 1) (Rat.logHeight₁_natCast n)

theorem rational_height_bound {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    logHeight₁ ((a : ℚ)/b) ≤ log (a:ℝ) + log (b:ℝ) := by
  letI : NeZero a := ⟨by omega⟩
  letI : NeZero b := ⟨by omega⟩
  simpa only [div_eq_mul_inv, logHeight₁_inv, Rat.logHeight₁_natCast]
    using logHeight₁_mul_le (a:ℚ) (b:ℚ)⁻¹

theorem log_of_gap {R D A : ℝ} (hR : R < 1) (hD : 0 < D) (hA : 0 < A)
    (h : D*(1-R) ≤ A) : log D ≤ log A - log |R-1| := by
  have hg : 0 < 1-R := by linarith
  have hh := log_le_log (mul_pos hD hg) h
  rw [log_mul hD.ne' hg.ne'] at hh
  rw [abs_of_neg (by linarith : R-1 < 0), neg_sub]
  linarith

end TijdemanApproximation
