import Conjectures.Goldbach.FfsumMass.FFOriginCost
import Conjectures.Goldbach.FfsumMass.FFModelFinal

section FFOriginFinal

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace FFSum.Pattern.Unmarked

open Critical SuperPolyChar2.Part52JointBinBound
noncomputable section

variable {F A : Poly} {n Q K d : ℕ} {C : ℝ}

/-- Increasing the exponent by three absorbs the two missing local density factors
and a fixed constant. No rate uniform in the starting exponent is needed. -/
theorem from_box (h : ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F →
      |totalSign F (n/Q) (monics (n-1))| ≤
        C * (1/(Q:ℝ)^K) * (kept F (n/Q) (monics (n-1))).card)
    (K : ℕ) : EmptyEstimate K := by
  obtain ⟨B,hb,hh⟩ := h (K+3) (by omega)
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * B * roughCost)
  filter_upwards [hh,eventually_ge_atTop 16,eventually_ge_atTop m] with Q hg hq hQ
  filter_upwards [hg,eventually_ge_atTop Q] with n hf hn F hF
  have hs := singular_pos n F
  have h₁ := (hf F hF).trans (mul_le_mul_of_nonneg_left (bound_source hq hn F) (by positivity))
  have h₂ := origin_factor (show 1 ≤ Q by omega) (hm.le.trans (Nat.cast_le.mpr hQ)) K
  rw [← mul_assoc] at h₁
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [totalSign,kept,sum_filter,one_div,inv_mul_eq_div] at h₃
  exact h₃

theorem three_from_box (h : ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F →
      |totalSign F (n/Q) (monics (n-1))| ≤
        C * (1/(Q:ℝ)^K) * (kept F (n/Q) (monics (n-1))).card) :
    Survival ∧ Mass ∧ Ternary := Degree.Assembly.remaining (from_box h)

end
end FFSum.Pattern.Unmarked

end FFOriginFinal
