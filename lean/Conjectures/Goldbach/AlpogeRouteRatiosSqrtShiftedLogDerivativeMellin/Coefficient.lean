import Mathlib
namespace ShiftedLogMellin
open Complex

noncomputable def tilt (f : ℕ → ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  f n * (((n:ℝ)^(-r):ℝ):ℂ)

theorem term_tilt (f : ℕ → ℂ) (r : ℝ) (z : ℂ) (n : ℕ) :
    LSeries.term (tilt f r) z n = LSeries.term f (z+(r:ℂ)) n := by
  by_cases h : n = 0
  · simp [h]
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast h
  rw [LSeries.term_of_ne_zero h,LSeries.term_of_ne_zero h,Complex.cpow_add _ _ hn]
  simp only [tilt, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
    Complex.ofReal_neg, Complex.cpow_neg, div_eq_mul_inv,mul_inv_rev]
  ring

theorem summable_tilt {f : ℕ → ℂ} {r : ℝ} {z : ℂ} (hf : LSeriesSummable f (z+(r:ℂ))) :
    LSeriesSummable (tilt f r) z := by
  change Summable (fun n => LSeries.term (tilt f r) z n)
  simp_rw [term_tilt]
  exact hf

theorem series_tilt (f : ℕ → ℂ) (r : ℝ) (z : ℂ) :
    LSeries (tilt f r) z = LSeries f (z+(r:ℂ)) := by simp only [LSeries,term_tilt]
end ShiftedLogMellin
