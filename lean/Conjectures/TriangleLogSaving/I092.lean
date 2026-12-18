import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open Complex

theorem Conjectures.TriangleLogSaving.I092 :
∀ (s : Finset ℕ) (w : ℕ → ℝ) (a z : ℕ → ℂ) (ε : ℂ),
  (∀ n ∈ s, ‖a n‖ = 1 ∧ ‖z n‖ = 1) →
  (∑ n ∈ s, (w n : ℂ) * starRingEnd ℂ (a n) * z n) + ε = 1 →
  (∑ n ∈ s, w n * ‖a n - z n‖ ^ 2) = 2 * ((∑ n ∈ s, w n) - 1) + 2 * ε.re := by
  intro s w a z ε hu he
  have hr := congrArg Complex.re he
  rw [Complex.add_re, Complex.re_sum, Complex.one_re] at hr
  have term (n : ℕ) (hn : n ∈ s) :
      w n * ‖a n - z n‖ ^ 2 =
        2 * w n - 2 * ((w n : ℂ) * starRingEnd ℂ (a n) * z n).re := by
    have ha := Complex.sq_norm (a n)
    have hz := Complex.sq_norm (z n)
    rw [(hu n hn).1, Complex.normSq_apply] at ha
    rw [(hu n hn).2, Complex.normSq_apply] at hz
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    linear_combination -w n * ha - w n * hz
  rw [Finset.sum_congr rfl term, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  linarith only [hr]

