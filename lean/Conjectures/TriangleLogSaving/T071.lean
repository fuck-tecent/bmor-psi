import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

theorem Conjectures.TriangleLogSaving.T071 :
∀ (B : ℝ), 0 < B →
  let f : ℝ → ℝ → ℝ := fun ε x => x ^ 2 - ε ^ 2
  (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, f ε x = 0 ↔ x = -ε ∨ x = ε) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f ε x| ≤ 1 ∧ |deriv (f ε) x| ≤ 2 ∧ |deriv (deriv (f ε)) x| ≤ 2) ∧
    deriv (f ε) (-ε) ≠ 0 ∧ deriv (f ε) ε ≠ 0 ∧
    (∀ x ∈ Set.Icc (-ε) ε, |f ε x| ≤ ε ^ 2) ∧ |f ε 0| = ε ^ 2 ∧
    min B (max 0 (Real.log (1 / (ε ^ 2)))) ≤ B) ∧
  (∀ M : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ M < max 0 (Real.log (1 / (ε ^ 2)))) := by
  intro B _ f
  constructor
  · intro ε hε he
    have d : deriv (f ε) = fun x => 2 * x := by
      funext x
      simp [f]
    have dd (x : ℝ) : deriv (deriv (f ε)) x = 2 := by
      rw [d]
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, min_le_left _ _⟩
    · intro x _
      change x ^ 2 - ε ^ 2 = 0 ↔ _
      rw [sq_sub_sq, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_comm]
    · rintro x ⟨hl, hu⟩
      rw [dd, d]
      change |x ^ 2 - ε ^ 2| ≤ 1 ∧ |2 * x| ≤ 2 ∧ |(2 : ℝ)| ≤ 2
      have hx : x ^ 2 ≤ 1 := by nlinarith
      have hs : ε ^ 2 ≤ 1 := by nlinarith
      simp only [abs_le]
      exact ⟨⟨by linarith [sq_nonneg x], by linarith [sq_nonneg ε]⟩,
        ⟨by linarith, by linarith⟩, by norm_num⟩
    · rw [d]
      exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr hε.ne')
    · rw [d]
      exact mul_ne_zero (by norm_num) hε.ne'
    · rintro x ⟨hl, hu⟩
      change |x ^ 2 - ε ^ 2| ≤ ε ^ 2
      have hx : x ^ 2 ≤ ε ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
      exact abs_le.mpr ⟨by linarith [sq_nonneg x], by linarith [sq_nonneg ε]⟩
    · simp [f, abs_of_nonneg (sq_nonneg ε)]
  · intro M
    let ε := min (1 / 4 : ℝ) (Real.exp (-(|M| + 1)))
    have hp : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
    have hl := Real.log_le_log hp (min_le_right (1 / 4 : ℝ) (Real.exp (-(|M| + 1))))
    rw [Real.log_exp] at hl
    refine ⟨ε, hp, lt_of_le_of_lt (min_le_left _ _) (by norm_num), lt_max_of_lt_right ?_⟩
    rw [one_div, Real.log_inv, Real.log_pow]
    norm_num
    unfold ε
    linarith [le_abs_self M, abs_nonneg M]

