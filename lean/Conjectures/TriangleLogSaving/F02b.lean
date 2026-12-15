import Mathlib

theorem Conjectures.TriangleLogSaving.F02b : (∀ (a b : ℤ) (q r Q : ℕ), 0 < q → 0 < r → q ≤ Q → r ≤ Q →
 (a : ℝ) / q ≠ (b : ℝ) / r →
 1 / (Q : ℝ)^2 ≤ |(a : ℝ) / q - (b : ℝ) / r|) := by
  intro a b q r Q hq hr hqQ hrQ hne
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hQpos : (0 : ℝ) < Q := lt_of_lt_of_le hqR (by exact_mod_cast hqQ)
  have hdenpos : (0 : ℝ) < (q : ℝ) * (r : ℝ) := mul_pos hqR hrR
  have hne_int : a * (r : ℤ) - b * (q : ℤ) ≠ 0 := by
    intro h0
    apply hne
    have hreal : (a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ) = 0 := by
      have := congrArg (fun x : ℤ => (x : ℝ)) h0
      push_cast at this
      exact this
    have hEq : (a : ℝ) * (r : ℝ) = (b : ℝ) * (q : ℝ) := by linarith
    field_simp [hqR.ne', hrR.ne']
    rw [mul_comm (q : ℝ) (b : ℝ)]
    exact hEq
  have hnum_int : (1 : ℤ) ≤ |a * (r : ℤ) - b * (q : ℤ)| := by
    exact Int.one_le_abs hne_int
  have hnum : (1 : ℝ) ≤ |(a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)| := by
    have := hnum_int
    have hcast : ((|a * (r : ℤ) - b * (q : ℤ)| : ℤ) : ℝ) =
        |(a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)| := by
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast hnum_int
  have hdiff : (a : ℝ) / q - (b : ℝ) / r =
      ((a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)) / ((q : ℝ) * (r : ℝ)) := by
    field_simp [hqR.ne', hrR.ne']
  rw [hdiff, abs_div, abs_of_pos hdenpos]
  have hqr_le : (q : ℝ) * (r : ℝ) ≤ (Q : ℝ)^2 := by
    have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hrQ' : (r : ℝ) ≤ Q := by exact_mod_cast hrQ
    nlinarith [hqR, hrR, hQpos]
  have h1 : 1 / (Q : ℝ)^2 ≤ 1 / ((q : ℝ) * (r : ℝ)) :=
    one_div_le_one_div_of_le hdenpos hqr_le
  have h2 : 1 / ((q : ℝ) * (r : ℝ)) ≤
      |(a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)| / ((q : ℝ) * (r : ℝ)) := by
    exact div_le_div_of_nonneg_right hnum hdenpos.le
  exact le_trans h1 h2
