import Mathlib
import Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality

theorem Conjectures.Goldbach.ErdosTuran1948DiscrepancyInequality : (
letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ (N H : ℕ) (x : Fin N → ℝ) (a b : ℝ),
    1 ≤ N → 1 ≤ H → 0 ≤ a → a ≤ b → b ≤ 1 →
    |(((Finset.univ.filter (fun k : Fin N => a ≤ Int.fract (x k) ∧ Int.fract (x k) < b)).card : ℝ) / (N : ℝ)) - (b - a)| ≤
      C * ((1 : ℝ) / ((H : ℝ) + 1) +
        Finset.sum (Finset.Icc 1 H) (fun h =>
          (1 / (h : ℝ)) * (‖Finset.sum Finset.univ (fun k : Fin N =>
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x k : ℂ)))‖ / (N : ℝ))))
) := by
  obtain ⟨C, hC, hlib⟩ := Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality
  refine ⟨C, hC, fun N H x a b hN hH ha hab hb => ?_⟩
  have h2 := hlib N H hN hH x a b ha hab hb
  have e : ∀ h : ℕ,
      ‖(Finset.sum Finset.univ (fun n : Fin N =>
        Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * x n)))) / (N : ℂ)‖ =
      ‖Finset.sum Finset.univ (fun k : Fin N =>
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x k : ℂ)))‖ / (N : ℝ) := by
    intro h
    have hs : (Finset.sum Finset.univ (fun n : Fin N =>
        Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * x n)))) =
        Finset.sum Finset.univ (fun k : Fin N =>
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x k : ℂ))) := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [Complex.ofReal_natCast, mul_assoc (2 * (Real.pi : ℂ) * Complex.I)]
    rw [hs, norm_div, Complex.norm_natCast]
  simp only [e] at h2
  exact h2
