import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelCore

/-!
# GRH Smooth-Rough Model `Λ_Q`: U3 Pseudorandomness and Exponential-Sum Cancellation

Thin wrapper connecting the pure-Mathlib `GrhRoughModelCore` to the verified GRH theorem
`LFunction_eq_zero_re` (from `Main`), `Conjectures.Goldbach.GrhProgressionError`, and
`Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum`.
-/

namespace MrtTt2018

open Finset Real Complex

noncomputable section

/-- Under GRH, `Λ - Λ_Q` exhibits uniform exponential-sum cancellation
`≪ exp(-c (log N)^(1/10))` across all frequencies `α : ℝ`. -/
theorem grh_lambda_sub_lambdaQ_exp_sum :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 16 ≤ N → ∀ (α : ℝ),
        ‖((N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            (((ArithmeticFunction.vonMangoldt n - lambdaQ (roughQ N) n : ℝ) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ)))‖ ≤
          C * Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) :=
  grh_lambda_sub_lambdaQ_exp_sum_core
    (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
    Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum.1

end

end MrtTt2018
