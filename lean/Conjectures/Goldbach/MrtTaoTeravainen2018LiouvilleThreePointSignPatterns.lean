import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.Bridge
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReduction

theorem Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns : (letI := Classical.propDecidable;
∀ (s : Fin 3 → Bool) (ε : ℝ),
  0 < ε →
  ∃ X₀ : ℝ, 3 ≤ X₀ ∧
    ∀ x : ℝ, X₀ ≤ x →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun n : ℕ =>
              ∀ j : Fin 3,
                ((-1 : ℝ) ^ (Nat.primeFactorsList (n + j.val)).length) =
                  (if s j then (1 : ℝ) else (-1 : ℝ))),
          ((1 : ℝ) / (n : ℝ))) -
       ((1 : ℝ) / 8) * Real.log x| ≤
        ε * Real.log x) := by
  exact MrtTt2018.three_point_sign_patterns_of_orthog MrtTt2018.lambda_sub_lambdaQ_orthog_locQuad
