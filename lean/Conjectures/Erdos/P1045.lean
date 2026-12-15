import Mathlib
import Conjectures.Erdos.P1045.Defs
import Conjectures.Erdos.P1045.MainReduction
import Conjectures.Erdos.P1045.SmallSolved
import Conjectures.Erdos.P1045.ProfileSolved

theorem Conjectures.Erdos.P1045 : ((
letI := Classical.propDecidable;
∀ n : ℕ, Odd n → 3 ≤ n →
  ∀ z : Fin n → ℂ, (∀ i j : Fin n, ‖z i - z j‖ ≤ 2) →
    (∏ i : Fin n, ∏ j : Fin n, if i = j then (1 : ℝ) else ‖z i - z j‖) ≤
      (1 / Real.cos (Real.pi / (2 * (n : ℝ)))) ^ (n * (n - 1)) *
        ∏ i : Fin n, ∏ j : Fin n, if i = j then (1 : ℝ) else
          ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i : ℕ) : ℂ) / (n : ℂ)) -
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℕ) : ℂ) / (n : ℂ))‖
)) := by
  apply Conjectures.Erdos.P1045.MainReduction.main_from_row_criterion
  intro n ho h5
  by_cases hs : n ≤ 323
  · exact Conjectures.Erdos.P1045.SmallSolved.small_solved n ho h5 hs
  · exact Conjectures.Erdos.P1045.ProfileSolved.profile_solved n ho (by omega)
