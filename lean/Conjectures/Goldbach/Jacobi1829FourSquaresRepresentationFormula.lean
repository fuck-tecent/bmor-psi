import Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.RepresentationSeries
import Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.DivisorSeries
import Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.CuspDecay

open GoldbachJacobiFourSquares

theorem Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula : (letI := Classical.propDecidable;
∀ n : ℕ, 1 ≤ n →
  Nat.card {v : Fin 4 → ℤ // Finset.sum Finset.univ (fun i : Fin 4 => (v i) ^ 2) = (n : ℤ)} =
    8 * Finset.sum ((Nat.divisors n).filter (fun d : ℕ => ¬(4 ∣ d))) (fun d : ℕ => d)) := by
  classical
  intro n hn
  have he := coefficients_unique_qParam_two hasSum_representations (fun z => by
    rw [jacobiTheta_fourth z]
    exact hasSum_divisorCoefficient z)
  have h := congrFun he n
  rw [GoldbachJacobiFourSquares.divisorCoefficient, ite_eq_right (by omega : n ≠ 0)] at h
  rw [← GoldbachJacobiFourSquares.representations_eq n]
  norm_cast at h
  convert h using 1
  congr 1
  apply Finset.sum_congr
  · ext d
    simp only [Finset.mem_filter]
  · intro d hd
    rfl
