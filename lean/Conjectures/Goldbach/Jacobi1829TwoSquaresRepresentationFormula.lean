import Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula.AuthorJacobi
import Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula.Residues

theorem Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula : (letI := Classical.propDecidable;
∀ n : ℕ, 1 ≤ n →
  (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)} : ℤ) =
    4 * ((((Nat.divisors n).filter (fun d : ℕ => d % 4 = 1)).card : ℤ) -
         (((Nat.divisors n).filter (fun d : ℕ => d % 4 = 3)).card : ℤ))) := by
  classical
  intro n hn
  have h := (SumSquares.pair_card_jacobi n hn).trans
    (congrArg (fun z : ℤ => 4 * z) (Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula.character_sum_eq_counts n.divisors))
  convert! h using 1 <;> congr! 8
