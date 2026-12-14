import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Explicit
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Conclusion

/- R. Tijdeman, On the equation of Catalan (1976), DOI 10.4064/aa-29-2-197-209.
The uniform exponent bound uses Matveev via Javier Cobos del Álamo and contributors.
Fixed odd-prime fibers use Cassels via Yao Xu and the verified Roth theorem.
The quadratic cases use Yao Xu's classical formalization. -/
theorem Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions : (letI := Classical.propDecidable;
Set.Finite {t : ℕ × ℕ × ℕ × ℕ |
  t.1 ≥ 2 ∧ t.2.1 ≥ 2 ∧ t.2.2.1 ≥ 2 ∧ t.2.2.2 ≥ 2 ∧
  (t.1 : ℤ) ^ t.2.2.1 - (t.2.1 : ℤ) ^ t.2.2.2 = 1}) := by
  obtain ⟨K,hK,h⟩ := TijdemanApproximation.exists_three_log_bound
  exact TijdemanReduction.finite_of_three_logs hK h
