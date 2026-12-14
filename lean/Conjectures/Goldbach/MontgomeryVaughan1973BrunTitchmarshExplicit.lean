import Mathlib
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh

theorem Conjectures.Goldbach.MontgomeryVaughan1973BrunTitchmarshExplicit : (letI := Classical.propDecidable;
∀ x q a : ℕ, 1 ≤ q → q < x → Nat.Coprime a q →
  ((((Finset.Icc 2 x).filter (fun p : ℕ => Nat.Prime p ∧ p % q = a % q)).card : ℝ)
    ≤ 2 * (x : ℝ) / ((Nat.totient q : ℝ) * Real.log ((x : ℝ) / (q : ℝ))))) := by
  intro x q a hq hx ha
  have h := Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh
    (x : ℝ) q a hq (by exact_mod_cast hx) ha
  simpa only [Nat.floor_natCast] using h
