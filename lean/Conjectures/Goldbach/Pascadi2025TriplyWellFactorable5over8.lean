import Mathlib
import Main
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base071
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime078
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Global079

/-
Fixed-residue dispersion with triply well-factorable coefficients.
Approach adapted from Alexandru Pascadi, arXiv:2505.00653v2, section 4,
and James Maynard, arXiv:2006.07088, section 6.
Includes adaptations of the Goldbach-Proofs contributors' sieve and
distribution lemmas and of the Erdos287 contributors' ClassicalDI,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef. Apache-2.0, see LICENSE.
-/

theorem Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8 : (letI := Classical.propDecidable; ∀ (a : ℕ) (ε A : ℝ), 1 ≤ a → 0 < ε → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), Real.exp 2 ≤ x → let Q : ℝ := x ^ ((5 : ℝ) / 8 - ε); ∀ (lam : ℕ → ℝ), (∀ d : ℕ, (d = 0 ∨ Q < (d : ℝ)) → lam d = 0) → (∀ (R S T : ℝ), 1 ≤ R → 1 ≤ S → 1 ≤ T → R * S * T = Q → ∃ (α β γ : ℕ → ℝ), (∀ n : ℕ, |α n| ≤ 1 ∧ (n = 0 ∨ R < (n : ℝ) → α n = 0)) ∧ (∀ n : ℕ, |β n| ≤ 1 ∧ (n = 0 ∨ S < (n : ℝ) → β n = 0)) ∧ (∀ n : ℕ, |γ n| ≤ 1 ∧ (n = 0 ∨ T < (n : ℝ) → γ n = 0)) ∧ (∀ d : ℕ, 1 ≤ d → lam d = ∑ r ∈ d.divisors, ∑ s ∈ (d / r).divisors, α r * β s * γ (d / r / s))) → |∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d => Nat.Coprime d a), lam d * ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % d = a % d), ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ))| ≤ C * x / (Real.log x) ^ A) := by
  apply Pascal.Global.frozen_of_final_natural
  apply Pascal.Global.final_natural_of_centered
  apply Pascal.Global.global_centered_of_shell
  intro a A ha η hη hη'
  exact Pascal.Prime.eventually_hb_shell LFunction_eq_zero_re
    Pascal.pascadi_typeII a A ha hη hη'
