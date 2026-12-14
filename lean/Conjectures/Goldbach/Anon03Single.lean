import Mathlib
import Conjectures.Goldbach.Anon03Single.AsOne
import Conjectures.Goldbach.Anon03Single.AsTwo
import Conjectures.Goldbach.Anon03Single.AsCombine
import Conjectures.Goldbach.Anon03Single.AsAtypical
import Conjectures.Goldbach.Anon03Single.AsOuter

theorem Conjectures.Goldbach.Anon03Single : (by
  classical
  exact
    let l := fun n : ℕ => (-1 : ℝ)^n.primeFactorsList.length
    ∀ B D ε : ℝ, 0 < B → 0 < D → 0 < ε → ε < 1/2 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ X a H h q b : ℕ, N ≤ X → X ≤ a → a+H ≤ 2*X → (X : ℝ)/(Real.log X)^D ≤ H →
    1 ≤ h → (h : ℝ) ≤ (Real.log X)^B → 1 ≤ q → (q : ℝ) ≤ (Real.log X)^B →
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → f 1 = 1 → (∀ m n, Nat.Coprime m n → f (m*n) = f m * f n) → ‖∑ n ∈ (Finset.Ico a (a+H)).filter (fun n => n % q = b % q), (f n * (l (n+h) : ℂ))‖ ≤ C * ((H : ℝ)/q) * (Real.log X)^(-1/2+ε)) := by
  exact ASingle.outer ASingle.atypical (ASingle.TI.combine ASingle.TI.typeOne ASingle.TI.typeTwo)
