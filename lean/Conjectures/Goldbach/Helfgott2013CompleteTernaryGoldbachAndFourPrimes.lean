import Mathlib
import Main
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Assemble
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Finite
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Reduction

theorem Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes : (letI := Classical.propDecidable;
(∀ N : ℕ, 7 ≤ N → N % 2 = 1 →
  ∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N, ∃ p₃ ∈ Finset.Icc 2 N,
    p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N) ∧
(∀ N : ℕ, 8 ≤ N → N % 2 = 0 →
  ∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N,
    ∃ p₃ ∈ Finset.Icc 2 N, ∃ p₄ ∈ Finset.Icc 2 N,
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧ p₁ + p₂ + p₃ + p₄ = N) ∧
(∀ N : ℕ, 4 ≤ N →
  (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + p₂ = N) ∨
  (∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N) ∨
  (∃ p₁ p₂ p₃ p₄ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧ p₁ + p₂ + p₃ + p₄ = N))) := by
  apply CompleteTernaryReduction.finish
  refine CompleteTernaryReduction.assemble_ranges (B := 625000000000)
    (T := 20000000000000000000) ?_ ?_ ?_
  · intro e he hl hu
    exact Or.inl (ExactBinary.binary_all e he hl hu)
  · intro n _ hl hu ho
    obtain ⟨p, hp, htwo, hlo, hhi⟩ := FourPrime.handoff_window riemannHypothesis hl hu.le
    have he := Nat.Odd.sub_odd (Nat.odd_iff.mpr ho) (hp.odd_of_ne_two (by omega))
    exact ⟨p, hp, by omega, ExactBinary.binary_all (n-p) he (by omega) (by omega)⟩
  · intro n hn ho
    exact FourPrime.upper_triples riemannHypothesis LFunction_eq_zero_re_of_isPrimitive
      n hn (Nat.odd_iff.mpr ho)
