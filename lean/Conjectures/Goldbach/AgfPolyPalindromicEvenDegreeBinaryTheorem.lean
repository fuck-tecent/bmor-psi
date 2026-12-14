import Mathlib
import Conjectures.Goldbach.AgfPolyPalindromicEvenDegreeBinaryTheorem.Construction

theorem Conjectures.Goldbach.AgfPolyPalindromicEvenDegreeBinaryTheorem : (by
  classical
  exact ∀ (k : ℕ), 1 ≤ k → ∀ f : Polynomial ℤ,
    f.natDegree ≤ 2 * k →
    (∀ i : ℕ, i ≤ 2 * k → f.coeff i = f.coeff (2 * k - i)) →
    ∃ g h : Polynomial ℤ,
      g.natDegree = 2 * k ∧ h.natDegree = 2 * k ∧
      (∀ i : ℕ, i ≤ 2 * k → g.coeff i = g.coeff (2 * k - i)) ∧
      (∀ i : ℕ, i ≤ 2 * k → h.coeff i = h.coeff (2 * k - i)) ∧
      Irreducible g ∧ Irreducible h ∧ g + h = f) := by
  exact SesameMirror.decompose
