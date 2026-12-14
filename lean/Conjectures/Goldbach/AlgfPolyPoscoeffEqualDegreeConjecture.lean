import Mathlib
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Dispatch
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FiniteRange

theorem Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture : (by
  classical
  exact ∀ f : Polynomial ℤ, 1 ≤ f.natDegree →
    (∀ k : ℕ, k ≤ f.natDegree → 3 ≤ f.coeff k) →
    ∃ g h : Polynomial ℤ,
      g.natDegree = f.natDegree ∧ h.natDegree = f.natDegree ∧
      (∀ k : ℕ, k ≤ f.natDegree → 1 ≤ g.coeff k ∧ 1 ≤ h.coeff k) ∧
      Irreducible g ∧ Irreducible h ∧ g + h = f) := by
  intro f hn hc
  exact PosSplit.split_of_covered PosSplit.Middle.all_covered hn ⟨rfl,hc⟩
