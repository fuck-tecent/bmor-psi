import Mathlib
import Conjectures.Goldbach.AgfPolyNonufdZnegFiveEqualDegreeBinaryTheorem.Binary
import Conjectures.Goldbach.AgfPolyNonufdZnegFiveEqualDegreeBinaryTheorem.Inert

theorem Conjectures.Goldbach.AgfPolyNonufdZnegFiveEqualDegreeBinaryTheorem : (by
  classical
  exact ∀ (n : ℕ), 2 ≤ n → ∀ f : Polynomial (Zsqrtd (-5)),
    f.natDegree ≤ n →
    ∃ g h : Polynomial (Zsqrtd (-5)),
      g.natDegree = n ∧ h.natDegree = n ∧
      Irreducible g ∧ Irreducible h ∧ g + h = f) := by
  intro n hn f hf
  have hd := SesameQuadratic.domain
  exact SesameQuadratic.binary (show 0 < n by omega) f hf
    (SesameQuadratic.parameters (f.coeff n))
