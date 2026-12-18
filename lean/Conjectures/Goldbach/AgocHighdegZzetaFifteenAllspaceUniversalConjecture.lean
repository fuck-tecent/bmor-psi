import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Finish

theorem Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span
      {Polynomial.X ^ 8 - Polynomial.X ^ 7 + Polynomial.X ^ 5 - Polynomial.X ^ 4 + Polynomial.X ^ 3 - Polynomial.X + 1}
    ∀ z : Polynomial ℤ ⧸ I,
      ∃ p q : Polynomial ℤ ⧸ I, Prime p ∧ Prime q ∧ p + q = z) := by
  intro I z
  exact Fifteen.represents_ringEquiv Fifteen.quotientEquiv
    (Fifteen.Aux.represents_of_last Fifteen.Aux.Sift.last (Fifteen.quotientEquiv z))
