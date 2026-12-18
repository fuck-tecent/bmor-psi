import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part031

theorem Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture : by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span
      {Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1}
    ∀ z : Polynomial ℤ ⧸ I,
      ∃ p q : Polynomial ℤ ⧸ I, Prime p ∧ Prime q ∧ p + q = z :=
  Seven.Aux.finish Seven.Aux.Sift.last
