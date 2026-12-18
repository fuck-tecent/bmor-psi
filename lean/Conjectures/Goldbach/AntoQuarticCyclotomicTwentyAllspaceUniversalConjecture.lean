import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.StrictBound

theorem Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture : (by
  classical
  exact
    let P20 : Polynomial ℤ := Polynomial.X ^ 8 - Polynomial.X ^ 6 + Polynomial.X ^ 4 - Polynomial.X ^ 2 + 1
    ∀ z : Polynomial ℤ ⧸ Ideal.span ({P20} : Set (Polynomial ℤ)),
      ∃ p q : Polynomial ℤ ⧸ Ideal.span ({P20} : Set (Polynomial ℤ)),
        Prime p ∧ Prime q ∧ p + q = z) := by
  intro P20 z
  exact Twenty.represents_ringEquiv Twenty.quotientEquiv
    (Twenty.universal (Twenty.quotientEquiv z))
