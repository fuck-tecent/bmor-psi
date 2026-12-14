import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Reduction
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Differences

/-!
# Splitting traceless Eisenstein matrices into two with prime determinant

Use the form Z² + UV, whose sign is immaterial for primality.
After an integral change of variables we may prescribe both upper
off-diagonal entries to be the same nonzero a. If the first diagonal
parameter is t, the two desired primes p and q can be taken with

  p - q = t² + (z - t)² + a v,      p ≡ t² mod a.

The local choice of a progression t = r + m s makes both prime
residues invertible. The modulus m is a multiple of a and of W!.
The latter condition disposes of the small primes uniformly.

The proof of the prime difference assertion uses the existing
number field estimates in AgfImagQnegTwentythreeMitsuiTernaryTheorem.
The new average uses s = x + y. Its mixed phase has coefficient 4m²,
so an inverse bilinear estimate gives decay off the major arcs and
also at rational centers of order d after multiplication by 4m².
The latter saving is d^(-1/32). Squared local Fourier mass on the
nonzero characters modulo a rational prime p is at most 8/p.
Consequently the absolute contribution outside the subgroup killed
by m is arbitrarily small relative to the main term for large W.

On the subgroup the phases cancel. An exact translation identity on
a finite grid and a Lipschitz estimate for the box weights give a
positive lower bound after choosing the aspect ratio. The analytic
errors tend to zero for these fixed choices.

Sources for the field, character and local calculations are credited
in the individual modules. The two analytic inputs for primes are
N23Main.major with prime-power removal and CMGold.pSum_parseval_bound.
-/

theorem Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture : (by
  classical
  exact
    let R3 := QuadraticAlgebra ℤ (-1) 1
    ∀ z u v : R3,
      ∃ z₁ u₁ v₁ z₂ u₂ v₂ : R3,
        Prime (- z₁ ^ 2 - u₁ * v₁) ∧ Prime (- z₂ ^ 2 - u₂ * v₂) ∧
        z₁ + z₂ = z ∧ u₁ + u₂ = u ∧ v₁ + v₂ = v) := by
  exact SLEis.from_differences SLEis.differences
