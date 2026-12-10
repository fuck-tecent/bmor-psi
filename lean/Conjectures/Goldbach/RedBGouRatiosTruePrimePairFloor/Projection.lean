import Conjectures.Goldbach.GouPrimitiveConductorProjection
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Objects

/-!
Paper (2.12), taken from the verified module `GouPrimitiveConductorProjection`, in named form.
-/

namespace GouB2

/-- Paper (2.12): `Σ_{q ∣ N} φ*(q) K_q(h) = φ(N) S(h) [N ∣ h, h even]`. -/
theorem projection (N h : ℕ) (hN : 0 < N) (hh : 0 < h) :
    (∑ q ∈ N.divisors, (phiStar q : ℝ) * Kq q h) =
      if N ∣ h ∧ Even h then (Nat.totient N : ℝ) * SS h else 0 := by
  classical
  have key := Conjectures.Goldbach.GouPrimitiveConductorProjection
  exact key N h hN hh

end GouB2
