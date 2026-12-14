import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.MissingFactor
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Sieve

namespace HBFixed

/-- Remove both analytic hypotheses from the exceptional-set estimate
once the location of the zeros of the pole-removed zeta functions is given. -/
theorem bad_of_zeros (herh : (∀ (F : Type) [Field F] [NumberField F],
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2))) : BadBound := by
  apply uniform_bad
  intro K fK nK
  obtain ⟨g, hg, he, hz⟩ := herh K
  exact ⟨g, hg, he, fun s hs h => (ne_of_gt hs) (hz s (by linarith) h)⟩

/-- The same base works at all sufficiently large cutoffs. We retain
the progression on which the existing sieve estimates were proved. -/
theorem two_of_estimates (est : Input) (herh : (∀ (F : Type) [Field F] [NumberField F],
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2))) :
    ∀ᶠ X : ℕ in Filter.atTop, (1/350:ℝ) * (X:ℝ) / (Real.log X)^2 ≤
      ((baseTwo X).card:ℝ) :=
  explicit_count_two est (bad_of_zeros herh)

end HBFixed
