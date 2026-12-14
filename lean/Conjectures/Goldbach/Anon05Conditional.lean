import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll
import Conjectures.Goldbach.Anon05Conditional.AcFinish

/- Conditional Liouville patterns at shift one.
   OurGoldbachProofs, Two-point Elliott correlations and local limits
   in the Gaussian integers, section 11.1, revision 66d7489.

   Restrict both weights to squarefree elements. Prime values stay
   unchanged, so the loss estimate from Anon05Sign applies. For the
   denominator, AcShell bounds the reciprocal square mass of primary
   primes by 0.48. AcUnion and AcDensity count the excluded multiples
   on both disks, with an extra boundary term for translation. -/

theorem Conjectures.Goldbach.Anon05Conditional : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let Z := fun z : ℤ × ℤ => (⟨z.1,z.2⟩ : GaussianInt)
    let l := fun z : GaussianInt => (-1 : ℤ)^(UniqueFactorizationMonoid.factors z).card
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let T := (S X).filter (fun z => Squarefree (Z z) ∧ Squarefree (Z z + 1))
    ∀ s t : ℤ, |s| = 1 → |t| = 1 → |((T.filter (fun z => l (Z z) = s ∧ l (Z z+1) = t)).card : ℝ)/T.card - 1/4| ≤ C / (Real.log X)^γ) := by
  exact Ac05.conditional Conjectures.Goldbach.Ogp05DiskAll
