import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll
import Conjectures.Goldbach.Anon05Joint.AjCentral
import Conjectures.Goldbach.Anon05Joint.AjALarge
import Conjectures.Goldbach.Anon05Joint.AjSFourier

/- Joint local limit law for total prime factor counts.
   OurGoldbachProofs, Two-point Elliott correlations and local limits
   in the Gaussian integers, sections 9 and 10, revision 66d7489.

   Estimate the characteristic function on the square of radius
   U^(-7/16) using the two independent phase parameters of the
   congruence recursion. A cubic expansion suffices on this square.
   Use phase repulsion on the larger frequency elsewhere. Apply the
   one dimensional inversion and Gaussian transform in each variable.
   Aj05Aux contains the needed proofs from our simultaneous work on
   total prime factor differences, included here for independence. -/

theorem Conjectures.Goldbach.Anon05Joint : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let F := fun x y : ℤ => ((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).card : ℤ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ a b : ℤ, |((((S X).filter (fun z => F z.1 z.2 = a ∧ F (z.1+1) z.2 = b)).card : ℝ)/(S X).card) - Real.exp (-(((a : ℝ)-U X)^2+((b : ℝ)-U X)^2)/(2*U X))/(2*Real.pi*U X)| ≤ C / (U X)^(9/8 : ℝ)) := by
  exact Aj05.fourier (Aj05.large Conjectures.Goldbach.Ogp05DiskAll) Aj05.central
