import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll
import Conjectures.Goldbach.Anon05Sign.AsPFinish
import Conjectures.Goldbach.Anon05Sign.AsPDist
import Conjectures.Goldbach.Anon05Sign.AsALow
import Conjectures.Goldbach.Anon05Sign.AsSMedium
import Conjectures.Goldbach.Anon05Sign.AsHigh

/- Four Liouville patterns in a Gaussian disk.
   Based on OurGoldbachProofs, Two-point Elliott correlations and local
   limits in the Gaussian integers, sections 9 and 11.1, revision 66d7489.

   AsALow pairs the prime intervals in logarithmic coordinates at y and
   2y, applying Gaussian Siegel-Walfisz in each residue class. For the
   other ranges AsLoss squares the twist. AsPLarge compares finite
   harmonic sums to force a large mean on a disk if prime loss is small.
   AsSMedium uses three lattice shears or a dilation. AsHigh averages
   bilinear shifts in perpendicular directions, so that at each outer
   lattice point one of the two directions admits the estimate AsSBilin.
   AsPDist combines these bounds. AsPFinish and AsAReduce then apply
   the disk correlation theorem to the three nonconstant indicator terms. -/

theorem Conjectures.Goldbach.Anon05Sign : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let Z := fun z : ℤ × ℤ => (⟨z.1,z.2⟩ : GaussianInt)
    let l := fun z : GaussianInt => (-1 : ℤ)^(UniqueFactorizationMonoid.factors z).card
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let T := S X
    ∀ s t : ℤ, |s| = 1 → |t| = 1 → |((T.filter (fun z => l (Z z) = s ∧ l (Z z+1) = t)).card : ℝ)/T.card - 1/4| ≤ C / (Real.log X)^γ) := by
  exact As05.finish Conjectures.Goldbach.Ogp05DiskAll
    (As05.distinct_bound As05.lowRadial As05.medium As05.high)
