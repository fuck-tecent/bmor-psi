import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.Setup

/-! # Balanced semiprime exceptions in the sieve -/

noncomputable section
namespace HBArtin

open scoped Classical in
def balanced (H : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.Icc 2 H).filter (fun p => p.Prime ∧ ∃ q r : ℕ,
    q.Prime ∧ r.Prime ∧ q ≤ r ∧ (r : ℝ) < (H : ℝ) ^ ((1 : ℝ)/2 + δ) ∧ p = 4*q*r+1)

end HBArtin
