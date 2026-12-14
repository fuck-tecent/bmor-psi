import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.Setup

/-! The primes counted by the lower linear sieve. -/

noncomputable section
namespace HBArtin

open scoped Classical in
def lowerSet (H : ℕ) : Finset ℕ :=
  (Finset.range H).filter (fun p => p.Prime ∧ p % 120 = 53 ∧
    ∀ q : ℕ, q.Prime → q ∣ ((p - 1) / 4) → (H : ℝ) ^ ((2501 : ℝ) / 10000) ≤ q)

end HBArtin
