import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.Setup

/-! The three-prime contribution removed from the lower sieve. -/

noncomputable section
namespace HBArtin

open scoped Classical in
def switchSet (H : ℕ) : Finset ℕ :=
  (Finset.range H).filter (fun p => p.Prime ∧ p % 120 = 53 ∧
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧
      (H : ℝ) ^ ((1 : ℝ) / 4) ≤ a ∧ (H : ℝ) ^ ((1 : ℝ) / 4) ≤ b ∧
      (H : ℝ) ^ ((1 : ℝ) / 4) ≤ c ∧ (p - 1) / 4 = a * b * c)

end HBArtin
