import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7EmbBox

/-! Shared definitions for Chen's switched (bilinear) sieve term in the thin box `boxW w`.

* `IsChenBimoduleK y m`: `m = primary (q₂ * q₃)` for primary primes `y ≤ N q₂ ≤ N q₃`.
* `chenPairs w z y`: pairs `(m, n)` with `n ∈ boxW w`, `m ∣ n` a Chen bimodule and
  `n = m * k` for a prime `k` with `z ≤ N k < y`. -/

open NumberField CMGold
open scoped Classical

noncomputable section

namespace Shanks7

/-- `m = primary (q₂ * q₃)` with primary primes `q₂, q₃` and `y ≤ N q₂ ≤ N q₃`. -/
def IsChenBimoduleK (y : ℕ) (m : 𝓞 K7) : Prop :=
  IsPrimary m ∧ ∃ q₂ q₃ : 𝓞 K7,
    IsPrimaryPrime q₂ ∧ IsPrimaryPrime q₃ ∧
    y ≤ CMGold.nrm q₂ ∧ CMGold.nrm q₂ ≤ CMGold.nrm q₃ ∧ m = primary (q₂ * q₃)

/-- Index set of Chen's switched term inside `boxW w`. -/
def chenPairs (w : 𝓞 K7) (z y : ℕ) : Finset (𝓞 K7 × 𝓞 K7) :=
  ((kPrimaryBall (boxWXtilde w)) ×ˢ (boxW w)).filter (fun t =>
    IsChenBimoduleK y t.1 ∧ ∃ k : 𝓞 K7, Prime k ∧ z ≤ CMGold.nrm k ∧ CMGold.nrm k < y ∧
      t.2 = t.1 * k)

end Shanks7
end
