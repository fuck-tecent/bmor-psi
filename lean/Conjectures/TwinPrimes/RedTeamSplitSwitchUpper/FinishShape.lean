import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Core
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNumbers

open Filter Finset Real ChenCore

namespace TwinSwitch.Sieve

noncomputable def rate (i : Fin 160) := 4 / theta i * (1 + charge i)

def ordinary (U V : ℕ) : Finset ℕ := (Ioc U V).filter Nat.Prime

def selected (I J : Finset ℕ) : Finset (ℕ × ℕ) :=
  (I ×ˢ J).filter (fun z => Nat.Prime (z.1 * z.2 - 2))

/-- Sieve estimate for one rectangle with an arbitrary short prime set. -/
def RectUpper : Prop :=
  ∀ i : Fin 160, ∀ η : ℝ, 0 < η →
    ∀ᶠ X : ℕ in atTop, ∀ (t : ℝ) (N U V : ℕ) (I : Finset ℕ),
      binLo i ≤ t → t ≤ binHi i →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      X ≤ 3*(N*U) → N*U ≤ 2*X →
      U ≤ V → 2*(V-U) ≤ U →
      (∀ r ∈ I, r.Prime ∧ N < r ∧ r ≤ 2*N) →
      ((selected I (ordinary U V)).card : ℝ) ≤
        ((I ×ˢ ordinary U V).card : ℝ) * ((rate i + η) * twinConst / log X)
        + X / (log X)^4

end TwinSwitch.Sieve
