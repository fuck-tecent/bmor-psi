import Conjectures.Goldbach.OaildGoldRough.FI.HighDefs
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/APDefs.lean, Apache-2.0. -/

/-!
# A moving reduced residue in a dyadic block

The Heath-Brown decomposition uses the dyadic upper endpoint for its
truncation, while the convolution is evaluated only up to the even target.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure, Parts 005-009
(Apache-2.0).
-/

noncomputable section
namespace FIGold
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped ArithmeticFunction.zeta

def APFactor (J k : ℕ) (x : ℝ) (α β : ℕ → ℝ) : Prop :=
  let H : ℕ := 2 ^ k
  (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β n| ≤ (n.divisors.card : ℝ) ^ J) ∧
  (∀ n : ℕ, (⌊(H : ℝ) ^ x⌋₊ < n → α n = 0) ∧
    (⌊(H : ℝ) ^ (53 / 100 - x : ℝ)⌋₊ < n → β n = 0))

def apKernel (L r n : ℕ) : ℝ :=
  if Nat.Coprime L r then hbKernel L r n else 0

def apCentered (L r : ℕ) (F : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ (Ico 1 L).filter Odd, F n * apKernel L r n

def apSum (L : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ (Ico 1 L).filter Odd, f n * apKernel L r n

def APSaving (F : ℕ → ℕ → ℕ → ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      ((∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        APSplit J k c) →
      |weightedError (highModuliAbove (49999/100000) k) c (F (2 ^ k) L)| ≤ ε * scale k

def APValid (H L P b : ℕ) (B : ArithmeticFunction ℝ) (f : ℕ → ℝ) : Prop :=
  (∀ n ∈ Ico 1 H, |f n| ≤ Real.log H * (n.divisors.card:ℝ)^b) ∧
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ (H:ℝ) / (Real.log H)^P ∧
    ∀ n ∈ Ico 1 L, Odd n → r3Core H P n → (H:ℝ) / (Real.log H)^P < ((L-n:ℕ):ℝ) →
      n ∉ E → f n = B n

def APReduced (b : ℕ) (B : ℕ → ArithmeticFunction ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∃ f : ℕ → ℝ, APValid (2^k) L (r3Power J b) b (B (2^k)) f ∧
      ∀ c : ℕ → ℝ, APSplit J k c →
        |weightedError (highModuliAbove (49999/100000) k) c (apSum L f)| ≤ ε * scale k

def apPair (H L r : ℕ) : ℝ :=
  apCentered L r (log * truncatedMoebius (Nat.sqrt H))

def apQuad (H L r : ℕ) : ℝ :=
  let M := truncatedMoebius (Nat.sqrt H)
  apCentered L r ((log * M) * ((ζ : ArithmeticFunction ℝ) * M))

end FIGold
