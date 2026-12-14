import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/MoveCosts.lean, Apache-2.0. -/

/-!
# Variance terms for the moving residue

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 011-012
(Apache-2.0). H is the scale and L is the actual even target.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

def qBand (L Q : ℕ) := (r4Band Q).filter (fun q => Nat.Coprime L q)

def dBand (H L D : ℕ) := (r4Ds H D).filter (fun d => Nat.Coprime L d)

def moveSum (H L N Q D : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ q ∈ qBand L Q, ∑ d ∈ dBand H L D,
    ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e), f q d e

def goodCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e => (r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))).re)

def ppCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (fun _ _ => (r5PPerr M (q*d):ℂ))).re)

def badCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (r5BadJJ L M (q*d))).re)

def mixedCost (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (fun x _ => r5Mixed L M (q*d) x)).re)

def ShortUnits (L : ℕ) (A : ℕ → ℝ) := ∀ n : ℕ, A n ≠ 0 → Nat.Coprime L n

def RightUnits (L : ℕ) (ell : ℕ → ℕ → ℂ) := ∀ d r : ℕ, ell d r ≠ 0 → Nat.Coprime L r

def Inside (L : ℕ) (B A : ℕ → ℝ) := ∀ n m : ℕ, A n ≠ 0 → B m ≠ 0 → m*n < L

def MoveBound (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → ShortUnits L A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    (R:ℝ) ≤ (H:ℝ)^(53/100-r4X H N) →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
    f H L M N Q D R A ell ≤ r4V0 H M N Q D a

def moveForm (H L Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) (piece : ℕ → ℝ) : ℂ :=
  ∑ q ∈ qBand L Q, ∑ d ∈ dBand H L D, ∑ r ∈ r4Rs H R,
    γ q d * ell d r * (piece (q*(d*r)) : ℂ)

def trim (L : ℕ) (A : ℕ → ℝ) (n : ℕ) : ℝ := if Nat.Coprime L n then A n else 0

def MoveWAt (J P a k L : ℕ) (Good : R4Condition) : Prop :=
  let H : ℕ := 2^k
  ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Inside L B A → Good H N A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    (R:ℝ) ≤ (H:ℝ)^(53/100-r4X H N) →
    ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell → RightUnits L ell →
    ‖moveForm H L Q D R γ ell (r4Rect L M N B A)‖ ≤ (H:ℝ)/(Real.log H)^a

def MoveW : Prop :=
  DirichletGRH → ∀ J P a : ℕ, ∃ Good : R4Condition,
    R4Available Good ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k → MoveWAt J P a k L Good

end FIGold
