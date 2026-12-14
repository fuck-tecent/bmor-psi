import Conjectures.Goldbach.OaildGoldRough.FI.APDefs
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/APCommonDefs.lean, Apache-2.0. -/

/-!
# Common bilinear test with a moving endpoint

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 010 and
011, commit ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).

The dyadic mesh depends on H. The product of the upper bounds in a
retained cell must lie strictly below the actual target L.
-/

noncomputable section
namespace FIGold
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

def APTest (J k L : ℕ) (x : ℝ) (F : ArithmeticFunction ℝ) (C : ℝ) : Prop :=
  ∀ α β : ℕ → ℝ, APFactor J k x α β →
    ∀ u v : ℕ → ℂ, (∀ a, ‖u a‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) →
    ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k))
       (fun r => apCentered L r F) α (r3SmallBeta (2^k) β) u v‖ ≤ C

def APCommonAt (J P A k L : ℕ) : Prop :=
  let H : ℕ := 2^k
  ∀ d : ℕ, d = 2 ∨ d = 4 → ∀ (p : Fin d → ℕ × ℕ) (t : Finset (Fin d)) (j : Fin d),
    R3Grouping H P univ p t j →
    (1 + r3Rho H (P+2)) ^ (2 * (univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size H (P+2) (p i)) < L →
    ∀ (f g : Fin d → ℕ → ℝ), (∀ i, R4Kind (f i)) → (∀ i, R4Kind (g i)) →
    APTest J k L (r4X H (r3N H P p t))
      (r3LongSide H (P+2) p univ t f g * r3ShortSide H (P+2) p t g)
      (((H:ℝ)/(Real.log H)^A)/2)

def APCommon : Prop :=
  DirichletGRH → ∀ J P A : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k → APCommonAt J P A k L

end FIGold
