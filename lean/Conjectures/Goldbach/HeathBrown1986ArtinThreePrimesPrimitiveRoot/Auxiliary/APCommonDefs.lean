import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APDefs
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/APCommonDefs.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Joint bilinear test for the shifted arithmetic progression

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 010 and
011, commit ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

def APTest (J k : ℕ) (x : ℝ) (F : ArithmeticFunction ℝ) (C : ℝ) : Prop :=
  ∀ α β : ℕ → ℝ, APFactor J k x α β →
    ∀ u v : ℕ → ℂ, (∀ a, ‖u a‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) →
    ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k))
       (fun r => apCentered (2^k) r F) α (r3SmallBeta (2^k) β) u v‖ ≤ C

def APCommonAt (J P A k : ℕ) : Prop :=
  let H : ℕ := 2^k
  ∀ d : ℕ, d = 2 ∨ d = 4 → ∀ (p : Fin d → ℕ × ℕ) (t : Finset (Fin d)) (j : Fin d),
    R3Grouping H P univ p t j →
    ∀ (f g : Fin d → ℕ → ℝ), (∀ i, R4Kind (f i)) → (∀ i, R4Kind (g i)) →
    APTest J k (r4X H (r3N H P p t))
      (r3LongSide H (P+2) p univ t f g * r3ShortSide H (P+2) p t g)
      (((H:ℝ)/(Real.log H)^A)/2)

def APCommon : Prop :=
  DirichletGRH → ∀ J P A : ℕ, ∀ᶠ k : ℕ in atTop, APCommonAt J P A k

end HBFixedSieve
