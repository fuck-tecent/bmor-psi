import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedZeroDefs

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedW.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# A rectangular estimate in one reduced class

The factorization and physical bounds are those of logtrusoul's
Dyadic2kLitHighModulusGhClosure Part011 (Apache-2.0). We put the short
variable into a fixed class only after requiring distribution of the
full short variable.
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter Goldbach.Dyadic2k.HighModulus

def artinForm (H Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) (piece : ℕ → ℝ) : ℂ :=
  ∑ q ∈ artinBand Q, ∑ d ∈ artinDs H D, ∑ r ∈ r4Rs H R,
    γ q d * ell d r * (piece (q*(d*r)) : ℂ)

def FixedWAt (J P a k : ℕ) (Good : R4Condition) : Prop :=
  let H : ℕ := 2^k
  ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Good H N A →
    ∀ j : ℕ, j < 120 → Nat.Coprime j 120 →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    (R:ℝ) ≤ (H:ℝ)^(55/100-r4X H N) →
    ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell →
    ‖artinForm H Q D R γ ell (r4Rect 1 M N B (onClass j A))‖ ≤ (H:ℝ)/(Real.log H)^a

def FixedW : Prop :=
  DirichletGRH → ∀ J P a : ℕ, ∃ Good : R4Condition,
    R4Available Good ∧ ∀ᶠ k : ℕ in atTop, FixedWAt J P a k Good

theorem restricted_physical {H P M N : ℕ} {B A : ℕ → ℝ} (hp : R4Physical H P M N B A)
    (j : ℕ) : R4Physical H P M N B (onClass j A) := by
  have h (n : ℕ) (ha : onClass j A n ≠ 0) : A n ≠ 0 := by
    intro he
    exact ha (by simp [onClass, he])
  refine ⟨hp.short,hp.order,hp.lower,hp.upper,hp.exponent,hp.half,hp.left,
    fun n ha => hp.right n (h n ha), fun n m ha => hp.inside n m (h n ha),
    fun n ha => hp.rough n (h n ha), hp.longWeight, ?_⟩
  intro n
  unfold onClass
  split
  · exact hp.shortWeight n
  · rw [abs_zero]
    exact (Even.pow_nonneg (by decide : Even (4:ℕ)) _)

end HBFixedSieve
