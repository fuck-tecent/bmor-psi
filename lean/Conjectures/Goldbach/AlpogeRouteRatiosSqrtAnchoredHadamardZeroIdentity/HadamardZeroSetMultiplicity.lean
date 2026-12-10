import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardZeroSet

/- Adapted from the linnik-69-slab reference proof by JiangZhexin. Copyright (c) 2026 Nicholas Bulka. All rights reserved. Apache-2.0. -/
open scoped BigOperators

namespace Hadamard

structure ZeroSetMultiplicity (f : ℂ → ℂ) extends ZeroSet f where
  
  mult : Zero → ℕ
  
  mult_pos : ∀ ρ : Zero, 0 < mult ρ

namespace ZeroSetMultiplicity

variable {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f)

def ZeroWithMultiplicity : Type := Σ ρ : Z.Zero, Fin (Z.mult ρ)

def zWithMultiplicity : Z.ZeroWithMultiplicity → ℂ := fun i => Z.z i.1

@[simp] lemma zWithMultiplicity_mk (ρ : Z.Zero) (k : Fin (Z.mult ρ)) :
    Z.zWithMultiplicity ⟨ρ, k⟩ = Z.z ρ := rfl

noncomputable def canonicalProductZeroSetMultiplicity [Countable Z.Zero] (s : ℂ) : ℂ :=
  ∏' i : Z.ZeroWithMultiplicity, weierstrass_E 1 (s / Z.zWithMultiplicity i)

end ZeroSetMultiplicity

end Hadamard
