import Conjectures.EmberEdisonNumberTheory.OaiCubicGramJacobiPrime
import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussHeckeFunctionalEquation.HeckeFunctions

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicGaussHeckeFunctionalEquation :
    (∀ (q : OAI.CubicFirstMoment.Eisenstein), q ≠ 0 →
      ∀ (χ : MulChar (OAI.CubicFirstMoment.Residues q) ℂ),
      (∀ J : Ideal (OAI.CubicFirstMoment.Residues q), (∃ ρ : MulChar ((OAI.CubicFirstMoment.Residues q) ⧸ J) ℂ,
        ∀ u : (OAI.CubicFirstMoment.Residues q)ˣ, ρ (Ideal.Quotient.mk J u) = χ u) → J = ⊥) → χ ≠ 1 →
      let scale : ℝ := 2 / (Real.sqrt 3 * Real.sqrt (OAI.CubicFirstMoment.norm q))
      let theta := fun (ρ : MulChar (OAI.CubicFirstMoment.Residues q) ℂ) (t : ℝ) =>
        tsum (fun a : OAI.CubicFirstMoment.Eisenstein => ρ (Ideal.Quotient.mk (OAI.CubicFirstMoment.modulus q) a) *
          Complex.exp (-(Real.pi : ℂ) * (scale * t : ℝ) * (OAI.CubicFirstMoment.norm a : ℂ)))
      let L := fun ρ s => (1/6 : ℂ) * mellin (theta ρ) s
      Differentiable ℂ (L χ) ∧ ∃ w : ℂ, ‖w‖ = 1 ∧
        ∀ s : ℂ, L χ s = w * L χ⁻¹ (1 - s)) := by
  intro q hq χ hχ hn
  refine ⟨OAI.CubicFirstMoment.HeckeTheta.completedHeckeMellin_entire q hq χ hχ hn,
    OAI.CubicFirstMoment.HeckeTheta.heckeRootNumber q hq χ, OAI.CubicFirstMoment.HeckeTheta.heckeRootNumber_norm q hq χ hχ, ?_⟩
  exact OAI.CubicFirstMoment.HeckeTheta.completedHeckeMellin_functional_equation q hq χ hχ hn
