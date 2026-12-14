import Conjectures.EmberEdisonNumberTheory.OaiPattersonEisensteinAdditiveLargeSieve.Estimates_NormSeries
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.LatticePoisson

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 













noncomputable section
open scoped BigOperators
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

namespace CubicFirstMoment

 
def huxleyPhase (q h n : Eisenstein) : ℂ :=
  let z : ℂ := (n:ℂ)*(h:ℂ)/(traceLambda*(q:ℂ))
  Complex.exp (2*(Real.pi:ℂ)*Complex.I*(z+star z))

def additiveSievePolynomial (N : Finset Eisenstein) (v : Eisenstein → ℂ)
    (q h : Eisenstein) : ℂ :=
  ∑ n ∈ N, v n*huxleyPhase q h n

def huxleyModulusMass (q : Eisenstein) (N : Finset Eisenstein)
    (v : Eisenstein → ℂ) : ℝ :=
  ∑' h : Residues q, if IsUnit h then
    ‖additiveSievePolynomial N v q (residueRepresentative q h)‖^2 else 0

def huxleySieveMass (Q Z : ℝ) (v : Eisenstein → ℂ) : ℝ :=
  ∑ q ∈ nonzeroNormBall Q, huxleyModulusMass q (nonzeroNormBall Z) v

lemma huxleyModulusMass_nonneg (q : Eisenstein) (N : Finset Eisenstein)
    (v : Eisenstein → ℂ) : 0 ≤ huxleyModulusMass q N v := by
  apply tsum_nonneg
  intro h
  split_ifs <;> positivity

 

def HuxleyAdditiveLargeSieve : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Q Z : ℝ, 1 ≤ Q → 1 ≤ Z →
    ∀ v : Eisenstein → ℂ,
      huxleySieveMass Q Z v ≤ C*(Q^2+Z)*∑ n ∈ nonzeroNormBall Z, ‖v n‖^2

lemma norm_huxleyPhase (q h n : Eisenstein) : ‖huxleyPhase q h n‖ = 1 := by
  unfold huxleyPhase
  rw [Complex.norm_exp]
  generalize (n:ℂ)*(h:ℂ)/(traceLambda*(q:ℂ)) = z
  simp [Complex.mul_re,Complex.mul_im]

end CubicFirstMoment

end

end OAI
