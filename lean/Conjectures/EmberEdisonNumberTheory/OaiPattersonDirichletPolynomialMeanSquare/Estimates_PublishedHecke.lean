import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.Reciprocity

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 











noncomputable section
open scoped BigOperators
open Filter Asymptotics

namespace CubicFirstMoment

 

def mixedCubic (q₁ q₂ a : Eisenstein) : ℂ :=
  cubicSymbol q₁ a * star (cubicSymbol q₂ a)

theorem mixedCubic_mul {q₁ q₂ : Eisenstein}
    (h₁ : primary q₁) (h₂ : primary q₂) (a b : Eisenstein) :
    mixedCubic q₁ q₂ (a * b) = mixedCubic q₁ q₂ a * mixedCubic q₁ q₂ b := by
  simp only [mixedCubic, cubicSymbol_mul_upper h₁, cubicSymbol_mul_upper h₂, star_mul]
  ring

theorem mixedCubic_one {q₁ q₂ : Eisenstein}
    (h₁ : primary q₁) (h₂ : primary q₂) : mixedCubic q₁ q₂ 1 = 1 := by
  rw [mixedCubic, cubic_reciprocity h₁ (by norm_num [primary]),
    cubic_reciprocity h₂ (by norm_num [primary]),
    cubicSymbol_one_lower, cubicSymbol_one_lower, star_one, mul_one]

theorem mixedCubic_norm_of_coprime {q₁ q₂ a : Eisenstein}
    (h₁ : primary q₁) (h₂ : primary q₂) (ha : IsCoprime (q₁ * q₂) a) :
    ‖mixedCubic q₁ q₂ a‖ = 1 := by
  rw [mixedCubic, norm_mul, norm_star,
    norm_cubicSymbol_of_isCoprime h₁ ha.of_mul_left_left,
    norm_cubicSymbol_of_isCoprime h₂ ha.of_mul_left_right, one_mul]

 
def MixedCubicNonprincipal (q₁ q₂ : Eisenstein) : Prop :=
  ∃ a : Eisenstein, primary a ∧ IsCoprime (q₁ * q₂) a ∧ mixedCubic q₁ q₂ a ≠ 1

 




def CubicPrimeSiegelWalfisz : Prop :=
  ∀ A D : ℝ, 0 < A → 0 < D →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 < X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        ∀ q₁ q₂ : Eisenstein,
          primary q₁ → primary q₂ → Squarefree q₁ → Squarefree q₂ →
          IsCoprime q₁ q₂ → MixedCubicNonprincipal q₁ q₂ →
          norm (q₁ * q₂) ≤ (Real.log X) ^ A →
          ‖primeCutoffSum (mixedCubic q₁ q₂) X‖ ≤ C * X / (Real.log X) ^ D

 


theorem mixedCubic_prod {ι : Type*} (s : Finset ι) (f : ι → Eisenstein)
    {q₁ q₂ : Eisenstein} (h₁ : primary q₁) (h₂ : primary q₂) :
    mixedCubic q₁ q₂ (∏ i ∈ s, f i) = ∏ i ∈ s, mixedCubic q₁ q₂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mixedCubic_one h₁ h₂]
  | @insert i s hi ih => simp [hi, mixedCubic_mul h₁ h₂, ih]

 


theorem independent_prime_tuple_character_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (supports : ι → Finset Eisenstein) (w : ι → Eisenstein → ℂ)
    {q₁ q₂ : Eisenstein} (h₁ : primary q₁) (h₂ : primary q₂) :
    (∑ f ∈ Fintype.piFinset supports,
      (∏ i, w i (f i)) * mixedCubic q₁ q₂ (∏ i, f i)) =
      ∏ i, ∑ p ∈ supports i, w i p * mixedCubic q₁ q₂ p := by
  classical
  simp_rw [mixedCubic_prod _ _ h₁ h₂, ← Finset.prod_mul_distrib]
  exact (Finset.prod_univ_sum supports (fun i p => w i p * mixedCubic q₁ q₂ p)).symm

end CubicFirstMoment

end

end OAI
