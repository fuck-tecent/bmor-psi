import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSquarefreeNorm
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.CharacterGram

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate :
    (by
  classical
  exact
    let dyad := fun P (p : OAI.CubicFirstMoment.Eisenstein) =>
      OAI.CubicFirstMoment.primary p ∧ Squarefree p ∧ P ≤ OAI.CubicFirstMoment.norm p ∧ OAI.CubicFirstMoment.norm p < 2 * P
    let gram := fun (p q : OAI.CubicFirstMoment.Eisenstein) (W : ℝ → ℂ) (Z : ℝ) =>
      tsum (fun n : OAI.CubicFirstMoment.Eisenstein => if OAI.CubicFirstMoment.primary n then
        W (OAI.CubicFirstMoment.norm n / Z) * OAI.CubicFirstMoment.cubicSymbol p n * star (OAI.CubicFirstMoment.cubicSymbol q n) else 0)
    ∀ (W : ℝ → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W →
      HasCompactSupport W → tsupport W ⊆ Set.Ioi (0 : ℝ) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (P Z : ℝ) (p : OAI.CubicFirstMoment.Eisenstein), 1 ≤ P → 1 ≤ Z → dyad P p →
          tsum (fun q : OAI.CubicFirstMoment.Eisenstein => if dyad P q ∧ q ≠ p then ‖gram p q W Z‖^2 else 0) ≤
            C * (P*Z)^ε * Z * (P + (P^3/Z)^(2/3 : ℝ))) := by
  intro dyad gram W hdiff hsupport hpositive ε hε
  obtain ⟨C, hC, bound⟩ := OAI.CubicFirstMoment.characterGram W hdiff hsupport hpositive ε hε
  refine ⟨C, hC, ?_⟩
  intro P Z p hP hZ hp
  have hp' : OAI.CubicFirstMoment.gramDyad P p := hp
  have hkernel (q : OAI.CubicFirstMoment.Eisenstein) :
      gram p q W Z = OAI.CubicFirstMoment.primaryCharacterGram p q W Z := by
    dsimp only [gram, OAI.CubicFirstMoment.primaryCharacterGram]
  refine le_trans ?_ (bound P Z p hP hZ hp')
  apply le_of_eq
  apply tsum_congr
  intro q
  by_cases hq : OAI.CubicFirstMoment.gramDyad P q ∧ q ≠ p
  · have hq' : dyad P q ∧ q ≠ p := hq
    simp only [if_pos hq, if_pos hq', hkernel q]
  · have hq' : ¬ (dyad P q ∧ q ≠ p) := hq
    simp only [if_neg hq, if_neg hq']
