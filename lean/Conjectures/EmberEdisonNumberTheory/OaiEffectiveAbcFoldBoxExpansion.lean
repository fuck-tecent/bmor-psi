import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part092ExpansionMain
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldBoxExpansion.Fold.BoxExpansion

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/BoxExpansion.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldBoxExpansion : (by
  classical
  exact ∀ (p : OAI.NumberTheory.ABC.Effective.Params) {I : Type}
      (R : OAI.NumberTheory.ABC.Transport.Routing (OAI.NumberTheory.ABC.Decoder.G p.s ℤ) (Option I → ℝ)),
    (∀ σ : ℝ, 1 / p.X ^ 510 ≤ σ → σ ≤ p.σ.a / (2 * (p.s : ℝ)^3) →
      ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
        (m : ℝ) ≤ 12 * (p.s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * p.q ∧
        ∀ (i : Fin p.s) (g : OAI.NumberTheory.ABC.Decoder.G p.s ℤ) (t : ℤ),
          R.ride (fun j : Fin m × Fin ν => g * OAI.NumberTheory.ABC.Decoder.simple i (j.1.val : ℤ))
            (fun j => g * OAI.NumberTheory.ABC.Decoder.simple i (t + j.1.val))
            (fun label => label.elim (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) (fun _ => p.q * p.X^600))
            (10 * (p.s : ℝ)^3 * σ / p.σ.a + 1 / p.X^40)) →
    ∀ (A : ℝ) (j : ℕ) (B : ℝ), (p.s : ℝ)^56 ≤ A → A ≤ (p.s : ℝ)^220 →
      B = OAI.NumberTheory.ABC.Transport.Expansion.level p.s A j → B ≤ p.X^1000 →
        ∃ D : ℕ, Real.log D ≤ p.X^1100 ∧
          OAI.NumberTheory.ABC.Transport.Routing.Shuttle R
            (fun g : OAI.NumberTheory.ABC.Transport.Box p.s A => g.val) (fun g : OAI.NumberTheory.ABC.Transport.Box p.s B => g.val)
            (fun label => label.elim (p.q * B * Real.exp A) (fun _ => p.q * p.X^610))
            (2 * Real.exp (-A / (64 * p.s))) D) := by
  intro p I R h
  have labelCost_eq (a b : ℝ) :
      OAI.NumberTheory.ABC.Effective.Fold.labelCost (I := I) a b =
        (fun label : Option I => label.elim a (fun _ => b)) := by
    funext label
    cases label <;> rfl
  have move : OAI.NumberTheory.ABC.Effective.Fold.CanMove p R := by
    unfold OAI.NumberTheory.ABC.Effective.Fold.CanMove
    simpa only [labelCost_eq] using h
  have expansion := OAI.NumberTheory.ABC.Effective.Fold.expand p (R := R) move
  unfold OAI.NumberTheory.ABC.Effective.Fold.CanExpand at expansion
  simpa only [labelCost_eq] using expansion
