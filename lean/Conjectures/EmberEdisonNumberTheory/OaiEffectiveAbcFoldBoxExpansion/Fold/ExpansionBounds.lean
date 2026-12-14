import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part092ExpansionMain

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/ExpansionBounds.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

variable (p : Params) {I : Type}

 
def labelCost (a b : ℝ) : Option I → ℝ
  | none => a
  | some _ => b

@[simp] theorem labelCost_none (a b : ℝ) : labelCost (I := I) a b none = a := rfl
@[simp] theorem labelCost_some (a b : ℝ) (i : I) : labelCost a b (some i) = b := rfl

 
set_option maxRecDepth 8192 in
def CanMove (R : Routing (G p.s ℤ) (Option I → ℝ)) : Prop :=
  ∀ σ : ℝ, 1 / p.X ^ 510 ≤ σ → σ ≤ p.σ.a / (2 * (p.s : ℝ)^3) →
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (p.s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * p.q ∧
      ∀ (i : Fin p.s) (g : G p.s ℤ) (t : ℤ),
        R.ride (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
          (fun j => g * simple i (t + j.1.val))
          (labelCost (10 * m * ν * log (2 + m + |(t : ℝ)|)) (p.q * p.X^600))
          (10 * (p.s : ℝ)^3 * σ / p.σ.a + 1 / p.X^40)

 
set_option maxRecDepth 8192 in
def CanExpand (R : Routing (G p.s ℤ) (Option I → ℝ)) : Prop :=
  ∀ (A : ℝ) (j : ℕ) (B : ℝ), (p.s : ℝ)^56 ≤ A → A ≤ (p.s : ℝ)^220 →
    B = Expansion.level p.s A j → B ≤ p.X^1000 →
      ∃ D : ℕ, log D ≤ p.X^1100 ∧
        Routing.Shuttle R (fun g : Box p.s A => g.val) (fun g : Box p.s B => g.val)
          (labelCost (p.q * B * exp A) (p.q * p.X^610))
          (2 * exp (-A / (64 * p.s))) D

end OAI.NumberTheory.ABC.Effective.Fold
