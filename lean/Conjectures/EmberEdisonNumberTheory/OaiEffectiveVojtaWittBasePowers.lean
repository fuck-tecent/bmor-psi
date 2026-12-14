import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittBasePowers.Jacobian_BasePowers

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittBasePowers :
    (∀ {ι : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] (z : ι → ℤ) (i : ι),
      let b : ℕ := p ^ (s - 1)
      let f : OAI.NumberTheory.ABC.Witt.WP ι s (ZMod p) := MvPolynomial.X (i, (0 : Fin s)) ^ b
      let c : ι → OAI.NumberTheory.ABC.Witt.W p s (ZMod p) := fun j => (z j : OAI.NumberTheory.ABC.Witt.W p s (ZMod p))
      OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) (b : ℝ) f ∧
        OAI.NumberTheory.ABC.Witt.Jet c ((b : ℝ) / 2) f (z i : OAI.NumberTheory.ABC.Witt.WP ι s (ZMod p)) ∧
        OAI.NumberTheory.ABC.Witt.waeval c f = (z i : ZMod p)) := by
  intro ι p s _ _ z i
  exact ⟨OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.deg_basePower p s i, OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.jet_basePower p s z i,
    OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.eval_basePower p s z i⟩
