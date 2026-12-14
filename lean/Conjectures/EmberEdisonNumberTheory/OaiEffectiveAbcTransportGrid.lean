import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part092ExpansionMain
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcTransportGrid.Fold.BoxScales

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/BoxScales.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcTransportGrid : (by
  classical
  exact ∀ p : OAI.NumberTheory.ABC.Effective.Params, ∃ start hub far pad : ℝ,
    (∃ j, hub = OAI.NumberTheory.ABC.Transport.Expansion.level p.s start j) ∧
    (∃ j, far = OAI.NumberTheory.ABC.Transport.Expansion.level p.s hub j) ∧
    (∃ j, pad = OAI.NumberTheory.ABC.Transport.Expansion.level p.s hub j) ∧
    start = 512 * (p.s : ℝ) ^ 196 ∧
    (p.s : ℝ) ^ 214 ≤ hub ∧ hub ≤ 2 * (p.s : ℝ) ^ 214 ∧
    10 * p.H / p.k ≤ far ∧ far ≤ 2 * (10 * p.H / p.k) ∧
    p.X ^ 100 ≤ pad ∧ pad ≤ 2 * p.X ^ 100) := by
  intro p
  obtain ⟨scales⟩ := OAI.NumberTheory.ABC.Effective.Fold.plan p
  exact ⟨scales.start, scales.hub, scales.far, scales.pad, scales.grid_hub,
    scales.grid_far, scales.grid_pad, scales.bounds⟩
