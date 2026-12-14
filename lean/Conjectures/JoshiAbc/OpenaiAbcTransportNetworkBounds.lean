import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcTransportGrid.Fold.BoxScales
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part078BoxMain
import Conjectures.JoshiAbc.OpenaiAbcTransportNetworkBounds.Fold.NetworkBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.JoshiAbc.OpenaiAbcTransportNetworkBounds : (by
  classical
  exact ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p),
    Real.log (Fintype.card (OAI.NumberTheory.ABC.Transport.Box p.s r.start)) ≤ p.σ.B ∧
    Real.log (Fintype.card (OAI.NumberTheory.ABC.Transport.Box p.s r.hub)) ≤ p.σ.cmask * p.σ.B ∧
    2 * Real.exp (-r.start / (64 * p.s)) ≤ Real.exp (-p.σ.lam * p.σ.B) ∧
    2 * Real.exp (-r.hub / (64 * p.s)) ≤ Real.exp (-p.σ.kappa * p.σ.B) / 7 ∧
    Real.exp (-r.far / (16 * p.s)) ≤ Real.exp (-p.σ.kappa * p.σ.B) / 7 ∧
    1 / p.X ^ 50 + 1 / p.X ^ 50 ≤ Real.exp (-p.σ.kappa * p.σ.B) / 7) := by
  intro p r
  exact ⟨r.start_box, r.hub_box, r.first_leak, r.leg_leaks⟩
