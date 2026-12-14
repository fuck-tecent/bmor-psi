import Conjectures.EmberEdisonNumberTheory.OaiVojtaLongWittJets.Geometry_JetCounting_LongJets
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittLengthThreshold.Jacobian_WittLengthThreshold

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittLengthThreshold :
    (∀ (I : Type) [Fintype I] (m p L : ℕ) (B H K : ℝ),
      10 ≤ B → (Fintype.card I : ℝ) ≤ B → (L : ℝ) ≤ B → 0 ≤ H → H ≤ B →
      Real.exp (B ^ 8) ≤ K → Real.exp (K ^ 20) ≤ (m : ℝ) → 0 < p →
      OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I m p ((m : ℝ) ^ 3 * (p : ℝ) ^ m) L H (1 / K)) := by
  intro I _ m p L B H K hB hi hL hh hH hBK hm hp
  exact OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.atScale_explicit hB hi hL hh hH hBK hm hp
