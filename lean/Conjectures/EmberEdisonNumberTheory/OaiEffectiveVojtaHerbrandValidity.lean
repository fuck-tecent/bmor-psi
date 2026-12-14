import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandGroundTerms
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandValidity.HerbrandSearch_Computability

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandValidity :
    (∀ (c : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Clock) (φ ψ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (p : ℕ × ℕ),
      (∃ n : ℕ, OAI.NumberTheory.EffectiveVojta.HerbrandSearch.check c φ ψ p n = true) ↔
        ∀ w : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.World, φ.eval w [] →
          ψ.eval w [c.num w p.1, c.num w p.2]) := by
  exact OAI.NumberTheory.EffectiveVojta.HerbrandSearch.exists_check
