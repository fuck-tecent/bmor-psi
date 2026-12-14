import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandValidity.HerbrandSearch_Completeness
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandGroundTerms.HerbrandSearch_Soundness

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch
open Herbrand

theorem exists_check (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) :
    (∃ n, check c φ ψ p n = true) ↔ Valid c φ ψ p :=
  ⟨fun ⟨_, h⟩ => sound h, complete⟩

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
