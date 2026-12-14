import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReadBaseline
import Conjectures.Erdos.P20.Rules

/-
SPDX-License-Identifier: Apache-2.0
See https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: selected the indicated source lemmas and grouped them, narrowed
dependencies, and ported to 4.36. The planar spectrum is constructed here
from the arithmetic tensor geometry theorem, not from the circuit route.
-/

namespace OAI.Combinatorics.Sunflower
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open scoped Classical

universe u

theorem erdosRadoSunflower (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  let s := Classical.arbitrary Tower.Stage
  obtain ⟨v,hv,_⟩ := Height.heightObstruction s.field.toSubfield s.mem
  exact erdosRadoSunflower_of_tight.{u} v hv r hr

end OAI.Combinatorics.Sunflower
