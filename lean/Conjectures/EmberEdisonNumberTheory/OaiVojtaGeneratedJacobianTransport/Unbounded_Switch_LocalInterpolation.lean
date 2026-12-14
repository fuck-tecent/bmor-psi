import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianTransport.Unbounded_Switch_AsymptoticBounds
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_Interpolation

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Filter

namespace Stage

variable {I : Type} {s : Stage} {J : Finset s.K}

 

def AtStates (σ : J → Bool) (a : Bool) (g : J → s.K → s.K) : Prop :=
  (∀ j, Specializes (some (state (σ j))) (g j) j) ∧
  (∀ j, σ j = a → Specializes none (g j) j)

 



def SwitchTo (x : I → s.K) (σ : J → Bool) (g : J → s.K → s.K) (t : s.K) : Prop :=
  ∃ (y : I → s.K) (d : s.K) (Z : Set s.K), d ≠ 0 ∧ Pays x t (extend y t) d Z ∧
    ∀ L : Finset s.K, ↑L ⊆ Z → ∃ T : Finset s.K,
      L ⊆ T ∧ (∀ j, ∃ z ∈ T, d * z = g j t / (t - state (σ j))) ∧
      Good (extend y t) T

 
def CanSwitch (s : Stage) : Prop :=
  ∀ {I : Type} [Fintype I] {x : I → s.K} {J : Finset s.K}, (∀ j ∈ J, j ≠ 0) →
    ∀ σ : J → Bool,
      (∀ a, ∃ g, AtStates σ a g ∧ ∀ᶠ t in cocountable, SwitchTo x σ g t) →
      Good x J

end Stage
end OAI.NumberTheory.Vojta.Unbounded.Switch
