import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_GeneratedExpressions
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_Ultrafield_BoundedHeight
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_ArithmeticJacobian_HeightCriterion

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

 

structure Stage where
  ι : Type
  F : ι → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  u : Ultrafilter ι
  H : ι → ℝ
  tends : Tendsto H u atTop


instance stageField (s : Stage) (i : s.ι) : Field (s.F i) := s.field i
instance stageNumberField (s : Stage) (i : s.ι) : NumberField (s.F i) := s.numberField i


namespace Stage

variable (s : Stage)

 
def K : Type := Ultrafield.bddHeight (F := s.F) s.tends

instance : Field s.K :=
  (inferInstance : Field (Ultrafield.bddHeight (F := s.F) s.tends))

def inc : s.K →+* Ultrafield s.u s.F :=
  (Ultrafield.bddHeight (F := s.F) s.tends).subtype

instance : CharZero s.K :=
  (inferInstance : CharZero (Ultrafield.bddHeight (F := s.F) s.tends))

lemma inc_range {x} :
    (∃ y, s.inc y = x) ↔ ∃ C, ∀ᶠ i in s.u, height (x.rep i) ≤ C * s.H i :=
  ⟨by rintro ⟨y, rfl⟩; exact (Ultrafield.mem_bddHeight (h := s.tends)).mp y.property,
    fun h => ⟨⟨x, Ultrafield.mem_bddHeight.mpr h⟩, rfl⟩⟩

end Stage
end OAI.NumberTheory.Vojta.Unbounded.Switch
