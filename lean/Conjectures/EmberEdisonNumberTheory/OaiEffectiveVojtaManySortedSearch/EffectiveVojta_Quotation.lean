import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Operations
import Mathlib.Computability.Primrec.List

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
open Encodable

namespace OAI.NumberTheory.EffectiveVojta

universe u

section

 
class Named (α : Type) where
  tag : Tag

instance : Named ℕ := ⟨Tag.atom 1000119000784001424⟩
instance : Named ℤ := ⟨Tag.atom 1000114000767001418⟩
instance : Named Bool := ⟨Tag.atom 1000110001047003531004167⟩

abbrev prodTag (a b : Tag) : Tag := .join (Tag.atom 1000124001176003927004564) (.join a b)

instance {α β : Type} [Named α] [Named β] : Named (α × β) :=
  ⟨prodTag (Named.tag α) (Named.tag β)⟩

instance {α : Type} [Named α] : Named (List α) := ⟨.join (Tag.atom 1000120001131003769004403) (Named.tag α)⟩

variable {C : Type u}

 
abbrev Fam.quote (α : Type) [Nonempty α] [Named α] : Fam C :=
  ⟨Named.tag α, fun _ => α, fun _ => inferInstance⟩

abbrev Fam.prod (A B : Fam C) : Fam C :=
  ⟨prodTag A.tag B.tag, fun c => A c × B c, fun c => Nonempty.map2 Prod.mk (A.nonempty c) (B.nonempty c)⟩

def ManySortedModel.pair (M : ManySortedModel C) {A B : Fam C} (x : M.ty A) (y : M.ty B) : M.ty (A.prod B) :=
  M.fn (Fam.arr (A) (Fam.arr (B) (A.prod B))) (Tag.atom 386767332011054140219595653) (fun _ => Prod.mk) x y

def ManySortedModel.boolTrue (M : ManySortedModel C) : M.ty (.quote Bool) :=
  M.fn _ (Tag.atom 392888126149290850255345296) (fun _ => true)

def ManySortedModel.boolFalse (M : ManySortedModel C) : M.ty (.quote Bool) :=
  M.fn _ (Tag.atom 546725365303224334299325551) (fun _ => false)

end

namespace ManySortedModel

 
noncomputable def decodeD (α : Type) [Primcodable α] [Nonempty α] (n : ℕ) : α :=
  (decode n).getD (Classical.choice inferInstance)

variable {C : Type u} {α : Type} [Primcodable α] [Nonempty α]

@[simp] theorem decodeD_encode (x : α) :
    decodeD α (encode x) = x := by simp [decodeD]

variable [Named α]

 
noncomputable def quote (M : ManySortedModel C) (x : α) : M.ty (.quote α) :=
  M.fn (Fam.arr (.nat) (.quote α)) (Tag.atom 148945656626621017657399521) (fun _ => decodeD α) (M.raw (encode x))

 

theorem quote_eq (M : ManySortedModel C) (x : α) :
    M.quote x =
      M.fn (Fam.arr (.nat) (.quote α)) (Tag.atom 148945656626621017657399521) (fun _ => decodeD α) (M.raw (encode x)) := by rfl

@[simp] theorem quote_std (c : C) (x : α) : (std c).quote x = x := by
  rw [quote_eq, raw_std]
  exact decodeD_encode x


end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
