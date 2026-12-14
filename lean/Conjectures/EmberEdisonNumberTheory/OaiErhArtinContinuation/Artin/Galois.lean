import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.Defs
import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Arithmetic.Arith_CFT_Odd

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Artin/Galois.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation NumberField Arith

variable {k : Type} [Field k] {K L : IntermediateField ℚ ℂ}

theorem isOpenMap_inclusion_GK [NumberField L] (h : K ≤ L) :
    IsOpenMap (Subgroup.inclusion (GK_antitone h)) :=
  (isOpen_GK L).isOpenMap_subtype_val.subtype_mk _

namespace Artin

variable (A : Artin k (GK K))

 
abbrev res (h : K ≤ L) : Artin k (GK L) :=
  A.comp (Subgroup.inclusion (GK_antitone h)) (continuous_subtype_val.subtype_mk _)

@[simp] theorem character_res (h : K ≤ L) (g : GK L) :
    (A.res h).character g = A.character (Subgroup.inclusion (GK_antitone h) g) := rfl

variable [NumberField K]

 
abbrev ind (h : L ≤ K) : Artin k (GK L) :=
  A.coind (Subgroup.inclusion (GK_antitone h)) (isOpenMap_inclusion_GK h)

 
abbrev overQ : Artin k (GK ⊥) :=
  A.ind bot_le

 
def IsOdd [IsTotallyReal K] : Prop :=
  ∀ g, A.ρ (archConjK K g) = -1

end Artin

namespace Arith.CFT.Char

variable {G : Type} [Group G] [TopologicalSpace G] (χ : CFT.Char G)

 
abbrev toArtin : Artin qbar G where
  V := qbar
  ρ := (algebraMap qbar (Module.End qbar qbar)).toMonoidHom.comp χ.toMonoidHom
  isOpen_ker := by
    convert χ.isOpen_ker using 1
    ext
    simp

@[simp] theorem toArtin_dim : χ.toArtin.dim = 1 :=
  Module.finrank_self _

theorem toArtin_rho (g : G) : χ.toArtin.ρ g = algebraMap qbar _ (χ g) := rfl

theorem toArtin_apply (g : G) (x : qbar) : χ.toArtin.ρ g x = χ g * x := rfl

@[simp] theorem toArtin_ker : χ.toArtin.ρ.ker = χ.ker := by
  ext g
  change algebraMap qbar (Module.End qbar (↥qbar)) (χ g) = 1 ↔ χ g = 1
  simp

@[simp] theorem toArtin_character : χ.toArtin.character = χ := by
  funext g
  change LinearMap.trace qbar (↥qbar) (χ g • 1) = _
  simp

@[simp] theorem isOdd_toArtin_iff [NumberField K] [IsTotallyReal K] (χ : GalChar K) :
    χ.toArtin.IsOdd ↔ χ.IsOdd := by
  unfold Artin.IsOdd IsOdd
  let f := algebraMap qbar (Module.End qbar (↥qbar))
  have hf : f (-1) = -1 := by simp [f]
  refine forall_congr' (fun g => ?_)
  change f (χ (archConjK K g)) = -1 ↔ χ (archConjK K g) = -1
  rw [← hf]
  exact f.injective.eq_iff

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
