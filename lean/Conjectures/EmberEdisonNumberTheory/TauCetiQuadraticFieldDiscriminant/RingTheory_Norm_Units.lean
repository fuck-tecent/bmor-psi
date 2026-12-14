import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/Norm/Units.lean
-/

section

namespace TauCeti

variable (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S]


 
noncomputable def Algebra.normUnits : Sˣ →* Rˣ :=
  Units.map (Algebra.norm R : S →* R)

 
@[simp]
theorem Algebra.coe_normUnits (x : Sˣ) : (Algebra.normUnits R x : R) = Algebra.norm R (x : S) := by
  simp [Algebra.normUnits]


 
@[simp]
theorem Algebra.normUnits_unitsMap_algebraMap [Module.Free R S] (a : Rˣ) :
    Algebra.normUnits R (Units.map (algebraMap R S : R →* S) a) = a ^ Module.finrank R S :=
  Units.ext <| by simp


 
theorem Algebra.pow_finrank_mem_range_normUnits [Module.Free R S] (a : Rˣ) :
    a ^ Module.finrank R S ∈ (Algebra.normUnits R : Sˣ →* Rˣ).range :=
  ⟨Units.map (algebraMap R S : R →* S) a, Algebra.normUnits_unitsMap_algebraMap R a⟩


 
theorem Algebra.range_powMonoidHom_le_range_normUnits [Module.Free R S] {n : ℕ}
    (hn : Module.finrank R S ∣ n) :
    (powMonoidHom n : Rˣ →* Rˣ).range ≤ (Algebra.normUnits R : Sˣ →* Rˣ).range := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨k, rfl⟩ := hn
  rw [powMonoidHom_apply, pow_mul']
  exact Algebra.pow_finrank_mem_range_normUnits R (a ^ k)

section BaseChange

open scoped TensorProduct

variable (S) [Module.Free R S]




 
theorem Algebra.range_powMonoidHom_le_range_normUnits_baseChange
    (F : Type*) [CommRing F] [Algebra R F] :
    (powMonoidHom (Module.finrank R S) : Fˣ →* Fˣ).range ≤
      (Algebra.normUnits F (S := F ⊗[R] S)).range := by
  nontriviality F
  have : Nontrivial R := (algebraMap R F).domain_nontrivial
  exact Algebra.range_powMonoidHom_le_range_normUnits F (by rw [Module.finrank_baseChange])

end BaseChange

section NormGroup

variable (K L : Type*) [Field K] [Field L] [Algebra K L]



 
noncomputable def normGroup [_hfin : Module.Finite K L] : Subgroup Kˣ :=
  (Algebra.normUnits K : Lˣ →* Kˣ).range

variable {K L} in
 
@[simp]
theorem mem_normGroup_iff [Module.Finite K L] {x : Kˣ} :
    x ∈ normGroup K L ↔ ∃ y : Lˣ, Algebra.norm K (y : L) = x := by
  simp [normGroup, Units.ext_iff]

variable {K L} in

 
theorem mem_normGroup_iff_exists_normUnits [Module.Finite K L] {x : Kˣ} :
    x ∈ normGroup K L ↔ ∃ y : Lˣ, Algebra.normUnits K y = x :=
  Iff.rfl

 
theorem normUnits_mem_normGroup [Module.Finite K L] (y : Lˣ) :
    Algebra.normUnits K y ∈ normGroup K L :=
  ⟨y, rfl⟩


variable {K} in

 
theorem pow_finrank_mem_normGroup [Module.Finite K L] (a : Kˣ) :
    a ^ Module.finrank K L ∈ normGroup K L :=
  mem_normGroup_iff.2 ⟨Units.map (algebraMap K L).toMonoidHom a, by simp [Algebra.norm_algebraMap]⟩

end NormGroup

end TauCeti

section

open TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L]



 
theorem AlgHom.normGroup_le_normGroup {M : Type*} [Field M] [Algebra K M] [Module.Finite K L]
    [Module.Finite K M] (f : M →ₐ[K] L) : normGroup K L ≤ normGroup K M := by
  let _ : Algebra M L := f.toRingHom.toAlgebra
  have : IsScalarTower K M L := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : Module.Finite M L := .of_restrictScalars_finite K M L
  rintro _ ⟨y, rfl⟩
  exact ⟨Algebra.normUnits M y, Units.ext (by simp [Algebra.norm_norm])⟩
end
