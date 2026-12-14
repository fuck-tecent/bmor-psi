import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.FieldTheory_Galois_Basic
import Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveDiscriminantBounds.LinearAlgebra_Dimension_IsQuadraticExtension
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.LinearAlgebra_Matrix_Charpoly_FinTwo
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.RingTheory_Norm_Units
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.RingTheory_NormTrace_BaseChange
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.LinearAlgebra_Matrix_RationalCanonicalFormFinTwo

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/Norm/Quadratic.lean
-/

section

namespace TauCeti

variable {F : Type*} [Field F]

 

section Basis

variable {E : Type*} [Ring E] [Algebra F E] [Algebra.IsQuadraticExtension F E]


 
private theorem leftMulMatrix_quadraticExtensionBasis {x : E}
    (hx : x ∉ Set.range (algebraMap F E)) {t d : F}
    (hx2 : x * x = algebraMap F E t * x - algebraMap F E d) :
    Algebra.leftMulMatrix
      (quadraticExtensionBasis F E hx (Algebra.IsQuadraticExtension.finrank_eq_two F E)) x =
      companionFinTwo t d := by
  let b := quadraticExtensionBasis F E hx (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  
  change Algebra.leftMulMatrix b x = companionFinTwo t d
  have e0 : x * b 0 = b 1 := by
    simp [b]
  have e1 : x * b 1 = (-d) • b 0 + t • b 1 := by
    simp only [b, quadraticExtensionBasis_zero, quadraticExtensionBasis_one, Algebra.smul_def,
      mul_one, map_neg]
    rw [hx2, sub_eq_neg_add]
  rw [companionFinTwo_def]
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j <;> fin_cases i <;> simp [e0, e1]

end Basis

 

namespace Algebra

variable {E : Type*}


 
theorem norm_eq_of_mul_self_eq [Ring E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {x : E} (hx : x ∉ Set.range (algebraMap F E)) {t d : F}
    (hx2 : x * x = algebraMap F E t * x - algebraMap F E d) :
    Algebra.norm F x = d := by
  rw [Algebra.norm_eq_matrix_det
      (quadraticExtensionBasis F E hx (Algebra.IsQuadraticExtension.finrank_eq_two F E)),
    leftMulMatrix_quadraticExtensionBasis hx hx2,
    det_companionFinTwo]

end Algebra

end TauCeti

section CommRing

variable (K L : Type*) [CommRing K] [Nontrivial K] [CommRing L] [Algebra K L]
variable [Algebra.IsQuadraticExtension K L]

namespace Algebra.IsQuadraticExtension


 
@[simp]
theorem trace_algebraMap_add_algebraMap_mul (a b : K) (θ : L) :
    Algebra.trace K L (algebraMap K L b + algebraMap K L a * θ)
      = a * Algebra.trace K L θ + 2 * b := by
  rw [map_add, Algebra.trace_algebraMap, ← Algebra.smul_def, map_smul,
    Algebra.IsQuadraticExtension.finrank_eq_two]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring


 
@[simp]
theorem norm_algebraMap_add_algebraMap_mul (a b : K) (θ : L) :
    Algebra.norm K (algebraMap K L b + algebraMap K L a * θ)
      = b ^ 2 + a * b * Algebra.trace K L θ + a ^ 2 * Algebra.norm K θ := by
  classical
  let bs : Module.Basis (Fin 2) K L :=
    Module.finBasisOfFinrankEq K L (finrank_eq_two K L)
  have key : Algebra.leftMulMatrix bs (algebraMap K L b + algebraMap K L a * θ)
      = a • Algebra.leftMulMatrix bs θ - (-b) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [neg_smul, sub_neg_eq_add, add_comm, map_add, map_mul, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.smul_def]
    simp [Algebra.smul_def]
  rw [Algebra.norm_eq_matrix_det bs, Algebra.trace_eq_matrix_trace bs,
    Algebra.norm_eq_matrix_det bs, key, TauCeti.Matrix.det_smul_sub_smul_one_fin_two]
  ring




 
theorem discrim_eq_zero_of_mem_range_algebraMap {θ : L} (hθ : θ ∈ Set.range (algebraMap K L)) :
    Algebra.trace K L θ ^ 2 - 4 * Algebra.norm K θ = 0 := by
  obtain ⟨c, rfl⟩ := hθ
  rw [Algebra.trace_algebraMap, Algebra.norm_algebraMap, finrank_eq_two K L]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

end Algebra.IsQuadraticExtension

end CommRing

namespace Module.Basis

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]



 
theorem norm_eq_of_apply_zero_eq_one (B : Module.Basis (Fin 2) K L) (hB : B 0 = 1) (w : L) :
    Algebra.norm K w = B.repr w 0 ^ 2 + B.repr w 0 * B.repr w 1 * Algebra.trace K L (B 1) +
      B.repr w 1 ^ 2 * Algebra.norm K (B 1) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim _ _
  have : Algebra.IsQuadraticExtension K L :=
    { toFree := .of_basis B
      finrank_eq_two' := by rw [Module.finrank_eq_card_basis B, Fintype.card_fin] }
  conv_lhs => rw [← B.sum_repr w]
  rw [Fin.sum_univ_two, hB, Algebra.smul_def, Algebra.smul_def, mul_one,
    Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul]
  ring

end Module.Basis

section SquareRoot

variable {K L : Type*} [Field K] [CommRing L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

namespace Algebra.IsQuadraticExtension


 
theorem trace_eq_neg_of_sq_add_mul_add_eq_zero {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    {t c : K} (h : θ ^ 2 + algebraMap K L t * θ + algebraMap K L c = 0) :
    Algebra.trace K L θ = -t := by
  
  
  by_contra hne
  have hsq := sq_eq_trace_smul_sub_norm K θ
  rw [Algebra.smul_def] at hsq
  have key : algebraMap K L (Algebra.trace K L θ + t) * θ =
      algebraMap K L (Algebra.norm K θ - c) := by
    rw [map_add, map_sub]
    linear_combination h - hsq
  have hne' : Algebra.trace K L θ + t ≠ 0 := fun h0 ↦ hne (by linear_combination h0)
  refine hθ ⟨(Algebra.trace K L θ + t)⁻¹ * (Algebra.norm K θ - c), ?_⟩
  rw [map_mul, ← key, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul]


 
theorem norm_eq_of_sq_add_mul_add_eq_zero {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    {t c : K} (h : θ ^ 2 + algebraMap K L t * θ + algebraMap K L c = 0) :
    Algebra.norm K θ = c := by
  have := Module.nontrivial_of_finrank_eq_succ (finrank_eq_two K L)
  have hsq := sq_eq_trace_smul_sub_norm K θ
  rw [Algebra.smul_def, trace_eq_neg_of_sq_add_mul_add_eq_zero hθ h, map_neg] at hsq
  have key : algebraMap K L (Algebra.norm K θ - c) = 0 := by
    rw [map_sub]
    linear_combination hsq - h
  exact sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap K L).injective).mp key)




 
theorem trace_eq_zero_of_sq_eq {x : L} {d : K} (hx : x ∉ Set.range (algebraMap K L))
    (hx2 : x ^ 2 = algebraMap K L d) : Algebra.trace K L x = 0 := by
  simpa using trace_eq_neg_of_sq_add_mul_add_eq_zero (t := 0) (c := -d) hx (by simp [hx2])


 
theorem norm_eq_neg_of_sq_eq {x : L} {d : K} (hx : x ∉ Set.range (algebraMap K L))
    (hx2 : x ^ 2 = algebraMap K L d) : Algebra.norm K x = -d :=
  norm_eq_of_sq_add_mul_add_eq_zero (t := 0) hx (by simp [hx2])


 
theorem trace_algebraMap_add_algebraMap_mul_of_sq_eq {x : L} {d : K}
    (hx : x ∉ Set.range (algebraMap K L)) (hx2 : x ^ 2 = algebraMap K L d) (a b : K) :
    Algebra.trace K L (algebraMap K L b + algebraMap K L a * x) = 2 * b := by
  rw [trace_algebraMap_add_algebraMap_mul, trace_eq_zero_of_sq_eq hx hx2, mul_zero, zero_add]


 
theorem norm_algebraMap_add_algebraMap_mul_of_sq_eq {x : L} {d : K}
    (hx : x ∉ Set.range (algebraMap K L)) (hx2 : x ^ 2 = algebraMap K L d) (a b : K) :
    Algebra.norm K (algebraMap K L b + algebraMap K L a * x) = b ^ 2 - a ^ 2 * d := by
  rw [norm_algebraMap_add_algebraMap_mul, trace_eq_zero_of_sq_eq hx hx2,
    norm_eq_neg_of_sq_eq hx hx2]
  ring

end Algebra.IsQuadraticExtension

end SquareRoot

section QuadraticField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

namespace Algebra.IsQuadraticExtension



 
theorem trace_inv (a : L) :
    Algebra.trace K L a⁻¹ = Algebra.trace K L a / Algebra.norm K a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ (finrank_eq_two K L)
  have hN : Algebra.norm K a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have h : algebraMap K L (Algebra.norm K a) * a⁻¹ = algebraMap K L (Algebra.trace K L a) - a := by
    have h2 := sq_eq_trace_smul_sub_norm K a
    rw [Algebra.smul_def] at h2
    field_simp
    linear_combination h2
  have h3 := congrArg (Algebra.trace K L) h
  rw [← Algebra.smul_def, map_smul, map_sub, Algebra.trace_algebraMap, finrank_eq_two K L,
    smul_eq_mul, two_nsmul] at h3
  rw [eq_div_iff hN]
  linear_combination h3

end Algebra.IsQuadraticExtension

end QuadraticField

namespace TauCeti

variable {K : Type*} (L : Type*) [Field K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]


 
theorem mem_normGroup_iff_exists_sq_sub_mul_sq {x : L} {a : K}
    (hx : x ∉ Set.range (algebraMap K L)) (hx2 : x ^ 2 = algebraMap K L a) (b : Kˣ) :
    b ∈ normGroup K L ↔ ∃ u v : K, (b : K) = u ^ 2 - a * v ^ 2 := by
  rw [mem_normGroup_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨v, u, huv⟩ :=
      Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul K L hx (y : L)
    refine ⟨u, v, ?_⟩
    rw [huv, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hx hx2] at hy
    linear_combination -hy
  · rintro ⟨u, v, hb⟩
    let y := algebraMap K L u + algebraMap K L v * x
    have hy : Algebra.norm K y = b := by
      rw [Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hx hx2]
      linear_combination -hb
    have hy0 : y ≠ 0 := fun h => b.ne_zero (by simpa [h] using hy.symm)
    exact ⟨Units.mk0 y hy0, hy⟩

end TauCeti

namespace TauCeti.Algebra

open scoped TensorProduct

variable {K L : Type*} [Field K] [CommRing L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]



 
theorem mem_range_normUnits_baseChange_iff_exists_sq_sub_mul_sq
    (F : Type*) [CommRing F] [Algebra K F] {θ : L} {d : K}
    (hθ : θ ∉ Set.range (algebraMap K L)) (hθ2 : θ ^ 2 = algebraMap K L d) (a : Fˣ) :
    a ∈ (Algebra.normUnits F (S := F ⊗[K] L)).range ↔
      ∃ x y : F, (a : F) = x ^ 2 - algebraMap K F d * y ^ 2 := by
  let b := quadraticExtensionBasis K L hθ (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  let B := b.baseChange F
  have hB : B 0 = 1 := by simp [B, b, Algebra.TensorProduct.one_def]
  have htr : Algebra.trace F (F ⊗[K] L) (B 1) = 0 := by
    simp [B, b, Algebra.trace_baseChange_tmul,
      Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hθ hθ2]
  have hN : Algebra.norm F (B 1) = -algebraMap K F d := by
    simp [B, b, Algebra.IsQuadraticExtension.norm_eq_neg_of_sq_eq hθ hθ2]
  have hnorm (z : F ⊗[K] L) :
      Algebra.norm F z = B.repr z 0 ^ 2 - algebraMap K F d * B.repr z 1 ^ 2 := by
    rw [B.norm_eq_of_apply_zero_eq_one hB, htr, hN]
    ring
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨B.repr (z : F ⊗[K] L) 0, B.repr (z : F ⊗[K] L) 1,
      (Algebra.coe_normUnits F z).trans (hnorm _)⟩
  · rintro ⟨x, y, ha⟩
    let z := B.equivFun.symm ![x, y]
    have hz : Algebra.norm F z = a := by simp [hnorm, z, ha]
    have hzunit : IsUnit z := by
      rw [← Algebra.lmul_isUnit_iff (R := F), LinearMap.isUnit_iff_isUnit_det,
        ← Algebra.norm_apply]
      exact hz.symm ▸ a.isUnit
    refine ⟨hzunit.unit, Units.ext ?_⟩
    simpa only [Algebra.coe_normUnits, IsUnit.unit_spec] using hz

end TauCeti.Algebra

section Field

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable [Algebra.IsQuadraticExtension K L]

namespace Algebra.IsQuadraticExtension


 
theorem algebraMap_trace_eq_add {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) (x : L) :
    algebraMap K L (Algebra.trace K L x) = x + σ x := by
  classical
  have := isGalois_of_algEquiv_ne_one K L hσ
  rw [trace_eq_sum_automorphisms, univ_eq_pair K L hσ, Finset.sum_pair (Ne.symm hσ)]
  simp


 
theorem algebraMap_norm_eq_mul {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) (x : L) :
    algebraMap K L (Algebra.norm K x) = x * σ x := by
  classical
  have := isGalois_of_algEquiv_ne_one K L hσ
  rw [Algebra.norm_eq_prod_automorphisms, univ_eq_pair K L hσ, Finset.prod_pair (Ne.symm hσ)]
  simp

variable [Algebra.IsSeparable K L]









 
@[simp]
theorem discrim_eq_zero_iff_mem_range_algebraMap {θ : L} :
    Algebra.trace K L θ ^ 2 - 4 * Algebra.norm K θ = 0 ↔ θ ∈ Set.range (algebraMap K L) := by
  refine ⟨fun h0 => ?_, discrim_eq_zero_of_mem_range_algebraMap K L⟩
  obtain ⟨σ, hσ⟩ := exists_algEquiv_ne_one K L
  have h1 : (θ - σ θ) ^ 2 = 0 := by
    have h2 := congrArg (algebraMap K L) h0
    simp only [map_sub, map_pow, map_mul, map_zero, map_ofNat,
      algebraMap_trace_eq_add K L hσ, algebraMap_norm_eq_mul K L hσ] at h2
    linear_combination h2
  exact (mem_range_algebraMap_iff_apply_eq_self K L hσ).mpr
    (sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)).symm



 
theorem discrim_ne_zero {θ : L} (hθ : θ ∉ Set.range (algebraMap K L)) :
    Algebra.trace K L θ ^ 2 - 4 * Algebra.norm K θ ≠ 0 :=
  fun h0 => hθ ((discrim_eq_zero_iff_mem_range_algebraMap K L).mp h0)




 
theorem exists_discrim_ne_zero :
    ∃ θ : L, Algebra.trace K L θ ^ 2 - 4 * Algebra.norm K θ ≠ 0 :=
  ⟨_, discrim_ne_zero K L (exists_notMem_range_algebraMap K L).choose_spec⟩

end Algebra.IsQuadraticExtension

end Field

end
