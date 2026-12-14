import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Discriminant
import Mathlib.LinearAlgebra.Matrix.Notation
import Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveDiscriminantBounds.FieldTheory_Trace
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.Algebra_Squarefree
import Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveDiscriminantBounds.LinearAlgebra_Dimension_IsQuadraticExtension

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/NumberField/Quadratic/Basic.lean
-/

section

open Polynomial NumberField Module
open scoped Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}


 
theorem minpoly_rat_quadratic (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    minpoly ℚ (θ : K) = X ^ 2 - C ((d : ℤ) : ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K (IsIntegralClosure.isIntegral ℤ K θ), hmin]
  simp [Polynomial.map_sub, Polynomial.map_pow]


 
theorem finrank_rat_eq_two (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : finrank ℚ K = 2 := by
  have hint : IsIntegral ℚ (θ : K) := θ.isIntegral_coe.tower_top
  rw [(PowerBasis.ofAdjoinEqTop' hint hgen).finrank,
    ← (PowerBasis.ofAdjoinEqTop' hint hgen).natDegree_minpoly, PowerBasis.ofAdjoinEqTop'_gen,
    minpoly_rat_quadratic hmin, natDegree_X_pow_sub_C]


 
theorem finrank_rat_eq_two_of_minpoly_eq_X_sq_sub_X_add {ω : 𝓞 K} {c : ℤ}
    (hmin : minpoly ℤ ω = X ^ 2 - X + C c) (hgen : Algebra.adjoin ℚ {(ω : K)} = ⊤) :
    finrank ℚ K = 2 := by
  have hint : IsIntegral ℚ (ω : K) := ω.isIntegral_coe.tower_top
  rw [(PowerBasis.ofAdjoinEqTop' hint hgen).finrank,
    ← (PowerBasis.ofAdjoinEqTop' hint hgen).natDegree_minpoly, PowerBasis.ofAdjoinEqTop'_gen,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ω.isIntegral_coe, RingOfIntegers.minpoly_coe,
    (minpoly.monic ω.isIntegral).natDegree_map, hmin]
  simpa using (isMonicOfDegree_sub_add_two (R := ℤ) 1 c).natDegree_eq

omit [NumberField K] in
 
@[simp] theorem gen_sq (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    θ ^ 2 = algebraMap ℤ (𝓞 K) d := by
  have hae := minpoly.aeval ℤ θ
  rw [hmin] at hae
  have h2 : θ ^ 2 - algebraMap ℤ (𝓞 K) d = 0 := by
    simpa [map_sub, map_pow, aeval_X, aeval_C] using hae
  linear_combination h2

omit [NumberField K] in
 
@[simp] theorem coe_gen_sq (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    (θ : K) ^ 2 = algebraMap ℤ K d := by
  have := congrArg (algebraMap (𝓞 K) K) (gen_sq hmin)
  rwa [map_pow, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K] at this

omit [NumberField K] in

 
theorem coe_gen_sq_ratCast [CharZero K] (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    (θ : K) ^ 2 = algebraMap ℚ K ((d : ℤ) : ℚ) := by
  rw [coe_gen_sq hmin, IsScalarTower.algebraMap_apply ℤ ℚ K]; norm_num

 
theorem gen_notMem_range (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    (θ : K) ∉ (algebraMap ℚ K).range := by
  
  
  rintro ⟨q, hq⟩
  have hdvd : minpoly ℚ (algebraMap ℚ K q) ∣ (X - C q) := minpoly.dvd ℚ _ (by simp)
  have h1 : (minpoly ℚ (algebraMap ℚ K q)).natDegree ≤ 1 := by
    simpa [natDegree_X_sub_C] using Polynomial.natDegree_le_of_dvd hdvd (X_sub_C_ne_zero q)
  rw [hq, minpoly_rat_quadratic hmin, natDegree_X_pow_sub_C] at h1
  norm_num at h1

omit [NumberField K] in
 
theorem coe_gen_ne_zero (hmin : minpoly ℤ θ = X ^ 2 - C d) : (θ : K) ≠ 0 := fun h0 => by
  
  have hθ : θ = 0 := Subtype.ext h0
  have := minpoly.min ℤ θ monic_X (by rw [hθ]; simp)
  rw [hmin, degree_X, degree_X_pow_sub_C (by norm_num)] at this
  norm_num at this

 
theorem exists_eq_add_mul_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (x : K) :
    ∃ a b : ℚ, x = algebraMap ℚ K b + algebraMap ℚ K a * (θ : K) := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨finrank_rat_eq_two hmin hgen⟩
  exact Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ K
    (gen_notMem_range hmin) x

omit [NumberField K] in
 
theorem not_isSquare_radicand (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    ¬ IsSquare (((d : ℤ) : ℚ)) := by
  intro h
  
  
  obtain ⟨m, hm⟩ := Rat.isSquare_intCast_iff.mp h
  have hfac : (θ - algebraMap ℤ (𝓞 K) m) * (θ + algebraMap ℤ (𝓞 K) m) = 0 := by
    have hsq := gen_sq hmin
    rw [hm, map_mul] at hsq
    linear_combination hsq
  obtain ⟨c, hc⟩ : ∃ c : ℤ, aeval θ (X - C c) = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact ⟨m, by simp; linear_combination h⟩
    · exact ⟨-m, by simp; linear_combination h⟩
  have := minpoly.min ℤ θ (monic_X_sub_C c) hc
  rw [hmin, degree_X_sub_C, degree_X_pow_sub_C (by norm_num)] at this
  norm_num at this



 
theorem exists_gen_of_sq_eq_intCast [Algebra.IsQuadraticExtension ℚ K] {z : K} {n : ℤ}
    (hz2 : z ^ 2 = (n : K)) (hzQ : z ∉ Set.range (algebraMap ℚ K)) :
    ∃ θ : 𝓞 K, minpoly ℤ θ = X ^ 2 - C n ∧ Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  have hpz : aeval z (X ^ 2 - C n) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hz2, algebraMap_int_eq, eq_intCast, sub_self]
  have hint : IsIntegral ℤ z := ⟨_, monic_X_pow_sub_C _ two_ne_zero, hpz⟩
  refine ⟨⟨z, hint⟩, ?_, ?_⟩
  · set θ : 𝓞 K := ⟨z, hint⟩
    have hθ : IsIntegral ℤ θ := RingOfIntegers.isIntegral θ
    have hpθ : aeval θ (X ^ 2 - C n) = 0 :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K <| by
        rw [← aeval_algebraMap_apply, map_zero]
        exact hpz
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθ)
      (monic_X_pow_sub_C _ two_ne_zero) (minpoly.isIntegrallyClosed_dvd hθ hpθ) ?_).symm
    
    have hrat := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hθ
    have hpos := minpoly.natDegree_pos (hint.tower_top (A := ℚ))
    have hne : (minpoly ℚ z).natDegree ≠ 1 := fun h => hzQ (minpoly.natDegree_eq_one_iff.mp h)
    
    have hθz : algebraMap (𝓞 K) K θ = z := RingOfIntegers.map_mk z hint
    rw [natDegree_X_pow_sub_C, ← (minpoly.monic hθ).natDegree_map (algebraMap ℤ ℚ), ← hrat, hθz]
    omega
  · rw [eq_top_iff]
    intro w _
    obtain ⟨p, q, rfl⟩ :=
      Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ K hzQ w
    exact add_mem (Subalgebra.algebraMap_mem _ q)
      (mul_mem (Subalgebra.algebraMap_mem _ p) (Algebra.self_mem_adjoin_singleton ℚ z))










 
theorem exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top (hK : finrank ℚ K = 2) :
    ∃ (θ : 𝓞 K) (d : ℤ), minpoly ℤ θ = X ^ 2 - C d ∧ Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧
      Squarefree d := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨x, hx⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap ℚ K
  obtain ⟨a, b, hab⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ K hx (x ^ 2)
  set e : ℚ := a ^ 2 + 4 * b with he
  
  set y : K := 2 * x - algebraMap ℚ K a with hy
  have hy2 : y ^ 2 = algebraMap ℚ K e := by
    rw [hy, he, map_add, map_pow, map_mul, map_ofNat]
    linear_combination 4 * hab
  
  have hyQ : y ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, hq⟩
    refine hx ⟨(q + a) / 2, ?_⟩
    rw [map_div₀, map_add, hq, hy, map_ofNat]
    ring
  
  have he0 : e ≠ 0 := fun h0 =>
    hyQ ⟨0, by
      rw [map_zero]
      exact ((pow_eq_zero_iff two_ne_zero).mp (by rw [hy2, h0, map_zero])).symm⟩
  
  obtain ⟨d, c, hd, hc0, hdc⟩ := Rat.exists_squarefree_int_mul_sq he0
  have hcK : algebraMap ℚ K c ≠ 0 := fun h0 => hc0 ((map_eq_zero _).mp h0)
  have hw2 : (y / algebraMap ℚ K c) ^ 2 = (d : K) := by
    rw [div_pow, hy2, hdc, map_mul, map_pow, mul_div_assoc,
      div_self (pow_ne_zero 2 hcK), mul_one, map_intCast]
  have hwQ : y / algebraMap ℚ K c ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, hq⟩
    exact hyQ ⟨q * c, by rw [map_mul, hq, div_mul_cancel₀ _ hcK]⟩
  obtain ⟨θ, hmin, hgen⟩ := exists_gen_of_sq_eq_intCast hw2 hwQ
  exact ⟨θ, d, hmin, hgen, hd⟩

 
theorem trace_gen_eq_zero (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    Algebra.trace ℚ K (θ : K) = 0 := by
  
  have hd' : (θ : K) ^ 2 = algebraMap ℚ K ((d : ℤ) : ℚ) := coe_gen_sq_ratCast hmin
  exact trace_eq_zero_of_sq_ratCast hd' (gen_notMem_range hmin)

 
theorem discr_one_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Algebra.discr ℚ ![(1 : K), (θ : K)] = ((4 * d : ℤ) : ℚ) := by
  
  have hd' : (θ : K) ^ 2 = algebraMap ℚ K ((d : ℤ) : ℚ) := coe_gen_sq_ratCast hmin
  rw [TauCeti.Algebra.discr_one_elem_eq_of_sq_algebraMap (finrank_rat_eq_two hmin hgen) hd'
    (gen_notMem_range hmin)]
  push_cast; ring

 
theorem discr_one_halfGen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Algebra.discr ℚ ![(1 : K), (1 + (θ : K)) / 2] = ((d : ℤ) : ℚ) := by
  
  have hP : ![(1 : K), (1 + (θ : K)) / 2]
      = (!![1, 0; 1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ K) *ᵥ
          ![(1 : K), (θ : K)] := by
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hP, Algebra.discr_of_matrix_mulVec, discr_one_gen hmin hgen, Matrix.det_fin_two_of]
  push_cast; ring

end NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}


 
theorem smul_gen_eq_or_eq_neg (hmin : minpoly ℤ θ = X ^ 2 - C d) (σ : K ≃ₐ[ℚ] K) :
    σ • θ = θ ∨ σ • θ = -θ := by
  have hσ : (σ • θ) ^ 2 = θ ^ 2 := by
    rw [← smul_pow', gen_sq hmin, smul_algebraMap]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hσ

end TauCeti.NumberField
