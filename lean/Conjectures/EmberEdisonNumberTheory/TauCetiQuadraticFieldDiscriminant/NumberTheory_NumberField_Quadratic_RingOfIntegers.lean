import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_NumberField_Quadratic_Basic
import Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveDiscriminantBounds.NumberTheory_NumberField_Internal_QuadraticIntegralBasis
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_NumberField_Discriminant_OfIntegralBasis
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.NumberTheory.SumTwoSquares
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_LegendreSymbol_NormForm
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.Algebra_Squarefree
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.RingTheory_Norm_Quadratic
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_NumberField_IntegralSqrt

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/NumberField/Quadratic/RingOfIntegers.lean
-/

section

open Polynomial NumberField Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

 
private theorem exists_intCast_eq_of_algebraMap_mem_range {q : ℚ}
    (h : algebraMap ℚ K q ∈ (algebraMap (𝓞 K) K).range) : ∃ n : ℤ, (n : ℚ) = q := by
  obtain ⟨w, hw⟩ := h
  have hint : IsIntegral ℤ q := by
    have hwint : IsIntegral ℤ (algebraMap ℚ K q) := by
      rw [← hw]; exact (IsIntegralClosure.isIntegral ℤ K w).algebraMap
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ K)
      (FaithfulSMul.algebraMap_injective ℚ K)).mp hwint
  exact (IsIntegrallyClosed.isIntegral_iff).mp hint


 
private theorem den_eq_one_of_squarefree_mul_sq_isInt {d : ℤ} (hd : Squarefree d) {B : ℚ} {m : ℤ}
    (h : (d : ℚ) * B ^ 2 = (m : ℚ)) : B.den = 1 := by
  have hden : (B.den : ℚ) ≠ 0 := by exact_mod_cast B.den_ne_zero
  
  have hnumden : (B.num : ℚ) = B * (B.den : ℚ) := (div_eq_iff hden).mp (Rat.num_div_den B)
  have key : (d : ℚ) * (B.num : ℚ) ^ 2 = (m : ℚ) * (B.den : ℚ) ^ 2 := by
    have hsq : (B.num : ℚ) ^ 2 = B ^ 2 * (B.den : ℚ) ^ 2 := by rw [hnumden]; ring
    rw [hsq, ← mul_assoc, h]
  have keyZ : d * B.num ^ 2 = m * (B.den : ℤ) ^ 2 := by exact_mod_cast key
  
  have hdvd : ((B.den : ℤ)) ^ 2 ∣ d * B.num ^ 2 := ⟨m, by rw [keyZ]; ring⟩
  have hcop : IsCoprime (B.num) ((B.den : ℤ)) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using B.reduced)
  have hcop2 : IsCoprime ((B.den : ℤ) ^ 2) (B.num ^ 2) := hcop.symm.pow
  have hdvdd : ((B.den : ℤ)) ^ 2 ∣ d := hcop2.dvd_of_dvd_mul_right hdvd
  have hunit : IsUnit ((B.den : ℤ)) := hd _ (by rw [← pow_two]; exact hdvdd)
  have hb1 : (B.den : ℤ) = 1 := by
    rcases Int.isUnit_iff.mp hunit with h1 | h1
    · exact h1
    · have _hpos : (0 : ℤ) < (B.den : ℤ) := by exact_mod_cast B.pos
      omega
  exact_mod_cast hb1

variable {θ : 𝓞 K} {d : ℤ}


 
private theorem exists_intCast_coords (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {z : 𝓞 K} {a c : ℚ}
    (hz : (z : K) = algebraMap ℚ K a + algebraMap ℚ K c * (θ : K)) :
    (∃ A : ℤ, (A : ℚ) = 2 * a) ∧ (∃ N : ℤ, (N : ℚ) = a ^ 2 - (d : ℚ) * c ^ 2) := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨finrank_rat_eq_two hmin hgen⟩
  
  have htr : Algebra.trace ℚ K (z : K) = 2 * a := by
    rw [hz, Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul ℚ K c a (θ : K),
      trace_gen_eq_zero hmin]
    ring
  have hAex : ∃ A : ℤ, (A : ℚ) = 2 * a :=
    ⟨Algebra.trace ℤ (𝓞 K) z, by rw [Algebra.coe_trace_int, htr]⟩
  refine ⟨hAex, ?_⟩
  obtain ⟨A, hA⟩ := hAex
  
  have hroot : (z : K) ^ 2 - algebraMap ℚ K (2 * a) * (z : K)
      + algebraMap ℚ K (a ^ 2 - (d : ℚ) * c ^ 2) = 0 := by
    have hθ : (θ : K) ^ 2 = algebraMap ℚ K ((d : ℤ) : ℚ) := coe_gen_sq_ratCast hmin
    rw [hz]
    simp only [map_mul, map_sub, map_pow, map_ofNat]
    linear_combination (algebraMap ℚ K c) ^ 2 * hθ
  have hmem : algebraMap ℚ K (a ^ 2 - (d : ℚ) * c ^ 2) ∈ (algebraMap (𝓞 K) K).range := by
    refine ⟨algebraMap ℤ (𝓞 K) A * z - z ^ 2, ?_⟩
    have heq : algebraMap ℚ K (a ^ 2 - (d : ℚ) * c ^ 2)
        = algebraMap ℤ K A * (z : K) - (z : K) ^ 2 := by
      have : algebraMap ℚ K (2 * a) = algebraMap ℤ K A := by
        rw [← hA, IsScalarTower.algebraMap_apply ℤ ℚ K]; norm_num
      rw [this] at hroot; linear_combination hroot
    rw [heq, map_sub, map_mul, map_pow, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K,
      RingOfIntegers.coe_eq_algebraMap]
  obtain ⟨N, hN⟩ := exists_intCast_eq_of_algebraMap_mem_range hmem
  exact ⟨N, hN⟩



 
private theorem two_dvd_of_sq_sub_mul_sq {A B N : ℤ} (hd4 : d % 4 = 2 ∨ d % 4 = 3)
    (h : A ^ 2 - d * B ^ 2 = 4 * N) : 2 ∣ A ∧ 2 ∣ B := by
  have key : ∀ x y w : ZMod 4, (w = 2 ∨ w = 3) → x ^ 2 - w * y ^ 2 = 0 →
      (x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2) := by decide
  have hw : (d : ZMod 4) = 2 ∨ (d : ZMod 4) = 3 := by
    rcases hd4 with h1 | h1
    · left
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 2) 4).mpr (by omega)
      push_cast at h0; exact sub_eq_zero.mp h0
    · right
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 3) 4).mpr (by omega)
      push_cast at h0; exact sub_eq_zero.mp h0
  have heq0 : (A : ZMod 4) ^ 2 - (d : ZMod 4) * (B : ZMod 4) ^ 2 = 0 := by
    have hc : ((A ^ 2 - d * B ^ 2 : ℤ) : ZMod 4) = ((4 * N : ℤ) : ZMod 4) := by rw [h]
    push_cast at hc
    rw [hc, (by decide : (4 : ZMod 4) = 0)]; ring
  obtain ⟨hA, hB⟩ := key _ _ _ hw heq0
  refine ⟨?_, ?_⟩
  · rcases hA with h0 | h2
    · exact dvd_trans (by norm_num) ((ZMod.intCast_zmod_eq_zero_iff_dvd A 4).mp h0)
    · have h0 : ((A - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h2]; ring
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (A - 2) 4).mp h0; omega
  · rcases hB with h0 | h2
    · exact dvd_trans (by norm_num) ((ZMod.intCast_zmod_eq_zero_iff_dvd B 4).mp h0)
    · have h0 : ((B - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h2]; ring
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (B - 2) 4).mp h0; omega


 
private theorem two_dvd_sub_of_sq_sub_mul_sq {A B N : ℤ} (hd4 : d % 4 = 1)
    (h : A ^ 2 - d * B ^ 2 = 4 * N) : 2 ∣ (A - B) := by
  have key : ∀ x y : ZMod 4, x ^ 2 - (1 : ZMod 4) * y ^ 2 = 0 → x - y = 0 ∨ x - y = 2 := by decide
  have hd1 : (d : ZMod 4) = 1 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 1) 4).mpr (by omega)
    push_cast at h0; exact sub_eq_zero.mp h0
  have heq0 : (A : ZMod 4) ^ 2 - (1 : ZMod 4) * (B : ZMod 4) ^ 2 = 0 := by
    have hc : ((A ^ 2 - d * B ^ 2 : ℤ) : ZMod 4) = ((4 * N : ℤ) : ZMod 4) := by rw [h]
    push_cast at hc
    rw [← hd1, hc, (by decide : (4 : ZMod 4) = 0)]; ring
  rcases key _ _ heq0 with h0 | h2
  · have h0' : ((A - B : ℤ) : ZMod 4) = 0 := by push_cast; exact h0
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (A - B) 4).mp h0'; omega
  · have h0' : ((A - B - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h2]; ring
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (A - B - 2) 4).mp h0'; omega





 
private theorem exists_half_int_coords (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (z : 𝓞 K) :
    ∃ A B N : ℤ, (z : K) = algebraMap ℚ K ((A : ℚ) / 2) + algebraMap ℚ K ((B : ℚ) / 2) * (θ : K)
      ∧ A ^ 2 - d * B ^ 2 = 4 * N := by
  have hfr := finrank_rat_eq_two hmin hgen
  obtain ⟨bs, hbs, _⟩ := Internal.exists_basis_eq_one_self_of_notMem_range_of_isIntegral
    hfr (gen_notMem_range hmin) θ.isIntegral_coe
  set a := bs.repr (z : K) 0
  set c := bs.repr (z : K) 1
  have hz : (z : K) = algebraMap ℚ K a + algebraMap ℚ K c * (θ : K) := by
    have hsum := bs.sum_repr (z : K)
    rw [Fin.sum_univ_two, hbs] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    rw [← hsum, Algebra.smul_def, Algebra.smul_def, mul_one]
  obtain ⟨⟨A, hA⟩, ⟨N, hN⟩⟩ := exists_intCast_coords hmin hgen hz
  
  have h2c : (d : ℚ) * (2 * c) ^ 2 = ((A ^ 2 - 4 * N : ℤ) : ℚ) := by push_cast; rw [hA, hN]; ring
  have hcden : (2 * c).den = 1 := den_eq_one_of_squarefree_mul_sq_isInt hsf h2c
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (B : ℚ) = 2 * c :=
    ⟨(2 * c).num, by rw [← Rat.num_div_den (2 * c), hcden]; simp⟩
  have hABN : A ^ 2 - d * B ^ 2 = 4 * N := by
    have : ((A ^ 2 - d * B ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by push_cast; rw [hA, hB, hN]; ring
    exact_mod_cast this
  refine ⟨A, B, N, ?_, hABN⟩
  have hAa : (A : ℚ) / 2 = a := by rw [hA]; ring
  have hBc : (B : ℚ) / 2 = c := by rw [hB]; ring
  rw [hz, hAa, hBc]


 
private theorem exists_int_repr (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d)
    (hd4 : d % 4 = 2 ∨ d % 4 = 3) (z : 𝓞 K) : ∃ k l : ℤ, z = k • (1 : 𝓞 K) + l • θ := by
  obtain ⟨A, B, N, hz, hABN⟩ := exists_half_int_coords hmin hgen hsf z
  
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := two_dvd_of_sq_sub_mul_sq hd4 hABN
  have hAk : (A : ℚ) / 2 = (k : ℚ) := by rw [hk]; push_cast; ring
  have hBl : (B : ℚ) / 2 = (l : ℚ) := by rw [hl]; push_cast; ring
  
  
  refine ⟨k, l, RingOfIntegers.coe_injective ?_⟩
  change (z : K) = ((k • (1 : 𝓞 K) + l • θ) : K)
  rw [hz, hAk, hBl]
  push_cast [zsmul_eq_mul, map_intCast]
  ring

 
noncomputable def halfGen (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd4 : d % 4 = 1) : 𝓞 K :=
  ⟨(1 + (θ : K)) / 2, TauCeti.isIntegral_one_add_div_two_of_sq_eq (coe_gen_sq hmin) hd4⟩

 
@[simp] theorem coe_halfGen (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd4 : d % 4 = 1) :
    (halfGen hmin hd4 : K) = (1 + (θ : K)) / 2 := by
  unfold halfGen; rfl

 
theorem adjoin_rat_halfGen_eq_top (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd4 : d % 4 = 1) :
    Algebra.adjoin ℚ {(halfGen hmin hd4 : K)} = ⊤ := by
  rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  have hθ : (θ : K) = 2 * (halfGen hmin hd4 : K) - 1 := by rw [coe_halfGen]; ring
  rw [hθ]
  exact sub_mem (mul_mem (ofNat_mem _ 2) (Algebra.subset_adjoin (Set.mem_singleton _))) (one_mem _)


 
theorem minpoly_halfGen (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd4 : d % 4 = 1) :
    minpoly ℤ (halfGen hmin hd4) = X ^ 2 - X + C ((1 - d) / 4) := by
  set ω := halfGen hmin hd4
  set c : ℤ := (1 - d) / 4
  have h4 : 4 * c = 1 - d := by omega
  have hmonic : (X ^ 2 - X + C c : ℤ[X]).Monic := by
    simpa using (isMonicOfDegree_sub_add_two (R := ℤ) 1 c).monic
  have hdeg : (X ^ 2 - X + C c : ℤ[X]).natDegree = 2 := by
    simpa using (isMonicOfDegree_sub_add_two (R := ℤ) 1 c).natDegree_eq
  have hint : IsIntegral ℤ ω := Algebra.IsIntegral.isIntegral ω
  
  have hroot : aeval ω (X ^ 2 - X + C c : ℤ[X]) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_zero, ← aeval_algebraMap_apply]
    have hωK : algebraMap (𝓞 K) K ω = (1 + (θ : K)) / 2 := coe_halfGen hmin hd4
    have hθ : ((θ : K)) ^ 2 = (d : K) := coe_gen_sq hmin
    have h4K : (4 : K) * (c : K) = 1 - (d : K) := by exact_mod_cast h4
    rw [map_add, map_sub, map_pow, aeval_X, aeval_C, hωK, algebraMap_int_eq, eq_intCast]
    linear_combination (1 / 4 : K) * hθ + (1 / 4 : K) * h4K
  
  
  have hnotmem : ω ∉ (algebraMap ℤ (𝓞 K)).range := by
    rintro ⟨n, hn⟩
    apply gen_notMem_range hmin
    refine ⟨2 * n - 1, ?_⟩
    have hωK : (ω : K) = (1 + (θ : K)) / 2 := coe_halfGen hmin hd4
    have hnK : (ω : K) = (n : K) := by
      rw [← hn]; simp [algebraMap_int_eq, eq_intCast]
    rw [hωK] at hnK
    rw [map_sub, map_mul, map_one, map_ofNat, map_intCast]
    linear_combination -2 * hnK
  have h2le : 2 ≤ (minpoly ℤ ω).natDegree := (minpoly.two_le_natDegree_iff hint).mpr hnotmem
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic
    (minpoly.isIntegrallyClosed_dvd hint hroot) (by rw [hdeg]; exact h2le)).symm



 
private theorem exists_int_repr_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1) (z : 𝓞 K) :
    ∃ k l : ℤ, z = k • (1 : 𝓞 K) + l • halfGen hmin hd4 := by
  obtain ⟨A, B, N, hz, hABN⟩ := exists_half_int_coords hmin hgen hsf z
  obtain ⟨m, hm⟩ := two_dvd_sub_of_sq_sub_mul_sq hd4 hABN
  have hmABK : (A : K) - (B : K) = 2 * (m : K) := by exact_mod_cast hm
  
  
  refine ⟨m, B, RingOfIntegers.coe_injective ?_⟩
  change (z : K) = ((m • (1 : 𝓞 K) + B • halfGen hmin hd4) : K)
  rw [hz]
  push_cast [zsmul_eq_mul, map_intCast, map_div₀, map_ofNat, coe_halfGen]
  field_simp
  linear_combination hmABK



 
private theorem span_eq_top_of_int_repr {g : 𝓞 K} {bs : Basis (Fin 2) ℚ K}
    (hbs : (bs : Fin 2 → K) = ![1, (g : K)]) (hb : ∀ i, IsIntegral ℤ (bs i))
    (hrepr : ∀ z : 𝓞 K, ∃ k l : ℤ, z = k • (1 : 𝓞 K) + l • g) :
    Submodule.span ℤ (Set.range fun i => (⟨bs i, hb i⟩ : 𝓞 K)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨k, l, hkl⟩ := hrepr z
  
  
  have e0 : (⟨bs 0, hb 0⟩ : 𝓞 K) = 1 := by
    apply RingOfIntegers.coe_injective; change bs 0 = (1 : K); rw [hbs]; rfl
  have e1 : (⟨bs 1, hb 1⟩ : 𝓞 K) = g := by
    apply RingOfIntegers.coe_injective; change bs 1 = (g : K); rw [hbs]; rfl
  have h1 : (1 : 𝓞 K) ∈ Submodule.span ℤ (Set.range fun i => (⟨bs i, hb i⟩ : 𝓞 K)) :=
    e0 ▸ Submodule.subset_span (Set.mem_range_self 0)
  have hg : g ∈ Submodule.span ℤ (Set.range fun i => (⟨bs i, hb i⟩ : 𝓞 K)) :=
    e1 ▸ Submodule.subset_span (Set.mem_range_self 1)
  rw [hkl]
  exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hg)


 
theorem adjoin_halfGen_eq_top_of_mod_four_eq_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1) :
    Algebra.adjoin ℤ {halfGen hmin hd4} = (⊤ : Subalgebra ℤ (𝓞 K)) := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨k, l, hkl⟩ := exists_int_repr_one hmin hgen hsf hd4 z
  rw [hkl]
  exact add_mem (zsmul_mem (one_mem _) k)
    (zsmul_mem (Algebra.subset_adjoin (Set.mem_singleton _)) l)



 
theorem discr_eq_of_squarefree_of_mod_four_eq_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1) :
    NumberField.discr K = d := by
  have hfr := finrank_rat_eq_two hmin hgen
  have hωnotmem : ((1 + (θ : K)) / 2) ∉ (algebraMap ℚ K).range := by
    rintro ⟨q, hq⟩
    exact gen_notMem_range hmin ⟨2 * q - 1, by rw [map_sub, map_mul, map_one, map_ofNat, hq]; ring⟩
  obtain ⟨bs, hbs, hb⟩ := Internal.exists_basis_eq_one_self_of_notMem_range_of_isIntegral
    hfr hωnotmem (TauCeti.isIntegral_one_add_div_two_of_sq_eq (coe_gen_sq hmin) hd4)
  have hdd : Algebra.discr ℚ (bs : Fin 2 → K) = ((d : ℤ) : ℚ) := by
    rw [hbs]; exact discr_one_halfGen hmin hgen
  have hbs' : (bs : Fin 2 → K) = ![1, (halfGen hmin hd4 : K)] := by rw [coe_halfGen]; exact hbs
  have hspan := span_eq_top_of_int_repr hbs' hb (exists_int_repr_one hmin hgen hsf hd4)
  exact_mod_cast discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int bs hb hspan hdd


 
private theorem norm_gen_eq_neg_radicand (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Algebra.norm ℚ (θ : K) = -((d : ℤ) : ℚ) := by
  have hint : IsIntegral ℚ (θ : K) := θ.isIntegral_coe.tower_top
  set pb : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop' hint hgen
  have hpbgen : pb.gen = (θ : K) := PowerBasis.ofAdjoinEqTop'_gen hint hgen
  have hpbdim : pb.dim = 2 := by rw [← pb.finrank, finrank_rat_eq_two hmin hgen]
  have hnorm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [hpbgen, hpbdim, minpoly_rat_quadratic hmin] at hnorm
  simpa using hnorm

 
private theorem norm_eq_of_coords (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {z : 𝓞 K} {a c : ℚ}
    (hz : (z : K) = algebraMap ℚ K a + algebraMap ℚ K c * (θ : K)) :
    Algebra.norm ℚ (z : K) = a ^ 2 - ((d : ℤ) : ℚ) * c ^ 2 := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨finrank_rat_eq_two hmin hgen⟩
  rw [hz, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul ℚ K c a (θ : K),
    trace_gen_eq_zero hmin, norm_gen_eq_neg_radicand hmin hgen]
  ring








 
theorem exists_sq_sub_mul_sq_eq_four_mul_norm (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (z : 𝓞 K) :
    ∃ A B : ℤ, A ^ 2 - d * B ^ 2 = 4 * Algebra.norm ℤ z := by
  obtain ⟨A, B, -, hz, -⟩ := exists_half_int_coords hmin hgen hsf z
  refine ⟨A, B, ?_⟩
  have hQ : Algebra.norm ℚ (z : K) = ((A : ℚ) / 2) ^ 2 - ((d : ℤ) : ℚ) * ((B : ℚ) / 2) ^ 2 :=
    norm_eq_of_coords hmin hgen hz
  have hcast : ((A ^ 2 - d * B ^ 2 : ℤ) : ℚ) = ((4 * Algebra.norm ℤ z : ℤ) : ℚ) := by
    push_cast
    rw [Algebra.coe_norm_int, hQ]
    ring
  exact_mod_cast hcast


 
theorem exists_sq_sub_mul_sq_eq_norm_of_mod_four_ne_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) (z : 𝓞 K) :
    ∃ A B : ℤ, A ^ 2 - d * B ^ 2 = Algebra.norm ℤ z := by
  obtain ⟨A, B, hz⟩ := exists_int_repr hmin hgen hsf
    (TauCeti.Int.emod_four_eq_two_or_three_of_squarefree hsf hd4) z
  refine ⟨A, B, ?_⟩
  have hzK : (z : K) = algebraMap ℚ K (A : ℚ) + algebraMap ℚ K (B : ℚ) * (θ : K) := by
    rw [hz]
    push_cast [zsmul_eq_mul]
    simp
  have hQ : Algebra.norm ℚ (z : K) = (A : ℚ) ^ 2 - ((d : ℤ) : ℚ) * (B : ℚ) ^ 2 :=
    norm_eq_of_coords hmin hgen hzK
  have hcast : ((A ^ 2 - d * B ^ 2 : ℤ) : ℚ) = ((Algebra.norm ℤ z : ℤ) : ℚ) := by
    push_cast
    rw [Algebra.coe_norm_int, hQ]
  exact_mod_cast hcast

variable (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
  (hsf : Squarefree d) (hd4 : d % 4 ≠ 1)

include hmin hgen hsf hd4 in

 
theorem adjoin_gen_eq_top_of_mod_four_ne_one :
    Algebra.adjoin ℤ {θ} = (⊤ : Subalgebra ℤ (𝓞 K)) := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨k, l, hkl⟩ := exists_int_repr hmin hgen hsf
    (TauCeti.Int.emod_four_eq_two_or_three_of_squarefree hsf hd4) z
  rw [hkl]
  exact add_mem (zsmul_mem (one_mem _) k)
    (zsmul_mem (Algebra.subset_adjoin (Set.mem_singleton θ)) l)

include hmin hgen hsf hd4 in


 
theorem discr_eq_four_mul_of_mod_four_ne_one : NumberField.discr K = 4 * d := by
  have hfr := finrank_rat_eq_two hmin hgen
  have hd4' := TauCeti.Int.emod_four_eq_two_or_three_of_squarefree hsf hd4
  obtain ⟨bs, hbs, hb⟩ := Internal.exists_basis_eq_one_self_of_notMem_range_of_isIntegral
    hfr (gen_notMem_range hmin) θ.isIntegral_coe
  
  have hdd : Algebra.discr ℚ (bs : Fin 2 → K) = ((4 * d : ℤ) : ℚ) := by
    rw [hbs]; exact discr_one_gen hmin hgen
  have hspan := span_eq_top_of_int_repr hbs hb (exists_int_repr hmin hgen hsf hd4')
  exact discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int bs hb hspan hdd

end NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}


 
theorem prod_dvd_natAbs_of_mod_four_eq_one
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd4 : d % 4 = 1) {s : Finset ℕ}
    (hpprime : ∀ p ∈ s, p.Prime) (hdvddiscr : ∀ p ∈ s, (p : ℤ) ∣ NumberField.discr K) :
    (∏ p ∈ s, p) ∣ d.natAbs := by
  have hdisc : NumberField.discr K = d :=
    NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4
  exact Finset.prod_primes_dvd d.natAbs (fun p hp => (hpprime p hp).prime) fun p hp => by
    simpa [hdisc] using Int.natAbs_dvd_natAbs.mpr (hdvddiscr p hp)


 
theorem prod_dvd_two_mul_natAbs_of_mod_four_ne_one
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) {s : Finset ℕ}
    (hpprime : ∀ p ∈ s, p.Prime) (hdvddiscr : ∀ p ∈ s, (p : ℤ) ∣ NumberField.discr K) :
    (∏ p ∈ s, p) ∣ 2 * d.natAbs := by
  have hdisc : NumberField.discr K = 4 * d :=
    NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4
  exact Finset.prod_primes_dvd (2 * d.natAbs) (fun p hp => (hpprime p hp).prime)
    fun p hp => by
      have h4 : p ∣ 4 * d.natAbs := by
        simpa [hdisc, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr (hdvddiscr p hp)
      rcases ((hpprime p hp).dvd_mul).mp h4 with h' | h'
      · 
        have h22 : p ∣ 2 ^ 2 := by simpa using h'
        exact ((hpprime p hp).dvd_of_dvd_pow h22).mul_right _
      · exact h'.mul_left 2



 
theorem isSquare_neg_one_of_norm_eq_neg_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {p : ℕ} [Fact p.Prime]
    (hpd : (p : ℤ) ∣ d) {z : 𝓞 K} (hz : Algebra.norm ℚ (z : K) = -1) :
    IsSquare (-1 : ZMod p) := by
  obtain ⟨A, B, hAB⟩ := exists_sq_sub_mul_sq_eq_four_mul_norm hmin hgen hsf z
  have hzℤ : Algebra.norm ℤ z = -1 := by exact_mod_cast (Algebra.coe_norm_int z).trans hz
  have h := jacobiSym_eq_one_of_dvd_of_four_mul_eq_sq_sub_mul_sq (n := -1) hpd (by simp)
    (by rw [hAB, hzℤ])
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff p (by simp)] at h
  exact_mod_cast h



 
theorem norm_ne_neg_one_of_mod_four_eq_three_of_dvd (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {p : ℕ}
    (hp : p % 4 = 3) (hpd : (p : ℤ) ∣ d) (z : 𝓞 K) : Algebra.norm ℚ (z : K) ≠ -1 := fun hz => by
  have hsqf : Squarefree p := Int.squarefree_natCast.mp (hsf.squarefree_of_dvd hpd)
  obtain ⟨q, hq, hq3⟩ : ∃ q ∈ p.primeFactors, q % 4 = 3 := by
    by_contra h
    push Not at h
    exact (ZMod.isSquare_neg_one_iff' hsqf).mp
      ((ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three hsqf).mpr h) dvd_rfl hp
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have hqd : (q : ℤ) ∣ d :=
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq)).trans hpd
  exact ZMod.exists_sq_eq_neg_one_iff.mp (isSquare_neg_one_of_norm_eq_neg_one hmin hgen hsf hqd hz)
    hq3

end TauCeti.NumberField
