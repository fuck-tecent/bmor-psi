import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Conjectures.EmberEdisonNumberTheory.TauCetiCyclotomicDiscriminantSupport.DifferentDerivative

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Adapted module headers for Goldbach.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/NumberField/Cyclotomic/Ramification.lean
-/

section

namespace IsCyclotomicExtension

open NumberField TauCeti in


 
theorem natCast_mem_differentIdeal (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (m : ℕ) [IsCyclotomicExtension {m} K M] :
    (m : 𝓞 M) ∈ differentIdeal (𝓞 K) (𝓞 M) := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · 
    simp
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) K M
    (Set.mem_singleton m) (NeZero.ne m)
  
  
  simpa using natCast_mul_mem_differentIdeal_of_pow_eq (K := K) (L := M) (x := hζ.toInteger)
    (a := (1 : 𝓞 K)) (IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := m) hζ)
    (by rw [map_one]; exact hζ.toInteger_isPrimitiveRoot.pow_eq_one)

open NumberField in

 
theorem isUnramifiedAt_of_natCast_notMem {K : Type*} [Field K] [NumberField K]
    (F : Type*) [Field F] [Algebra K F] (m : ℕ)
    [IsCyclotomicExtension {m} K F] {p : Ideal (𝓞 K)} (hm : (m : 𝓞 K) ∉ p)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver p] : Algebra.IsUnramifiedAt (𝓞 K) Q := by
  have : NumberField F := IsCyclotomicExtension.numberField {m} K F
  by_contra hQ
  refine hm ((Ideal.mem_of_liesOver Q p _).mpr ?_)
  simpa using Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hQ)
    (natCast_mem_differentIdeal K F m)

open NumberField in


 
theorem prime_dvd_natAbs_discr_or_dvd_of_dvd_natAbs_discr (K M : Type*) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] (m : ℕ) [IsCyclotomicExtension {m} K M]
    {p : ℕ} (hp : p.Prime) (hpM : p ∣ (NumberField.discr M).natAbs) :
    p ∣ (NumberField.discr K).natAbs ∨ p ∣ m := by
  
  
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) M (𝓞 M)] at hpM
  rcases hp.dvd_mul.mp hpM with h | h
  · 
    refine Or.inr (hp.dvd_of_dvd_pow (n := Module.finrank ℤ (𝓞 M)) (h.trans ?_))
    have hnorm := Ideal.absNorm_dvd_norm_of_mem (natCast_mem_differentIdeal K M m)
    rwa [Algebra.norm_natCast, ← Nat.cast_pow, Int.natCast_dvd_natCast] at hnorm
  · exact Or.inl (hp.dvd_of_dvd_pow h)

end IsCyclotomicExtension

end
