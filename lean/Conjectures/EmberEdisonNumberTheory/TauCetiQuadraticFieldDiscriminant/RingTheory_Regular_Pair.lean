import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Ideal.Operations

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/Regular/Pair.lean
-/

section

universe u v

open RingTheory.Sequence Module Pointwise

section Pow

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

 
theorem TauCeti.isSMulRegular_quotSMulTop_iff {a b : R} :
    IsSMulRegular (QuotSMulTop a M) b ↔
      ∀ m c : M, a • c = b • m → m ∈ a • (⊤ : Submodule R M) :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem _ b).trans <| forall_congr' fun m ↦ by
    simp [Submodule.mem_smul_pointwise_iff_exists (b • m)]

 
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotSMulTop_pow {a b : R}
    (h : IsWeaklyRegular M [a, b]) (n j : ℕ) : IsSMulRegular (QuotSMulTop (a ^ n) M) (b ^ j) := by
  obtain ⟨ha, hb⟩ := (isWeaklyRegular_cons_iff M a [b]).1 h
  rw [isWeaklyRegular_singleton_iff] at hb
  refine isSMulRegular_iff_right_eq_zero_of_smul.2 fun q hq ↦ ?_
  induction q using Submodule.Quotient.induction_on with | H x => ?_
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
  rw [Submodule.Quotient.mk_eq_zero]
  
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hq
    
    have hxa : x ∈ a • (⊤ : Submodule R M) := by
      refine (Submodule.Quotient.mk_eq_zero _).1 ((hb.pow j).right_eq_zero_of_smul ?_)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← hy, pow_succ',
        mul_smul]
      exact Submodule.smul_mem_pointwise_smul _ a ⊤ trivial
    obtain ⟨x', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hxa
    
    have hx' : b ^ j • x' = a ^ n • y := ha <| by
      simp only [smul_comm a (b ^ j), ← mul_smul, ← pow_succ', hy]
    obtain ⟨c, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
      (ih x' (hx' ▸ Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial))
    rw [smul_smul, ← pow_succ']
    exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial


 
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotSMulTop_pow_swap {a b : R}
    (h : IsWeaklyRegular M [a, b]) (n j : ℕ) : IsSMulRegular (QuotSMulTop (b ^ n) M) (a ^ j) := by
  have ha : IsSMulRegular M (a ^ j) := ((isWeaklyRegular_cons_iff M a [b]).1 h).1.pow j
  refine TauCeti.isSMulRegular_quotSMulTop_iff.2 fun m c hc ↦ ?_
  
  obtain ⟨d, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
    (TauCeti.isSMulRegular_quotSMulTop_iff.1 (h.isSMulRegular_quotSMulTop_pow j n) c m hc.symm)
  
  obtain rfl : b ^ n • d = m := ha <| by simp only [← hc, smul_comm (a ^ j)]
  exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial


 
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotient_pow_smul_top {a b : R}
    (h : IsWeaklyRegular M [a, b]) (n : ℕ) :
    IsSMulRegular (M ⧸ (Ideal.span {b} ^ n • ⊤ : Submodule R M)) a := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  simpa only [pow_one] using h.isSMulRegular_quotSMulTop_pow_swap n 1

namespace RingTheory.Sequence.IsWeaklyRegular


 
theorem pow_smul_top_inf_pow_smul_top_eq_mul_smul_top
    {a b : R} (h : IsWeaklyRegular M [a, b]) (r s : ℕ) :
    a ^ r • (⊤ : Submodule R M) ⊓ b ^ s • ⊤ = (a ^ r * b ^ s) • ⊤ := by
  apply le_antisymm
  · simpa only [smul_smul, inf_comm, mul_comm] using
      smul_top_inf_eq_smul_of_isSMulRegular_on_quot (h.isSMulRegular_quotSMulTop_pow r s)
  · rw [mul_smul]
    apply le_inf
    · exact smul_mono_right _ le_top
    · rw [smul_comm]
      exact smul_mono_right _ le_top


 
theorem span_singleton_pow_inf_span_singleton_pow_eq_span_singleton_mul
    {a b : R} (h : IsWeaklyRegular R [a, b]) (r s : ℕ) :
    Ideal.span {a ^ r} ⊓ Ideal.span {b ^ s} = Ideal.span {a ^ r * b ^ s} := by
  simpa only [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top,
    Ideal.span_singleton_mul_span_singleton] using
      h.pow_smul_top_inf_pow_smul_top_eq_mul_smul_top r s

end RingTheory.Sequence.IsWeaklyRegular

end Pow
