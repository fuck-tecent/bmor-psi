import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Adapted module headers for Goldbach.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Algebra/Polynomial/Card/BoundedCoeff.lean
-/

open Polynomial

namespace TauCeti.Polynomial

variable {R : Type*} [Semiring R]



 
private theorem coeff_injOn_natDegree_le (d : ℕ) :
    Set.InjOn (fun (f : R[X]) (i : Fin (d + 1)) => f.coeff i) {f | f.natDegree ≤ d} := by
  intro f hf g hg hfg
  rw [Set.mem_ofPred_eq] at hf hg
  exact (ext_iff_natDegree_le hf hg).2 fun i hi => congrFun hfg ⟨i, Nat.lt_succ_of_le hi⟩










 
theorem ncard_natDegree_le_coeff_mem_pi (d : ℕ) (s : Fin (d + 1) → Finset R) :
    {f : R[X] | f.natDegree ≤ d ∧ ∀ i : Fin (d + 1), f.coeff i ∈ s i}.ncard =
      ∏ i, (s i).card := by
  classical
  have hinj : Set.InjOn (fun (f : R[X]) (i : Fin (d + 1)) => f.coeff i)
      {f : R[X] | f.natDegree ≤ d ∧ ∀ i : Fin (d + 1), f.coeff i ∈ s i} :=
    (coeff_injOn_natDegree_le d).mono fun f hf => hf.1
  rw [← hinj.ncard_image, ← Fintype.card_piFinset s, ← Set.ncard_coe_finset]
  congr 1
  ext c
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf.2
  · 
    intro hc
    have hcoeff (i : Fin (d + 1)) : (ofFn (d + 1) c).coeff i = c i :=
      ofFn_coeff_eq_val_of_lt c i.2
    refine ⟨ofFn (d + 1) c, ⟨Nat.le_of_lt_succ (ofFn_natDegree_lt d.succ_pos c), fun i => ?_⟩,
      funext hcoeff⟩
    rw [hcoeff]
    exact hc i



 
theorem finite_setOf_natDegree_le_coeff_mem_pi (d : ℕ) {s : Fin (d + 1) → Set R}
    (hs : ∀ i, (s i).Finite) :
    {f : R[X] | f.natDegree ≤ d ∧ ∀ i : Fin (d + 1), f.coeff i ∈ s i}.Finite := by
  refine ((Set.Finite.pi hs).subset ?_).of_finite_image
    ((coeff_injOn_natDegree_le d).mono fun _ hf => hf.1)
  exact Set.image_subset_iff.2 fun _ hf i _ => hf.2 i





 
theorem finite_setOf_natDegree_le_coeff_mem (d : ℕ) {U : Set R} (hU : U.Finite) :
    {f : R[X] | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ U}.Finite :=
  (finite_setOf_natDegree_le_coeff_mem_pi d fun _ => hU).subset fun _ hf => ⟨hf.1, fun i => hf.2 i⟩




 
theorem ncard_natDegree_le_coeff_mem_le (d : ℕ) (U : Finset R) :
    {f : R[X] | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ U}.ncard ≤ U.card ^ (d + 1) :=
  calc {f : R[X] | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ U}.ncard
      ≤ {f : R[X] | f.natDegree ≤ d ∧ ∀ i : Fin (d + 1), f.coeff i ∈ U}.ncard :=
        Set.ncard_le_ncard (fun _ hf => ⟨hf.1, fun i => hf.2 i⟩)
          (finite_setOf_natDegree_le_coeff_mem_pi d fun _ => U.finite_toSet)
    _ = ∏ _i : Fin (d + 1), U.card := ncard_natDegree_le_coeff_mem_pi d fun _ => U
    _ = U.card ^ (d + 1) := by rw [Finset.prod_const, Finset.card_fin]




 
private theorem setOf_abs_intCoeff_le_eq (d B : ℕ) :
    {f : ℤ[X] | f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (B : ℤ)} =
      {f : ℤ[X] | f.natDegree ≤ d ∧ ∀ i : Fin (d + 1), f.coeff i ∈ Finset.Icc (-(B : ℤ)) B} := by
  ext f
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc, ← abs_le]
  refine and_congr_right fun hd => ⟨fun h i => h i, fun h i => ?_⟩
  rcases le_or_gt i d with hi | hi
  · exact h ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi), abs_zero]
    exact B.cast_nonneg



 
theorem ncard_natDegree_le_abs_intCoeff_le (d B : ℕ) :
    {f : ℤ[X] | f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (B : ℤ)}.ncard = (2 * B + 1) ^ (d + 1) := by
  have hU : (Finset.Icc (-(B : ℤ)) B).card = 2 * B + 1 := by
    rw [Int.card_Icc]; omega
  rw [setOf_abs_intCoeff_le_eq, ncard_natDegree_le_coeff_mem_pi]
  simp [hU]


 
theorem finite_setOf_natDegree_le_abs_intCoeff_le (d B : ℕ) :
    {f : ℤ[X] | f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (B : ℤ)}.Finite := by
  rw [setOf_abs_intCoeff_le_eq]
  exact finite_setOf_natDegree_le_coeff_mem_pi d fun _ => (Finset.Icc (-(B : ℤ)) B).finite_toSet

end TauCeti.Polynomial
