import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveDiscriminantBounds.FieldTheory_Trace
import Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveDiscriminantBounds.NumberTheory_NumberField_Internal_QuadraticIntegralBasis
import Mathlib.Algebra.Polynomial.Monic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Adjusted module headers and imports.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/Discriminant/Basic.lean
-/

open Module

namespace NumberField


 
theorem abs_discr_le_of_basis_isIntegral {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(NumberField.discr K : ℚ)| ≤ |Algebra.discr ℚ (b : ι → K)| := by
  classical
  
  set c := NumberField.integralBasis K with hc
  
  obtain ⟨e, -⟩ : ∃ _ : Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K) ≃ ι, True := by
    refine ⟨Fintype.equivOfCardEq ?_, trivial⟩
    rw [← Module.finrank_eq_card_basis c, ← Module.finrank_eq_card_basis b]
  
  set P : Matrix ι ι ℚ := (c.reindex e).toMatrix b with hPdef
  have hdiscc : Algebra.discr ℚ (c.reindex e) = (NumberField.discr K : ℚ) := by
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, hc, NumberField.coe_discr]
  have hP : Algebra.discr ℚ b = P.det ^ 2 * (NumberField.discr K : ℚ) := by
    rw [← hdiscc]
    convert Algebra.discr_of_matrix_vecMul (c.reindex e) P using 2
    convert (Module.Basis.toMatrix_map_vecMul (c.reindex e) b).symm using 1
  
  obtain ⟨d, hd⟩ : ∃ d : ℤ, P.det = d := by
    have hP_int : ∀ i j, ∃ z : ℤ, P i j = z := by
      intro i j
      obtain ⟨y, hy⟩ : ∃ y : NumberField.RingOfIntegers K, b j = algebraMap _ K y :=
        ⟨⟨b j, hb j⟩, rfl⟩
      refine ⟨(NumberField.RingOfIntegers.basis K).repr y (e.symm i), ?_⟩
      rw [hPdef, Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, hc, hy]
      simp
    choose f hf using hP_int
    exact ⟨(Matrix.of f).det, by simp [hf, Matrix.det_apply']⟩
  rw [hP, abs_mul, hd]
  rcases eq_or_ne d 0 with hd0 | hd0
  · exact absurd (by rw [hP, hd, hd0]; push_cast; ring)
      (Algebra.discr_not_zero_of_basis ℚ b)
  · refine le_mul_of_one_le_left (abs_nonneg _) ?_
    rw [abs_pow]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs hd0)


 
theorem abs_discr_le_of_basis_isIntegral_of_abs_discr_le {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) {B : ℚ} (hB : |Algebra.discr ℚ (b : ι → K)| ≤ B) :
    |(NumberField.discr K : ℚ)| ≤ B :=
  (abs_discr_le_of_basis_isIntegral b hb).trans hB


 
theorem natAbs_discr_le_of_basis_isIntegral_of_discr_eq_int {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) {d : ℤ} (hdisc : Algebra.discr ℚ (b : ι → K) = (d : ℚ)) :
    (NumberField.discr K).natAbs ≤ d.natAbs := by
  have hq : |(NumberField.discr K : ℚ)| ≤ |(d : ℚ)| := by
    simpa [hdisc] using abs_discr_le_of_basis_isIntegral b hb
  rw [← Nat.cast_le (α := ℤ), Nat.cast_natAbs, Nat.cast_natAbs]
  exact_mod_cast hq


 
theorem natAbs_discr_le_of_basis_isIntegral_of_discr_eq_int_of_natAbs_le
    {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) {d : ℤ} {D : ℕ}
    (hdisc : Algebra.discr ℚ (b : ι → K) = (d : ℚ)) (hd : d.natAbs ≤ D) :
    (NumberField.discr K).natAbs ≤ D :=
  (natAbs_discr_le_of_basis_isIntegral_of_discr_eq_int b hb hdisc).trans hd


 
theorem natAbs_discr_le_of_basis_isIntegral_of_discr_eq_nat
    {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) {D : ℕ}
    (hdisc : Algebra.discr ℚ (b : ι → K) = (D : ℚ)) : (NumberField.discr K).natAbs ≤ D := by
  exact natAbs_discr_le_of_basis_isIntegral_of_discr_eq_int_of_natAbs_le
    b hb (d := (D : ℤ)) (by simpa using hdisc) (by simp)



 
theorem abs_discr_le_int_of_basis_isIntegral_of_discr_eq_int_of_natAbs_le
    {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) {d : ℤ} {D : ℕ}
    (hdisc : Algebra.discr ℚ (b : ι → K) = (d : ℚ)) (hd : d.natAbs ≤ D) :
    |NumberField.discr K| ≤ (D : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast
    natAbs_discr_le_of_basis_isIntegral_of_discr_eq_int_of_natAbs_le b hb hdisc hd


 
theorem abs_discr_le_of_sq_intCast {K : Type*} [Field K] [NumberField K]
    {x : K} {a : ℤ} (hfin : finrank ℚ K = 2)
    (hx2 : x ^ 2 = algebraMap ℤ K a) (hx : x ∉ (algebraMap ℚ K).range) :
    |(NumberField.discr K : ℚ)| ≤ 4 * |(a : ℚ)| := by
  classical
  
  have hcast : algebraMap ℤ K a = algebraMap ℚ K (a : ℚ) := by
    rw [IsScalarTower.algebraMap_apply ℤ ℚ K, eq_intCast (algebraMap ℤ ℚ) a]
  have hx2' : x ^ 2 = algebraMap ℚ K (a : ℚ) := hx2.trans hcast
  
  have hxint : IsIntegral ℤ x := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C a,
      Polynomial.monic_X_pow_sub_C a (by norm_num), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, ← hx2, sub_self]
  
  
  obtain ⟨b, hbcoe, hb_int⟩ :=
    Internal.exists_basis_eq_one_self_of_notMem_range_of_isIntegral hfin hx hxint
  
  have hmain := NumberField.abs_discr_le_of_basis_isIntegral b hb_int
  rw [hbcoe, TauCeti.Algebra.discr_one_elem_eq_of_sq_algebraMap hfin hx2' hx] at hmain
  simpa [abs_mul] using hmain


 
theorem abs_discr_le_int_of_sq_intCast {K : Type*} [Field K] [NumberField K]
    {x : K} {a : ℤ} (hfin : finrank ℚ K = 2)
    (hx2 : x ^ 2 = algebraMap ℤ K a) (hx : x ∉ (algebraMap ℚ K).range) :
    |NumberField.discr K| ≤ 4 * |a| := by
  exact_mod_cast abs_discr_le_of_sq_intCast hfin hx2 hx

end NumberField
