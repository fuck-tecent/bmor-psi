import Mathlib

/-
Copyright (c) 2026 contributors to lixiang90's Analytic Number Theory project. All rights reserved.
Adapted from DedekindEta. Licensed under Apache 2.0.
-/

noncomputable section

open Complex Filter Function Set Topology

open UpperHalfPlane hiding I

open ModularForm ModularGroup SlashInvariantForm

open scoped BigOperators Manifold MatrixGroups Real ArithmeticFunction.sigma

namespace GoldbachPartition

section DefinitionAndProduct

theorem eta_eq_cexp_mul_tprod (z : ℂ) :
    ModularForm.eta z =
      Complex.exp (π * Complex.I * z / 12) *
        ∏' n : ℕ, (1 - Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * z)) := by
  have h1 : Function.Periodic.qParam 24 z = Complex.exp (π * Complex.I * z / 12) := by
    simp only [Periodic.qParam]
    congr 1
    push_cast
    ring
  have h2 :
      (∏' n : ℕ, (1 - ModularForm.eta_q n z)) =
        ∏' n : ℕ, (1 - Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * z)) := by
    refine tprod_congr fun n => ?_
    rw [ModularForm.eta_q_eq_cexp]
  rw [ModularForm.eta, h1, h2]

theorem eta_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : ModularForm.eta z ≠ 0 :=
  ModularForm.eta_ne_zero hz

end DefinitionAndProduct

section InversionAndBranch

theorem cpow_half_neg_I_mul_eq (τ : ℍ) :
    (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) = (Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (τ : ℂ) := by
  have hargτ_pos : 0 < (τ : ℂ).arg := by
    have hnonneg : 0 ≤ (τ : ℂ).arg := Complex.arg_nonneg_iff.mpr τ.im_pos.le
    have hne : (τ : ℂ).arg ≠ 0 := by
      intro h0
      have him := (Complex.arg_eq_zero_iff.mp h0).2
      exact τ.im_pos.ne' him
    exact lt_of_le_of_ne hnonneg hne.symm
  have hargτ_lt : (τ : ℂ).arg < π := by
    have hle : (τ : ℂ).arg ≤ π := Complex.arg_le_pi _
    have hne : (τ : ℂ).arg ≠ π := by
      intro hpi
      have him := (Complex.arg_eq_pi_iff.mp hpi).2
      exact τ.im_pos.ne' him
    exact lt_of_le_of_ne hle hne
  have hsum_mem : (-Complex.I).arg + (τ : ℂ).arg ∈ Set.Ioc (-π) π := by
    rw [Complex.arg_neg_I]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmul := Complex.mul_cpow hsum_mem (1 / 2 : ℂ)
  have hhalf : (1 / 2 : ℂ) = (2⁻¹ : ℂ) := by norm_num
  rw [hhalf] at hmul ⊢
  rw [hmul]
  have hI_arg : Complex.I.arg ≠ π := by
    rw [Complex.arg_I]
    linarith [Real.pi_pos]
  have hnegI : (-Complex.I) ^ (2⁻¹ : ℂ) = (Complex.sqrt Complex.I)⁻¹ := by
    rw [← Complex.inv_I, Complex.inv_cpow Complex.I (2⁻¹ : ℂ) hI_arg]
    rfl
  rw [hnegI]
  rfl

theorem eta_inv (τ : ℍ) :
    ModularForm.eta (-(τ : ℂ)⁻¹) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * ModularForm.eta (τ : ℂ) := by
  have he :
      ModularForm.eta (-1 / (τ : ℂ)) =
        (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (τ : ℂ) * ModularForm.eta (τ : ℂ)) := by
    simpa only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] using
      ModularForm.eta_comp_eq_csqrt_I_inv τ.2
  rw [show -(τ : ℂ)⁻¹ = -1 / (τ : ℂ) by ring, he, ← mul_assoc, cpow_half_neg_I_mul_eq τ]

end InversionAndBranch

end GoldbachPartition
