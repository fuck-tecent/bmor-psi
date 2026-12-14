import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLPrimitiveRootNumberNorm
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.PrimitiveCharacters
import Mathlib.NumberTheory.Harmonic.Bounds

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticPolyaVinogradov (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open Complex Finset ZMod

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

theorem IsPrimitive.norm_gaussSum_stdAddChar
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (_hq : 1 < q) :
    ‖gaussSum χ stdAddChar‖ = Real.sqrt q := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hpow : (q : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt q : ℂ) := by
    calc
      (q : ℂ) ^ (1 / 2 : ℂ) = (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by norm_num
      _ = (((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
        (Complex.ofReal_cpow (le_of_lt hqpos) (1 / 2 : ℝ)).symm
      _ = (Real.sqrt q : ℂ) := by rw [Real.sqrt_eq_rpow]
  have hr := hχ.norm_rootNumber
  rw [rootNumber, norm_div, norm_div, norm_pow, Complex.norm_I, one_pow,
    hpow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hr
  have hsqrt : Real.sqrt (q : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hqpos
  field_simp [hsqrt] at hr
  exact hr

theorem IsPrimitive.sum_range_fourier_completion
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (M : ℕ) :
    (∑ n ∈ range M, χ (n : ZMod q)) =
      (q : ℂ)⁻¹ * gaussSum χ stdAddChar *
        ∑ j : ZMod q, χ⁻¹ (-j) *
          ∑ n ∈ range M, stdAddChar (j * (n : ZMod q)) := by
  have hinv (n : ℕ) :
      χ (n : ZMod q) = (q : ℂ)⁻¹ *
        ∑ j : ZMod q, stdAddChar (j * (n : ZMod q)) *
          (χ⁻¹ (-j) * gaussSum χ stdAddChar) := by
    have hdft (j : ZMod q) :
        ZMod.dft (χ : ZMod q → ℂ) j = χ⁻¹ (-j) * gaussSum χ stdAddChar :=
      hχ.fourierTransform_eq_inv_mul_gaussSum j
    have hi := congrArg (fun f : ZMod q → ℂ => f (n : ZMod q))
      (ZMod.dft.symm_apply_apply (χ : ZMod q → ℂ))
    rw [ZMod.invDFT_apply] at hi
    simp only [hdft, smul_eq_mul] at hi
    exact hi.symm
  simp_rw [hinv]
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc
    (q : ℂ)⁻¹ * ∑ j : ZMod q, ∑ n ∈ range M,
        stdAddChar (j * (n : ZMod q)) * (χ⁻¹ (-j) * gaussSum χ stdAddChar) =
        (q : ℂ)⁻¹ * gaussSum χ stdAddChar *
          ∑ j : ZMod q, χ⁻¹ (-j) *
            ∑ n ∈ range M, stdAddChar (j * (n : ZMod q)) := by
      rw [mul_assoc]
      apply congrArg ((q : ℂ)⁻¹ * ·)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring

end DirichletCharacter
