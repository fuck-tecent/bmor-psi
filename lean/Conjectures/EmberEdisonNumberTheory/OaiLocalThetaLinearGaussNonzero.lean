import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiLocalThetaLinearGaussNonzero :
    (∀ (F : Type) [Field F] [Fintype F] (χ : MulChar F ℂ),
      χ ^ 2 ≠ 1 →
        χ ≠ χ ^ 3 ∧
        ∀ (ψ : AddChar F ℂ), ψ.IsPrimitive → ∀ ε : F, ε ≠ 0 →
          (Fintype.card F : ℂ)⁻¹ * gaussSum χ (ψ.mulShift (-1)) *
            gaussSum χ⁻¹ ψ * χ ε ≠ 0) := by
  intro F _ _ χ hχ₂
  have hχ : χ ≠ 1 := by
    intro h
    exact hχ₂ (by simp [h])
  constructor
  · intro h
    apply hχ₂
    calc
      χ ^ 2 = χ ^ 3 * χ⁻¹ := by group
      _ = χ * χ⁻¹ := by rw [← h]
      _ = 1 := by group
  · intro ψ hψ ε hε
    have hχinv : χ⁻¹ ≠ 1 := by
      intro h
      apply hχ
      calc
        χ = (χ⁻¹)⁻¹ := by group
        _ = 1 := by rw [h]; simp
    have hcard : (Fintype.card F : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : F)⟩).ne'
    have hψshift : (ψ.mulShift (-1)).IsPrimitive :=
      AddChar.IsPrimitive.of_ne_one
        (hψ (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)))
    have hg1 := gaussSum_ne_zero_of_nontrivial hcard hχ hψshift
    have hg2 := gaussSum_ne_zero_of_nontrivial hcard hχinv hψ
    have hχε : χ ε ≠ 0 := χ.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hε)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hcard) hg1) hg2) hχε
