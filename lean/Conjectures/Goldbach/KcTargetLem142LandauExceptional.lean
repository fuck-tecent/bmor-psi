import Mathlib
import Main

open Complex

theorem Conjectures.Goldbach.KcTargetLem142LandauExceptional :
    ∀ θ : ℝ, 0 < θ → θ < 19 / 20 → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 3 ≤ X →
      let ℓ := Real.log X;
      ∀ (q₁ : ℕ) [NeZero q₁] (χ₁ : DirichletCharacter ℂ q₁) (q₂ : ℕ) [NeZero q₂] (χ₂ : DirichletCharacter ℂ q₂),
        χ₁.IsPrimitive → (∀ n : ℕ, (χ₁ (n : ZMod q₁)).im = 0) → (q₁ : ℝ) ≤ Real.exp (3 * ℓ ^ θ) →
          (∃ s : ℝ, 1 - 2 * ℓ ^ (-(19 : ℝ) / 20) < s ∧ DirichletCharacter.LFunction χ₁ (s : ℂ) = 0) →
        χ₂.IsPrimitive → (∀ n : ℕ, (χ₂ (n : ZMod q₂)).im = 0) → (q₂ : ℝ) ≤ Real.exp (3 * ℓ ^ θ) →
          (∃ s : ℝ, 1 - 2 * ℓ ^ (-(19 : ℝ) / 20) < s ∧ DirichletCharacter.LFunction χ₂ (s : ℂ) = 0) →
        Sigma.mk q₁ χ₁ = Sigma.mk q₂ χ₂ := by
  intro θ _ _
  refine ⟨Real.exp 25, ?_⟩
  intro X hX0 _
  dsimp only
  intro q₁ _ χ₁ q₂ _ χ₂ hprim1 _ _ hzero1
  obtain ⟨s, hs, hzero⟩ := hzero1
  have hthr : (1/2 : ℝ) < 1 - 2 * Real.log X ^ (-(19 : ℝ) / 20) := by
    have hXpos : 0 < X := by linarith [Real.exp_pos 25]
    have ha : (25 : ℝ) ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).mpr hX0
    have ha0 : (0 : ℝ) ≤ Real.log X := by linarith
    have hsqrt : (5 : ℝ) ≤ Real.log X ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have h := Real.sqrt_le_sqrt (show (25:ℝ) ≤ Real.log X from ha)
      have h25 : Real.sqrt (25 : ℝ) = 5 := by norm_num
      rw [h25] at h
      exact h
    have hpow : Real.log X ^ (1/2 : ℝ) ≤ Real.log X ^ ((19 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h5 : (5 : ℝ) ≤ Real.log X ^ ((19 : ℝ) / 20) := le_trans hsqrt hpow
    have hinv : (Real.log X ^ ((19 : ℝ) / 20))⁻¹ ≤ (5 : ℝ)⁻¹ := by
      have h := (inv_le_inv₀ (by positivity : (0:ℝ) < Real.log X ^ ((19:ℝ)/20))
        (by norm_num : (0:ℝ) < 5)).2 h5
      simpa using h
    have hne : Real.log X ^ (-(19 : ℝ) / 20) ≤ (1/5 : ℝ) := by
      rw [show (-(19 : ℝ) / 20) = -((19 : ℝ) / 20) by ring,
        Real.rpow_neg ha0 ((19 : ℝ) / 20)]
      have h5i : (5 : ℝ)⁻¹ = (1/5 : ℝ) := by norm_num
      linarith [hinv, h5i]
    linarith
  have hsgt : (1/2 : ℝ) < s := by linarith
  have hne : DirichletCharacter.LFunction χ₁ (s : ℂ) ≠ 0 := by
    by_cases hs1 : (1 : ℝ) ≤ s
    · by_cases hchi : χ₁ = 1
      · have hc := (DirichletCharacter.isPrimitive_def χ₁).mp hprim1
        rw [hchi, DirichletCharacter.conductor_one] at hc
        have hq1 : q₁ = 1 := hc.symm
        subst hq1
        rw [DirichletCharacter.LFunction_modOne_eq]
        exact riemannZeta_ne_zero_of_one_le_re (by rw [Complex.ofReal_re]; exact hs1)
      · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₁ (Or.inl hchi)
          (by rw [Complex.ofReal_re]; exact hs1)
    · have hlt : s < 1 := by linarith
      intro hz
      have h := LFunction_eq_zero_re q₁ χ₁ (s : ℂ) (by rw [Complex.ofReal_re]; linarith)
        (by rw [Complex.ofReal_re]; exact hlt) hz
      rw [Complex.ofReal_re] at h
      linarith
  exact absurd hzero hne


