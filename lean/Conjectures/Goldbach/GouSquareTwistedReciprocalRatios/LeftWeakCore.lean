import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Basic

noncomputable section

namespace GoldbachSquareRatios

private theorem left_phase_norm {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (x : ℝ) :
    ‖phase k l x‖ = 1 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl' : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  unfold phase
  rw [show (l : ℂ) / k = (((l : ℝ) / k : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hl' hk')]
  simp [Complex.mul_re, Complex.mul_im]

theorem weak_bound_of_inputs
    (hinv : ∀ d e : ℝ, 0 < d → 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      1 / 2 + d ≤ s.re → ‖invZeta s‖ ≤ C * (1 + |s.im|) ^ e)
    (hdiag : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      η ≤ s.re → ‖diagonal s‖ ≤ C)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ) (k l : ℕ) (a b : ℝ) (z : ℂ),
      2 ≤ U → 1 ≤ k → 1 ≤ l → |a| ≤ U → |b| ≤ U → η / 2 ≤ z.re →
      ‖integralError U k l a b z‖ ≤ C * U ^ (1 + ε) * (1 + |z.im|) ^ (2 : ℝ) := by
  let e := min (ε / 2) 1
  have he : 0 < e := lt_min (by linarith) zero_lt_one
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε / 2 := min_le_left _ _
  obtain ⟨C, hC, hI⟩ := hinv (η/2) e (by linarith) he
  obtain ⟨D, hD, hDall⟩ := hdiag η hη
  refine ⟨(3*C)^2 + D, by positivity, ?_⟩
  intro U k l a b z hU hk hl ha hb hz
  have hpU : 0 < U := by linarith
  have oneU : 1 ≤ U := by linarith
  let Y := 1 + |z.im|
  have oneY : 1 ≤ Y := by dsimp [Y]; linarith [abs_nonneg z.im]
  have pY : 0 < Y := lt_of_lt_of_le zero_lt_one oneY
  let A := U ^ (ε/2)
  have pA : 0 < A := Real.rpow_pos_of_pos hpU _
  have oneA : 1 ≤ A := Real.one_le_rpow oneU (by linarith)
  have hSingle (t : ℝ) (ht : |t| ≤ 2*U) : ‖invZeta (argument z t)‖ ≤ (3*C) * A * Y := by
    have hh := hI (argument z t) (by rw [argument_re]; linarith)
    rw [argument_im] at hh
    have hsum : 1 + |z.im + t| ≤ 3 * U * Y := by
      have htri := abs_add_le z.im t
      have hprod : 0 ≤ (3*U-1)*|z.im| := mul_nonneg (by linarith) (abs_nonneg _)
      dsimp [Y]
      nlinarith
    have hthree : (3:ℝ)^e ≤ 3 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) he1
    have hu : U^e ≤ A := Real.rpow_le_rpow_of_exponent_le oneU heε
    have hy : Y^e ≤ Y := by simpa using Real.rpow_le_rpow_of_exponent_le oneY he1
    calc
      ‖invZeta (argument z t)‖ ≤ C * (1 + |z.im + t|) ^ e := hh
      _ ≤ C * (3 * U * Y) ^ e :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsum he.le) hC.le
      _ = C * (((3 : ℝ)^e * U^e) * Y^e) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ 3*U) pY.le, Real.mul_rpow (by norm_num) hpU.le]
      _ ≤ C * ((3 * A) * Y) := by gcongr
      _ = (3*C) * A * Y := by ring
  have hint : ‖∫ x in (0:ℝ)..U, integrand k l a b z x‖ ≤ ((3*C)*A*Y)^2 * U := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := U)
      (f := integrand k l a b z) (C := ((3*C)*A*Y)^2) (by
        intro x hx
        rw [Set.uIoc_of_le hpU.le] at hx
        have hxabs : |x| ≤ U := by simpa [abs_of_pos hx.1] using hx.2
        have h₁ := hSingle (a+x) ((abs_add_le _ _).trans (by linarith))
        have h₂ := hSingle (b-x) ((abs_sub _ _).trans (by linarith))
        simp only [integrand, norm_mul, left_phase_norm hk hl x, one_mul, pow_two]
        exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
    simpa [sub_zero, abs_of_pos hpU] using H
  have hc : η ≤ (center a b z).re := by rw [center_re]; linarith
  have hdTerm : ‖if k = l then (U:ℂ) * diagonal (center a b z) else 0‖ ≤ U*D := by
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpU]
      exact mul_le_mul_of_nonneg_left (hDall _ hc) hpU.le
    · simp only [norm_zero]; positivity
  have hA2 : A^2 = U^ε := by
    dsimp [A]
    rw [pow_two, ← Real.rpow_add hpU, show ε/2+ε/2=ε by ring]
  have hUe : U * A^2 = U^(1+ε) := by rw [hA2, Real.rpow_add hpU, Real.rpow_one]
  have hdGrow : U*D ≤ U*D*A^2*Y^2 := by
    have hA1 : 1 ≤ A^2 := one_le_pow₀ oneA
    have hY1 : 1 ≤ Y^2 := one_le_pow₀ oneY
    exact (le_mul_of_one_le_right (by positivity) hA1).trans
      (le_mul_of_one_le_right (by positivity) hY1)
  change ‖(∫ x in (0:ℝ)..U, integrand k l a b z x) - _‖ ≤ _
  calc
    _ ≤ ((3*C)*A*Y)^2 * U + U*D :=
      (norm_sub_le _ _).trans (add_le_add hint hdTerm)
    _ ≤ ((3*C)*A*Y)^2 * U + U*D*A^2*Y^2 := add_le_add le_rfl hdGrow
    _ = ((3*C)^2 + D) * (U*A^2) * Y^2 := by ring
    _ = ((3*C)^2 + D) * U^(1+ε) * (1+|z.im|)^(2 : ℝ) := by
      rw [hUe, Real.rpow_two]

end GoldbachSquareRatios
