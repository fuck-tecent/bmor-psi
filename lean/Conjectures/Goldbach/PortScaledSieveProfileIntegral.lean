import Mathlib

-- Independent proof of WestriverOfJLU, Goldbach1745928.SieveCalculus.scaled_profile_integral
-- at 70e18424dccaf9bf10046fb1056d89d5220acc25.
theorem Conjectures.Goldbach.PortScaledSieveProfileIntegral : (by
  classical
  exact
    ∀ (F G : ℝ → ℝ) (R a b : ℝ),
      R ≠ 0 →
      (∀ u ∈ Set.uIcc a b, u ≠ 0) →
      (∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun s => s * F s) (G (R / u - 1)) (R / u)) →
      IntervalIntegrable (fun u => G (R / u - 1) / u ^ 2) MeasureTheory.volume a b →
      F (R / a) / a - F (R / b) / b = ∫ u in a..b, G (R / u - 1) / u ^ 2) := by
  intro F G R a b hR hzero hprofile hint
  let primitive := fun u : ℝ => -((R / u) * F (R / u)) / R
  have deriv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt primitive (G (R / u - 1) / u ^ 2) u := by
    intro u hu
    have harg := (hasDerivAt_const u R).fun_div (hasDerivAt_id' u) (hzero u hu)
    have h := ((hprofile u hu).comp u harg).neg.div_const R
    convert h using 1
    · rfl
    · field_simp [hR, hzero u hu]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv hint]
  dsimp [primitive]
  field_simp [hR, hzero a Set.left_mem_uIcc, hzero b Set.right_mem_uIcc]
  ring
