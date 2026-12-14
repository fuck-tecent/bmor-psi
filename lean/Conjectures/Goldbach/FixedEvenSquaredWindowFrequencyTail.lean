import Mathlib

theorem Conjectures.Goldbach.FixedEvenSquaredWindowFrequencyTail : (by
  classical
  exact ∀ (v : ℝ → ℂ) (k : ℝ → ℝ) (m B C c : ℝ),
    MeasureTheory.Integrable v → Measurable k →
    0 ≤ m → 0 ≤ B → 0 ≤ C → 0 < c →
    (∀ u, ‖v u‖ ≤ B) → (∀ u, |k u| ≤ 1) →
    (∀ u, (21/4 : ℝ)*m ≤ |u| →
      |k u| ≤ C * Real.exp (-c * Real.exp (6*(|u|-(21/4 : ℝ)*m)))) →
    ∀ t, (21/2 : ℝ)*m ≤ |t| →
      ‖∫ u : ℝ, (k u : ℂ)*v u*((k (t-u) : ℂ)*v (t-u))‖ ≤
        2*C*B*(∫ u : ℝ, ‖v u‖) *
          Real.exp (-c * Real.exp (3*|t|-(63/2 : ℝ)*m))) := by
  intro v k m B C c hv _hm _hm0 hB hC hc hvB hk ht t htm
  let D := C * Real.exp (-c * Real.exp (3*|t|-(63/2 : ℝ)*m))
  have hD : 0 ≤ D := mul_nonneg hC (Real.exp_pos _).le
  have small (x : ℝ) (hx : |t| ≤ 2*|x|) : |k x| ≤ D := by
    apply (ht x (by linarith)).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (by linarith)) (by linarith))) hC
  have simple (x : ℝ) : |k x| * ‖v x‖ ≤ ‖v x‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (hk x)
  have tail (x : ℝ) (hx : |t| ≤ 2*|x|) : |k x| * ‖v x‖ ≤ D * B :=
    mul_le_mul (small x hx) (hvB x) (norm_nonneg _) hD
  have hi : MeasureTheory.Integrable (fun x => ‖v (t-x)‖) :=
    hv.norm.comp_sub_left t
  refine (MeasureTheory.norm_integral_le_of_norm_le
    (g := fun x => D * B * (‖v x‖ + ‖v (t-x)‖))
    ((hv.norm.add hi).const_mul (D * B)) (Filter.Eventually.of_forall ?_)).trans ?_
  · intro x
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hab := abs_add_le x (t-x)
    rw [show x+(t-x)=t by ring] at hab
    by_cases h : |t| ≤ 2*|x|
    · exact (mul_le_mul (tail x h) (simple _) (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))
    · rw [mul_comm (|k x| * ‖v x‖)]
      exact (mul_le_mul (tail (t-x) (by linarith)) (simple x) (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity))
  · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hv.norm hi,
        MeasureTheory.integral_sub_left_eq_self (fun x => ‖v x‖) MeasureTheory.volume t]
    unfold D
    exact le_of_eq (by ring)
