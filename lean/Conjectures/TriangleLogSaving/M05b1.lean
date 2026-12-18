import Mathlib

open scoped BigOperators
open MeasureTheory

namespace M05b1Proof

lemma exp_pi_div_two_mul_I : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring]
  rw [Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

lemma exp_pi_mul_I : Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) = -1 := by
  rw [show Complex.I * ((Real.pi : ℝ) : ℂ) = ((Real.pi : ℝ) : ℂ) * Complex.I by ring]
  rw [Complex.exp_ofReal_mul_I]
  simp

lemma norm_exp_I_mul (u : ℝ) : ‖Complex.exp (Complex.I * (u : ℂ))‖ = 1 := by
  rw [show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring]
  exact Complex.norm_exp_ofReal_mul_I u

lemma norm_sq_I_sub_one : ‖(Complex.I - 1 : ℂ)‖ ^ 2 = 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq_apply]

lemma norm_sq_I_sub_two : ‖(Complex.I - 2 : ℂ)‖ ^ 2 = 5 := by
  rw [← Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq_apply]

lemma norm_sq_one : ‖(-1 : ℂ)‖ ^ 2 = 1 := by
  norm_num

theorem main :
    ∃ (T h0 : ℝ) (f1 f2 : ℝ → ℝ → ℝ → ℂ),
      0 < T ∧
      (∀ t h u : ℝ,
        f1 t h u = Complex.exp (Complex.I * ((t + h + u : ℝ) : ℂ)) ∧
        f2 t h u = Complex.exp (Complex.I * ((2 * t + u : ℝ) : ℂ))) ∧
      let I1 : ℝ → ℂ := fun u =>
        ∫ t in (0 : ℝ)..T, deriv (fun v : ℝ => f1 t h0 v) u
      let I2 : ℝ → ℂ := fun u =>
        ∫ t in (0 : ℝ)..T, deriv (fun v : ℝ => f2 t h0 v) u
      let Itot : ℝ → ℂ := fun u =>
        ∫ t in (0 : ℝ)..T, deriv (fun v : ℝ => f1 t h0 v + f2 t h0 v) u
      ((1 / (2 * Real.pi)) *
          ∫ u in (0 : ℝ)..(2 * Real.pi), ‖Itot u‖ ^ 2) ≠
        ((1 / (2 * Real.pi)) *
          ∫ u in (0 : ℝ)..(2 * Real.pi), (‖I1 u‖ ^ 2 + ‖I2 u‖ ^ 2)) := by
  classical
  let f1 : ℝ → ℝ → ℝ → ℂ := fun t h u =>
    Complex.exp (Complex.I * ((t + h + u : ℝ) : ℂ))
  let f2 : ℝ → ℝ → ℝ → ℂ := fun t h u =>
    Complex.exp (Complex.I * ((2 * t + u : ℝ) : ℂ))
  have hpi2 : 0 < Real.pi / 2 := by positivity
  refine ⟨Real.pi / 2, 0, f1, f2, hpi2, ?_, ?_⟩
  · intro t h u
    exact ⟨rfl, rfl⟩
  · let I1 : ℝ → ℂ := fun u =>
      ∫ t in (0 : ℝ)..(Real.pi / 2), deriv (fun v : ℝ => f1 t 0 v) u
    let I2 : ℝ → ℂ := fun u =>
      ∫ t in (0 : ℝ)..(Real.pi / 2), deriv (fun v : ℝ => f2 t 0 v) u
    let Itot : ℝ → ℂ := fun u =>
      ∫ t in (0 : ℝ)..(Real.pi / 2), deriv (fun v : ℝ => f1 t 0 v + f2 t 0 v) u
    change ((1 / (2 * Real.pi)) *
        ∫ u in (0 : ℝ)..(2 * Real.pi), ‖Itot u‖ ^ 2) ≠
      ((1 / (2 * Real.pi)) *
        ∫ u in (0 : ℝ)..(2 * Real.pi), (‖I1 u‖ ^ 2 + ‖I2 u‖ ^ 2))
    have hHA1 : ∀ t u : ℝ, HasDerivAt (fun v : ℝ => f1 t 0 v)
        (Complex.I * Complex.exp (Complex.I * ((t + 0 + u : ℝ) : ℂ))) u := by
      intro t u
      have hb : HasDerivAt (fun v : ℝ => Complex.I * (v : ℂ)) Complex.I u := by
        simpa [mul_one] using ((hasDerivAt_id (u : ℂ)).const_mul Complex.I).comp_ofReal
      have hshift := hb.add_const (Complex.I * ((t + 0 : ℝ) : ℂ))
      have hinner : HasDerivAt (fun v : ℝ => Complex.I * ((t + 0 + v : ℝ) : ℂ)) Complex.I u := by
        have hfun : (fun v : ℝ => Complex.I * ((t + 0 + v : ℝ) : ℂ)) =
            fun v : ℝ => Complex.I * (v : ℂ) + Complex.I * ((t + 0 : ℝ) : ℂ) := by
          funext v
          push_cast
          ring
        rw [hfun]
        exact hshift
      have hexp := hinner.cexp
      dsimp [f1]
      simpa [mul_comm] using hexp
    have hHA2 : ∀ t u : ℝ, HasDerivAt (fun v : ℝ => f2 t 0 v)
        (Complex.I * Complex.exp (Complex.I * ((2 * t + u : ℝ) : ℂ))) u := by
      intro t u
      have hb : HasDerivAt (fun v : ℝ => Complex.I * (v : ℂ)) Complex.I u := by
        simpa [mul_one] using ((hasDerivAt_id (u : ℂ)).const_mul Complex.I).comp_ofReal
      have hshift := hb.add_const (Complex.I * ((2 * t : ℝ) : ℂ))
      have hinner : HasDerivAt (fun v : ℝ => Complex.I * ((2 * t + v : ℝ) : ℂ)) Complex.I u := by
        have hfun : (fun v : ℝ => Complex.I * ((2 * t + v : ℝ) : ℂ)) =
            fun v : ℝ => Complex.I * (v : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) := by
          funext v
          push_cast
          ring
        rw [hfun]
        exact hshift
      have hexp := hinner.cexp
      dsimp [f2]
      simpa [mul_comm] using hexp
    have hderiv1 : ∀ t u : ℝ, deriv (fun v : ℝ => f1 t 0 v) u =
        Complex.I * Complex.exp (Complex.I * ((t + 0 + u : ℝ) : ℂ)) := by
      intro t u
      exact (hHA1 t u).deriv
    have hderiv2 : ∀ t u : ℝ, deriv (fun v : ℝ => f2 t 0 v) u =
        Complex.I * Complex.exp (Complex.I * ((2 * t + u : ℝ) : ℂ)) := by
      intro t u
      exact (hHA2 t u).deriv
    have hint1 : ∀ u : ℝ, IntervalIntegrable (fun t : ℝ => deriv (fun v : ℝ => f1 t 0 v) u)
        MeasureTheory.volume 0 (Real.pi / 2) := by
      intro u
      have hcont : Continuous (fun t : ℝ =>
          Complex.I * Complex.exp (Complex.I * ((t + 0 + u : ℝ) : ℂ))) := by
        fun_prop
      have hfun : (fun t : ℝ => deriv (fun v : ℝ => f1 t 0 v) u) =
          fun t : ℝ => Complex.I * Complex.exp (Complex.I * ((t + 0 + u : ℝ) : ℂ)) := by
        funext t
        exact hderiv1 t u
      rw [hfun]
      exact hcont.intervalIntegrable 0 (Real.pi / 2)
    have hint2 : ∀ u : ℝ, IntervalIntegrable (fun t : ℝ => deriv (fun v : ℝ => f2 t 0 v) u)
        MeasureTheory.volume 0 (Real.pi / 2) := by
      intro u
      have hcont : Continuous (fun t : ℝ =>
          Complex.I * Complex.exp (Complex.I * ((2 * t + u : ℝ) : ℂ))) := by
        fun_prop
      have hfun : (fun t : ℝ => deriv (fun v : ℝ => f2 t 0 v) u) =
          fun t : ℝ => Complex.I * Complex.exp (Complex.I * ((2 * t + u : ℝ) : ℂ)) := by
        funext t
        exact hderiv2 t u
      rw [hfun]
      exact hcont.intervalIntegrable 0 (Real.pi / 2)
    have hI1 : ∀ u : ℝ, I1 u = (Complex.I - 1) * Complex.exp (Complex.I * (u : ℂ)) := by
      intro u
      dsimp [I1]
      rw [show (∫ t in (0 : ℝ)..(Real.pi / 2), deriv (fun v : ℝ => f1 t 0 v) u) =
          ∫ t in (0 : ℝ)..(Real.pi / 2),
            Complex.I * Complex.exp (Complex.I * ((t + 0 + u : ℝ) : ℂ)) by
        apply intervalIntegral.integral_congr
        intro t _
        exact hderiv1 t u]
      have hfun : (fun t : ℝ => Complex.I * Complex.exp (Complex.I * ((t + 0 + u : ℝ) : ℂ))) =
          fun t : ℝ => (Complex.I * Complex.exp (Complex.I * (u : ℂ))) *
            Complex.exp (Complex.I * (t : ℂ)) := by
        funext t
        push_cast
        rw [show (t : ℂ) + 0 + (u : ℂ) = (t : ℂ) + (u : ℂ) by ring]
        rw [show Complex.I * ((t : ℂ) + (u : ℂ)) = Complex.I * (t : ℂ) + Complex.I * (u : ℂ) by ring,
          Complex.exp_add]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
      rw [integral_exp_mul_complex (a := (0 : ℝ)) (b := Real.pi / 2) (c := Complex.I) Complex.I_ne_zero]
      rw [exp_pi_div_two_mul_I]
      simp
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    have hI2 : ∀ u : ℝ, I2 u = -Complex.exp (Complex.I * (u : ℂ)) := by
      intro u
      dsimp [I2]
      rw [show (∫ t in (0 : ℝ)..(Real.pi / 2), deriv (fun v : ℝ => f2 t 0 v) u) =
          ∫ t in (0 : ℝ)..(Real.pi / 2),
            Complex.I * Complex.exp (Complex.I * ((2 * t + u : ℝ) : ℂ)) by
        apply intervalIntegral.integral_congr
        intro t _
        exact hderiv2 t u]
      have hfun : (fun t : ℝ => Complex.I * Complex.exp (Complex.I * ((2 * t + u : ℝ) : ℂ))) =
          fun t : ℝ => (Complex.I * Complex.exp (Complex.I * (u : ℂ))) *
            Complex.exp ((2 * Complex.I) * (t : ℂ)) := by
        funext t
        push_cast
        rw [show Complex.I * ((2 : ℂ) * (t : ℂ) + (u : ℂ)) =
            Complex.I * (u : ℂ) + (2 * Complex.I) * (t : ℂ) by ring,
          Complex.exp_add]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
      have h2I : (2 * Complex.I) ≠ 0 :=
        mul_ne_zero (by norm_num) Complex.I_ne_zero
      rw [integral_exp_mul_complex (a := (0 : ℝ)) (b := Real.pi / 2) (c := 2 * Complex.I) h2I]
      have harg : (2 * Complex.I) * ((Real.pi / 2 : ℝ) : ℂ) =
          Complex.I * ((Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [harg, exp_pi_mul_I]
      simp
      field_simp [Complex.I_ne_zero]
      ring
    have hItot : ∀ u : ℝ, Itot u = (Complex.I - 2) * Complex.exp (Complex.I * (u : ℂ)) := by
      intro u
      have hsum : Itot u = I1 u + I2 u := by
        dsimp [Itot, I1, I2]
        rw [show (∫ t in (0 : ℝ)..(Real.pi / 2),
            deriv (fun v : ℝ => f1 t 0 v + f2 t 0 v) u) =
          ∫ t in (0 : ℝ)..(Real.pi / 2),
            (deriv (fun v : ℝ => f1 t 0 v) u + deriv (fun v : ℝ => f2 t 0 v) u) by
          apply intervalIntegral.integral_congr
          intro t _
          change deriv (fun v : ℝ => f1 t 0 v + f2 t 0 v) u =
            deriv (fun v : ℝ => f1 t 0 v) u + deriv (fun v : ℝ => f2 t 0 v) u
          have hsraw := (hHA1 t u).add (hHA2 t u)
          have hs : HasDerivAt (fun v : ℝ => f1 t 0 v + f2 t 0 v)
              (Complex.I * Complex.exp (Complex.I * ((t + 0 + u : ℝ) : ℂ)) +
                Complex.I * Complex.exp (Complex.I * ((2 * t + u : ℝ) : ℂ))) u := by
            convert hsraw using 1
          have hd1 := (hHA1 t u).deriv
          have hd2 := (hHA2 t u).deriv
          rw [hs.deriv, hd1, hd2]]
        exact intervalIntegral.integral_add (hint1 u) (hint2 u)
      rw [hsum, hI1 u, hI2 u]
      ring
    have hnorm1 : ∀ u : ℝ, ‖I1 u‖ ^ 2 = 2 := by
      intro u
      rw [hI1 u, norm_mul, norm_exp_I_mul u, mul_one, norm_sq_I_sub_one]
    have hnorm2 : ∀ u : ℝ, ‖I2 u‖ ^ 2 = 1 := by
      intro u
      rw [hI2 u, norm_neg, norm_exp_I_mul u]
      norm_num
    have hnormT : ∀ u : ℝ, ‖Itot u‖ ^ 2 = 5 := by
      intro u
      rw [hItot u, norm_mul, norm_exp_I_mul u, mul_one, norm_sq_I_sub_two]
    have hleft : (∫ u in (0 : ℝ)..(2 * Real.pi), ‖Itot u‖ ^ 2) = (2 * Real.pi) * 5 := by
      have hfun : (fun u : ℝ => ‖Itot u‖ ^ 2) = fun _ : ℝ => (5 : ℝ) := by
        funext u
        exact hnormT u
      rw [hfun, intervalIntegral.integral_const]
      simp
    have hright : (∫ u in (0 : ℝ)..(2 * Real.pi), (‖I1 u‖ ^ 2 + ‖I2 u‖ ^ 2)) =
        (2 * Real.pi) * 3 := by
      have hfun : (fun u : ℝ => ‖I1 u‖ ^ 2 + ‖I2 u‖ ^ 2) = fun _ : ℝ => (3 : ℝ) := by
        funext u
        rw [hnorm1 u, hnorm2 u]
        norm_num
      rw [hfun, intervalIntegral.integral_const]
      simp
    intro heq
    rw [hleft, hright] at heq
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi] at heq
    norm_num at heq

end M05b1Proof

theorem Conjectures.TriangleLogSaving.M05b1 : (∃ (T h0 : ℝ) (f1 f2 : ℝ → ℝ → ℝ → ℂ),
  0 < T ∧
  (∀ t h u : ℝ,
    f1 t h u = Complex.exp (Complex.I * ((t + h + u : ℝ) : ℂ)) ∧
    f2 t h u = Complex.exp (Complex.I * ((2 * t + u : ℝ) : ℂ))) ∧
  let I1 : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..T, deriv (fun v : ℝ => f1 t h0 v) u
  let I2 : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..T, deriv (fun v : ℝ => f2 t h0 v) u
  let Itot : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..T, deriv (fun v : ℝ => f1 t h0 v + f2 t h0 v) u
  ((1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), ‖Itot u‖ ^ 2) ≠
    ((1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), (‖I1 u‖ ^ 2 + ‖I2 u‖ ^ 2)) ) := by
  classical
  exact M05b1Proof.main
