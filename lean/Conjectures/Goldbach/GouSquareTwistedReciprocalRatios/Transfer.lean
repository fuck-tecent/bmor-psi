import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Basic

noncomputable section

namespace GoldbachSquareRatios

def sourceIntegrand (k l : ℕ) (a b : ℂ) (x : ℝ) : ℂ :=
  phase k l x / (riemannZeta (1/2 + a + (x : ℂ) * Complex.I) *
    riemannZeta (1/2 + b + ((-x : ℝ) : ℂ) * Complex.I))

theorem center_at_real {a b : ℂ} {η : ℝ} (ha : a.re = η) (hb : b.re = η) :
    center a.im b.im (η : ℂ) = a + b := by
  apply Complex.ext
  · simp [center, Complex.mul_re, ha, hb, two_mul]
  · simp [center, Complex.mul_im]

private theorem argument_actual {a : ℂ} {η : ℝ} (ha : a.re = η) (x : ℝ) :
    argument (η : ℂ) (a.im + x) = 1/2 + a + (x : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [argument_re, Complex.mul_re, ha]
  · simp [argument_im, Complex.mul_im]

theorem source_eq {a b : ℂ} {η : ℝ} (hη : η ≤ 1/16) (ha : a.re = η) (hb : b.re = η)
    (k l : ℕ) :
    sourceIntegrand k l a b = integrand k l a.im b.im (η : ℂ) := by
  funext x
  have hn (t : ℝ) : argument (η : ℂ) t ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    rw [argument_re, Complex.ofReal_re, Complex.one_re] at hr
    linarith
  have hval (t : ℝ) : invZeta (argument (η : ℂ) t) = (riemannZeta (argument (η : ℂ) t))⁻¹ := by
    simp [invZeta, hn]
  unfold sourceIntegrand integrand
  rw [hval, hval, argument_actual ha x,
    show argument (η : ℂ) (b.im - x) = 1/2 + b + ((-x : ℝ) : ℂ) * Complex.I by
      simpa only [sub_eq_add_neg] using argument_actual hb (-x)]
  rw [div_eq_mul_inv, mul_inv_rev]
  ring

theorem error_at_real (U : ℝ) (k l : ℕ) {a b : ℂ} {η : ℝ}
    (hη : η ≤ 1/16) (ha : a.re = η) (hb : b.re = η) :
    (∫ x in (0 : ℝ)..U, sourceIntegrand k l a b x) -
      (if k = l then (U : ℂ) * diagonal (a + b) else 0) =
       integralError U k l a.im b.im (η : ℂ) := by
  rw [source_eq hη ha hb k l]
  unfold integralError
  rw [center_at_real ha hb]

end GoldbachSquareRatios
