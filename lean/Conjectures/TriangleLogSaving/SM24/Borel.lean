import Conjectures.TriangleLogSaving.SM24.Defs
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.AnalyticToolsComplexAnalysisBorelCaratheodory

open Real Filter Metric AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace Mesh24

/-- A nonvanishing disc transmits a lower bound from its centre to a small subdisc.
The exponent loss uses Borel–Carathéodory on the normalised analytic logarithm. -/
theorem transfer_lower (F : ℂ → ℂ) (p z : ℂ) (B R : ℝ)
    (hB : 0 < B) (hR : 0 < R)
    (hd : ‖z-p‖ ≤ R/5000)
    (ha : ∀ x ∈ ball p R, AnalyticAt ℂ F x ∧ F x ≠ 0 ∧ ‖F x‖ ≤ exp (5*B))
    (hp : exp (-(1.45*B)) ≤ ‖F p‖) :
    exp (-(1.455*B)) ≤ ‖F z‖ := by
  have hd' : z ∈ closedBall p (R/5000) := by
    rwa [mem_closedBall, dist_eq_norm]
  have hdR : R/5000 < R := by linarith
  have hz : z ∈ ball p R := closedBall_subset_ball hdR hd'
  have hf : DifferentiableOn ℂ F (ball p R) :=
    fun x hx => (ha x hx).1.differentiableAt.differentiableWithinAt
  obtain ⟨H, hH, hH0, hlog, _⟩ :=
    exists_holomorphic_log_on_ball hR hf (fun x hx => (ha x hx).2.1)
  have hp0 : 0 < ‖F p‖ := (exp_pos _).trans_le hp
  have upper (x : ℂ) (hx : x ∈ ball p R) : (H x).re ≤ 7*B := by
    rw [← exp_le_exp, ← Complex.norm_exp, hlog x hx, norm_div, div_le_iff₀ hp0]
    apply (ha x hx).2.2.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    linarith
  have hh := borel_caratheodory_sub_on_closedBall
    (show 0 ≤ R/5000 by positivity) hdR hH upper hd'
  rw [hH0, sub_zero, Complex.zero_re, sub_zero] at hh
  have hh' : ‖H z‖ ≤ B / 200 := by
    apply hh.trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < R-R/5000)]
    nlinarith only [mul_pos hB hR]
  have lower : -(B/200) ≤ (H z).re :=
    neg_le.mp ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hh'))
  have heq : exp (H z).re * ‖F p‖ = ‖F z‖ := by
    rw [← Complex.norm_exp, hlog z hz, norm_div, div_mul_cancel₀ _ hp0.ne']
  rw [← heq]
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  linarith

theorem zeta_re (rh : RiemannHypothesis) (s : ℂ) (h : riemannZeta s = 0) (ht : s.im ≠ 0) :
    s.re = 1/2 := by
  apply rh s h
  · rintro ⟨n, rfl⟩
    simp at ht
  · rintro rfl
    simp at ht

/-- Thin layers next to the axis are covered by zero-free discs above points
that are separated from the real zeros. -/
theorem propagate {q : ℝ} (hq : 10000 ≤ q) (a c : ℝ) (F : ℂ → ℂ)
    (han : ∀ z : ℂ, |z.re-c| ≤ a+1 → |z.im| ≤ 1/10000 →
      AnalyticAt ℂ F z ∧ ‖F z‖ ≤ exp (5*q^16) ∧ (F z = 0 → z.im = 0))
    (hlow : ∀ z : ℂ, |z.re-c| ≤ a+1/2 → |z.im| ≤ 1/10000 →
      1/q^22 ≤ |z.im| → exp (-(1.45*q^16)) ≤ ‖F z‖)
    (z : ℂ) (hx : |z.re-c| ≤ a+1/2) (hy : |z.im| ≤ 1/10000)
    (hs : 1/q^22 ≤ |z.im| ∨ Away q F z.re) :
    exp (-(1.455*q^16)) ≤ ‖F z‖ := by
  have hq0 : 0 < q := by linarith
  have hqp : 1 ≤ q := by linarith
  have hq2 : 10000 ≤ q^21 := hq.trans (le_self_pow₀ hqp (by decide : (21 : ℕ) ≠ 0))
  have hr : 1/q^21 ≤ 1/10000 := one_div_le_one_div_of_le (by norm_num) hq2
  have hη : 2*(1/q^22) ≤ (1/q^21)/5000 := by
    rw [show (22:ℕ) = 21+1 by rfl, pow_succ]
    field_simp
    linarith
  have hr' : 1/q^21 + 1/q^22 ≤ 1/10000 := by
    have hq3 : 20000 ≤ q^21 := by
      have hp : q^2 ≤ q^21 := pow_le_pow_right₀ hqp (by decide)
      nlinarith
    have ht : 1/q^21 ≤ 1/20000 := one_div_le_one_div_of_le (by norm_num) hq3
    linarith
  by_cases hv : 1/q^22 ≤ |z.im|
  · apply le_trans _ (hlow z hx hy hv)
    rw [exp_le_exp]
    nlinarith only [pow_pos hq0 16]
  have hg := hs.resolve_left hv
  let p : ℂ := (z.re:ℂ) - ((1/q^22:ℝ):ℂ)*Complex.I
  have pre : p.re = z.re := by simp only [p, Complex.sub_re, Complex.mul_I_re, Complex.ofReal_im, Complex.ofReal_re, neg_zero, sub_zero]
  have pim : p.im = -(1/q^22) := by simp only [p, Complex.sub_im, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re, zero_sub]
  have pd : |p.im| = 1/q^22 := by rw [pim, abs_neg, abs_of_pos (by positivity)]
  apply transfer_lower F p z _ (1/q^21) (by positivity) (by positivity)
  · apply le_trans _ hη
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re, pre, sub_self, abs_zero, zero_add, Complex.sub_im, pim]
    have h := abs_sub z.im (-(1/q^22))
    rw [abs_neg, abs_of_pos (show 0 < 1/q^22 by positivity)] at h
    linarith
  · intro x hx'
    have dx : ‖x-p‖ < 1/q^21 := by rwa [mem_ball, dist_eq_norm] at hx'
    have xr := (Complex.abs_re_le_norm (x-p)).trans dx.le
    have xi := (Complex.abs_im_le_norm (x-p)).trans dx.le
    rw [Complex.sub_re, pre] at xr
    rw [Complex.sub_im] at xi
    have xwin : |x.re - c| ≤ a+1 := by linarith [abs_sub_le x.re z.re c]
    have xh : |x.im| ≤ 1/10000 := by
      rw [← sub_add_cancel x.im p.im]
      exact (abs_add_le ..).trans ((add_le_add xi pd.le).trans hr')
    obtain ⟨h₁, h₂, h₃⟩ := han x xwin xh
    refine ⟨h₁, ?_, h₂⟩
    intro hz
    apply hg x.re xr
    rwa [show (x.re:ℂ) = x by apply Complex.ext <;> simp [h₃ hz]]
  · apply hlow p
    · rwa [pre]
    · rw [pd]
      linarith [show 0 < 1/q^21 by positivity]
    · exact pd.ge

end Mesh24
