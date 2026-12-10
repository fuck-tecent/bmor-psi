import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Core
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Upstream.AlpogeRouteRatiosModelDiagonalQuotientEnvelope

namespace RatioDiag

theorem diag_zero {q : ℕ} [NeZero q] {x y s t : ℂ} (hxy : x + y = 1)
    (hx₀ : 3/8 ≤ x.re) (hx₁ : x.re ≤ 5/8) :
    RegularizedModelCoarseSource.GouMainAnalytic.numerator q x y s t = 0 := by
  have hy : y = 1-x := by linear_combination hxy
  rw [hy]
  exact RegularizedModelCoarseSource.GouMainAnalytic.numerator_reflect q x s t (by linarith) (by linarith)

theorem diag_analytic {q : ℕ} [NeZero q] (hRH : RiemannHypothesis)
    {x y s t : ℂ} {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/16)
    (hx₀ : 3/8 ≤ x.re) (hx₁ : x.re ≤ 5/8)
    (hy₀ : 3/8 ≤ y.re) (hy₁ : y.re ≤ 5/8)
    (hs : s.re = 1/2+η) (ht : t.re = 1/2+η) :
    AnalyticOnNhd ℂ (fun z : ℂ => RegularizedModelCoarseSource.GouMainAnalytic.numerator q (x+z/2) (y+z/2) s t)
      (Metric.closedBall 0 (1/4)) := by
  let r := (1/4 : ℝ) + η
  have hab {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
      -(1/4 + η) < z.re ∧ z.re < 1/4 + η := by
    have hn : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hn)
  have hdiff (w : ℂ) : Differentiable ℂ (fun z : ℂ => w + z/2) :=
    (differentiable_const _).add (differentiable_id.div_const 2)
  have hD : DifferentiableOn ℂ
      (fun z : ℂ => RegularizedModelCoarseSource.GouMainAnalytic.numerator q (x+z/2) (y+z/2) s t) (Metric.ball 0 r) := by
    apply RegularizedModelCoarseSource.GouMainAnalytic.numerator_curve_diff hRH q Metric.isOpen_ball
      (hdiff x).differentiableOn (hdiff y).differentiableOn
    · intro z hz
      simp only [Complex.add_re, Complex.div_ofNat_re]
      exact ⟨by linarith [(hab hz).1], by linarith [(hab hz).2]⟩
    · intro z hz
      simp only [Complex.add_re, Complex.div_ofNat_re]
      exact ⟨by linarith [(hab hz).1], by linarith [(hab hz).2]⟩
    · intro z hz
      simp only [Complex.add_re, Complex.div_ofNat_re]
      linarith [(hab hz).1]
    · intro z hz
      simp only [Complex.add_re, Complex.div_ofNat_re]
      linarith [(hab hz).1]
    · intro z hz
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]
      linarith [(hab hz).2]
    · intro z hz
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]
      linarith [(hab hz).2]
    · simp only [Complex.add_re]
      linarith
  exact (hD.analyticOnNhd Metric.isOpen_ball).mono
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith))

theorem bound_quotient {q : ℕ} [NeZero q] (hRH : RiemannHypothesis)
    {a b s t : ℂ} {η T M : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/16)
    (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ha₀ : 3/8 ≤ a.re) (ha₁ : a.re ≤ 5/8)
    (hb₀ : 3/8 ≤ b.re) (hb₁ : b.re ≤ 5/8)
    (hai : |a.im| ≤ T) (hbi : |b.im| ≤ T)
    (hs : s.re = 1/2+η) (ht : t.re = 1/2+η)
    (hpoint : ∀ A B : ℂ, 1/4 ≤ A.re → A.re ≤ 3/4 → 1/4 ≤ B.re → B.re ≤ 3/4 →
      |A.im| ≤ T+1/8 → |B.im| ≤ T+1/8 → ‖RegularizedModelCoarseSource.GouMainAnalytic.numerator q A B s t‖ ≤ M) :
    ‖(if a+b-1 = 0 then deriv
      (fun z : ℂ => RegularizedModelCoarseSource.GouMainAnalytic.numerator q (a+z/2) (b+z/2) s t) 0
      else RegularizedModelCoarseSource.GouMainAnalytic.numerator q a b s t / (a+b-1))‖ ≤ 4*M := by
  let v := a+b-1
  change ‖(if v=0 then _ else _ / v)‖ ≤ 4*M
  by_cases hnear : ‖v‖ ≤ 1/4
  · let x := a-v/2
    let y := b-v/2
    let G := fun z : ℂ => RegularizedModelCoarseSource.GouMainAnalytic.numerator q (x+z/2) (y+z/2) s t
    have hxy : x+y=1 := by dsimp [x,y,v]; ring
    have hx₀ : 3/8 ≤ x.re := by
      simp only [x,v,Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.one_re]
      linarith
    have hx₁ : x.re ≤ 5/8 := by
      simp only [x,v,Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.one_re]
      linarith
    have hy₀ : 3/8 ≤ y.re := by
      simp only [y,v,Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.one_re]
      linarith
    have hy₁ : y.re ≤ 5/8 := by
      simp only [y,v,Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.one_re]
      linarith
    have hxi : |x.im| ≤ T := by
      simp only [x,v,Complex.sub_im,Complex.add_im,Complex.div_ofNat_im,Complex.one_im]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hai).1,(abs_le.mp hbi).2],
        by linarith [(abs_le.mp hai).2,(abs_le.mp hbi).1]⟩
    have hyi : |y.im| ≤ T := by
      simp only [y,v,Complex.sub_im,Complex.add_im,Complex.div_ofNat_im,Complex.one_im]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hbi).1,(abs_le.mp hai).2],
        by linarith [(abs_le.mp hbi).2,(abs_le.mp hai).1]⟩
    have hG0 : G 0=0 := by simpa [G] using diag_zero (s:=s) (t:=t) (q:=q) hxy hx₀ hx₁
    have hG := diag_analytic (q:=q) hRH hη hη₁ hx₀ hx₁ hy₀ hy₁ hs ht
    have hbound (z : ℂ) (hz : ‖z‖ ≤ 1/4) : ‖G z‖ ≤ M := by
      have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
      have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
      apply hpoint
      · simp only [Complex.add_re, Complex.div_ofNat_re]; linarith [hr.1]
      · simp only [Complex.add_re, Complex.div_ofNat_re]; linarith [hr.2]
      · simp only [Complex.add_re, Complex.div_ofNat_re]; linarith [hr.1]
      · simp only [Complex.add_re, Complex.div_ofNat_re]; linarith [hr.2]
      · simp only [Complex.add_im, Complex.div_ofNat_im]
        exact abs_le.mpr ⟨by linarith [(abs_le.mp hxi).1,hi.1],
          by linarith [(abs_le.mp hxi).2,hi.2]⟩
      · simp only [Complex.add_im, Complex.div_ofNat_im]
        exact abs_le.mpr ⟨by linarith [(abs_le.mp hyi).1,hi.1],
          by linarith [(abs_le.mp hyi).2,hi.2]⟩
    have hval := (RegularizedModelCoarseSource.AlpogeRouteRatiosModelDiagonalQuotientEnvelope
      G M hM hG0 hG hbound).2 v hnear
    by_cases hv : v=0
    · simpa only [hv, ite_true, G, x, y, zero_div, sub_zero] using hval
    · simpa only [hv, ite_false, G, x, y, sub_add_cancel] using hval
  · have hv : v≠0 := by intro h; simp [h] at hnear
    rw [ite_eq_right hv, norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hv)).mpr
    have hlarge := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hnear)) hM
    linarith [hpoint a b (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)]

end RatioDiag
