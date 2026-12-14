import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic
import Conjectures.NegMoments.ZetaHadamardVerticalDeriv

/-!
# Enclosing zeta zeros from point certificates

The Cauchy estimates and open mapping argument are adapted from
`MertensGonekHejhalNegativeMomentsBarrier.FirstZero`, namespace
`MertensBarrier.FirstZero.ZeroBall`, in turn based on
`Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b`.
Here the two radii are independent. A coarse evaluation at the second point
gives a lower bound on the derivative, and the high precision at the center
alone controls the final radius. The Abel estimate is imported from
`Conjectures.NegMoments.ZetaHadamardVerticalDeriv` (Prime Number Theorem And,
revision a4fb6989).
-/

open private mem_zetaAbelContinuationDomain_of_re norm_riemannZeta_le
  from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

open Complex Metric Set Filter
open scoped Topology

noncomputable section
namespace CesOsc

namespace Enclose

variable {f : ℂ → ℂ} {c z : ℂ} {ε : ℝ}

private lemma small_subset :
    closedBall c (1e-12 : ℝ) ⊆ closedBall c (1 / 4 : ℝ) :=
  closedBall_subset_closedBall (by norm_num)

/-- Uniform small-scale control of the first-order remainder. -/
lemma linear_error
    (ha : AnalyticOnNhd ℂ f (closedBall c (1 / 4 : ℝ)))
    (hb : ∀ w ∈ closedBall c (1 / 4 : ℝ), ‖f w‖ ≤ 30000)
    (hz : z ∈ closedBall c (1e-12 : ℝ)) :
    ‖f z - f c - (z - c) * deriv f c‖ ≤ (2e-6 : ℝ) * ‖z - c‖ := by
  have hsub {w : ℂ} (hw : w ∈ closedBall c (1e-12 : ℝ)) :
      closedBall w (1 / 5 : ℝ) ⊆ closedBall c (1 / 4 : ℝ) := by
    intro v hv
    have hdist := dist_triangle v w c
    rw [mem_closedBall] at hw hv ⊢
    linarith
  have hsecond (w : ℂ) (hw : w ∈ closedBall c (1e-12 : ℝ)) :
      ‖deriv (deriv f) w‖ ≤ (1500000 : ℝ) := by
    have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (f := f) 2 (by norm_num : (0 : ℝ) < 1 / 5)
      (ha.differentiableOn.diffContOnCl_ball (hsub hw))
      (fun v hv => hb v (hsub hw (sphere_subset_closedBall hv)))
    norm_num [iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial] at hh
    exact hh
  have hderiv (w : ℂ) (hw : w ∈ closedBall c (1e-12 : ℝ)) :
      ‖deriv f w - deriv f c‖ ≤ (2e-6 : ℝ) := by
    have hh := (convex_closedBall c (1e-12 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (ha.deriv v (small_subset hv)).differentiableAt)
      hsecond (mem_closedBall_self (by norm_num)) hw
    linarith [mem_closedBall_iff_norm.mp hw]
  let g : ℂ → ℂ := fun w => f w - f c - (w - c) * deriv f c
  have hg (w : ℂ) (hw : w ∈ closedBall c (1e-12 : ℝ)) :
      HasDerivAt g (deriv f w - deriv f c) w := by
    have hf : HasDerivAt f (deriv f w) w :=
      (ha w (small_subset hw)).differentiableAt.hasDerivAt
    have hl : HasDerivAt (fun y : ℂ => (y - c) * deriv f c) (deriv f c) w := by
      convert! (((hasDerivAt_id w).sub_const c).smul_const (deriv f c)) using 1
      simp [smul_eq_mul]
    exact (hf.sub_const (f c)).sub hl
  have hh := (convex_closedBall c (1e-12 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hg w hw).hasDerivWithinAt) hderiv
    (mem_closedBall_self (by norm_num)) hz
  simpa only [g, sub_self, zero_mul, sub_zero] using hh

/-- The auxiliary sample may lie in any direction from the center. -/
lemma deriv_of_sample
    (ha : AnalyticOnNhd ℂ f (closedBall c (1 / 4 : ℝ)))
    (hb : ∀ w ∈ closedBall c (1 / 4 : ℝ), ‖f w‖ ≤ 30000)
    (he : 0 < ε) (hes : 10^7 * ε ≤ ‖z - c‖) (hd : ‖z - c‖ ≤ 1e-12)
    (hs : ‖f c‖ ≤ ε) (hl : 1e-5 * ‖z - c‖ ≤ ‖f z‖) :
    5e-6 ≤ ‖deriv f c‖ := by
  have herr := linear_error ha hb (mem_closedBall_iff_norm.mpr hd)
  have h₁ := norm_le_norm_add_norm_sub (f c) (f z)
  rw [norm_sub_rev (f c) (f z)] at h₁
  have h₂ := norm_le_norm_add_norm_sub ((z - c) * deriv f c) (f z - f c)
  rw [norm_sub_rev ((z - c) * deriv f c), norm_mul] at h₂
  have hp : 0 < ‖z - c‖ := by linarith
  apply le_of_mul_le_mul_left _ hp
  linarith

/-- A derivative certificate gives an enclosure proportional to the residual. -/
lemma zero_of_deriv
    (ha : AnalyticOnNhd ℂ f (closedBall c (1 / 4 : ℝ)))
    (hb : ∀ w ∈ closedBall c (1 / 4 : ℝ), ‖f w‖ ≤ 30000)
    (he : 0 < ε) (hes : 10^7 * ε ≤ 1e-12)
    (hs : ‖f c‖ ≤ ε) (hl : 5e-6 ≤ ‖deriv f c‖) :
    ∃ w ∈ closedBall c (10^7 * ε), f w = 0 := by
  have hfreq : ∃ᶠ w in 𝓝 c, f w ≠ f c := by
    by_contra h
    have heq : f =ᶠ[𝓝 c] fun _ => f c := by
      filter_upwards [not_frequently.mp h] with w hw
      exact not_not.mp hw
    have hzero := heq.deriv_eq
    simp only [deriv_const] at hzero
    rw [hzero, norm_zero] at hl
    norm_num at hl
  have hboundary (w : ℂ) (hw : w ∈ sphere c (10^7 * ε)) :
      (30 : ℝ) * ε ≤ ‖f w - f c‖ := by
    have herr := linear_error ha hb (closedBall_subset_closedBall hes (sphere_subset_closedBall hw))
    have hh := norm_le_norm_add_norm_sub (f w - f c) ((w - c) * deriv f c)
    rw [norm_mul, mem_sphere_iff_norm.mp hw] at hh
    rw [mem_sphere_iff_norm.mp hw] at herr
    linarith [mul_le_mul_of_nonneg_left hl he.le]
  have hi := (ha.differentiableOn.diffContOnCl_ball
      ((closedBall_subset_closedBall hes).trans small_subset)).ball_subset_image_closedBall
    (by positivity : (0 : ℝ) < 10^7 * ε) hboundary hfreq
  have hzero : (0 : ℂ) ∈ ball (f c) (30 * ε / 2) := by
    rw [mem_ball_iff_norm, zero_sub, norm_neg]
    linarith
  exact hi hzero

lemma rectangle {u : ℝ} (hu : 10 ≤ u) (hu' : u ≤ 1600)
    (hz : z ∈ closedBall (rho u) (1 / 4 : ℝ)) :
    1 / 4 ≤ z.re ∧ z.re ≤ 3 / 4 ∧ 9 ≤ z.im ∧ z.im ≤ 1601 := by
  have hn := mem_closedBall_iff_norm.mp hz
  have hr := (abs_re_le_norm (z - rho u)).trans hn
  have hi := (abs_im_le_norm (z - rho u)).trans hn
  rw [sub_re, show (rho u).re = 1 / 2 by simp [rho]] at hr
  rw [sub_im, show (rho u).im = u by simp [rho]] at hi
  rcases abs_le.mp hr with ⟨hr₀, hr₁⟩
  rcases abs_le.mp hi with ⟨hi₀, hi₁⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma zeta_analytic {u : ℝ} (hu : 10 ≤ u) (hu' : u ≤ 1600) :
    AnalyticOnNhd ℂ riemannZeta (closedBall (rho u) (1 / 4 : ℝ)) := by
  intro s hs
  refine analyticOn_riemannZeta s ?_
  change s ≠ 1
  have hi := (rectangle hu hu' hs).2.2.1
  intro he
  norm_num [he] at hi

lemma zeta_bound {u : ℝ} (hu : 10 ≤ u) (hu' : u ≤ 1600) :
    ∀ s ∈ closedBall (rho u) (1 / 4 : ℝ), ‖riemannZeta s‖ ≤ 10000 := by
  intro s hs
  obtain ⟨hr, hr', hi, hi'⟩ := rectangle hu hu' hs
  have hs1 : s ≠ 1 := by
    intro he
    norm_num [he] at hi
  have hnorm : ‖s‖ ≤ (1602 : ℝ) := by
    have hh := norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hh
    linarith
  have hinv : ‖1 / (s - 1)‖ ≤ (1 : ℝ) := by
    have hh := abs_im_le_norm (s - 1)
    simp only [sub_im, one_im, sub_zero] at hh
    rw [abs_of_nonneg (by linarith)] at hh
    have hh1 : 1 ≤ ‖s - 1‖ := by linarith
    simpa only [norm_div, norm_one, div_one] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hh1)
  have hz := norm_riemannZeta_le s (mem_zetaAbelContinuationDomain_of_re hs1
    (by change (1 / 10 : ℝ) < s.re; linarith))
  have hdiv : ‖s‖ / s.re ≤ (6408 : ℝ) := by
    apply (div_le_iff₀ (by linarith)).2
    linarith
  linarith

lemma shift_norm (u : ℝ) {δ : ℝ} (hd : 0 ≤ δ) :
    ‖rho (u + δ) - rho u‖ = δ := by
  have h : rho (u + δ) - rho u = (δ : ℂ) * I := by
    unfold rho
    push_cast
    ring
  rw [h, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hd]

lemma on_line (hRH : RiemannHypothesis) {u r : ℝ}
    (hu : 10 ≤ u) (hu' : u ≤ 1600) (hr : r ≤ 1e-12)
    (hz : z ∈ closedBall (rho u) r) (hz0 : riemannZeta z = 0) :
    ∃ v : ℝ, |v - u| ≤ r ∧ riemannZeta (rho v) = 0 := by
  have hi := (rectangle hu hu' (small_subset (closedBall_subset_closedBall hr hz))).2.2.1
  have hnt : ¬∃ n : ℕ, z = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    norm_num [hn] at hi
  have hn1 : z ≠ 1 := by
    intro he
    norm_num [he] at hi
  have hre := hRH z hz0 hnt hn1
  have he : rho z.im = z := by
    apply Complex.ext <;> simp [rho, hre]
  have hd := (abs_im_le_norm (z - rho u)).trans (mem_closedBall_iff_norm.mp hz)
  rw [sub_im, show (rho u).im = u by simp [rho]] at hd
  exact ⟨z.im, hd, by rwa [he]⟩

end Enclose

open Enclose

/-- Enclose a genuine critical-line zero from the residual and a derivative bound. -/
theorem enclose_zero_deriv (hRH : RiemannHypothesis) {u ε : ℝ}
    (hu : 10 ≤ u) (hu' : u ≤ 1600) (he : 0 < ε) (hes : 10^7 * ε ≤ 1e-12)
    (hs : ‖riemannZeta (rho u)‖ ≤ ε) (hl : 5e-6 ≤ ‖deriv riemannZeta (rho u)‖) :
    ∃ v : ℝ, |v - u| ≤ 10^7 * ε ∧ riemannZeta (rho v) = 0 := by
  obtain ⟨z, hz, hz0⟩ := zero_of_deriv (zeta_analytic hu hu')
    (fun s h => (zeta_bound hu hu' s h).trans (by norm_num)) he hes hs hl
  exact on_line hRH hu hu' hes hz hz0

/-- A high-precision evaluation at the center and a low-precision one nearby suffice. -/
theorem enclose_zero (hRH : RiemannHypothesis) {u ε δ : ℝ}
    (hu : 10 ≤ u) (hu' : u ≤ 1600) (he : 0 < ε)
    (hes : 10^7 * ε ≤ δ) (hd : δ ≤ 1e-12)
    (hs : ‖riemannZeta (rho u)‖ ≤ ε) (hl : 1e-5 * δ ≤ ‖riemannZeta (rho (u + δ))‖) :
    ∃ v : ℝ, |v - u| ≤ 10^7 * ε ∧ riemannZeta (rho v) = 0 := by
  apply enclose_zero_deriv hRH hu hu' he (hes.trans hd) hs
  have hn := shift_norm u (δ := δ) (by linarith)
  apply deriv_of_sample (z := rho (u + δ)) (zeta_analytic hu hu')
    (fun s h => (zeta_bound hu hu' s h).trans (by norm_num)) he _ _ hs
  all_goals rwa [hn]

end CesOsc
