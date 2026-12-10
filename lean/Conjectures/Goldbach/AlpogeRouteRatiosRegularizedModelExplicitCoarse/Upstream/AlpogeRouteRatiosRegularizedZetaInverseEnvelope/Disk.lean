import Mathlib

/- Adapted from Goldbach-Proofs/goldbach-proofs, revision e2cca9593b78168ebcf790f9d0c976cf1b43b1fe,
lean/Conjectures/Goldbach/AlpogeRouteRatiosRegularizedZetaInverseEnvelope/Disk.lean, git blob 4caf5f048243f02c5b143bd7c4aee1ffefb8ea51.
Original declarations: exists_normalizedLog_on_ball, disk_lower. -/

/- Normalized logarithm from DeepThreeQuartersExceptionalZeroCriterion.lean, blob d6271672, GoldbachGrhLogDerivative.exists_normalizedLog_on_ball, following Zeta23/WeilEF/Landau.lean as credited there. -/
open Complex Metric Set Filter
open scoped Topology
namespace RegularizedModelCoarseSource.PoleInverse
private theorem exists_normalizedLog_on_ball {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) R))
    (hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) :
    ∃ J : ℂ → ℂ, J 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) R, HasDerivAt J (logDeriv g z) z) ∧
      (∀ z ∈ ball (0 : ℂ) R, (J z).re = Real.log ‖g z‖ - Real.log ‖g 0‖) := by
  let U : Set ℂ := ball 0 R
  have hLog : DifferentiableOn ℂ (logDeriv g) U := by
    intro z hz
    change DifferentiableWithinAt ℂ (fun w => deriv g w / g w) U z
    exact ((hg z hz).deriv.differentiableAt.div (hg z hz).differentiableAt
      (hg0 z hz)).differentiableWithinAt
  obtain ⟨J, hJ0, hJ⟩ := hLog.isExactOn_ball.with_val_at 0 0
  refine ⟨J, hJ0, hJ, ?_⟩
  let k : ℂ → ℂ := fun z => exp (-J z) * g z
  have hk (z : ℂ) (hz : z ∈ U) : HasDerivAt k 0 z := by
    have hD := (hJ z hz).neg.cexp.mul (hg z hz).differentiableAt.hasDerivAt
    convert hD using 1
    simp only [logDeriv_apply]
    field_simp [hg0 z hz]
    norm_num
  have hc : (0 : ℂ) ∈ U := mem_ball_self hR
  have hConst : EqOn k (fun _ => g 0) U := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun z hz => (hk z hz).differentiableAt.differentiableWithinAt) (differentiableOn_const (g 0))
      ?_ hc (by simp [k, hJ0])
    intro z hz
    rw [(hk z hz).deriv, deriv_const]
  intro z hz
  have hAt := hConst hz
  change exp (-J z) * g z = g 0 at hAt
  have hExp : exp (J z) * g 0 = g z := by
    rw [← hAt, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hNorm := congrArg norm hExp
  rw [norm_mul, norm_exp] at hNorm
  have hLn := congrArg Real.log hNorm
  rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr (hg0 0 hc)), Real.log_exp] at hLn
  linarith

theorem disk_lower {f : ℂ → ℂ} {B : ℝ} (hB : 2 ≤ B)
    (hf : AnalyticOnNhd ℂ f (ball 0 (23/16))) (hn : ∀ z ∈ ball 0 (23/16), f z ≠ 0)
    (hu : ∀ z ∈ ball 0 (23/16), ‖f z‖ ≤ 20*B^2) (hc : B/6 ≤ ‖f 0‖)
    {z : ℂ} (hz : ‖z‖ ≤ 5/4) : ‖f 0‖ ≤ ‖f z‖*(120*B)^14 := by
  have hz' : z ∈ ball (0:ℂ) (23/16) := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨J,hJ0,hd,hre⟩ := exists_normalizedLog_on_ball (by norm_num : (0:ℝ)<23/16) hf hn
  have hB0 : 0<B := by linarith
  have hcenter : 0<‖f 0‖ := by linarith
  let L := Real.log (120*B)
  have hL : 0<L := Real.log_pos (by linarith)
  have hmap : MapsTo J (ball 0 (23/16)) {w | w.re ≤ L} := by
    intro w hw
    change (J w).re ≤ L
    rw [hre w hw,← Real.log_div (norm_ne_zero_iff.mpr (hn w hw)) hcenter.ne']
    apply Real.log_le_log (div_pos (norm_pos_iff.mpr (hn w hw)) hcenter)
    apply (div_le_iff₀ hcenter).2
    have hh := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 120*B)
    nlinarith only [hh,hu w hw]
  have hb := borelCaratheodory_zero hL (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    hmap (by norm_num) hz' hJ0
  have h14 : ‖J z‖ ≤ 14*L := by
    apply hb.trans
    apply (div_le_iff₀ (by linarith)).2
    nlinarith only [mul_le_mul_of_nonneg_left hz hL.le,hL.le]
  have hr := (Complex.abs_re_le_norm (J z)).trans h14
  rw [hre z hz'] at hr
  have he := Real.exp_le_exp.mpr (show Real.log ‖f 0‖ ≤ Real.log ‖f z‖+14*L by linarith [(abs_le.mp hr).1])
  rw [Real.exp_log hcenter,Real.exp_add,Real.exp_log (norm_pos_iff.mpr (hn z hz')),
    show 14*L = (14:ℕ)*Real.log (120*B) by rfl,Real.exp_nat_mul,Real.exp_log (by positivity)] at he
  exact he
end RegularizedModelCoarseSource.PoleInverse
