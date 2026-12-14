import Mathlib

-- Portions adapted from Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.BorelCaratheodoryPerron.
namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped BigOperators Classical Topology
open Complex MeasureTheory Metric Set
noncomputable section


/-- If `f` is holomorphic and nonvanishing on `Metric.ball c R` (`0 < R`), then there exists
`g : ℂ → ℂ` holomorphic on `Metric.ball c R` with `g c = Complex.log (f c)`,
`∀ z ∈ Metric.ball c R, HasDerivAt g (deriv f z / f z) z`, and
`∀ z ∈ Metric.ball c R, Complex.exp (g z) = f z`. -/
theorem exists_holomorphic_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball c R))
    (hf_ne0 : ∀ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ,
      (∀ z ∈ Metric.ball c R, HasDerivAt g (deriv f z / f z) z) ∧
      g c = Complex.log (f c) ∧
      (∀ z ∈ Metric.ball c R, Complex.exp (g z) = f z) := by
  have hlogd_diff : DifferentiableOn ℂ (fun z => deriv f z / f z) (Metric.ball c R) :=
    (hf_diff.deriv Metric.isOpen_ball).div hf_diff hf_ne0
  have hexact : Complex.IsExactOn (fun z => deriv f z / f z) (Metric.ball c R) :=
    hlogd_diff.isExactOn_ball
  obtain ⟨g, hg_val, hg_deriv⟩ := hexact.with_val_at c (Complex.log (f c))
  refine ⟨g, hg_deriv, hg_val, fun z hz => ?_⟩
  -- Show h(w) := f w * exp(-g w) has derivative 0 on ball c R, hence is constant = 1
  let h : ℂ → ℂ := fun w => f w * Complex.exp (-g w)
  have hh_deriv : ∀ w ∈ Metric.ball c R, HasDerivAt h 0 w := by
    intro w hw
    have hf_w : HasDerivAt f (deriv f w) w :=
      (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hg_w : HasDerivAt g (deriv f w / f w) w := hg_deriv w hw
    have hexp_w : HasDerivAt (fun u => Complex.exp (-g u))
        (Complex.exp (-g w) * -(deriv f w / f w)) w := hg_w.neg.cexp
    have hmul := hf_w.mul hexp_w
    have hzero : deriv f w * Complex.exp (-g w) +
        f w * (Complex.exp (-g w) * -(deriv f w / f w)) = 0 := by
      have hne : f w ≠ 0 := hf_ne0 w hw
      field_simp [hne]
      ring
    rwa [hzero] at hmul
  have hz_eq_c : h z = h c :=
    (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hh_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, (hh_deriv w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (Metric.mem_ball_self hR)
  have hhc : h c = 1 := by
    dsimp [h]
    rw [hg_val, Complex.exp_neg, Complex.exp_log (hf_ne0 c (Metric.mem_ball_self hR)),
      mul_inv_cancel₀ (hf_ne0 c (Metric.mem_ball_self hR))]
  rw [hhc] at hz_eq_c
  dsimp [h] at hz_eq_c
  rw [Complex.exp_neg] at hz_eq_c
  have hexp_ne : Complex.exp (g z) ≠ 0 := Complex.exp_ne_zero _
  calc Complex.exp (g z) = 1 * Complex.exp (g z) := (one_mul _).symm
    _ = (f z * (Complex.exp (g z))⁻¹) * Complex.exp (g z) := by rw [hz_eq_c]
    _ = f z := inv_mul_cancel_right₀ hexp_ne (f z)

theorem norm_logDeriv_bound_on_strip {f : ℂ → ℂ} {B cLow δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/4)
    (hB : 2 ≤ B) (hcLow : 0 < cLow)
    (hf_diff : DifferentiableOn ℂ f {s : ℂ | (1 / 2 : ℝ) < s.re})
    (hf_ne0 : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → f s ≠ 0)
    (hf_upper : ∀ s : ℂ, (1/2 + δ : ℝ) ≤ s.re → s.re ≤ 4 →
      ‖f s‖ ≤ B * (|s.im| + 2) ^ 2)
    (hf_lower : ∀ t : ℝ, cLow ≤ ‖f (2 + (t : ℂ) * Complex.I)‖)
    {s : ℂ} (hs1 : (1/2 + 3*δ : ℝ) ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖deriv f s / f s‖ ≤
      (δ⁻¹ * ((3/δ) * 4 + (3/δ) * (4 + (|Real.log cLow| + Real.pi) / Real.log 4))) *
        Real.log (B * (|s.im| + 2)) := by
  let t : ℝ := s.im
  let c : ℂ := 2 + (t : ℂ) * Complex.I
  let R : ℝ := 3/2 - δ
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hball_sub : Metric.ball c R ⊆ {w : ℂ | (1 / 2 : ℝ) < w.re} := by
    intro w hw
    have hdist : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre_abs : |w.re - 2| ≤ ‖w - c‖ := by
      have := Complex.abs_re_le_norm (w - c)
      simpa [c] using this
    have hre_lo : 2 - R < w.re := by linarith [(abs_le.mp hre_abs).1]
    change (1 / 2 : ℝ) < w.re
    dsimp [R] at hre_lo; linarith
  obtain ⟨g, hg_deriv, hg_c, hge⟩ := exists_holomorphic_log_on_ball hR_pos
    (hf_diff.mono hball_sub) (fun w hw => hf_ne0 w (hball_sub hw))
  -- Upper bound on Re(g w) for w ∈ ball c R
  let L : ℝ := Real.log (B * (|t| + 2))
  have hB_t : 4 ≤ B * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hL_ge : Real.log 4 ≤ L := Real.log_le_log (by norm_num) hB_t
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL_pos : 0 < L := lt_of_lt_of_le hlog4_pos hL_ge
  let M : ℝ := 4 * L
  have hM_pos : 0 < M := by positivity
  have hg_re_le : ∀ w ∈ Metric.ball c R, (g w).re ≤ M := by
    intro w hw
    have hdist : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre_abs : |w.re - 2| ≤ ‖w - c‖ := by
      simpa [c] using Complex.abs_re_le_norm (w - c)
    have him_abs : |w.im - t| ≤ ‖w - c‖ := by
      simpa [c] using Complex.abs_im_le_norm (w - c)
    have hw_re1 : (1/2 + δ : ℝ) ≤ w.re := by dsimp [R] at hdist; linarith [(abs_le.mp hre_abs).1]
    have hw_re2 : w.re ≤ 4 := by dsimp [R] at hdist; linarith [(abs_le.mp hre_abs).2]
    have hw_im : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have h1 : |w.im| ≤ |t| + R := by
        have := (abs_le.mp him_abs).1
        have := (abs_le.mp him_abs).2
        rw [abs_le]; constructor <;> linarith [neg_le_abs t, le_abs_self t]
      dsimp [R] at h1; linarith [abs_nonneg t]
    have hfw_le : ‖f w‖ ≤ (B * (|t| + 2)) ^ 4 := by
      have h1 := hf_upper w hw_re1 hw_re2
      have h2 : B * (|w.im| + 2) ^ 2 ≤ B * (2 * (|t| + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw_im 2) (by linarith)
      have h3 : B * (2 * (|t| + 2)) ^ 2 = 4 * B * (|t| + 2) ^ 2 := by ring
      have h4 : 4 * B * (|t| + 2) ^ 2 ≤ (B * (|t| + 2)) ^ 4 := by
        have ht2 : 2 ≤ |t| + 2 := by linarith [abs_nonneg t]
        have hB3 : 8 ≤ B ^ 3 := by nlinarith [sq_nonneg B]
        have ht2_sq : 4 ≤ (|t| + 2) ^ 2 := by nlinarith
        have hmul4 : 4 ≤ B ^ 3 * (|t| + 2) ^ 2 := by nlinarith
        have heq : (B * (|t| + 2)) ^ 4 = (B ^ 3 * (|t| + 2) ^ 2) * (B * (|t| + 2) ^ 2) := by ring
        rw [heq]
        nlinarith [mul_nonneg (by linarith : 0 ≤ B) (pow_nonneg (by linarith : 0 ≤ |t| + 2) 2)]
      linarith
    have hexp_eq : Real.exp (g w).re = ‖f w‖ := by
      rw [← hge w hw, Complex.norm_exp]
    have hfw_pos : 0 < ‖f w‖ := norm_pos_iff.mpr (hf_ne0 w (hball_sub hw))
    have hlog := Real.log_le_log hfw_pos hfw_le
    rw [← hexp_eq, Real.log_exp, Real.log_pow] at hlog
    simpa [M, L] using hlog
  -- Bound ‖g c‖ = ‖Complex.log (f c)‖
  have hgc_le : ‖g c‖ ≤ (4 + (|Real.log cLow| + Real.pi) / Real.log 4) * L := by
    rw [hg_c]
    have hfc_pos : 0 < ‖f c‖ := lt_of_lt_of_le hcLow (hf_lower t)
    have hfc_hi : ‖f c‖ ≤ (B * (|t| + 2)) ^ 4 := by
      have h1 := hf_upper c (by dsimp [c]; norm_num; linarith) (by dsimp [c]; norm_num)
      have hc_im : c.im = t := by simp [c]
      rw [hc_im] at h1
      have ht2 : 2 ≤ |t| + 2 := by linarith [abs_nonneg t]
      have hB3 : 8 ≤ B ^ 3 := by nlinarith [sq_nonneg B]
      have ht2_sq : 4 ≤ (|t| + 2) ^ 2 := by nlinarith
      have hmul1 : 1 ≤ B ^ 3 * (|t| + 2) ^ 2 := by nlinarith
      have heq : (B * (|t| + 2)) ^ 4 = (B ^ 3 * (|t| + 2) ^ 2) * (B * (|t| + 2) ^ 2) := by ring
      rw [heq]
      nlinarith [mul_nonneg (by linarith : 0 ≤ B) (pow_nonneg (by linarith : 0 ≤ |t| + 2) 2)]
    have hlog_hi : Real.log ‖f c‖ ≤ 4 * L := by
      have h := Real.log_le_log hfc_pos hfc_hi
      rw [Real.log_pow] at h; simpa [L] using h
    have hlog_lo : Real.log cLow ≤ Real.log ‖f c‖ := Real.log_le_log hcLow (hf_lower t)
    have habs_log : |Real.log ‖f c‖| ≤ 4 * L + |Real.log cLow| := by
      rw [abs_le]
      constructor
      · linarith [neg_le_abs (Real.log cLow), hL_pos]
      · linarith [abs_nonneg (Real.log cLow)]
    have hnorm_clog : ‖Complex.log (f c)‖ ≤ |Real.log ‖f c‖| + Real.pi := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log (f c))
      rw [Complex.log_re, Complex.log_im] at h1
      have him : |(f c).arg| ≤ Real.pi := Complex.abs_arg_le_pi _
      linarith
    have hscale : |Real.log cLow| + Real.pi ≤ ((|Real.log cLow| + Real.pi) / Real.log 4) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog4_pos]
      exact mul_le_mul_of_nonneg_left hL_ge (by positivity)
    linarith
  -- Apply Borel–Carathéodory to G w := g (c + w) on ball 0 R
  let G : ℂ → ℂ := fun w => g (c + w)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 R) := by
    intro w hw
    have hcw : c + w ∈ Metric.ball c R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have h1 : HasDerivAt g (deriv f (c + w) / f (c + w)) (c + w) := hg_deriv (c + w) hcw
    have h2 : HasDerivAt (fun u : ℂ => c + u) 1 w := (hasDerivAt_id w).const_add c
    exact (h1.comp w h2).differentiableAt.differentiableWithinAt
  have hG_maps : Set.MapsTo G (Metric.ball 0 R) {z : ℂ | z.re ≤ M} := by
    intro w hw
    exact hg_re_le (c + w) (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  -- Uniform bound on ‖g z‖ for all z ∈ sphere s (δ)
  let r : ℝ := δ
  have hr_pos : 0 < r := by exact hδ
  have hcl_sub : Metric.closedBall s r ⊆ Metric.ball c R := by
    intro z hz
    have hzs : ‖z - s‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hsc : ‖s - c‖ ≤ (3/2 - 3*δ) := by
      have heq : s - c = ((s.re - 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [c, t]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hzc : ‖z - c‖ ≤ r + (3/2 - 3*δ) := by
      calc ‖z - c‖ = ‖(z - s) + (s - c)‖ := by ring_nf
        _ ≤ ‖z - s‖ + ‖s - c‖ := norm_add_le _ _
        _ ≤ r + (3/2 - 3*δ) := add_le_add hzs hsc
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [r, R] at hzc ⊢; linarith
  have hBnd_sphere : ∀ z ∈ Metric.sphere s r,
      ‖g z‖ ≤ ((3/δ) * 4 + (3/δ) * (4 + (|Real.log cLow| + Real.pi) / Real.log 4)) * L := by
    intro z hz
    have hzs : ‖z - s‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hsc : ‖s - c‖ ≤ (3/2 - 3*δ) := by
      have heq : s - c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c, t]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have hzc_le : ‖z - c‖ ≤ (3/2 - 2*δ) := by
      have h1 : ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - s) (s - c)
      dsimp [r] at hzs; linarith
    have hzc_lt : z - c ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
    have hbc := Complex.borelCaratheodory hM_pos hG_diff hG_maps hR_pos hzc_lt
    have hG_eq : G (z - c) = g z := by dsimp [G]; ring_nf
    have hG0 : G 0 = g c := by dsimp [G]; simp
    rw [hG_eq, hG0] at hbc
    have hdenom_ge : δ ≤ R - ‖z - c‖ := by dsimp [R]; linarith
    have hdenom_pos : 0 < R - ‖z - c‖ := lt_of_lt_of_le hδ hdenom_ge

    have hterm1 : 2 * M * ‖z - c‖ / (R - ‖z - c‖) ≤ (3 / δ) * M := by
      calc
        _ ≤ 3 * M / δ := by
          refine div_le_div₀ (by positivity) ?_ hδ hdenom_ge
          nlinarith only [mul_le_mul_of_nonneg_left (show ‖z - c‖ ≤ (3 : ℝ)/2 by linarith) hM_pos.le]
        _ = _ := by ring
    have hterm2 : ‖g c‖ * (R + ‖z - c‖) / (R - ‖z - c‖) ≤ (3 / δ) * ‖g c‖ := by
      calc
        _ ≤ 3 * ‖g c‖ / δ := by
          refine div_le_div₀ (by positivity) ?_ hδ hdenom_ge
          nlinarith only [mul_le_mul_of_nonneg_left (show R + ‖z - c‖ ≤ (3 : ℝ) by
            dsimp [R]; linarith) (norm_nonneg (g c))]
        _ = _ := by ring
    have hterm2' : (3 / δ) * ‖g c‖ ≤ (3 / δ) * (4 + (|Real.log cLow| + Real.pi) / Real.log 4) * L := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hgc_le (by positivity)
    dsimp [M] at hterm1
    linarith
  -- Apply Cauchy's derivative bound on ball s r
  have hg_diffCont : DiffContOnCl ℂ g (Metric.ball s r) := by
    have hdiff_cl : DifferentiableOn ℂ g (Metric.closedBall s r) := fun z hz =>
      (hg_deriv z (hcl_sub hz)).differentiableAt.differentiableWithinAt
    exact ⟨hdiff_cl.mono Metric.ball_subset_closedBall,
      (hdiff_cl.continuousOn).mono (by rw [closure_ball s hr_pos.ne'])⟩
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hg_diffCont hBnd_sphere
  have hderiv_eq : deriv g s = deriv f s / f s :=
    (hg_deriv s (hcl_sub (Metric.mem_closedBall_self hr_pos.le))).deriv
  rw [hderiv_eq] at hcauchy
  calc ‖deriv f s / f s‖
      ≤ ((3/δ) * 4 + (3/δ) * (4 + (|Real.log cLow| + Real.pi) / Real.log 4)) * L / r := hcauchy
    _ = (δ⁻¹ * ((3/δ) * 4 + (3/δ) * (4 + (|Real.log cLow| + Real.pi) / Real.log 4))) * L := by
        dsimp [r]; ring

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
