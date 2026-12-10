import Mathlib
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.AnalyticContinuationL
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.EulerAndLogDeriv
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.ArtinNonvanishing

/-!
# Borel–Carathéodory Log-Derivative Bounds and Effective Truncated Perron Formula

This module proves:
1. `norm_logDeriv_bound_on_strip`: for any holomorphic nonvanishing function `f` on
   `{s : ℂ | 2/3 < s.re}` with polynomial bound `‖f s‖ ≤ B * (|s.im| + 2)^2` on
   `0.68 ≤ s.re ≤ 4` and uniform positive lower bound `cLow ≤ ‖f (2 + i t)‖`,
   Borel–Carathéodory + Cauchy's derivative bound give
   `‖deriv f s / f s‖ ≤ C * Real.log (B * (|s.im| + 2))` uniformly on `0.70 ≤ s.re ≤ 2`.
2. Application to `D_twist q chi s := -deriv FK s / FK s + deriv Frat s / Frat s` (where the
   `1/(s-1)` poles cancel identically when `chi = 1`), yielding
   `‖D_twist q chi s‖ ≤ C_D * Real.log (2 * q * (|s.im| + 2))` on `0.70 ≤ s.re ≤ 2`.
3. Effective truncated Perron formula for `y > 0, y ≠ 1` proved via
   `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` and `Real.arctan_inv_of_pos`.
4. Rectangle shift from `Re s = 2` to `Re s = 7 / 10` at height `T = X ^ (5 / 4)`, yielding
   `‖∑ n ∈ Finset.Icc 1 X, (((cK n - Λ n : ℝ) : ℂ)) * chi n‖ ≤ C * X ^ (3 / 4) * (log (2 * q * X)) ^ 3`.
-/

namespace AlpogeCubic229

open scoped BigOperators Classical Topology
open Complex MeasureTheory Metric Set

noncomputable section

/-! ### Part 1: Holomorphic logarithm on a disk & Borel–Carathéodory derivative bound -/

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

/-- **Borel–Carathéodory + Cauchy Log-Derivative Bound on the Strip `0.70 ≤ Re s ≤ 2`**:
Given `f` holomorphic and nonvanishing on `{s | 2/3 < s.re}` with
`‖f s‖ ≤ B * (|s.im| + 2)^2` on `0.68 ≤ s.re ≤ 4` (`2 ≤ B`) and `cLow ≤ ‖f (2 + i t)‖` (`0 < cLow`),
we have `‖deriv f s / f s‖ ≤ C_bc * Real.log (B * (|s.im| + 2))` on `0.70 ≤ s.re ≤ 2`,
where `C_bc` depends ONLY on `cLow`. -/
theorem norm_logDeriv_bound_on_strip {f : ℂ → ℂ} {B cLow : ℝ}
    (hB : 2 ≤ B) (hcLow : 0 < cLow)
    (hf_diff : DifferentiableOn ℂ f {s : ℂ | (2 / 3 : ℝ) < s.re})
    (hf_ne0 : ∀ s : ℂ, (2 / 3 : ℝ) < s.re → f s ≠ 0)
    (hf_upper : ∀ s : ℂ, (68 / 100 : ℝ) ≤ s.re → s.re ≤ 4 →
      ‖f s‖ ≤ B * (|s.im| + 2) ^ 2)
    (hf_lower : ∀ t : ℝ, cLow ≤ ‖f (2 + (t : ℂ) * Complex.I)‖)
    {s : ℂ} (hs1 : (70 / 100 : ℝ) ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖deriv f s / f s‖ ≤
      (200 * (262 * 4 + 263 * (4 + (|Real.log cLow| + Real.pi) / Real.log 4))) *
        Real.log (B * (|s.im| + 2)) := by
  let t : ℝ := s.im
  let c : ℂ := 2 + (t : ℂ) * Complex.I
  let R : ℝ := 132 / 100
  have hR_pos : 0 < R := by dsimp [R]; norm_num
  have hball_sub : Metric.ball c R ⊆ {w : ℂ | (2 / 3 : ℝ) < w.re} := by
    intro w hw
    have hdist : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre_abs : |w.re - 2| ≤ ‖w - c‖ := by
      have := Complex.abs_re_le_norm (w - c)
      simpa [c] using this
    have hre_lo : 2 - R < w.re := by linarith [(abs_le.mp hre_abs).1]
    change (2 / 3 : ℝ) < w.re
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
    have hw_re1 : (68 / 100 : ℝ) ≤ w.re := by dsimp [R] at hdist; linarith [(abs_le.mp hre_abs).1]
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
      have h1 := hf_upper c (by dsimp [c]; norm_num) (by dsimp [c]; norm_num)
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
  -- Uniform bound on ‖g z‖ for all z ∈ sphere s (1 / 200)
  let r : ℝ := 1 / 200
  have hr_pos : 0 < r := by dsimp [r]; norm_num
  have hcl_sub : Metric.closedBall s r ⊆ Metric.ball c R := by
    intro z hz
    have hzs : ‖z - s‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hsc : ‖s - c‖ ≤ 130 / 100 := by
      have heq : s - c = ((s.re - 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [c, t]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hzc : ‖z - c‖ ≤ r + 130 / 100 := by
      calc ‖z - c‖ = ‖(z - s) + (s - c)‖ := by ring_nf
        _ ≤ ‖z - s‖ + ‖s - c‖ := norm_add_le _ _
        _ ≤ r + 130 / 100 := add_le_add hzs hsc
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [r, R] at hzc ⊢; linarith
  have hBnd_sphere : ∀ z ∈ Metric.sphere s r,
      ‖g z‖ ≤ (262 * 4 + 263 * (4 + (|Real.log cLow| + Real.pi) / Real.log 4)) * L := by
    intro z hz
    have hzs : ‖z - s‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hsc : ‖s - c‖ ≤ 130 / 100 := by
      have heq : s - c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c, t]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have hzc_le : ‖z - c‖ ≤ 131 / 100 := by
      have h1 : ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - s) (s - c)
      dsimp [r] at hzs; linarith
    have hzc_lt : z - c ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
    have hbc := Complex.borelCaratheodory hM_pos hG_diff hG_maps hR_pos hzc_lt
    have hG_eq : G (z - c) = g z := by dsimp [G]; ring_nf
    have hG0 : G 0 = g c := by dsimp [G]; simp
    rw [hG_eq, hG0] at hbc
    have hdenom_ge : (1 / 100 : ℝ) ≤ R - ‖z - c‖ := by dsimp [R]; linarith
    have hdenom_pos : 0 < R - ‖z - c‖ := lt_of_lt_of_le (by norm_num) hdenom_ge
    have hterm1 : 2 * M * ‖z - c‖ / (R - ‖z - c‖) ≤ 262 * M := by
      rw [div_le_iff₀ hdenom_pos]
      dsimp [R] at hdenom_ge ⊢
      nlinarith [hM_pos]
    have hterm2 : ‖g c‖ * (R + ‖z - c‖) / (R - ‖z - c‖) ≤ 263 * ‖g c‖ := by
      rw [div_le_iff₀ hdenom_pos]
      dsimp [R] at hdenom_ge ⊢
      nlinarith [norm_nonneg (g c)]
    have hterm2' : 263 * ‖g c‖ ≤ 263 * (4 + (|Real.log cLow| + Real.pi) / Real.log 4) * L := by
      nlinarith [hgc_le]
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
      ≤ (262 * 4 + 263 * (4 + (|Real.log cLow| + Real.pi) / Real.log 4)) * L / r := hcauchy
    _ = (200 * (262 * 4 + 263 * (4 + (|Real.log cLow| + Real.pi) / Real.log 4))) * L := by
        dsimp [r]; ring

/-! ### Part 2: Unified Log-Derivative Difference `D_twist` & Strip Bound -/

/-- Unified holomorphic continuation of `L_K(s, χ)` / `(s - 1) L_K(s, 1)`. -/
def FK_hol (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if chi = 1 then LK_star q chi else LK_ext q chi

/-- Unified holomorphic continuation of `L(s, χ)` / `(s - 1) L(s, 1)`. -/
def Frat_hol (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if chi = 1 then Lrat_star q chi else Lrat_ext q chi

/-- Difference of negative logarithmic derivatives:
`D_twist q chi s = -FK'/FK + Frat'/Frat`.
On `Re s > 1`, this equals `LSeries (fun n => ((cK n - Λ n : ℝ) : ℂ) * chi n) s` for BOTH
principal and non-principal `chi` (since the `1/(s-1)` poles cancel identically when `chi = 1`). -/
def D_twist (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -(deriv (FK_hol q chi) s / FK_hol q chi s) + deriv (Frat_hol q chi) s / Frat_hol q chi s

theorem differentiableOn_FK_hol (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (FK_hol q chi) {s : ℂ | (2 / 3 : ℝ) < s.re} := by
  unfold FK_hol
  split_ifs with h
  · exact differentiableOn_LK_star q chi
  · exact differentiableOn_LK_ext q chi h

theorem differentiableOn_Frat_hol (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (Frat_hol q chi) {s : ℂ | (2 / 3 : ℝ) < s.re} := by
  unfold Frat_hol
  split_ifs with h
  · exact differentiableOn_Lrat_star q chi
  · exact differentiableOn_Lrat_ext q chi h

theorem FK_hol_ne_zero (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    (hERH : ERHHyp) (hArtin : ArtinHyp) {s : ℂ} (hs : (2 / 3 : ℝ) < s.re) :
    FK_hol q chi s ≠ 0 := by
  unfold FK_hol
  split_ifs with h
  · subst h; exact LK_star_one_ne_zero hERH hs
  · exact LK_ext_ne_zero chi h hERH hArtin hs

theorem Frat_hol_ne_zero (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    (hERH : ERHHyp) (hArtin : ArtinHyp) {s : ℂ} (hs : (2 / 3 : ℝ) < s.re) :
    Frat_hol q chi s ≠ 0 := by
  unfold Frat_hol
  split_ifs with h
  · subst h; exact Lrat_star_one_ne_zero hERH hs
  · exact Lrat_ext_ne_zero chi h hERH hArtin hs

theorem differentiableOn_D_twist (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    (hERH : ERHHyp) (hArtin : ArtinHyp) :
    DifferentiableOn ℂ (D_twist q chi) {s : ℂ | (2 / 3 : ℝ) < s.re} := by
  have hopen : IsOpen {s : ℂ | (2 / 3 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h1 : DifferentiableOn ℂ (fun s => deriv (FK_hol q chi) s / FK_hol q chi s)
      {s : ℂ | (2 / 3 : ℝ) < s.re} :=
    ((differentiableOn_FK_hol q chi).deriv hopen).div (differentiableOn_FK_hol q chi)
      (fun s hs => FK_hol_ne_zero q chi hERH hArtin hs)
  have h2 : DifferentiableOn ℂ (fun s => deriv (Frat_hol q chi) s / Frat_hol q chi s)
      {s : ℂ | (2 / 3 : ℝ) < s.re} :=
    ((differentiableOn_Frat_hol q chi).deriv hopen).div (differentiableOn_Frat_hol q chi)
      (fun s hs => Frat_hol_ne_zero q chi hERH hArtin hs)
  exact h1.neg.add h2

/-- Arithmetic coefficient `dCoeff q chi n = ((cK n - Λ n : ℝ) : ℂ) * chi n`. -/
def dCoeff (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (((cK n - ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * chi (n : ZMod q)

theorem LSeriesSummable_dCoeff (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (dCoeff q chi) s := by
  have h1 := LSeriesSummable_cK_chi q chi hs
  have h2 : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * chi (n : ZMod q)) s := by
    have hv : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    refine Summable.of_norm_bounded hv.norm fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, norm_div, norm_mul]
      have hchi := norm_dirichletChar_le_one chi ((k + 1 : ℕ) : ZMod q)
      have hnum : ‖(ArithmeticFunction.vonMangoldt (k + 1) : ℂ)‖ * ‖chi ((k + 1 : ℕ) : ZMod q)‖ ≤
          ‖(ArithmeticFunction.vonMangoldt (k + 1) : ℂ)‖ := by
        calc _ ≤ ‖(ArithmeticFunction.vonMangoldt (k + 1) : ℂ)‖ * 1 :=
              mul_le_mul_of_nonneg_left hchi (norm_nonneg _)
          _ = _ := mul_one _
      exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
  have hsub := h1.sub h2
  refine hsub.congr fun n => ?_
  cases n with
  | zero => simp [LSeries.term]
  | succ k =>
    simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.sub_apply, dCoeff, Complex.ofReal_sub, sub_mul, sub_div]

/-- On `Re s > 1`, `D_twist q chi s = LSeries (dCoeff q chi) s` for BOTH `chi = 1` and `chi ≠ 1`. -/
theorem D_twist_eq_LSeries (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    D_twist q chi s = LSeries (dCoeff q chi) s := by
  have hopen1 : IsOpen {w : ℂ | (1 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem1 : {w : ℂ | (1 : ℝ) < w.re} ∈ 𝓝 s := hopen1.mem_nhds hs
  have hdiff_L : D_twist q chi s =
      -(deriv (LSeries (aK_chi q chi)) s / LSeries (aK_chi q chi) s) +
        deriv (LSeries (aRat_chi q chi)) s / LSeries (aRat_chi q chi) s := by
    unfold D_twist FK_hol Frat_hol
    split_ifs with hchi
    · -- Principal case: (s - 1) factor cancels in log-derivative difference!
      have hs1_ne : s - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this; linarith
      have hLK_ne := LSeries_aK_chi_ne_zero chi hs
      have hLr_ne := LSeries_aRat_chi_ne_zero chi hs
      have hevK : LK_star q chi =ᶠ[𝓝 s] fun w => (w - 1) * LSeries (aK_chi q chi) w := by
        filter_upwards [hmem1] with w hw using LK_star_eq_mul_LSeries q chi hw
      have hevR : Lrat_star q chi =ᶠ[𝓝 s] fun w => (w - 1) * LSeries (aRat_chi q chi) w := by
        filter_upwards [hmem1] with w hw using Lrat_star_eq_mul_LSeries q chi hw
      have hLK_diffAt : DifferentiableAt ℂ (LSeries (aK_chi q chi)) s := by
        have h1 : DifferentiableAt ℂ (fun w => LK_star q chi w / (w - 1)) s :=
          ((differentiableOn_LK_star q chi).differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (2 / 3 : ℝ) < s.re by linarith))).div
            ((differentiableAt_id).sub (differentiableAt_const 1)) hs1_ne
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hmem1] with w hw
        have hw1 : w - 1 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp at this; linarith
        rw [LK_star_eq_mul_LSeries q chi hw, mul_div_cancel_left₀ _ hw1]
      have hLr_diffAt : DifferentiableAt ℂ (LSeries (aRat_chi q chi)) s := by
        have h1 : DifferentiableAt ℂ (fun w => Lrat_star q chi w / (w - 1)) s :=
          ((differentiableOn_Lrat_star q chi).differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (2 / 3 : ℝ) < s.re by linarith))).div
            ((differentiableAt_id).sub (differentiableAt_const 1)) hs1_ne
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hmem1] with w hw
        have hw1 : w - 1 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp at this; linarith
        rw [Lrat_star_eq_mul_LSeries q chi hw, mul_div_cancel_left₀ _ hw1]
      have hderK : deriv (LK_star q chi) s =
          LSeries (aK_chi q chi) s + (s - 1) * deriv (LSeries (aK_chi q chi)) s := by
        rw [hevK.deriv_eq]
        have h : HasDerivAt (fun w => (w - 1) * LSeries (aK_chi q chi) w)
            (1 * LSeries (aK_chi q chi) s + (s - 1) * deriv (LSeries (aK_chi q chi)) s) s :=
          ((hasDerivAt_id s).sub_const 1).mul hLK_diffAt.hasDerivAt
        simpa using h.deriv
      have hderR : deriv (Lrat_star q chi) s =
          LSeries (aRat_chi q chi) s + (s - 1) * deriv (LSeries (aRat_chi q chi)) s := by
        rw [hevR.deriv_eq]
        have h : HasDerivAt (fun w => (w - 1) * LSeries (aRat_chi q chi) w)
            (1 * LSeries (aRat_chi q chi) s + (s - 1) * deriv (LSeries (aRat_chi q chi)) s) s :=
          ((hasDerivAt_id s).sub_const 1).mul hLr_diffAt.hasDerivAt
        simpa using h.deriv
      rw [hderK, hderR, LK_star_eq_mul_LSeries q chi hs, Lrat_star_eq_mul_LSeries q chi hs]
      field_simp [hs1_ne, hLK_ne, hLr_ne]
      ring
    · -- Non-principal case: LK_ext = LSeries and Lrat_ext = LSeries on Re w > 1!
      have hevK : LK_ext q chi =ᶠ[𝓝 s] LSeries (aK_chi q chi) := by
        filter_upwards [hmem1] with w hw using LK_ext_eq_LSeries hchi hw
      have hevR : Lrat_ext q chi =ᶠ[𝓝 s] LSeries (aRat_chi q chi) := by
        filter_upwards [hmem1] with w hw using Lrat_ext_eq_LSeries hchi hw
      rw [hevK.deriv_eq, hevR.deriv_eq, LK_ext_eq_LSeries hchi hs, Lrat_ext_eq_LSeries hchi hs]
  rw [hdiff_L]
  have hK := neg_deriv_LSeries_aK_chi_div chi hs
  have hR := neg_deriv_LSeries_aRat_chi_div chi hs
  have h1 : -(deriv (LSeries (aK_chi q chi)) s / LSeries (aK_chi q chi) s) =
      LSeries (fun n => (cK n : ℂ) * chi (n : ZMod q)) s := by
    rw [← neg_div]; exact hK
  have h2 : deriv (LSeries (aRat_chi q chi)) s / LSeries (aRat_chi q chi) s =
      -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * chi (n : ZMod q)) s := by
    have := congrArg Neg.neg hR
    simpa [neg_div] using this
  rw [h1, h2, ← sub_eq_add_neg]
  have hs1 := LSeriesSummable_cK_chi q chi hs
  have hs2 : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * chi (n : ZMod q)) s := by
    have hv : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    refine Summable.of_norm_bounded hv.norm fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, norm_div, norm_mul]
      have hchi := norm_dirichletChar_le_one chi ((k + 1 : ℕ) : ZMod q)
      have hnum : ‖(ArithmeticFunction.vonMangoldt (k + 1) : ℂ)‖ * ‖chi ((k + 1 : ℕ) : ZMod q)‖ ≤
          ‖(ArithmeticFunction.vonMangoldt (k + 1) : ℂ)‖ := by
        calc _ ≤ ‖(ArithmeticFunction.vonMangoldt (k + 1) : ℂ)‖ * 1 :=
              mul_le_mul_of_nonneg_left hchi (norm_nonneg _)
          _ = _ := mul_one _
      exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
  rw [← LSeries_sub hs1 hs2]
  unfold LSeries
  refine tsum_congr fun n => ?_
  cases n with
  | zero => simp [LSeries.term]
  | succ k =>
    simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.sub_apply, dCoeff, Complex.ofReal_sub, sub_mul]

/-- **Uniform Strip Bound for `D_twist`**:
There exists an absolute constant `C_D > 0` such that for ALL `q ≥ 1`, ALL `chi`, and ALL `s`
with `70 / 100 ≤ s.re ≤ 2`,
`‖D_twist q chi s‖ ≤ C_D * Real.log (2 * (q : ℝ) * (|s.im| + 2))`. -/
theorem exists_norm_D_twist_strip_bound (hERH : ERHHyp) (hArtin : ArtinHyp) :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
      (s : ℂ), (70 / 100 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖D_twist q chi s‖ ≤ C_D * Real.log (2 * (q : ℝ) * (|s.im| + 2)) := by
  obtain ⟨CLK_ext, hCLK_ext_pos, hCLK_ext⟩ := norm_LK_ext_bound
  obtain ⟨CLK_star, hCLK_star_pos, hCLK_star⟩ := norm_LK_star_bound
  obtain ⟨CLr_ext, hCLr_ext_pos, hCLr_ext⟩ := norm_Lrat_ext_bound
  obtain ⟨CLr_star, hCLr_star_pos, hCLr_star⟩ := norm_Lrat_star_bound
  obtain ⟨cLowK, _, hcLowK_pos, _, hcLowK⟩ := norm_LSeries_aK_chi_re_two_bounds
  obtain ⟨cLowR, _, hcLowR_pos, _, hcLowR⟩ := norm_LSeries_aRat_chi_re_two_bounds
  let C0 : ℝ := max 2 (max (max CLK_ext CLK_star) (max CLr_ext CLr_star))
  have hC0_ge2 : 2 ≤ C0 := le_max_left _ _
  let Kbc : ℝ :=
    (200 * (262 * 4 + 263 * (4 + (|Real.log cLowK| + Real.pi) / Real.log 4))) +
    (200 * (262 * 4 + 263 * (4 + (|Real.log cLowR| + Real.pi) / Real.log 4)))
  have hKbc_pos : 0 < Kbc := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h1 : 0 ≤ (|Real.log cLowK| + Real.pi) / Real.log 4 := by positivity
    have h2 : 0 ≤ (|Real.log cLowR| + Real.pi) / Real.log 4 := by positivity
    dsimp [Kbc]; linarith
  let C_D : ℝ := Kbc * (Real.log C0 / Real.log 4 + 3)
  have hC_D_pos : 0 < C_D := by
    have : 0 ≤ Real.log C0 / Real.log 4 := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
    dsimp [C_D]; positivity
  refine ⟨C_D, hC_D_pos, fun q hq chi s hs1 hs2 => ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  let B : ℝ := C0 * (q : ℝ) ^ 3
  have hB_ge2 : 2 ≤ B := by
    have : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ hq1
    dsimp [B]; nlinarith
  -- Upper bounds on FK_hol and Frat_hol on 0.68 ≤ Re w ≤ 4
  have hFK_up : ∀ w : ℂ, (68 / 100 : ℝ) ≤ w.re → w.re ≤ 4 →
      ‖FK_hol q chi w‖ ≤ B * (|w.im| + 2) ^ 2 := by
    intro w hw1 hw2
    have h1 : 1 ≤ |w.im| + 2 := by linarith [abs_nonneg w.im]
    have hle_sq : |w.im| + 2 ≤ (|w.im| + 2) ^ 2 := by nlinarith
    unfold FK_hol
    split_ifs with h
    · have hbd := hCLK_star q chi w hw1 hw2
      have hC : CLK_star ≤ C0 := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hnn : 0 ≤ (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := by positivity
      calc ‖LK_star q chi w‖ ≤ CLK_star * (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := hbd
        _ ≤ C0 * (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := by nlinarith
    · have hbd := hCLK_ext q chi h w hw1 hw2
      have hC : CLK_ext ≤ C0 := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      calc ‖LK_ext q chi w‖ ≤ CLK_ext * (q : ℝ) ^ 3 * (|w.im| + 2) := hbd
        _ ≤ C0 * (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := by
            nlinarith [mul_nonneg (by positivity : 0 ≤ CLK_ext) (by positivity : 0 ≤ (q : ℝ) ^ 3),
              mul_nonneg (by positivity : 0 ≤ (q : ℝ) ^ 3) (by positivity : 0 ≤ (|w.im| + 2) ^ 2)]
  have hFr_up : ∀ w : ℂ, (68 / 100 : ℝ) ≤ w.re → w.re ≤ 4 →
      ‖Frat_hol q chi w‖ ≤ B * (|w.im| + 2) ^ 2 := by
    intro w hw1 hw2
    have h1 : 1 ≤ |w.im| + 2 := by linarith [abs_nonneg w.im]
    have hle_sq : |w.im| + 2 ≤ (|w.im| + 2) ^ 2 := by nlinarith
    have hq_le : (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith [sq_nonneg ((q : ℝ) - 1)]
    unfold Frat_hol
    split_ifs with h
    · have hbd := hCLr_star q chi w hw1 hw2
      have hC : CLr_star ≤ C0 := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc ‖Lrat_star q chi w‖ ≤ CLr_star * (q : ℝ) * (|w.im| + 2) ^ 2 := hbd
        _ ≤ C0 * (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := by
            have : CLr_star * (q : ℝ) ≤ C0 * (q : ℝ) ^ 3 := by nlinarith
            exact mul_le_mul_of_nonneg_right this (by positivity)
    · have hbd := hCLr_ext q chi h w hw1 hw2
      have hC : CLr_ext ≤ C0 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc ‖Lrat_ext q chi w‖ ≤ CLr_ext * (q : ℝ) * (|w.im| + 2) := hbd
        _ ≤ C0 * (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := by
            have : CLr_ext * (q : ℝ) ≤ C0 * (q : ℝ) ^ 3 := by nlinarith
            exact mul_le_mul this hle_sq (by positivity) (by positivity)
  -- Lower bounds at Re = 2
  have hnorm_1_it : ∀ t : ℝ, 1 ≤ ‖(2 + (t : ℂ) * Complex.I) - 1‖ := fun t => by
    have h1 : (1 : ℝ) ≤ |((2 + (t : ℂ) * Complex.I) - 1).re| := by simp; norm_num
    exact h1.trans (Complex.abs_re_le_norm _)
  have hFK_low : ∀ t : ℝ, cLowK ≤ ‖FK_hol q chi (2 + (t : ℂ) * Complex.I)‖ := fun t => by
    unfold FK_hol
    split_ifs with h
    · rw [LK_star_eq_mul_LSeries q chi (by simp : (1 : ℝ) < (2 + (t : ℂ) * Complex.I).re), norm_mul]
      calc cLowK = 1 * cLowK := (one_mul _).symm
        _ ≤ ‖(2 + (t : ℂ) * Complex.I) - 1‖ * ‖LSeries (aK_chi q chi) (2 + (t : ℂ) * Complex.I)‖ :=
            mul_le_mul (hnorm_1_it t) (hcLowK q chi t).1 hcLowK_pos.le (norm_nonneg _)
    · rw [LK_ext_eq_LSeries h (by simp : (1 : ℝ) < (2 + (t : ℂ) * Complex.I).re)]
      exact (hcLowK q chi t).1
  have hFr_low : ∀ t : ℝ, cLowR ≤ ‖Frat_hol q chi (2 + (t : ℂ) * Complex.I)‖ := fun t => by
    unfold Frat_hol
    split_ifs with h
    · rw [Lrat_star_eq_mul_LSeries q chi (by simp : (1 : ℝ) < (2 + (t : ℂ) * Complex.I).re), norm_mul]
      calc cLowR = 1 * cLowR := (one_mul _).symm
        _ ≤ ‖(2 + (t : ℂ) * Complex.I) - 1‖ * ‖LSeries (aRat_chi q chi) (2 + (t : ℂ) * Complex.I)‖ :=
            mul_le_mul (hnorm_1_it t) (hcLowR q chi t).1 hcLowR_pos.le (norm_nonneg _)
    · rw [Lrat_ext_eq_LSeries h (by simp : (1 : ℝ) < (2 + (t : ℂ) * Complex.I).re)]
      exact (hcLowR q chi t).1
  -- Apply Borel–Carathéodory to FK_hol and Frat_hol
  have hbK := norm_logDeriv_bound_on_strip hB_ge2 hcLowK_pos (differentiableOn_FK_hol q chi)
    (fun w hw => FK_hol_ne_zero q chi hERH hArtin hw) hFK_up hFK_low hs1 hs2
  have hbR := norm_logDeriv_bound_on_strip hB_ge2 hcLowR_pos (differentiableOn_Frat_hol q chi)
    (fun w hw => Frat_hol_ne_zero q chi hERH hArtin hw) hFr_up hFr_low hs1 hs2
  -- Relate log (B * (|s.im| + 2)) to log (2 * q * (|s.im| + 2))
  have hlog_cmp : Real.log (B * (|s.im| + 2)) ≤
      (Real.log C0 / Real.log 4 + 3) * Real.log (2 * (q : ℝ) * (|s.im| + 2)) := by
    have h4_le : 4 ≤ 2 * (q : ℝ) * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
    have hlog4_le : Real.log 4 ≤ Real.log (2 * (q : ℝ) * (|s.im| + 2)) :=
      Real.log_le_log (by norm_num) h4_le
    have hlogC0_le : Real.log C0 ≤ (Real.log C0 / Real.log 4) * Real.log (2 * (q : ℝ) * (|s.im| + 2)) := by
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog4_pos]
      exact mul_le_mul_of_nonneg_left hlog4_le (Real.log_nonneg (by linarith))
    have hprod_le : (q : ℝ) ^ 3 * (|s.im| + 2) ≤ (2 * (q : ℝ) * (|s.im| + 2)) ^ 3 := by
      have ht : 1 ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
      have ht3 : |s.im| + 2 ≤ (|s.im| + 2) ^ 3 := by nlinarith [sq_nonneg (|s.im| + 2)]
      have hq3 : 0 ≤ (q : ℝ) ^ 3 := by positivity
      have : (q : ℝ) ^ 3 * (|s.im| + 2) ≤ 8 * (q : ℝ) ^ 3 * (|s.im| + 2) ^ 3 := by nlinarith
      linarith [show (2 * (q : ℝ) * (|s.im| + 2)) ^ 3 = 8 * (q : ℝ) ^ 3 * (|s.im| + 2) ^ 3 by ring]
    have hlog_p : Real.log ((q : ℝ) ^ 3 * (|s.im| + 2)) ≤ 3 * Real.log (2 * (q : ℝ) * (|s.im| + 2)) := by
      have h := Real.log_le_log (by positivity) hprod_le
      rwa [Real.log_pow] at h
    have hsplit : Real.log (B * (|s.im| + 2)) = Real.log C0 + Real.log ((q : ℝ) ^ 3 * (|s.im| + 2)) := by
      dsimp [B]
      rw [mul_assoc, Real.log_mul (by linarith) (by positivity)]
    linarith
  calc ‖D_twist q chi s‖
      ≤ ‖-(deriv (FK_hol q chi) s / FK_hol q chi s)‖ + ‖deriv (Frat_hol q chi) s / Frat_hol q chi s‖ :=
        norm_add_le _ _
    _ = ‖deriv (FK_hol q chi) s / FK_hol q chi s‖ + ‖deriv (Frat_hol q chi) s / Frat_hol q chi s‖ := by
        rw [norm_neg]
    _ ≤ Kbc * Real.log (B * (|s.im| + 2)) := by dsimp [Kbc]; linarith
    _ ≤ Kbc * ((Real.log C0 / Real.log 4 + 3) * Real.log (2 * (q : ℝ) * (|s.im| + 2))) :=
        mul_le_mul_of_nonneg_left hlog_cmp hKbc_pos.le
    _ = C_D * Real.log (2 * (q : ℝ) * (|s.im| + 2)) := by dsimp [C_D]; ring

/-! ### Part 3: Effective Truncated Perron Integral -/

/-- Truncated vertical Perron integral `(1 / (2 π)) ∫_{-T}^T y^{σ + i t} / (σ + i t) dt`. -/
def perronIntegral (y σ T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T, ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I)

/-- Elementary arctan integral: `∫_{-T}^T 1 / (σ + i t) dt = 2 * arctan (T / σ)` for `σ > 0`. -/
theorem integral_inv_sigma_add_I_mul (σ T : ℝ) (hσ : 0 < σ) :
    (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹) = ((2 * Real.arctan (T / σ) : ℝ) : ℂ) := by
  have hd_ne : ∀ t : ℝ, (σ ^ 2 + t ^ 2 : ℝ) ≠ 0 := fun t =>
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (sq_nonneg t))
  have hsplit : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹ =
      ((σ / (σ ^ 2 + t ^ 2) : ℝ) : ℂ) + Complex.I * (((-t / (σ ^ 2 + t ^ 2) : ℝ) : ℂ)) := fun t => by
    have hd : (σ ^ 2 + t ^ 2 : ℝ) ≠ 0 := hd_ne t
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_pow]
    have hdC : (σ : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd
    field_simp [hdC]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hsplit]
  have hc1 : Continuous (fun t : ℝ => ((σ / (σ ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    have : Continuous (fun t : ℝ => σ / (σ ^ 2 + t ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_pow 2)) hd_ne
    exact Complex.continuous_ofReal.comp this
  have hc2 : Continuous (fun t : ℝ => Complex.I * (((-t / (σ ^ 2 + t ^ 2) : ℝ) : ℂ))) := by
    have : Continuous (fun t : ℝ => -t / (σ ^ 2 + t ^ 2)) :=
      continuous_neg.div (continuous_const.add (continuous_pow 2)) hd_ne
    exact continuous_const.mul (Complex.continuous_ofReal.comp this)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hodd : (∫ t in (-T)..T, Complex.I * (((-t / (σ ^ 2 + t ^ 2) : ℝ) : ℂ))) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have hre : (∫ t in (-T)..T, ((-t / (σ ^ 2 + t ^ 2) : ℝ) : ℂ)) =
        (((∫ t in (-T)..T, -t / (σ ^ 2 + t ^ 2)) : ℝ) : ℂ) := intervalIntegral.integral_ofReal
    rw [hre]
    have h0 : (∫ t in (-T)..T, -t / (σ ^ 2 + t ^ 2)) = 0 := by
      have hsym := intervalIntegral.integral_comp_neg (f := fun t : ℝ => -t / (σ ^ 2 + t ^ 2)) (a := -T) (b := T)
      have hneg : (fun t : ℝ => -(-t) / (σ ^ 2 + (-t) ^ 2)) = fun t : ℝ => -(-t / (σ ^ 2 + t ^ 2)) := by
        ext t; ring
      rw [neg_neg, hneg, intervalIntegral.integral_neg] at hsym
      linarith
    rw [h0, Complex.ofReal_zero, mul_zero]
  rw [hodd, add_zero, intervalIntegral.integral_ofReal]
  congr 1
  -- FTC for arctan(t / σ)
  have hder : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Real.arctan (u / σ)) (σ / (σ ^ 2 + t ^ 2)) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => Real.arctan (u / σ)) (1 / (1 + (t / σ) ^ 2) * (1 / σ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (t / σ)).comp t ((hasDerivAt_id t).div_const σ)
    have heq : 1 / (1 + (t / σ) ^ 2) * (1 / σ) = σ / (σ ^ 2 + t ^ 2) := by
      have hσ0 : σ ≠ 0 := hσ.ne'
      have hd : σ ^ 2 + t ^ 2 ≠ 0 := hd_ne t
      have hden1 : 1 + (t / σ) ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
      field_simp [hσ0, hd, hden1]
    rwa [heq] at h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hder t)
    ((continuous_const.div (continuous_const.add (continuous_pow 2)) hd_ne).intervalIntegrable (-T) T)
  rw [hftc, neg_div, Real.arctan_neg]
  ring

/-- Elementary arctan integral: `∫_{-U}^σ (2 * T) / (x^2 + T^2) dx = 2 * (arctan(σ / T) + arctan(U / T))`. -/
theorem integral_two_T_div_sq_add_sq (σ U T : ℝ) (hT : 0 < T) :
    (∫ x in (-U)..σ, (2 * T) / (x ^ 2 + T ^ 2)) = 2 * (Real.arctan (σ / T) + Real.arctan (U / T)) := by
  have hd_ne : ∀ x : ℝ, (x ^ 2 + T ^ 2 : ℝ) ≠ 0 := fun x =>
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hT))
  have hder : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 2 * Real.arctan (u / T)) ((2 * T) / (x ^ 2 + T ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => 2 * Real.arctan (u / T)) (2 * (1 / (1 + (x / T) ^ 2) * (1 / T))) x := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_arctan (x / T)).comp x ((hasDerivAt_id x).div_const T)).const_mul 2
    have heq : 2 * (1 / (1 + (x / T) ^ 2) * (1 / T)) = (2 * T) / (x ^ 2 + T ^ 2) := by
      have hT0 : T ≠ 0 := hT.ne'
      have hd : x ^ 2 + T ^ 2 ≠ 0 := hd_ne x
      have hden1 : 1 + (x / T) ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
      field_simp [hT0, hd, hden1]
      ring
    rwa [heq] at h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hder x)
    ((continuous_const.div ((continuous_pow 2).add continuous_const) hd_ne).intervalIntegrable (-U) σ)
  rw [hftc, neg_div, Real.arctan_neg]
  ring

/-- Effective truncated Perron bound for `0 < y < 1`:
`‖perronIntegral y σ T‖ ≤ y ^ σ / (Real.pi * T * |Real.log y|)`. -/
theorem norm_perronIntegral_lt_one {y σ T : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hσ : 0 < σ) (hT : 0 < T) :
    ‖perronIntegral y σ T‖ ≤ y ^ σ / (Real.pi * T * |Real.log y|) := by
  have hlog_neg : Real.log y < 0 := Real.log_neg hy0 hy1
  have habs_log : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
  -- For any U > σ, shift vertical line from σ to U using rectangle [σ, U] × [-T, T]
  let f : ℂ → ℂ := fun s => ((y : ℂ) ^ s) / s
  have hf_diff : ∀ U : ℝ, σ ≤ U →
      DifferentiableOn ℂ f (Set.uIcc σ U ×ℂ Set.uIcc (-T) T) := by
    intro U hU s hs
    have hs_re : σ ≤ s.re := by
      have := hs.1
      rw [Set.uIcc_of_le hU] at this; exact this.1
    have hs_ne0 : s ≠ 0 := by intro h0; rw [h0] at hs_re; simp at hs_re; linarith
    have hyC_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    exact (((hasDerivAt_id s).const_cpow (Or.inl hyC_ne)).differentiableAt.div
      differentiableAt_id hs_ne0).differentiableWithinAt
  have hbound_U : ∀ U : ℝ, σ + 1 ≤ U →
      ‖perronIntegral y σ T‖ ≤ y ^ σ / (Real.pi * T * |Real.log y|) + (T / (Real.pi * U)) * y ^ U := by
    intro U hU
    have hσU : σ ≤ U := by linarith
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((U : ℂ) + (T : ℂ) * Complex.I) (by
        have hz : ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).re = σ := by simp
        have hw : ((U : ℂ) + (T : ℂ) * Complex.I).re = U := by simp
        have hzi : ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im = -T := by simp
        have hwi : ((U : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
        rw [hz, hw, hzi, hwi]
        exact hf_diff U hσU)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, smul_eq_mul] at hrect
    -- Express ∫_{-T}^T f(σ + it) dt from hrect
    have hI_eq : Complex.I * (∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ x in σ..U, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ..U, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-T)..T, f ((U : ℂ) + (t : ℂ) * Complex.I)) := by
      linear_combination -hrect
    -- Bound horizontal integrals at ±T
    have hhoriz : ∀ sgn : ℝ, |sgn| = T →
        ‖∫ x in σ..U, f ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤ y ^ σ / (T * (-Real.log y)) := by
      intro sgn hsgn
      have hbd : ∀ x ∈ Set.Ioc σ U, ‖f ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤ (1 / T) * y ^ x := by
        intro x _
        dsimp [f]
        rw [norm_div, norm_ofReal_cpow_of_pos hy0]
        have hre : ((x : ℂ) + (sgn : ℂ) * Complex.I).re = x := by simp
        have hden : T ≤ ‖(x : ℂ) + (sgn : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * Complex.I)
          simpa [hsgn] using this
        rw [hre, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le x) hT hden
      have hint_rpow : IntervalIntegrable (fun x : ℝ => (1 / T) * y ^ x) volume σ U :=
        (continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne')).intervalIntegrable _ _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le hσU (ae_of_all _ hbd) hint_rpow
      -- Compute ∫_σ^U y^x dx = (y^U - y^σ) / log y ≤ y^σ / (-log y)
      have hftc : (∫ x in σ..U, y ^ x) = (y ^ U - y ^ σ) / Real.log y := by
        have hder : ∀ x : ℝ, HasDerivAt (fun u : ℝ => y ^ u / Real.log y) (y ^ x) x := fun x => by
          have h2 : HasDerivAt (fun u : ℝ => y ^ u) (y ^ x * Real.log y) x :=
            (Real.hasStrictDerivAt_const_rpow hy0 x).hasDerivAt
          convert h2.div_const (Real.log y) using 1
          rw [mul_div_cancel_right₀ _ hlog_neg.ne]
        rw [sub_div]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
          ((continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne').intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul, hftc] at h1
      have hyU_nn : 0 ≤ y ^ U := Real.rpow_nonneg hy0.le U
      have hle : (y ^ U - y ^ σ) / Real.log y ≤ y ^ σ / (-Real.log y) := by
        rw [show (y ^ U - y ^ σ) / Real.log y = (y ^ σ - y ^ U) / (-Real.log y) by
          field_simp [hlog_neg.ne]; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      calc ‖∫ x in σ..U, f ((x : ℂ) + (sgn : ℂ) * Complex.I)‖
          ≤ (1 / T) * ((y ^ U - y ^ σ) / Real.log y) := h1
        _ ≤ (1 / T) * (y ^ σ / (-Real.log y)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = y ^ σ / (T * (-Real.log y)) := by ring
    -- Bound vertical integral at U
    have hvert_U : ‖∫ t in (-T)..T, f ((U : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (2 * T / U) * y ^ U := by
      have hU_pos : 0 < U := by linarith
      have hbd : ∀ t ∈ Set.uIoc (-T) T, ‖f ((U : ℂ) + (t : ℂ) * Complex.I)‖ ≤ y ^ U / U := by
        intro t _
        dsimp [f]
        rw [norm_div, norm_ofReal_cpow_of_pos hy0]
        have hre : ((U : ℂ) + (t : ℂ) * Complex.I).re = U := by simp
        have hden : U ≤ ‖(U : ℂ) + (t : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((U : ℂ) + (t : ℂ) * Complex.I)
          simpa [abs_of_pos hU_pos] using this
        rw [hre]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le U) hU_pos hden
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (by
        intro t ht; exact hbd t ht)
      rw [sub_neg_eq_add, abs_of_pos (by linarith)] at h1
      calc _ ≤ y ^ U / U * (T + T) := h1
        _ = (2 * T / U) * y ^ U := by ring
    -- Combine bounds via hI_eq
    have hnorm_I : ‖∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * (y ^ σ / (T * (-Real.log y))) + (2 * T / U) * y ^ U := by
      have h1 : ‖Complex.I * (∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I))‖ =
          ‖∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by rw [norm_mul, norm_I, one_mul]
      rw [← h1, hI_eq]
      calc ‖(∫ x in σ..U, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
              (∫ x in σ..U, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
              Complex.I * (∫ t in (-T)..T, f ((U : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ ‖(∫ x in σ..U, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
              (∫ x in σ..U, f ((x : ℂ) + (T : ℂ) * Complex.I))‖ +
            ‖Complex.I * (∫ t in (-T)..T, f ((U : ℂ) + (t : ℂ) * Complex.I))‖ := norm_add_le _ _
        _ ≤ (‖∫ x in σ..U, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ +
              ‖∫ x in σ..U, f ((x : ℂ) + (T : ℂ) * Complex.I)‖) +
            ‖∫ t in (-T)..T, f ((U : ℂ) + (t : ℂ) * Complex.I)‖ := by
              rw [norm_mul, norm_I, one_mul]
              exact add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (y ^ σ / (T * (-Real.log y)) + y ^ σ / (T * (-Real.log y))) + (2 * T / U) * y ^ U := by
            exact add_le_add (add_le_add (hhoriz (-T) (by rw [abs_neg, abs_of_pos hT]))
              (hhoriz T (abs_of_pos hT))) hvert_U
        _ = _ := by ring
    unfold perronIntegral
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * (y ^ σ / (T * (-Real.log y))) + (2 * T / U) * y ^ U) :=
          mul_le_mul_of_nonneg_left hnorm_I (by positivity)
      _ = y ^ σ / (Real.pi * T * |Real.log y|) + (T / (Real.pi * U)) * y ^ U := by
          rw [habs_log]; field_simp [Real.pi_ne_zero, hT.ne', hlog_neg.ne]
  -- Take U → +∞: (T / (π * U)) * y^U → 0 since 0 < y < 1!
  have htend : Filter.Tendsto (fun U : ℝ => y ^ σ / (Real.pi * T * |Real.log y|) + (T / (Real.pi * U)) * y ^ U)
      Filter.atTop (nhds (y ^ σ / (Real.pi * T * |Real.log y|) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have hinv : Filter.Tendsto (fun U : ℝ => T / (Real.pi * U)) Filter.atTop (nhds 0) := by
      have : (fun U : ℝ => T / (Real.pi * U)) = fun U => (T / Real.pi) * U⁻¹ := by ext U; ring
      rw [this]
      simpa using tendsto_inv_atTop_zero.const_mul (T / Real.pi)
    have hy_tend : Filter.Tendsto (fun U : ℝ => y ^ U) Filter.atTop (nhds 0) := by
      have : (fun U : ℝ => y ^ U) = fun U => Real.exp (Real.log y * U) := by
        ext U; rw [Real.rpow_def_of_pos hy0]
      rw [this]
      exact Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hlog_neg Filter.tendsto_id)
    simpa using hinv.mul hy_tend
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨σ + 1, hbound_U⟩)

/-- Effective truncated Perron bound for `1 < y`:
`‖perronIntegral y σ T - 1‖ ≤ y ^ σ / (Real.pi * T * Real.log y)`. -/
theorem norm_perronIntegral_gt_one {y σ T : ℝ} (hy1 : 1 < y) (hσ : 0 < σ) (hT : 0 < T) :
    ‖perronIntegral y σ T - 1‖ ≤ y ^ σ / (Real.pi * T * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hlog_pos : 0 < Real.log y := Real.log_pos hy1
  -- Define entire function h(s) = (y^s - 1) / s (with h(0) = log y)
  let h : ℂ → ℂ := fun s => if s = 0 then (Real.log y : ℂ) else ((y : ℂ) ^ s - 1) / s
  have hh_diff : Differentiable ℂ h := by
    intro s
    by_cases hs : s = 0
    · subst hs
      -- Differentiable at 0 via Complex.differentiableOn_dslope!
      have hφ : Differentiable ℂ (fun w : ℂ => (y : ℂ) ^ w) := fun w =>
        ((hasDerivAt_id w).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))).differentiableAt
      have hφ_der0 : deriv (fun w : ℂ => (y : ℂ) ^ w) 0 = (Real.log y : ℂ) := by
        have hd : HasDerivAt (fun w : ℂ => (y : ℂ) ^ w) ((y : ℂ) ^ (0 : ℂ) * Complex.log (y : ℂ) * 1) 0 :=
          (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))
        rw [hd.deriv]; simp [Complex.ofReal_log hy0.le]
      have hdsl : DifferentiableOn ℂ (dslope (fun w : ℂ => (y : ℂ) ^ w) 0) Set.univ :=
        (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ 0))).mpr hφ.differentiableOn
      have hEq : h = dslope (fun w : ℂ => (y : ℂ) ^ w) 0 := by
        ext w
        by_cases hw : w = 0
        · subst hw; simp [h, dslope_same, hφ_der0]
        · simp [h, hw, dslope_of_ne, slope_def_field]
      rw [hEq]
      exact (hdsl.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ 0)))
    · have hev : h =ᶠ[𝓝 s] fun w => ((y : ℂ) ^ w - 1) / w := by
        filter_upwards [isOpen_ne.mem_nhds hs] with w hw
        simp [h, hw]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact (((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))).differentiableAt.sub
        (differentiableAt_const 1)).div differentiableAt_id hs
  -- For any U ≥ 1, apply Cauchy's theorem to h on [-U, σ] × [-T, T]
  have hbound_U : ∀ U : ℝ, 1 ≤ U →
      ‖perronIntegral y σ T - 1‖ ≤
        y ^ σ / (Real.pi * T * Real.log y) +
        (2 * T / (Real.pi * U)) + |Real.arctan (U / T) - Real.pi / 2| / Real.pi := by
    intro U hU
    have hU_pos : 0 < U := by linarith
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
      (((-U : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((σ : ℂ) + (T : ℂ) * Complex.I) hh_diff.differentiableOn
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, smul_eq_mul] at hrect
    -- Express ∫_{-T}^T h(σ + it) dt from hrect
    have hI_h : Complex.I * (∫ t in (-T)..T, h ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        Complex.I * (∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ x in (-U)..σ, h ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in (-U)..σ, h ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
      linear_combination hrect
    -- Note on Re = σ: y^s / s = h(s) + 1/s
    have hsplit_σ : (∫ t in (-T)..T, ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t in (-T)..T, h ((σ : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹) := by
      have hpw : ∀ t : ℝ, ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I) =
          h ((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹ := fun t => by
        have hne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
        simp only [h, hne, ↓reduceIte]
        field_simp [hne]; ring
      simp_rw [hpw]
      have hc1 : Continuous (fun t : ℝ => h ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
        hh_diff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      have hc2 : Continuous (fun t : ℝ => ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ fun t => by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
      exact intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
    -- Split h(x + iT) - h(x - iT) into (y^{x+iT}/(x+iT) - y^{x-iT}/(x-iT)) + (2 i T)/(x^2 + T^2)
    have hhoriz_diff : (∫ x in (-U)..σ, h ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in (-U)..σ, h ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) =
        (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (((2 * (Real.arctan (σ / T) + Real.arctan (U / T)) : ℝ) : ℂ)) := by
      have hcont_h : ∀ sgn : ℝ, Continuous (fun x : ℝ => h ((x : ℂ) + (sgn : ℂ) * Complex.I)) := fun sgn =>
        hh_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
      have hcont_y : ∀ sgn : ℝ, sgn ≠ 0 →
          Continuous (fun x : ℝ => ((y : ℂ) ^ ((x : ℂ) + (sgn : ℂ) * Complex.I)) / ((x : ℂ) + (sgn : ℂ) * Complex.I)) := fun sgn hsgn => by
        have hnum : Continuous (fun x : ℝ => (y : ℂ) ^ ((x : ℂ) + (sgn : ℂ) * Complex.I)) :=
          (Differentiable.continuous (fun w => ((hasDerivAt_id w).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))).differentiableAt)).comp
            (Complex.continuous_ofReal.add continuous_const)
        have hden : Continuous (fun x : ℝ => (x : ℂ) + (sgn : ℂ) * Complex.I) :=
          Complex.continuous_ofReal.add continuous_const
        exact hnum.div hden fun x h0 => by have := congrArg Complex.im h0; simp at this; exact hsgn this
      have hcont_2T : Continuous (fun x : ℝ => Complex.I * (((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ))) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.div ((continuous_pow 2).add continuous_const)
            (fun x => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hT)))))
      rw [← intervalIntegral.integral_sub ((hcont_h T).intervalIntegrable _ _) ((hcont_h (-T)).intervalIntegrable _ _)]
      have hpw : ∀ x : ℝ, h ((x : ℂ) + (T : ℂ) * Complex.I) - h ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) =
          (((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I) -
           ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) +
          Complex.I * (((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ)) := fun x => by
        have hne1 : (x : ℂ) + (T : ℂ) * Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        have hne2 : (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        have hd : (x ^ 2 + T ^ 2 : ℝ) ≠ 0 :=
          ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hT))
        simp only [h, hne1, hne2, ↓reduceIte]
        have hinv_diff : -((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ + ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹ =
            Complex.I * (((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ)) := by
          rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add,
            Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
          have hdC : (x : ℂ) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd
          have hne2' : (x : ℂ) - (T : ℂ) * Complex.I ≠ 0 := by
            simpa [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using hne2
          field_simp [hne1, hne2', hdC]
          ring_nf
          rw [Complex.I_pow_three]
          ring
        linear_combination hinv_diff
      simp_rw [hpw]
      rw [intervalIntegral.integral_add
        (((hcont_y T hT.ne').intervalIntegrable _ _).sub ((hcont_y (-T) (by linarith)).intervalIntegrable _ _))
        (hcont_2T.intervalIntegrable _ _),
        intervalIntegral.integral_sub ((hcont_y T hT.ne').intervalIntegrable _ _)
          ((hcont_y (-T) (by linarith)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_two_T_div_sq_add_sq σ U T hT]
    -- Combine into exact formula for perronIntegral y σ T - 1!
    have harctan_sum : Real.arctan (T / σ) + Real.arctan (σ / T) = Real.pi / 2 := by
      have h := Real.arctan_inv_of_pos (div_pos hT hσ)
      rw [inv_div] at h; linarith
    have hdiff_exact : perronIntegral y σ T - 1 =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I)⁻¹ *
          ((∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
           (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))) +
        (((Real.arctan (U / T) - Real.pi / 2) / Real.pi : ℝ) : ℂ) := by
      unfold perronIntegral
      rw [hsplit_σ, integral_inv_sigma_add_I_mul σ T hσ]
      have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h1 : Complex.I * (∫ t in (-T)..T, h ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          Complex.I * (∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
          ((∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
           (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))) +
          Complex.I * (((2 * (Real.arctan (σ / T) + Real.arctan (U / T)) : ℝ) : ℂ)) := by
        linear_combination hI_h + hhoriz_diff
      have hdiv : (∫ t in (-T)..T, h ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          (∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
          Complex.I⁻¹ *
            ((∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
             (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))) +
          (((2 * (Real.arctan (σ / T) + Real.arctan (U / T)) : ℝ) : ℂ)) := by
        apply mul_left_cancel₀ hI0
        rw [h1]
        field_simp [hI0]
      rw [hdiv]
      set A : ℂ := ∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      set B : ℂ := (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_ofNat]
      have harcC : (Real.arctan (T / σ) : ℂ) + (Real.arctan (σ / T) : ℂ) = (Real.pi : ℂ) / 2 := by
        exact_mod_cast harctan_sum
      field_simp [hI0, hpi0]
      linear_combination 2 * Complex.I * harcC
    -- Bound the 3 terms in hdiff_exact!
    -- Term 1: left vertical at -U (‖h(-U + it)‖ ≤ 2 / U since y^{-U} ≤ 1!)
    have ht1 : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        2 * T / (Real.pi * U) := by
      have hbd : ∀ t ∈ Set.uIoc (-T) T, ‖h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 / U := by
        intro t _
        have hne : ((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
        simp only [h, hne, ↓reduceIte, norm_div]
        have hyU_le1 : ‖(y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 := by
          rw [norm_ofReal_cpow_of_pos hy0]
          have hre : (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = -U := by simp
          rw [hre]
          exact Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
        have hnum : ‖(y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖ ≤ 2 := by
          calc _ ≤ ‖(y : ℂ) ^ (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_one]; linarith
            _ = 2 := by norm_num
        have hden : U ≤ ‖((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          simpa [abs_of_pos hU_pos] using this
        exact div_le_div₀ (by norm_num) hnum hU_pos hden
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_neg_eq_add, abs_of_pos (by linarith)] at hint
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, h (((-U : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (2 * Real.pi)⁻¹ * (2 / U * (T + T)) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = 2 * T / (Real.pi * U) := by field_simp [Real.pi_ne_zero, hU_pos.ne']; ring
    -- Term 2: horizontal integrals of y^s / s on [-U, σ] ± iT
    have hhoriz_y : ∀ sgn : ℝ, |sgn| = T →
        ‖∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (sgn : ℂ) * Complex.I)) / ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤
          y ^ σ / (T * Real.log y) := by
      intro sgn hsgn
      have hUσ : -U ≤ σ := by linarith
      have hbd : ∀ x ∈ Set.Ioc (-U) σ,
          ‖((y : ℂ) ^ ((x : ℂ) + (sgn : ℂ) * Complex.I)) / ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤ (1 / T) * y ^ x := by
        intro x _
        rw [norm_div, norm_ofReal_cpow_of_pos hy0]
        have hre : ((x : ℂ) + (sgn : ℂ) * Complex.I).re = x := by simp
        have hden : T ≤ ‖(x : ℂ) + (sgn : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * Complex.I)
          simpa [hsgn] using this
        rw [hre, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le x) hT hden
      have hint_rpow : IntervalIntegrable (fun x : ℝ => (1 / T) * y ^ x) volume (-U) σ :=
        (continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne')).intervalIntegrable _ _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le hUσ (ae_of_all _ hbd) hint_rpow
      have hftc : (∫ x in (-U)..σ, y ^ x) = (y ^ σ - y ^ (-U)) / Real.log y := by
        have hder : ∀ x : ℝ, HasDerivAt (fun u : ℝ => y ^ u / Real.log y) (y ^ x) x := fun x => by
          have h2 : HasDerivAt (fun u : ℝ => y ^ u) (y ^ x * Real.log y) x :=
            (Real.hasStrictDerivAt_const_rpow hy0 x).hasDerivAt
          convert h2.div_const (Real.log y) using 1
          rw [mul_div_cancel_right₀ _ hlog_pos.ne']
        rw [sub_div]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
          ((continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne').intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul, hftc] at h1
      have hle : (y ^ σ - y ^ (-U)) / Real.log y ≤ y ^ σ / Real.log y :=
        div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hy0.le (-U)]) hlog_pos.le
      calc _ ≤ (1 / T) * ((y ^ σ - y ^ (-U)) / Real.log y) := h1
        _ ≤ (1 / T) * (y ^ σ / Real.log y) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = y ^ σ / (T * Real.log y) := by ring
    have ht2 : ‖(((2 * Real.pi : ℝ) : ℂ) * Complex.I)⁻¹ *
          ((∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) -
           (∫ x in (-U)..σ, ((y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))‖ ≤
        y ^ σ / (Real.pi * T * Real.log y) := by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_I, mul_one]
      have hsub := (norm_sub_le _ _).trans (add_le_add (hhoriz_y T (abs_of_pos hT))
        (hhoriz_y (-T) (by rw [abs_neg, abs_of_pos hT])))
      calc (2 * Real.pi)⁻¹ * _
          ≤ (2 * Real.pi)⁻¹ * (y ^ σ / (T * Real.log y) + y ^ σ / (T * Real.log y)) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = y ^ σ / (Real.pi * T * Real.log y) := by field_simp [Real.pi_ne_zero, hT.ne', hlog_pos.ne']; ring
    -- Term 3: arctan(U/T) - π/2
    have ht3 : ‖(((Real.arctan (U / T) - Real.pi / 2) / Real.pi : ℝ) : ℂ)‖ =
        |Real.arctan (U / T) - Real.pi / 2| / Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
    rw [hdiff_exact]
    calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (2 * T / (Real.pi * U) + y ^ σ / (Real.pi * T * Real.log y)) +
          |Real.arctan (U / T) - Real.pi / 2| / Real.pi := by
            rw [ht3]; linarith
      _ = _ := by ring
  -- Take U → +∞
  have htend : Filter.Tendsto (fun U : ℝ =>
      y ^ σ / (Real.pi * T * Real.log y) + (2 * T / (Real.pi * U)) +
        |Real.arctan (U / T) - Real.pi / 2| / Real.pi)
      Filter.atTop (nhds (y ^ σ / (Real.pi * T * Real.log y) + 0 + 0)) := by
    refine (tendsto_const_nhds.add ?_).add ?_
    · have : (fun U : ℝ => 2 * T / (Real.pi * U)) = fun U => (2 * T / Real.pi) * U⁻¹ := by ext U; ring
      rw [this]
      simpa using tendsto_inv_atTop_zero.const_mul (2 * T / Real.pi)
    · have harc : Filter.Tendsto (fun U : ℝ => Real.arctan (U / T)) Filter.atTop (nhds (Real.pi / 2)) :=
        (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp
          (Filter.Tendsto.atTop_div_const hT Filter.tendsto_id)
      have hsub := harc.sub (tendsto_const_nhds (x := Real.pi / 2))
      rw [sub_self] at hsub
      simpa using (hsub.abs.div_const Real.pi)
  rw [add_zero, add_zero] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hbound_U⟩)

/-! ### Part 4: Perron Tail Sum Bound & Contour Shift to `Re s = 7 / 10` -/

set_option maxHeartbeats 800000 in
/-- **Main Analytic Bound**:
Under `ERHHyp` and `ArtinHyp`, there exists an absolute constant `C > 0` such that for all
`q ≥ 1`, `chi : DirichletCharacter ℂ q`, and `X : ℕ` with `2 ≤ X` and `(q : ℝ) ≤ (Real.log X) ^ 8`,
`‖∑ n ∈ Finset.Icc 1 X, (((cK n - Λ n : ℝ) : ℂ)) * chi n‖ ≤ C * X ^ (3 / 4) * (Real.log (2 * q * X)) ^ 3`. -/
theorem exists_cK_sub_vonMangoldt_twist_bound (hERH : ERHHyp) (hArtin : ArtinHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (X : ℕ),
      2 ≤ X → (q : ℝ) ≤ (Real.log X) ^ 8 →
      ‖∑ n ∈ Finset.Icc 1 X, dCoeff q chi n‖ ≤
        C * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
  obtain ⟨C_D, hC_D_pos, hD_bd⟩ := exists_norm_D_twist_strip_bound hERH hArtin
  -- Let's choose explicit universal constant C from C_D and absolute constants!
  -- First, prove the Perron tail sum + contour shift for any X ≥ 2, q ≤ (log X)^8:
  have hS2 : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(2 : ℝ)))) :=
    summable_rpow_neg_succ (by norm_num)
  have hS32 : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    summable_rpow_neg_succ (by norm_num)
  let Z2 : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ (-(2 : ℝ))
  let Z32 : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ (-(3 / 2 : ℝ))
  have hZ2_pos : 0 ≤ Z2 := tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  have hZ32_pos : 0 ≤ Z32 := tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  -- Constant C sufficiently large for all 4 contributions:
  -- 1. Left vertical at σ1 = 7/10: ≤ 20 * C_D * X^{3/4} * (log(2qX))^2
  -- 2. Top & bottom horizontals at ±T = ±X^{5/4}: ≤ 40 * C_D * X^{3/4} * log(2qX)
  -- 3. Perron tail sum for n ≤ 2X (near & far below): ≤ (200 * Z2 + 400) * X^{3/4} * (log(2qX))^3
  -- 4. Perron tail sum for n > 2X: ≤ 200 * Z32 * X^{3/4}
  let C : ℝ := 100 * C_D + 500 * Z2 + 500 * Z32 + 1000
  refine ⟨C, by dsimp [C]; positivity, fun q hq chi X hX2 hq_le => ?_⟩
  let X0 : ℝ := (X : ℝ) + 1 / 2
  let σ0 : ℝ := 2
  let σ1 : ℝ := 7 / 10
  let T : ℝ := Real.rpow (X : ℝ) (5 / 4)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hX0_pos : 0 < X0 := by dsimp [X0]; linarith
  have hX0_le : X0 ≤ 2 * (X : ℝ) := by dsimp [X0]; linarith
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hX_pos _
  have hT_ge1 : 1 ≤ T := Real.one_le_rpow (by linarith) (by norm_num)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlog2qX_ge1 : 1 ≤ Real.log (2 * (q : ℝ) * X) := by
    have h4 : Real.exp 1 ≤ 2 * (q : ℝ) * (X : ℝ) := by
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (q : ℝ) * X) := Real.log_le_log (Real.exp_pos 1) h4
  have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * X) := by linarith
  have hX34_nn : 0 ≤ Real.rpow (X : ℝ) (3 / 4) := Real.rpow_nonneg hX_pos.le _
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (2 * (q : ℝ) * X) :=
    Real.log_le_log hX_pos (by nlinarith)
  -- Helper: bound on coefficient |dCoeff q chi n| ≤ 4 * log n (for n ≥ 1)
  have hdCoeff_bd : ∀ n : ℕ, 1 ≤ n → ‖dCoeff q chi n‖ ≤ 4 * Real.log (n : ℝ) := by
    intro n hn
    unfold dCoeff
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hchi := norm_dirichletChar_le_one chi (n : ZMod q)
    have h1 : |cK n - ArithmeticFunction.vonMangoldt n| ≤ 4 * ArithmeticFunction.vonMangoldt n := by
      have hc0 := cK_nonneg n
      have hc3 := cK_le_three_vonMangoldt n
      have hv0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      rw [abs_le]; constructor <;> linarith
    have hv_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    calc |cK n - ArithmeticFunction.vonMangoldt n| * ‖chi (n : ZMod q)‖
        ≤ (4 * ArithmeticFunction.vonMangoldt n) * 1 :=
          mul_le_mul h1 hchi (norm_nonneg _) (by positivity)
      _ ≤ 4 * Real.log (n : ℝ) := by linarith
  -- Step 1: Interchange integral and L-series on Re s = 2!
  let I_main : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T, D_twist q chi ((σ0 : ℂ) + (t : ℂ) * Complex.I) *
      ((X0 : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) / ((σ0 : ℂ) + (t : ℂ) * Complex.I)
  have hhasSum_I : HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else dCoeff q chi n * perronIntegral (X0 / (n : ℝ)) σ0 T) I_main := by
    -- Apply intervalIntegral.hasSum_integral_of_dominated_convergence!
    let F : ℕ → ℝ → ℂ := fun n t =>
      if n = 0 then 0 else dCoeff q chi n * (((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) /
        ((σ0 : ℂ) + (t : ℂ) * Complex.I)
    let bnd : ℕ → ℝ → ℝ := fun n _ =>
      if n = 0 then 0 else 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / 2
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc (-T) T)) := by
      intro n
      by_cases hn : n = 0
      · subst hn; exact aestronglyMeasurable_const
      · have hpos : (0 : ℝ) < X0 / (n : ℝ) := div_pos hX0_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        have hcont : Continuous (F n) := by
          simp only [F, hn, ↓reduceIte]
          have h1 : Continuous (fun t : ℝ => ((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) :=
            (Differentiable.continuous (fun w => ((hasDerivAt_id w).const_cpow
              (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).differentiableAt)).comp
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          have h2 : Continuous (fun t : ℝ => (σ0 : ℂ) + (t : ℂ) * Complex.I) :=
            continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
          exact (continuous_const.mul h1).div h2 fun t h0 => by
            have := congrArg Complex.re h0; simp [σ0] at this
        exact hcont.aestronglyMeasurable
    have hF_bd : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.uIoc (-T) T → ‖F n t‖ ≤ bnd n t := by
      intro n
      refine ae_of_all _ fun t _ => ?_
      by_cases hn : n = 0
      · subst hn; simp [F, bnd]
      · simp only [F, bnd, hn, ↓reduceIte, norm_div, norm_mul]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hpos : (0 : ℝ) < X0 / (n : ℝ) := div_pos hX0_pos hn_pos
        rw [norm_ofReal_cpow_of_pos hpos]
        have hre : ((σ0 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp [σ0]
        rw [hre, Real.rpow_two]
        have hden : (2 : ℝ) ≤ ‖(σ0 : ℂ) + (t : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((σ0 : ℂ) + (t : ℂ) * Complex.I)
          simpa [σ0] using this
        have hnum := mul_le_mul_of_nonneg_right (hdCoeff_bd n (Nat.pos_of_ne_zero hn)) (sq_nonneg (X0 / (n : ℝ)))
        exact div_le_div₀ (by positivity) hnum (by norm_num) hden
    have hbnd_sum : Summable (fun n : ℕ => bnd n 0) := by
      have hdom : Summable (fun n : ℕ => (4 * X0 ^ 2) * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
        hS32.mul_left _
      have hshift : Summable (fun n : ℕ => bnd (n + 1) 0) := by
        refine Summable.of_nonneg_of_le (fun n => by
          simp only [bnd, Nat.succ_ne_zero, ↓reduceIte]
          have : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
          positivity) (fun n => ?_) hdom
        simp only [bnd, Nat.succ_ne_zero, ↓reduceIte]
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        -- log (n + 1) ≤ 2 * (n + 1)^(1/2)
        have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn1 (1 / 2))
          have h2 : Real.log (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) = (1 / 2) * Real.log ((n : ℝ) + 1) :=
            Real.log_rpow hn1 (1 / 2)
          push_cast; linarith
        have hpow_eq : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_sub hn1]; norm_num
        calc 4 * Real.log ((n + 1 : ℕ) : ℝ) * (X0 / ((n + 1 : ℕ) : ℝ)) ^ 2 / 2
            = 2 * X0 ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) ^ 2) := by
                have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
                rw [hcast]; field_simp [hn1.ne']; ring
          _ ≤ 2 * X0 ^ 2 * ((2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le (by positivity)) (by positivity)
          _ = 4 * X0 ^ 2 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2) := by ring
          _ = (4 * X0 ^ 2) * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [hpow_eq]
      exact (summable_nat_add_iff 1).mp hshift
    have hlim : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-T) T →
        HasSum (fun n => F n t)
          (D_twist q chi ((σ0 : ℂ) + (t : ℂ) * Complex.I) *
            ((X0 : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) / ((σ0 : ℂ) + (t : ℂ) * Complex.I)) := by
      refine ae_of_all _ fun t _ => ?_
      set s : ℂ := (σ0 : ℂ) + (t : ℂ) * Complex.I
      have hs1 : 1 < s.re := by simp [s, σ0]
      rw [D_twist_eq_LSeries q chi hs1]
      have hhs := (LSeriesSummable_dCoeff q chi hs1).hasSum
      have hmul := (hhs.mul_right ((X0 : ℂ) ^ s)).div_const s
      refine hmul.congr_fun fun n => ?_
      cases n with
      | zero => simp [F, LSeries.term]
      | succ k =>
        simp only [F, LSeries.term, Nat.succ_ne_zero, ↓reduceIte]
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hcp_div : (((X0 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ s) =
            ((X0 : ℂ) ^ s) / (((k + 1 : ℕ) : ℂ) ^ s) := by
          rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hX0_pos.le hk_pos.le,
            Complex.ofReal_natCast]
        rw [hcp_div]; ring
    have hdom_sum := intervalIntegral.hasSum_integral_of_dominated_convergence
      bnd hF_meas hF_bd (ae_of_all _ fun _ _ => hbnd_sum)
      (intervalIntegrable_const (c := ∑' n : ℕ, bnd n 0)) hlim
    have hsc := hdom_sum.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
    refine hsc.congr_fun fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte, perronIntegral]
      rw [show (fun t : ℝ => dCoeff q chi n * (((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) /
            ((σ0 : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ => dCoeff q chi n * ((((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) /
            ((σ0 : ℂ) + (t : ℂ) * Complex.I)) by ext t; ring,
        intervalIntegral.integral_const_mul]
      ring
  -- Step 2: Bound ‖I_main‖ via rectangle shift from σ0 = 2 to σ1 = 7/10!
  have hI_main_bd : ‖I_main‖ ≤ 60 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
    let g : ℂ → ℂ := fun s => D_twist q chi s * ((X0 : ℂ) ^ s) / s
    have hg_diff : DifferentiableOn ℂ g (Set.uIcc σ1 σ0 ×ℂ Set.uIcc (-T) T) := by
      intro s hs
      have hs_re : σ1 ≤ s.re := by
        have := hs.1; rw [Set.uIcc_of_le (by dsimp [σ1, σ0]; norm_num)] at this; exact this.1
      have hs_gt : (2 / 3 : ℝ) < s.re := by dsimp [σ1] at hs_re; linarith
      have hs_ne0 : s ≠ 0 := by intro h0; rw [h0] at hs_gt; simp at hs_gt; linarith
      have h1 : DifferentiableAt ℂ (D_twist q chi) s :=
        (differentiableOn_D_twist q chi hERH hArtin).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_gt)
      have h2 : DifferentiableAt ℂ (fun w : ℂ => (X0 : ℂ) ^ w) s :=
        ((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX0_pos.ne'))).differentiableAt
      exact ((h1.mul h2).div differentiableAt_id hs_ne0).differentiableWithinAt
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      ((σ1 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((σ0 : ℂ) + (T : ℂ) * Complex.I) (by
        have hz : ((σ1 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).re = σ1 := by simp
        have hw : ((σ0 : ℂ) + (T : ℂ) * Complex.I).re = σ0 := by simp
        have hzi : ((σ1 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im = -T := by simp
        have hwi : ((σ0 : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
        rw [hz, hw, hzi, hwi]; exact hg_diff)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, smul_eq_mul] at hrect
    have hI_eq : Complex.I * (∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I)) =
        Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
      linear_combination hrect
    -- Log bound on 2 * q * (T + 2) ≤ (2 * q * X)^4:
    have hlog_T : Real.log (2 * (q : ℝ) * (T + 2)) ≤ 4 * Real.log (2 * (q : ℝ) * X) := by
      have hT_le_X2 : T ≤ (X : ℝ) ^ 2 := by
        calc T = (X : ℝ) ^ (5 / 4 : ℝ) := rfl
          _ ≤ (X : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (X : ℝ) ^ 2 := Real.rpow_two (X : ℝ)
      have hprod_le : 2 * (q : ℝ) * (T + 2) ≤ (2 * (q : ℝ) * (X : ℝ)) ^ 4 := by
        have hT2 : T + 2 ≤ 2 * (X : ℝ) ^ 2 := by nlinarith
        have hq4 : (q : ℝ) ≤ (q : ℝ) ^ 4 := by
          calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (q : ℝ) ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
        have hX4 : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 4 := by
          exact pow_le_pow_right₀ (by linarith) (by norm_num)
        have : 2 * (q : ℝ) * (2 * (X : ℝ) ^ 2) ≤ 16 * (q : ℝ) ^ 4 * (X : ℝ) ^ 4 := by
          calc 2 * (q : ℝ) * (2 * (X : ℝ) ^ 2) = 4 * ((q : ℝ) * (X : ℝ) ^ 2) := by ring
            _ ≤ 16 * ((q : ℝ) ^ 4 * (X : ℝ) ^ 4) := by
                have hmul := mul_le_mul hq4 hX4 (by positivity) (by positivity)
                have hnn : 0 ≤ (q : ℝ) ^ 4 * (X : ℝ) ^ 4 := by positivity
                linarith
            _ = 16 * (q : ℝ) ^ 4 * (X : ℝ) ^ 4 := by ring
        calc 2 * (q : ℝ) * (T + 2) ≤ 2 * (q : ℝ) * (2 * (X : ℝ) ^ 2) := by nlinarith
          _ ≤ 16 * (q : ℝ) ^ 4 * (X : ℝ) ^ 4 := this
          _ = (2 * (q : ℝ) * (X : ℝ)) ^ 4 := by ring
      have h := Real.log_le_log (by positivity) hprod_le
      rwa [Real.log_pow] at h
    -- Bound left vertical integral at σ1 = 7/10
    have hX0_70 : X0 ^ σ1 ≤ 2 * Real.rpow (X : ℝ) (3 / 4) := by
      have h1 : X0 ^ (7 / 10 : ℝ) ≤ (2 * (X : ℝ)) ^ (7 / 10 : ℝ) :=
        Real.rpow_le_rpow hX0_pos.le hX0_le (by norm_num)
      have h2 : (2 * (X : ℝ)) ^ (7 / 10 : ℝ) = (2 : ℝ) ^ (7 / 10 : ℝ) * (X : ℝ) ^ (7 / 10 : ℝ) :=
        Real.mul_rpow (by norm_num) hX_pos.le
      have h2_le : (2 : ℝ) ^ (7 / 10 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (7 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hX_le : (X : ℝ) ^ (7 / 10 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      dsimp [σ1]; nlinarith [Real.rpow_nonneg hX_pos.le (7 / 10 : ℝ)]
    have hleft : ‖∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        120 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
      have hbd : ∀ t ∈ Set.Ioc (-T) T,
          ‖g ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            (C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4))) * (3 / (1 + |t|)) := by
        intro t ht
        have ht_le : |t| ≤ T := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        dsimp [g]
        rw [norm_div, norm_mul, norm_ofReal_cpow_of_pos hX0_pos]
        have hre : ((σ1 : ℂ) + (t : ℂ) * Complex.I).re = σ1 := by simp
        have him : ((σ1 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
        rw [hre]
        have hD := hD_bd q chi ((σ1 : ℂ) + (t : ℂ) * Complex.I) (by rw [hre]; dsimp [σ1]; norm_num)
          (by rw [hre]; dsimp [σ1]; norm_num)
        rw [him] at hD
        have hlog_t : Real.log (2 * (q : ℝ) * (|t| + 2)) ≤ 4 * Real.log (2 * (q : ℝ) * X) :=
          (Real.log_le_log (by positivity) (by nlinarith)).trans hlog_T
        have hD' : ‖D_twist q chi ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C_D * (4 * Real.log (2 * (q : ℝ) * X)) := hD.trans (mul_le_mul_of_nonneg_left hlog_t hC_D_pos.le)
        have hden : (1 + |t|) / 3 ≤ ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
          have h1 : σ1 ≤ ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
            have := Complex.abs_re_le_norm ((σ1 : ℂ) + (t : ℂ) * Complex.I)
            rw [hre, abs_of_pos (by dsimp [σ1]; norm_num)] at this
            exact this
          have h2 : |t| ≤ ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
            have := Complex.abs_im_le_norm ((σ1 : ℂ) + (t : ℂ) * Complex.I)
            simpa using this
          have h3 : 1 + |t| ≤ 3 * ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
            calc 1 + |t| ≤ 2 * σ1 + |t| := by dsimp [σ1]; linarith
              _ ≤ 2 * ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ + ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
                  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
              _ = 3 * ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by ring
          linarith [h3]
        have hnum : ‖D_twist q chi ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ * X0 ^ σ1 ≤
            C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4)) :=
          mul_le_mul hD' hX0_70 (Real.rpow_nonneg hX0_pos.le _) (by positivity)
        have hdiv : ‖D_twist q chi ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ * X0 ^ σ1 / ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ ≤
            (C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4))) / ((1 + |t|) / 3) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        calc ‖D_twist q chi ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ * X0 ^ σ1 / ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖
            ≤ (C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4))) / ((1 + |t|) / 3) := hdiv
          _ = (C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4))) * (3 / (1 + |t|)) := by
              rw [div_div_eq_mul_div, mul_div_assoc]
      have hint_inv : IntervalIntegrable (fun t : ℝ => (C_D * (4 * Real.log (2 * (q : ℝ) * X)) *
          (2 * Real.rpow (X : ℝ) (3 / 4))) * (3 / (1 + |t|))) volume (-T) T :=
        (continuous_const.mul (continuous_const.div (continuous_const.add continuous_abs)
          fun t => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)))).intervalIntegrable _ _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T) (ae_of_all _ hbd) hint_inv
      rw [intervalIntegral.integral_const_mul] at h1
      -- Compute ∫_{-T}^T 3 / (1 + |t|) dt = 6 * log (1 + T) ≤ 15 * log (2 * q * X)
      have hint_2 : (∫ t in (-T)..T, 3 / (1 + |t|)) = 6 * Real.log (1 + T) := by
        have hcont : Continuous (fun t : ℝ => 3 / (1 + |t|)) :=
          continuous_const.div (continuous_const.add continuous_abs)
            fun t => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t))
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
        have hpos_int : (∫ t in (0 : ℝ)..T, 3 / (1 + |t|)) = 3 * Real.log (1 + T) := by
          have heq : Set.EqOn (fun t : ℝ => 3 / (1 + |t|)) (fun t : ℝ => 3 / (1 + t)) (Set.uIcc 0 T) := by
            intro t ht; rw [Set.uIcc_of_le hT_pos.le] at ht; simp [abs_of_nonneg ht.1]
          rw [intervalIntegral.integral_congr heq]
          have hder : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun u : ℝ => 3 * Real.log (1 + u)) (3 / (1 + t)) t := by
            intro t ht
            rw [Set.uIcc_of_le hT_pos.le] at ht
            have h := (((hasDerivAt_id t).const_add 1).log (by linarith [ht.1] : 1 + t ≠ 0)).const_mul 3
            simpa [div_eq_mul_inv] using h
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
            ((continuousOn_const.div (continuousOn_const.add continuousOn_id)
              fun t ht => by
                rw [Set.uIcc_of_le hT_pos.le] at ht
                change (1 : ℝ) + t ≠ 0
                linarith [ht.1]).intervalIntegrable)
          rw [hftc]; simp
        have hneg_int : (∫ t in (-T)..0, 3 / (1 + |t|)) = 3 * Real.log (1 + T) := by
          have hsym := intervalIntegral.integral_comp_neg (f := fun t : ℝ => 3 / (1 + |t|)) (a := -T) (b := 0)
          simp only [neg_neg, neg_zero, abs_neg] at hsym
          rw [hsym, hpos_int]
        rw [hneg_int, hpos_int]; ring
      rw [hint_2] at h1
      have hlog1T : Real.log (1 + T) ≤ (5 / 2 : ℝ) * Real.log (2 * (q : ℝ) * X) := by
        have h1T : 1 + T ≤ (2 * (q : ℝ) * (X : ℝ)) ^ (5 / 2 : ℝ) := by
          have h1 : 1 + T ≤ 2 * T := by linarith
          have h2 : 2 * T = 2 * (X : ℝ) ^ (5 / 4 : ℝ) := rfl
          have h3 : 2 * (X : ℝ) ^ (5 / 4 : ℝ) ≤ (2 * (X : ℝ)) ^ (5 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hX_pos.le]
            have h2a : (2 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := by
              calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                _ ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            have hXa : (X : ℝ) ^ (5 / 4 : ℝ) ≤ (X : ℝ) ^ (5 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            exact mul_le_mul h2a hXa (Real.rpow_nonneg hX_pos.le _) (by positivity)
          have h4 : (2 * (X : ℝ)) ^ (5 / 2 : ℝ) ≤ (2 * (q : ℝ) * (X : ℝ)) ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
          linarith
        have h := Real.log_le_log (by positivity) h1T
        rwa [Real.log_rpow (by positivity)] at h
      calc _ ≤ (C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4))) *
              (6 * ((5 / 2 : ℝ) * Real.log (2 * (q : ℝ) * X))) :=
            h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ = 120 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by ring
    -- Bound horizontal integrals at ±i T on [σ1, σ0]
    have hhoriz_g : ∀ sgn : ℝ, |sgn| = T →
        ‖∫ x in σ1..σ0, g ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤
          30 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by
      intro sgn hsgn
      have hbd : ∀ x ∈ Set.uIoc σ1 σ0,
          ‖g ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤
            (C_D * (4 * Real.log (2 * (q : ℝ) * X))) * (4 * (X : ℝ) ^ 2) / T := by
        intro x hx
        rw [Set.uIoc_of_le (by dsimp [σ1, σ0]; norm_num)] at hx
        dsimp [g]
        rw [norm_div, norm_mul, norm_ofReal_cpow_of_pos hX0_pos]
        have hre : ((x : ℂ) + (sgn : ℂ) * Complex.I).re = x := by simp
        have him : ((x : ℂ) + (sgn : ℂ) * Complex.I).im = sgn := by simp
        rw [hre]
        have hD := hD_bd q chi ((x : ℂ) + (sgn : ℂ) * Complex.I)
          (by rw [hre]; dsimp [σ1] at hx; linarith [hx.1]) (by rw [hre]; dsimp [σ0] at hx; exact hx.2)
        rw [him, hsgn] at hD
        have hD' : ‖D_twist q chi ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤
            C_D * (4 * Real.log (2 * (q : ℝ) * X)) := hD.trans (mul_le_mul_of_nonneg_left hlog_T hC_D_pos.le)
        have hX0x : X0 ^ x ≤ 4 * (X : ℝ) ^ 2 := by
          calc X0 ^ x ≤ X0 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by dsimp [X0]; linarith) hx.2
            _ = X0 ^ 2 := Real.rpow_two X0
            _ ≤ (2 * (X : ℝ)) ^ 2 := by nlinarith
            _ = 4 * (X : ℝ) ^ 2 := by ring
        have hden : T ≤ ‖(x : ℂ) + (sgn : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * Complex.I)
          simpa [hsgn] using this
        exact div_le_div₀ (by positivity) (mul_le_mul hD' hX0x (Real.rpow_nonneg hX0_pos.le _) (by positivity)) hT_pos hden
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |σ0 - σ1| = 13 / 10 := by dsimp [σ0, σ1]; norm_num
      rw [hlen] at h1
      have hX2_div_T : (X : ℝ) ^ 2 / T = Real.rpow (X : ℝ) (3 / 4) := by
        dsimp [T]
        rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_sub hX_pos]
        norm_num
      calc _ ≤ (C_D * (4 * Real.log (2 * (q : ℝ) * X))) * (4 * (X : ℝ) ^ 2) / T * (13 / 10) := h1
        _ = (208 / 10 : ℝ) * C_D * ((X : ℝ) ^ 2 / T) * Real.log (2 * (q : ℝ) * X) := by ring
        _ = (208 / 10 : ℝ) * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by rw [hX2_div_T]
        _ ≤ 30 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by
            have hnn : 0 ≤ C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by positivity
            linarith
    -- Combine left + top + bottom and divide by 2π ≥ 3!
    have hnorm_I : ‖∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        180 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
      have h1 : ‖Complex.I * (∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I))‖ =
          ‖∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I)‖ := by rw [norm_mul, norm_I, one_mul]
      rw [← h1, hI_eq]
      have hlog_sq : Real.log (2 * (q : ℝ) * X) ≤ Real.log (2 * (q : ℝ) * X) ^ 2 := by nlinarith
      have htop := (hhoriz_g T (abs_of_pos hT_pos)).trans
        (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
      have hbot := (hhoriz_g (-T) (by rw [abs_neg, abs_of_pos hT_pos])).trans
        (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
      calc ‖Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)) +
              (∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
              (∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
          ≤ ‖Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)) +
              (∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I))‖ +
            ‖∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ ≤ (‖Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I))‖ +
              ‖∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)‖) +
            ‖∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ := by
              exact add_le_add (norm_add_le _ _) le_rfl
        _ = (‖∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ +
              ‖∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)‖) +
            ‖∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ := by
              rw [norm_mul, norm_I, one_mul]
        _ ≤ _ := by linarith
    dsimp [I_main]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2pi_ge : (3 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (3 : ℝ)⁻¹ * (180 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2) :=
          mul_le_mul (inv_anti₀ (by norm_num) h2pi_ge) hnorm_I (norm_nonneg _) (by positivity)
      _ ≤ 60 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
          have hnn : 0 ≤ C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by positivity
          linarith
  -- Step 3: Subtract ∑_{n ∈ Icc 1 X} dCoeff q chi n from I_main and bound the Perron error series!
  let errTerm : ℕ → ℂ := fun n =>
    if n = 0 then 0
    else if n ≤ X then dCoeff q chi n * (perronIntegral (X0 / (n : ℝ)) σ0 T - 1)
    else dCoeff q chi n * perronIntegral (X0 / (n : ℝ)) σ0 T
  have hhasSum_err : HasSum errTerm (I_main - ∑ n ∈ Finset.Icc 1 X, dCoeff q chi n) := by
    have hfin : HasSum (fun n : ℕ => if n ∈ Finset.Icc 1 X then dCoeff q chi n else 0)
        (∑ n ∈ Finset.Icc 1 X, dCoeff q chi n) := by
      have h : HasSum (fun n : ℕ => if n ∈ Finset.Icc 1 X then dCoeff q chi n else 0)
          (∑ n ∈ Finset.Icc 1 X, if n ∈ Finset.Icc 1 X then dCoeff q chi n else 0) :=
        hasSum_sum_of_ne_finset_zero (s := Finset.Icc 1 X) (fun n hn => by simp [hn])
      have hsum_eq : (∑ n ∈ Finset.Icc 1 X, if n ∈ Finset.Icc 1 X then dCoeff q chi n else 0) =
          ∑ n ∈ Finset.Icc 1 X, dCoeff q chi n :=
        Finset.sum_congr rfl fun n hn => by simp [hn]
      rwa [hsum_eq] at h
    refine (hhasSum_I.sub hfin).congr_fun fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [errTerm]
    · by_cases hle : n ≤ X
      · have hmem : n ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩
        simp only [errTerm, hn0, hle, hmem, ↓reduceIte]; ring
      · have hnot : n ∉ Finset.Icc 1 X := fun h => hle (Finset.mem_Icc.mp h).2
        simp only [errTerm, hn0, hle, hnot, ↓reduceIte, sub_zero]
  -- Pointwise norm bound on errTerm n for every n ≥ 1!
  have herr_pt : ∀ n : ℕ, 1 ≤ n →
      ‖errTerm n‖ ≤ 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hy_pos : 0 < X0 / (n : ℝ) := div_pos hX0_pos hn_pos
    by_cases hle : n ≤ X
    · have hy1 : 1 < X0 / (n : ℝ) := by
        rw [one_lt_div hn_pos]; dsimp [X0]
        have : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hle
        linarith
      have hlog_pos : 0 < Real.log (X0 / (n : ℝ)) := Real.log_pos hy1
      simp only [errTerm, hn0, hle, ↓reduceIte, norm_mul]
      have h1 := hdCoeff_bd n hn
      have h2 := norm_perronIntegral_gt_one hy1 (show (0 : ℝ) < σ0 by dsimp [σ0]; norm_num) hT_pos
      have hpow2 : (X0 / (n : ℝ)) ^ σ0 = (X0 / (n : ℝ)) ^ 2 := Real.rpow_two _
      rw [hpow2] at h2
      rw [abs_of_pos hlog_pos]
      calc _ ≤ (4 * Real.log (n : ℝ)) * ((X0 / (n : ℝ)) ^ 2 / (Real.pi * T * Real.log (X0 / (n : ℝ)))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
        _ = _ := by ring
    · have hy1 : X0 / (n : ℝ) < 1 := by
        rw [div_lt_one hn_pos]; dsimp [X0]
        have : (X : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show X + 1 ≤ n by omega)
        linarith
      simp only [errTerm, hn0, hle, ↓reduceIte, norm_mul]
      have h1 := hdCoeff_bd n hn
      have h2 := norm_perronIntegral_lt_one hy_pos hy1 (show (0 : ℝ) < σ0 by dsimp [σ0]; norm_num) hT_pos
      have hpow2 : (X0 / (n : ℝ)) ^ σ0 = (X0 / (n : ℝ)) ^ 2 := Real.rpow_two _
      rw [hpow2] at h2
      calc _ ≤ (4 * Real.log (n : ℝ)) * ((X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
        _ = _ := by ring
  -- Split errTerm into: (A) n ∈ [1, 2X] and (B) n > 2X!
  have hpartA : ‖∑ n ∈ Finset.range (2 * X + 1), errTerm n‖ ≤
      (200 * Z2 + 700) * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
    -- Split each n ∈ [1, 2X] into n ≤ X/2 (where |log(X0/n)| ≥ log 2 ≥ 1/2)
    -- and X/2 < n ≤ 2X (where (X0/n)^2 ≤ 9 and |log(X0/n)| ≥ |X0 - n| / (2 X0))!
    have hterm_le : ∀ n ∈ Finset.range (2 * X + 1),
        ‖errTerm n‖ ≤
          (if n = 0 then 0 else if 2 * n ≤ X then
            (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ (-(2 : ℝ)))
          else
            (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * (|X0 - (n : ℝ)|⁻¹)) := by
      intro n hn
      by_cases hn0 : n = 0
      · subst hn0; simp [errTerm]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hn_le : n ≤ 2 * X := by have := Finset.mem_range.mp hn; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hlogn : Real.log (n : ℝ) ≤ 2 * Real.log (2 * (q : ℝ) * X) := by
        have h1 : (n : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) := by
          have : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn_le
          nlinarith
        calc Real.log (n : ℝ) ≤ Real.log (2 * (q : ℝ) * X) := Real.log_le_log hn_pos h1
          _ ≤ 2 * Real.log (2 * (q : ℝ) * X) := by linarith
      have hpt := herr_pt n hn1
      simp only [hn0, ↓reduceIte]
      split_ifs with hsmall
      · -- Case 2 * n ≤ X: X0 / n ≥ 2, so |log(X0/n)| ≥ log 2 ≥ 1/2!
        have hratio : 2 ≤ X0 / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]; dsimp [X0]
          have : 2 * (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hsmall
          linarith
        have hlog_ge : (1 / 2 : ℝ) ≤ |Real.log (X0 / (n : ℝ))| := by
          rw [abs_of_pos (Real.log_pos (by linarith))]
          have h1 : Real.log 2 ≤ Real.log (X0 / (n : ℝ)) := Real.log_le_log (by norm_num) hratio
          linarith [Real.log_two_gt_d9]
        have hden : (3 / 2 : ℝ) * T ≤ Real.pi * T * |Real.log (X0 / (n : ℝ))| := by
          calc (3 / 2 : ℝ) * T = (3 * T) * (1 / 2) := by ring
            _ ≤ (Real.pi * T) * |Real.log (X0 / (n : ℝ))| :=
              mul_le_mul (mul_le_mul_of_nonneg_right Real.pi_gt_three.le hT_pos.le)
                hlog_ge (by norm_num) (by positivity)
        have hX02 : X0 ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by nlinarith
        have hpow_eq : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
          rw [Real.rpow_neg hn_pos.le, Real.rpow_two]
        rw [hpow_eq]
        calc ‖errTerm n‖
            ≤ 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|) := hpt
          _ ≤ (4 * (2 * Real.log (2 * (q : ℝ) * X)) * (4 * (X : ℝ) ^ 2 / (n : ℝ) ^ 2)) / ((3 / 2 : ℝ) * T) := by
              have hnum : 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 ≤
                  4 * (2 * Real.log (2 * (q : ℝ) * X)) * (4 * (X : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
                rw [div_pow]
                exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right hX02 (by positivity))
                  (by positivity) (by positivity)
              exact div_le_div₀ (by positivity) hnum (by positivity) hden
          _ ≤ (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ 2)⁻¹ := by
              rw [div_eq_mul_inv (4 * (X : ℝ) ^ 2)]
              have hnn : 0 ≤ (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) * ((n : ℝ) ^ 2)⁻¹ / T := by positivity
              have heq : (4 * (2 * Real.log (2 * (q : ℝ) * X)) * (4 * (X : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹)) /
                  ((3 / 2 : ℝ) * T) =
                  (64 / 3 : ℝ) * ((X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) * ((n : ℝ) ^ 2)⁻¹ / T) := by ring
              have heq2 : (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ 2)⁻¹ =
                  32 * ((X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) * ((n : ℝ) ^ 2)⁻¹ / T) := by ring
              rw [heq, heq2]; linarith
      · -- Case X < 2 * n and n ≤ 2 * X: X0/n ≤ 5 and |log(X0/n)| ≥ |X0 - n| / (2 * X + 1)!
        have hX_lt : (X : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : X < 2 * n)
        have hratio_le : X0 / (n : ℝ) ≤ 3 := by
          rw [div_le_iff₀ hn_pos]; dsimp [X0]; linarith
        have hlog_lb : |X0 - (n : ℝ)| / (2 * (X : ℝ)) ≤ |Real.log (X0 / (n : ℝ))| := by
          have hdiff_ne : X0 ≠ (n : ℝ) := by
            intro heq; dsimp [X0] at heq
            have h2 : (2 * X + 1 : ℕ) = 2 * n := by
              have : (2 * (X : ℝ) + 1) = 2 * (n : ℝ) := by linarith
              exact_mod_cast this
            omega
          by_cases hgt : (n : ℝ) < X0
          · have hy1 : 1 < X0 / (n : ℝ) := (one_lt_div hn_pos).mpr hgt
            rw [abs_of_pos (Real.log_pos hy1), abs_of_pos (by linarith)]
            have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hX0_pos hn_pos)
            rw [inv_div] at h1
            have h2 : 1 - (n : ℝ) / X0 = (X0 - (n : ℝ)) / X0 := by field_simp [hX0_pos.ne']
            rw [h2] at h1
            exact (div_le_div_of_nonneg_left (by linarith) hX0_pos hX0_le).trans h1
          · have hlt : X0 < (n : ℝ) := lt_of_le_of_ne (not_lt.mp hgt) hdiff_ne
            have hy1 : X0 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hlt
            rw [abs_of_neg (Real.log_neg (div_pos hX0_pos hn_pos) hy1), abs_of_neg (by linarith)]
            have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hX0_pos)
            rw [Real.log_div hn_pos.ne' hX0_pos.ne', inv_div] at h1
            have hlog_eq : -Real.log (X0 / (n : ℝ)) = Real.log (n : ℝ) - Real.log X0 := by
              rw [Real.log_div hX0_pos.ne' hn_pos.ne']; ring
            rw [hlog_eq]
            have h2 : 1 - X0 / (n : ℝ) = ((n : ℝ) - X0) / (n : ℝ) := by field_simp [hn_pos.ne']
            rw [h2] at h1
            have hn_le_2X : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn_le
            have hneg_eq : -(X0 - (n : ℝ)) = (n : ℝ) - X0 := by ring
            rw [hneg_eq]
            exact (div_le_div_of_nonneg_left (by linarith) hn_pos hn_le_2X).trans h1
        have hden_pos : 0 < Real.pi * T * (|X0 - (n : ℝ)| / (2 * (X : ℝ))) := by
          have habs_pos : 0 < |X0 - (n : ℝ)| := abs_pos.mpr (by
            intro heq; dsimp [X0] at heq
            have h2 : (2 * X + 1 : ℕ) = 2 * n := by
              have : (2 * (X : ℝ) + 1) = 2 * (n : ℝ) := by linarith
              exact_mod_cast this
            omega)
          positivity
        have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
        have hnum : 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 ≤
            4 * (2 * Real.log (2 * (q : ℝ) * X)) * 9 := by
          have hsq : (X0 / (n : ℝ)) ^ 2 ≤ 9 :=
            (pow_le_pow_left₀ (div_nonneg hX0_pos.le hn_pos.le) hratio_le 2).trans (by norm_num)
          exact mul_le_mul (by linarith) hsq (by positivity) (by positivity)
        have hden : 3 * T * (|X0 - (n : ℝ)| / (2 * (X : ℝ))) ≤
            Real.pi * T * |Real.log (X0 / (n : ℝ))| := by
          calc _ ≤ Real.pi * T * (|X0 - (n : ℝ)| / (2 * (X : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi3 hT_pos.le) (by positivity)
            _ ≤ Real.pi * T * |Real.log (X0 / (n : ℝ))| :=
                mul_le_mul_of_nonneg_left hlog_lb (by positivity)
        calc ‖errTerm n‖
            ≤ 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|) := hpt
          _ ≤ (4 * (2 * Real.log (2 * (q : ℝ) * X)) * 9) / (3 * T * (|X0 - (n : ℝ)| / (2 * (X : ℝ)))) :=
              div_le_div₀ (by positivity) hnum (by
                have habs_pos : 0 < |X0 - (n : ℝ)| := abs_pos.mpr (by
                  intro heq; dsimp [X0] at heq
                  have h2 : (2 * X + 1 : ℕ) = 2 * n := by
                    have : (2 * (X : ℝ) + 1) = 2 * (n : ℝ) := by linarith
                    exact_mod_cast this
                  omega)
                positivity) hden
          _ = (48 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹ := by
              field_simp [hT_pos.ne', hX_pos.ne']; ring
          _ ≤ (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹ := by
              have hnn : 0 ≤ (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T * |X0 - (n : ℝ)|⁻¹ := by positivity
              have heq1 : (48 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹ =
                  48 * ((X : ℝ) * Real.log (2 * (q : ℝ) * X) / T * |X0 - (n : ℝ)|⁻¹) := by ring
              have heq2 : (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹ =
                  160 * ((X : ℝ) * Real.log (2 * (q : ℝ) * X) / T * |X0 - (n : ℝ)|⁻¹) := by ring
              rw [heq1, heq2]; linarith
    -- Sum over n ∈ Finset.range (2 * X + 1)
    have hsum_norm := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
    -- Bound sum of first branch (2*n ≤ X) by 32 * Z2 * X^{3/4} * log(2qX)
    -- Bound sum of second branch (|X0 - n|⁻¹ for 1 ≤ n ≤ 2X) by 160 * X * log / T * (2 * ∑_{k < 2X} 1/(k + 1/2))
    have hsum_A1 : (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ 2 * n ≤ X),
        (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ (-(2 : ℝ)))) ≤
        32 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by
      rw [← Finset.mul_sum]
      have hsub_le : (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ 2 * n ≤ X),
          ((n : ℝ) ^ (-(2 : ℝ)))) ≤ Z2 := by
        let S' := ((Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ 2 * n ≤ X)).image (fun n => n - 1)
        have hsum_eq : (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ 2 * n ≤ X),
            ((n : ℝ) ^ (-(2 : ℝ)))) = ∑ k ∈ S', ((k + 1 : ℝ) ^ (-(2 : ℝ))) := by
          refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
          · intro n hn; exact Finset.mem_image_of_mem _ hn
          · intro a ha b hb hab
            have ha0 := (Finset.mem_filter.mp ha).2.1
            have hb0 := (Finset.mem_filter.mp hb).2.1
            omega
          · intro k hk
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
            exact ⟨n, hn, rfl⟩
          · intro n hn
            have hn0 := (Finset.mem_filter.mp hn).2.1
            have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
              have : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
              exact_mod_cast this
            rw [this]
        rw [hsum_eq]
        exact hS2.sum_le_tsum S' (fun _ _ => Real.rpow_nonneg (by positivity) _)
      have hX2_div_T : (X : ℝ) ^ 2 / T = Real.rpow (X : ℝ) (3 / 4) := by
        dsimp [T]; rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_sub hX_pos]; norm_num
      calc (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * _
          ≤ (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * Z2 :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = 32 * Z2 * ((X : ℝ) ^ 2 / T) * Real.log (2 * (q : ℝ) * X) := by ring
        _ = 32 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by rw [hX2_div_T]
    have hsum_A2 : (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X),
        (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹) ≤
        700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
      rw [← Finset.mul_sum]
      have hterm_2 : ∀ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X),
          |X0 - (n : ℝ)|⁻¹ ≤ 2 := by
        intro n _
        have hhalf : (1 / 2 : ℝ) ≤ |X0 - (n : ℝ)| := by
          dsimp [X0]
          by_cases hle : n ≤ X
          · have : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hle
            rw [abs_of_pos (by linarith)]; linarith
          · have : (X : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show X + 1 ≤ n by omega)
            rw [abs_of_neg (by linarith)]; linarith
        calc |X0 - (n : ℝ)|⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hhalf
          _ = 2 := by norm_num
      have hsum_le : (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X),
          |X0 - (n : ℝ)|⁻¹) ≤ 4 * (X : ℝ) := by
        have hcard : ((Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X)).card ≤ 2 * X := by
          have hsub : (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X) ⊆ Finset.Icc 1 (2 * X) := by
            intro n hn
            have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
            have h2 := (Finset.mem_filter.mp hn).2.1
            exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h2, by omega⟩
          exact (Finset.card_le_card hsub).trans (by simp)
        calc _ ≤ ∑ _n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X), (2 : ℝ) :=
              Finset.sum_le_sum hterm_2
          _ = (((Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X)).card : ℝ) * 2 := by simp
          _ ≤ (2 * (X : ℝ)) * 2 := by exact_mod_cast Nat.mul_le_mul_right 2 hcard
          _ = 4 * (X : ℝ) := by ring
      have hX2_div_T : (X : ℝ) ^ 2 / T = Real.rpow (X : ℝ) (3 / 4) := by
        dsimp [T]; rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_sub hX_pos]; norm_num
      have hlog_sq : Real.log (2 * (q : ℝ) * X) ≤ Real.log (2 * (q : ℝ) * X) ^ 2 := by nlinarith
      calc (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * _
          ≤ (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * (4 * (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 640 * ((X : ℝ) ^ 2 / T) * Real.log (2 * (q : ℝ) * X) := by ring
        _ = 640 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by rw [hX2_div_T]
        _ ≤ 700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
            have hnn : 0 ≤ Real.rpow (X : ℝ) (3 / 4) := Real.rpow_nonneg hX_pos.le _
            nlinarith
    -- Combine A1 and A2
    have hsplit_sum : (∑ n ∈ Finset.range (2 * X + 1),
        (if n = 0 then (0 : ℝ) else if 2 * n ≤ X then
          (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ (-(2 : ℝ)))
        else
          (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹)) =
        (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ 2 * n ≤ X),
          (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ (-(2 : ℝ)))) +
        (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X),
          (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * X + 1)) (fun n => n ≠ 0 ∧ 2 * n ≤ X)]
      congr 1
      · refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hn).2
        simp [h1, h2]
      · rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => n = 0)]
        have hz : (∑ n ∈ ((Finset.range (2 * X + 1)).filter (fun n => ¬ (n ≠ 0 ∧ 2 * n ≤ X))).filter (fun n => n = 0),
            (if n = 0 then (0 : ℝ) else if 2 * n ≤ X then
              (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ (-(2 : ℝ)))
            else
              (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹)) = 0 :=
          Finset.sum_eq_zero fun n hn => by simp [(Finset.mem_filter.mp hn).2]
        rw [hz, zero_add]
        have hfeq : ((Finset.range (2 * X + 1)).filter (fun n => ¬ (n ≠ 0 ∧ 2 * n ≤ X))).filter (fun n => ¬ n = 0) =
            (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X) := by
          ext n; simp only [Finset.mem_filter]; tauto
        rw [hfeq]
        refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hn).2
        simp [h1, h2]
    rw [hsplit_sum] at hsum_norm
    have hlog1 : Real.log (2 * (q : ℝ) * X) ≤ Real.log (2 * (q : ℝ) * X) ^ 3 := by
      have : 1 ≤ Real.log (2 * (q : ℝ) * X) ^ 2 := by nlinarith
      nlinarith
    have hlog2 : Real.log (2 * (q : ℝ) * X) ^ 2 ≤ Real.log (2 * (q : ℝ) * X) ^ 3 := by nlinarith
    calc ‖∑ n ∈ Finset.range (2 * X + 1), errTerm n‖
        ≤ 32 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) +
          700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by linarith
      _ ≤ 200 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 +
          700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
            have h1 : 32 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ≤
                200 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
              have hnn : 0 ≤ Z2 * Real.rpow (X : ℝ) (3 / 4) := by positivity
              calc 32 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X)
                  = (32 * (Z2 * Real.rpow (X : ℝ) (3 / 4))) * Real.log (2 * (q : ℝ) * X) := by ring
                _ ≤ (200 * (Z2 * Real.rpow (X : ℝ) (3 / 4))) * Real.log (2 * (q : ℝ) * X) ^ 3 :=
                    mul_le_mul (by linarith) hlog1 hlog_nn (by positivity)
                _ = 200 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by ring
            have h2 : 700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 ≤
                700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
              nlinarith [Real.rpow_nonneg hX_pos.le (3 / 4 : ℝ)]
            linarith
      _ = (200 * Z2 + 700) * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by ring
  -- Part B: tail n ≥ 2 * X + 1 (here X0 / n ≤ 1/2, so |log(X0 / n)| ≥ log 2 ≥ 1/2!)
  have hpartB : ‖∑' k : ℕ, errTerm (k + (2 * X + 1))‖ ≤
      200 * Z32 * Real.rpow (X : ℝ) (3 / 4) := by
    have hbd_k : ∀ k : ℕ, ‖errTerm (k + (2 * X + 1))‖ ≤
        (32 * Real.rpow (X : ℝ) (3 / 4)) * ((k + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
      intro k
      let n := k + (2 * X + 1)
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hratio_le : X0 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]; dsimp [X0, n]
        push_cast; linarith
      have hy_pos : 0 < X0 / (n : ℝ) := div_pos hX0_pos hn_pos
      have hlog_ge : (1 / 2 : ℝ) ≤ |Real.log (X0 / (n : ℝ))| := by
        rw [abs_of_neg (Real.log_neg hy_pos (by linarith))]
        have h1 : Real.log (X0 / (n : ℝ)) ≤ Real.log (1 / 2) := Real.log_le_log hy_pos hratio_le
        rw [one_div, Real.log_inv] at h1
        linarith [Real.log_two_gt_d9]
      have hden : (3 / 2 : ℝ) * T ≤ Real.pi * T * |Real.log (X0 / (n : ℝ))| := by
        calc (3 / 2 : ℝ) * T = (3 * T) * (1 / 2) := by ring
          _ ≤ (Real.pi * T) * |Real.log (X0 / (n : ℝ))| :=
            mul_le_mul (mul_le_mul_of_nonneg_right Real.pi_gt_three.le hT_pos.le)
              hlog_ge (by norm_num) (by positivity)
      have hlogn : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 2))
        have h2 : Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) = (1 / 2) * Real.log (n : ℝ) := Real.log_rpow hn_pos (1 / 2)
        linarith
      have hX02 : X0 ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by nlinarith
      have hpow_eq : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]; norm_num
      have hn_ge_k1 : (k : ℝ) + 1 ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith
      have hrpow_mono : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hn_ge_k1 (by norm_num)
      have hX2_div_T : (X : ℝ) ^ 2 / T = Real.rpow (X : ℝ) (3 / 4) := by
        dsimp [T]; rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_sub hX_pos]; norm_num
      calc ‖errTerm n‖
          ≤ 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|) :=
            herr_pt n hn1
        _ ≤ (4 * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (4 * (X : ℝ) ^ 2 / (n : ℝ) ^ 2)) / ((3 / 2 : ℝ) * T) := by
            have hnum : 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 ≤
                4 * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (4 * (X : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
              rw [div_pow]
              exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right hX02 (by positivity))
                (by positivity) (by positivity)
            exact div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (64 / 3 : ℝ) * ((X : ℝ) ^ 2 / T) * ((n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2) := by ring
        _ = (64 / 3 : ℝ) * Real.rpow (X : ℝ) (3 / 4) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hX2_div_T, hpow_eq]
        _ ≤ 32 * Real.rpow (X : ℝ) (3 / 4) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            have h1 : (64 / 3 : ℝ) * Real.rpow (X : ℝ) (3 / 4) ≤ 32 * Real.rpow (X : ℝ) (3 / 4) := by
              nlinarith [Real.rpow_nonneg hX_pos.le (3 / 4 : ℝ)]
            exact mul_le_mul h1 hrpow_mono (Real.rpow_nonneg hn_pos.le _) (by positivity)
    have hsum_dom : Summable (fun k : ℕ => (32 * Real.rpow (X : ℝ) (3 / 4)) * ((k + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      hS32.mul_left _
    have hsum_err_k : Summable (fun k : ℕ => ‖errTerm (k + (2 * X + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_k hsum_dom
    calc ‖∑' k : ℕ, errTerm (k + (2 * X + 1))‖
        ≤ ∑' k : ℕ, ‖errTerm (k + (2 * X + 1))‖ := norm_tsum_le_tsum_norm hsum_err_k
      _ ≤ ∑' k : ℕ, (32 * Real.rpow (X : ℝ) (3 / 4)) * ((k + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
          Summable.tsum_le_tsum hbd_k hsum_err_k hsum_dom
      _ = 32 * Real.rpow (X : ℝ) (3 / 4) * Z32 := tsum_mul_left
      _ ≤ 200 * Z32 * Real.rpow (X : ℝ) (3 / 4) := by
          nlinarith [mul_nonneg hZ32_pos (Real.rpow_nonneg hX_pos.le (3 / 4 : ℝ))]
  -- Step 4: Assemble final triangle inequality!
  have htsum_split : (∑' n : ℕ, errTerm n) =
      (∑ n ∈ Finset.range (2 * X + 1), errTerm n) + ∑' k : ℕ, errTerm (k + (2 * X + 1)) :=
    (hhasSum_err.summable.sum_add_tsum_nat_add (2 * X + 1)).symm
  have hsum_eq : ∑ n ∈ Finset.Icc 1 X, dCoeff q chi n = I_main - ∑' n : ℕ, errTerm n := by
    rw [hhasSum_err.tsum_eq]; ring
  rw [hsum_eq, htsum_split]
  have hlog2_le3 : Real.log (2 * (q : ℝ) * X) ^ 2 ≤ Real.log (2 * (q : ℝ) * X) ^ 3 := by nlinarith
  have h1_le3 : 1 ≤ Real.log (2 * (q : ℝ) * X) ^ 3 := by
    have : 1 ≤ Real.log (2 * (q : ℝ) * X) ^ 2 := by nlinarith
    nlinarith
  calc ‖I_main - ((∑ n ∈ Finset.range (2 * X + 1), errTerm n) + ∑' k : ℕ, errTerm (k + (2 * X + 1)))‖
      ≤ ‖I_main‖ + (‖∑ n ∈ Finset.range (2 * X + 1), errTerm n‖ + ‖∑' k : ℕ, errTerm (k + (2 * X + 1))‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 60 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 +
        ((200 * Z2 + 700) * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 +
         200 * Z32 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3) := by
          have hI' : ‖I_main‖ ≤ 60 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 :=
            hI_main_bd.trans (mul_le_mul_of_nonneg_left hlog2_le3 (by positivity))
          have hB' : ‖∑' k : ℕ, errTerm (k + (2 * X + 1))‖ ≤
              200 * Z32 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
            calc ‖∑' k : ℕ, errTerm (k + (2 * X + 1))‖
                ≤ 200 * Z32 * Real.rpow (X : ℝ) (3 / 4) * 1 := by simpa using hpartB
              _ ≤ 200 * Z32 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 :=
                  mul_le_mul_of_nonneg_left h1_le3 (by positivity)
          linarith
    _ = (60 * C_D + 200 * Z2 + 200 * Z32 + 700) *
          (Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3) := by ring
    _ ≤ C * (Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3) :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
    _ = C * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by ring

end

end AlpogeCubic229
