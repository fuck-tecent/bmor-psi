import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5HeckeL1
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5HeckeL2
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SWDefs

/-!
# Siegel's Lower Bound at `s = 1` via Estermann's Proof (`Cyc5Siegel`)

Proves `hecke_siegel_lower_of_L_one_pos : (∀ real quad unit-trivial χ ≠ 1, 0 < Re L(1, χ)) → SiegelLowerProp`
following Estermann (1948):
1. Pure power-series Estermann residue lower bound (`sg_estermann_residue_lower`) using
   Cauchy power series at `s = 2` on `Metric.ball 2 (9 / 8)`.
2. Euler-factor lower bound (`sg_euler_prod_lower`) for finite sets of primary primes dividing `q`.
3. Character-lift transport (`sg_liftRight`) and holomorphic `dslope` bounds on `Metric.ball 2 (9 / 8)`.
4. Classical Landau-Siegel dichotomy (no exceptional zero in `[1 - δ, 1)` via 2-factor Estermann
   product, vs. fixed exceptional zero `(q₁, χ₁, β₁)` via 4-factor Estermann product).
-/

namespace Cyc5Mitsui

open Complex Real Filter Topology

/-! ## Section 1: Pure Power-Series Estermann Core -/

/-- For `g : ℂ → ℂ` holomorphic on `Metric.ball 0 R`, real `k`-th derivatives of
`w ↦ (g w).re` coincide with `(iteratedDeriv k g x).re` for `|x| < R`. -/
lemma sg_iteratedDeriv_re_comp_ofReal {R : ℝ} (_hR : 0 < R) :
    ∀ (k : ℕ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) →
      ∀ (x : ℝ), |x| < R →
        iteratedDeriv k (fun w : ℝ => (g (w : ℂ)).re) x = (iteratedDeriv k g (x : ℂ)).re := by
  intro k
  induction k with
  | zero =>
    intro g _ x _
    simp
  | succ k ih =>
    intro g hg x hx
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hopen : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
    have hdg : DifferentiableOn ℂ (deriv g) (Metric.ball (0 : ℂ) R) := hg.deriv hopen
    have hev : deriv (fun w : ℝ => (g (w : ℂ)).re) =ᶠ[nhds x]
        fun w : ℝ => ((deriv g) (w : ℂ)).re := by
      have hU : IsOpen {w : ℝ | |w| < R} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hU.mem_nhds hx] with w hw
      have hw_mem : (w : ℂ) ∈ Metric.ball (0 : ℂ) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      have hd_g : HasDerivAt g (deriv g (w : ℂ)) (w : ℂ) :=
        (hg.differentiableAt (hopen.mem_nhds hw_mem)).hasDerivAt
      have hd_real : HasDerivAt (fun u : ℝ => g (u : ℂ)) (deriv g (w : ℂ)) w :=
        hd_g.comp_ofReal
      have hd_re : HasDerivAt (fun u : ℝ => (g (u : ℂ)).re) ((deriv g (w : ℂ)).re) w :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt w hd_real
      exact hd_re.deriv
    rw [hev.iteratedDeriv_eq]
    exact ih (deriv g) hdg x hx

/-- `k`-th derivative of `w ↦ (1 - w)⁻¹` on `w < 1`. -/
lemma sg_iteratedDeriv_inv_one_sub_aux :
    ∀ (k : ℕ) (x : ℝ), x < 1 →
      iteratedDeriv k (fun w : ℝ => (1 - w)⁻¹) x =
        (k.factorial : ℝ) * (1 - x) ^ (-(k + 1 : ℤ)) := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hU : IsOpen {w : ℝ | w < 1} := isOpen_lt continuous_id continuous_const
    have hev : iteratedDeriv k (fun w : ℝ => (1 - w)⁻¹) =ᶠ[nhds x]
        fun w : ℝ => (k.factorial : ℝ) * (1 - w) ^ (-(k + 1 : ℤ)) := by
      filter_upwards [hU.mem_nhds hx] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hne : 1 - x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun w : ℝ => 1 - w) (-1 : ℝ) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hd2 : HasDerivAt (fun w : ℝ => (1 - w) ^ (-(k + 1 : ℤ)))
        ((-(k + 1 : ℤ) : ℝ) * (1 - x) ^ (-(k + 1 : ℤ) - 1) * (-1)) x :=
      (hasDerivAt_zpow (-(k + 1 : ℤ)) (1 - x) (Or.inl hne)).comp x hd1
    have hd3 := hd2.const_mul (k.factorial : ℝ)
    rw [hd3.deriv, Nat.factorial_succ]
    have hexp : -(k + 1 : ℤ) - 1 = -((k + 1 : ℕ) + 1 : ℤ) := by omega
    rw [hexp]
    push_cast
    ring

lemma sg_iteratedDeriv_div_one_sub (lam : ℝ) (k : ℕ) :
    iteratedDeriv k (fun w : ℝ => lam / (1 - w)) 0 = (k.factorial : ℝ) * lam := by
  have heq : (fun w : ℝ => lam / (1 - w)) = fun w : ℝ => lam * (1 - w)⁻¹ := by
    ext w; ring
  rw [heq, iteratedDeriv_const_mul_field, sg_iteratedDeriv_inv_one_sub_aux k 0 (by norm_num)]
  simp [mul_comm]

lemma sg_log_le_rpow_div {δ : ℝ} (hδ : 0 < δ) {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ u ^ δ / δ := by
  have hu0 : 0 < u := by linarith
  have h1 : Real.log (u ^ δ) ≤ u ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 δ)
  rw [Real.log_rpow hu0] at h1
  exact (le_div_iff₀' hδ).mpr (by linarith)

/-- Elementary exponential bound used in the final step of `sg_estermann_residue_lower`. -/
lemma sg_estermann_pow_bound {M β : ℝ} (hM : 1 ≤ M) (hβ_lo : 31 / 32 ≤ β) (hβ_hi : β < 1) :
    let N : ℕ := ⌈Real.log (68 * M) / Real.log (34 / 33 : ℝ)⌉₊
    (2 - β) ^ N ≤ 2 * (68 * M) ^ (35 * (1 - β)) := by
  intro N
  have hlog34_ge : (1 / 34 : ℝ) ≤ Real.log (34 / 33 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33 / 34)
    have hinv : Real.log (33 / 34 : ℝ) = -Real.log (34 / 33 : ℝ) := by
      rw [show (33 / 34 : ℝ) = (34 / 33 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hlog34_pos : 0 < Real.log (34 / 33 : ℝ) := by linarith
  have hlog68_pos : 0 < Real.log (68 * M) := Real.log_pos (by linarith)
  have hw0_pos : 0 < 2 - β := by linarith
  have hw0_exp : 2 - β ≤ Real.exp (1 - β) := by
    rw [show 2 - β = (1 - β) + 1 by ring]; exact Real.add_one_le_exp (1 - β)
  have hN_lt : (N : ℝ) ≤ 35 * Real.log (68 * M) + 1 := by
    have hceil : (N : ℝ) < Real.log (68 * M) / Real.log (34 / 33 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv : Real.log (68 * M) / Real.log (34 / 33 : ℝ) ≤ 34 * Real.log (68 * M) := by
      calc Real.log (68 * M) / Real.log (34 / 33 : ℝ)
          ≤ Real.log (68 * M) / (1 / 34) :=
            div_le_div_of_nonneg_left hlog68_pos.le (by norm_num) hlog34_ge
        _ = 34 * Real.log (68 * M) := by ring
    linarith
  have hexp_1β : Real.exp (1 - β) ≤ 2 := by
    have h12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.exp_le_exp.mpr (by linarith : 1 - β ≤ 1 / 2)).trans h12
  calc (2 - β) ^ N ≤ (Real.exp (1 - β)) ^ N := pow_le_pow_left₀ hw0_pos.le hw0_exp N
    _ = Real.exp ((N : ℝ) * (1 - β)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp ((35 * Real.log (68 * M) + 1) * (1 - β)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN_lt (by linarith))
    _ = Real.exp (Real.log (68 * M) * (35 * (1 - β)) + (1 - β)) := by congr 1; ring
    _ = (68 * M) ^ (35 * (1 - β)) * Real.exp (1 - β) := by
        rw [Real.exp_add, ← Real.rpow_def_of_pos (by linarith : 0 < 68 * M)]
    _ ≤ (68 * M) ^ (35 * (1 - β)) * 2 :=
        mul_le_mul_of_nonneg_left hexp_1β (Real.rpow_nonneg (by linarith) _)
    _ = 2 * (68 * M) ^ (35 * (1 - β)) := by ring

lemma sg_estermann_taylor_data {F H : ℂ → ℂ} {lam M β : ℝ}
    (hβ_lo : 31 / 32 ≤ β) (hβ_hi : β < 1)
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (2 : ℂ) (9 / 8)))
    (hH_bd : ∀ s ∈ Metric.ball (2 : ℂ) (9 / 8), ‖H s‖ ≤ M)
    (hH_eq : ∀ s ∈ Metric.ball (2 : ℂ) (9 / 8), s ≠ 1 → H s = F s - (lam : ℂ) / (s - 1)) :
    ∃ c : ℕ → ℝ,
      HasSum (fun k : ℕ => (2 - β) ^ k * c k) (H (β : ℂ)).re ∧
      (∀ k : ℕ, c k =
        iteratedDeriv k (fun w : ℝ => (F ((2 - w : ℝ) : ℂ)).re) 0 / (k.factorial : ℝ) - lam) ∧
      (∀ k : ℕ, |c k| ≤ M * (16 / 17 : ℝ) ^ k) := by
  let g : ℂ → ℂ := fun z => H ((2 : ℂ) - z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (9 / 8)) := by
    refine hH_diff.comp ((differentiable_const (2 : ℂ)).sub differentiable_id).differentiableOn ?_
    intro z hz
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
    simpa [sub_sub_cancel_left, norm_neg] using hz
  have hg_bd : ∀ z ∈ Metric.ball (0 : ℂ) (9 / 8), ‖g z‖ ≤ M := by
    intro z hz
    refine hH_bd ((2 : ℂ) - z) ?_
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
    simpa [sub_sub_cancel_left, norm_neg] using hz
  let R : NNReal := ⟨17 / 16, by norm_num⟩
  have hR_pos : (0 : NNReal) < R := by change (0 : ℝ) < 17 / 16; norm_num
  have hR_sub : Metric.closedBall (0 : ℂ) (R : ℝ) ⊆ Metric.ball (0 : ℂ) (9 / 8) := by
    intro z hz
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hz ⊢
    have : (R : ℝ) = 17 / 16 := rfl
    linarith
  have hpr : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 (R : ℝ)) 0 (R : ENNReal) :=
    (hg_diff.mono hR_sub).hasFPowerSeriesOnBall hR_pos
  set w₀ : ℝ := 2 - β
  have hw₀_pos : 0 < w₀ := by dsimp [w₀]; linarith
  have hw₀_mem : (w₀ : ℂ) ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hw₀_pos.le]
    have hlt : w₀ < (R : ℝ) := by change 2 - β < 17 / 16; linarith
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff (by change (0 : ℝ) < 17 / 16; norm_num) |>.mpr hlt
  have hcoeff_eq : ∀ k : ℕ,
      (cauchyPowerSeries g 0 (R : ℝ)).coeff k = iteratedDeriv k g 0 / (k.factorial : ℂ) := by
    intro k
    have hfs := hpr.factorial_smul (1 : ℂ) k
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul,
      nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfs
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact (eq_div_iff hfac_ne).mpr (by rw [mul_comm]; exact hfs)
  have hhas_c : HasSum (fun k : ℕ => ((w₀ : ℂ) ^ k) * (iteratedDeriv k g 0 / (k.factorial : ℂ)))
      (g (w₀ : ℂ)) := by
    have hs := hpr.hasSum hw₀_mem
    simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at hs
    refine hs.congr_fun fun k => ?_
    rw [hcoeff_eq k]
  let c : ℕ → ℝ := fun k => (iteratedDeriv k g 0).re / (k.factorial : ℝ)
  have hhas_re : HasSum (fun k : ℕ => w₀ ^ k * c k) (H (β : ℂ)).re := by
    have hgw : g (w₀ : ℂ) = H (β : ℂ) := by
      dsimp [g, w₀]; push_cast; ring_nf
    rw [← hgw]
    have hr := Complex.hasSum_re hhas_c
    refine hr.congr_fun fun k => ?_
    dsimp [c]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_natCast, div_eq_mul_inv,
      ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_zero]
  have hc_eq_b : ∀ k : ℕ,
      c k = iteratedDeriv k (fun w : ℝ => (F ((2 - w : ℝ) : ℂ)).re) 0 / (k.factorial : ℝ) - lam := by
    intro k
    have hre_g : (iteratedDeriv k g 0).re =
        iteratedDeriv k (fun w : ℝ => (g (w : ℂ)).re) 0 :=
      (sg_iteratedDeriv_re_comp_ofReal (by norm_num : (0 : ℝ) < 9 / 8) k g hg_diff 0
        (by norm_num)).symm
    have hF_ev : (fun w : ℝ => (F ((2 - w : ℝ) : ℂ)).re) =ᶠ[nhds (0 : ℝ)]
        fun w : ℝ => (g (w : ℂ)).re + lam / (1 - w) := by
      have hU : IsOpen {w : ℝ | |w| < 1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hU.mem_nhds (by norm_num : |(0 : ℝ)| < 1)] with w hw
      have hw1 : w < 1 := (abs_lt.mp hw).2
      have hw_ball : ((2 - w : ℝ) : ℂ) ∈ Metric.ball (2 : ℂ) (9 / 8) := by
        simp only [Metric.mem_ball, dist_eq_norm, Complex.ofReal_sub, Complex.ofReal_ofNat,
          sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        linarith
      have hw_ne1 : ((2 - w : ℝ) : ℂ) ≠ 1 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      have heq := hH_eq ((2 - w : ℝ) : ℂ) hw_ball hw_ne1
      have hg_val : g (w : ℂ) = H ((2 - w : ℝ) : ℂ) := by
        dsimp [g]; push_cast; rfl
      rw [hg_val, heq]
      have hsub1 : ((2 - w : ℝ) : ℂ) - 1 = ((1 - w : ℝ) : ℂ) := by push_cast; ring
      rw [hsub1, ← Complex.ofReal_div, Complex.sub_re, Complex.ofReal_re]
      ring
    have hg_smooth : ContDiffAt ℝ k (fun w : ℝ => (g (w : ℂ)).re) 0 := by
      have h_an : AnalyticAt ℂ g 0 :=
        hg_diff.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))
      have h_ofR : ContDiffAt ℝ (↑k) (fun w : ℝ => (w : ℂ)) 0 :=
        Complex.ofRealCLM.contDiff.contDiffAt
      have h_g : ContDiffAt ℝ (↑k) g ((0 : ℝ) : ℂ) := by
        simpa using (h_an.contDiffAt.restrict_scalars ℝ).of_le le_top
      have h_cd : ContDiffAt ℝ (↑k) (fun w : ℝ => g (w : ℂ)) 0 := h_g.comp 0 h_ofR
      exact Complex.reCLM.contDiff.contDiffAt.comp 0 h_cd
    have hpole_smooth : ContDiffAt ℝ k (fun w : ℝ => lam / (1 - w)) 0 := by
      have hden : ContDiffAt ℝ (↑k) (fun w : ℝ => (1 : ℝ) - w) 0 :=
        contDiffAt_const.sub contDiffAt_id
      exact contDiffAt_const.div hden (by norm_num)
    have hF_deriv_eq : iteratedDeriv k (fun w : ℝ => (F ((2 - w : ℝ) : ℂ)).re) 0 =
        iteratedDeriv k (fun w : ℝ => (g (w : ℂ)).re) 0 +
          iteratedDeriv k (fun w : ℝ => lam / (1 - w)) 0 := by
      rw [hF_ev.iteratedDeriv_eq]
      exact iteratedDeriv_add hg_smooth hpole_smooth
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp [c]
    rw [hre_g, hF_deriv_eq, sg_iteratedDeriv_div_one_sub]
    field_simp [hfac_ne]
    ring
  have hc_bd : ∀ k : ℕ, |c k| ≤ M * (16 / 17 : ℝ) ^ k := by
    intro k
    have hdiff_cl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) (R : ℝ)) := by
      refine ⟨hg_diff.mono (Metric.ball_subset_closedBall.trans hR_sub), ?_⟩
      exact (hg_diff.mono hR_sub).continuousOn.mono
        (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (R : ℝ), ‖g z‖ ≤ M := fun z hz =>
      hg_bd z (hR_sub (Metric.sphere_subset_closedBall hz))
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (by change (0 : ℝ) < 17 / 16; norm_num) hdiff_cl hsphere
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc |c k| = |(iteratedDeriv k g 0).re| / (k.factorial : ℝ) := by
          dsimp [c]; rw [abs_div, abs_of_pos hfac_pos]
      _ ≤ ‖iteratedDeriv k g 0‖ / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hfac_pos.le
      _ ≤ ((k.factorial : ℝ) * M / (R : ℝ) ^ k) / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right hcauchy hfac_pos.le
      _ = M * (16 / 17 : ℝ) ^ k := by
          have hRval : (R : ℝ) = 17 / 16 := rfl
          rw [hRval]
          field_simp [hfac_pos.ne']
          rw [div_pow, div_pow]
          field_simp
  exact ⟨c, hhas_re, hc_eq_b, hc_bd⟩

/-- **Pure Power-Series Estermann Residue Lower Bound**:
If `H` is holomorphic and bounded by `M ≥ 1` on `Metric.ball 2 (9 / 8)`, agrees with
`F s - lam / (s - 1)` away from `s = 1`, `F(2 - w)` has nonnegative Taylor coefficients at `w = 0`
with `(F 2).re ≥ 1`, and `(F β).re ≤ 0` for `31 / 32 ≤ β < 1`, then
`(1 / 4) * (1 - β) * (68 * M) ^ (-(35 * (1 - β))) ≤ lam`. -/
theorem sg_estermann_residue_lower {F H : ℂ → ℂ} {lam M β : ℝ}
    (hlam : 0 ≤ lam) (hM : 1 ≤ M) (hβ_lo : 31 / 32 ≤ β) (hβ_hi : β < 1)
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (2 : ℂ) (9 / 8)))
    (hH_bd : ∀ s ∈ Metric.ball (2 : ℂ) (9 / 8), ‖H s‖ ≤ M)
    (hH_eq : ∀ s ∈ Metric.ball (2 : ℂ) (9 / 8), s ≠ 1 → H s = F s - (lam : ℂ) / (s - 1))
    (hF2 : 1 ≤ (F (2 : ℂ)).re)
    (hF_deriv : ∀ k : ℕ, 0 ≤ iteratedDeriv k (fun w : ℝ => (F ((2 - w : ℝ) : ℂ)).re) 0)
    (hFβ : (F (β : ℂ)).re ≤ 0) :
    (1 / 4 : ℝ) * (1 - β) * (68 * M) ^ (-(35 * (1 - β))) ≤ lam := by
  obtain ⟨c, hhas_re, hc_eq_b, hc_bd⟩ :=
    sg_estermann_taylor_data hβ_lo hβ_hi hH_diff hH_bd hH_eq
  set w₀ : ℝ := 2 - β
  have hw₀_gt1 : 1 < w₀ := by dsimp [w₀]; linarith
  have hw₀_le : w₀ ≤ 33 / 32 := by dsimp [w₀]; linarith
  have hw₀_pos : 0 < w₀ := by linarith
  let b : ℕ → ℝ := fun k =>
    iteratedDeriv k (fun w : ℝ => (F ((2 - w : ℝ) : ℂ)).re) 0 / (k.factorial : ℝ)
  have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k => div_nonneg (hF_deriv k) (Nat.cast_nonneg _)
  have hb0 : 1 ≤ b 0 := by
    dsimp [b]
    simpa using hF2
  -- Pick cutoff N = ⌈log(68 * M) / log(34 / 33)⌉₊
  have hlog34_ge : (1 / 34 : ℝ) ≤ Real.log (34 / 33 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33 / 34)
    have hinv : Real.log (33 / 34 : ℝ) = -Real.log (34 / 33 : ℝ) := by
      rw [show (33 / 34 : ℝ) = (34 / 33 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hlog34_pos : 0 < Real.log (34 / 33 : ℝ) := by linarith
  have h68M_gt1 : 1 < 68 * M := by linarith
  have hlog68_pos : 0 < Real.log (68 * M) := Real.log_pos h68M_gt1
  let N : ℕ := ⌈Real.log (68 * M) / Real.log (34 / 33 : ℝ)⌉₊
  have hN_ge : Real.log (68 * M) / Real.log (34 / 33 : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : 1 ≤ N := by
    have h0 : 0 < Real.log (68 * M) / Real.log (34 / 33 : ℝ) := div_pos hlog68_pos hlog34_pos
    exact Nat.ceil_pos.mpr h0
  have htail_half : 34 * M * (33 / 34 : ℝ) ^ N ≤ 1 / 2 := by
    have h1 : Real.log (68 * M) ≤ (N : ℝ) * Real.log (34 / 33 : ℝ) :=
      (div_le_iff₀ hlog34_pos).mp hN_ge
    have h2 : 68 * M ≤ (34 / 33 : ℝ) ^ N := by
      rw [← Real.log_pow] at h1
      calc 68 * M = Real.exp (Real.log (68 * M)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (Real.log ((34 / 33 : ℝ) ^ N)) := Real.exp_le_exp.mpr h1
        _ = (34 / 33 : ℝ) ^ N := Real.exp_log (by positivity)
    have h3 : (33 / 34 : ℝ) ^ N ≤ 1 / (68 * M) := by
      have hinv : (33 / 34 : ℝ) ^ N = ((34 / 33 : ℝ) ^ N)⁻¹ := by
        rw [← inv_pow]; norm_num
      rw [hinv, one_div]
      exact inv_anti₀ (by linarith) h2
    calc 34 * M * (33 / 34 : ℝ) ^ N ≤ 34 * M * (1 / (68 * M)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 / 2 := by field_simp; ring
  -- Split HasSum at N and bound tail by 1/2
  have hsplit : ∑ k ∈ Finset.range N, w₀ ^ k * c k + ∑' j : ℕ, w₀ ^ (j + N) * c (j + N) =
      (H (β : ℂ)).re :=
    (hhas_re.summable.sum_add_tsum_nat_add N).trans hhas_re.tsum_eq
  have htail_bd : |∑' j : ℕ, w₀ ^ (j + N) * c (j + N)| ≤ 1 / 2 := by
    have hsum_tail : Summable (fun j : ℕ => w₀ ^ (j + N) * c (j + N)) :=
      (summable_nat_add_iff N).mpr hhas_re.summable
    have hgeom : Summable (fun j : ℕ => (M * (33 / 34 : ℝ) ^ N) * (33 / 34 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm : ∀ j : ℕ, ‖w₀ ^ (j + N) * c (j + N)‖ ≤
        (M * (33 / 34 : ℝ) ^ N) * (33 / 34 : ℝ) ^ j := by
      intro j
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw₀_pos.le _)]
      have hw16 : w₀ * (16 / 17 : ℝ) ≤ 33 / 34 := by linarith
      calc w₀ ^ (j + N) * |c (j + N)|
          ≤ w₀ ^ (j + N) * (M * (16 / 17 : ℝ) ^ (j + N)) :=
            mul_le_mul_of_nonneg_left (hc_bd (j + N)) (pow_nonneg hw₀_pos.le _)
        _ = M * (w₀ * (16 / 17 : ℝ)) ^ (j + N) := by rw [mul_pow]; ring
        _ ≤ M * (33 / 34 : ℝ) ^ (j + N) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw16 _) (by linarith)
        _ = (M * (33 / 34 : ℝ) ^ N) * (33 / 34 : ℝ) ^ j := by rw [pow_add]; ring
    have hnorm_le : ‖∑' j : ℕ, w₀ ^ (j + N) * c (j + N)‖ ≤
        ∑' j : ℕ, (M * (33 / 34 : ℝ) ^ N) * (33 / 34 : ℝ) ^ j :=
      (norm_tsum_le_tsum_norm hsum_tail.norm).trans (hsum_tail.norm.tsum_le_tsum hterm hgeom)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hnorm_le
    rw [Real.norm_eq_abs] at hnorm_le
    calc |∑' j : ℕ, w₀ ^ (j + N) * c (j + N)|
        ≤ M * (33 / 34 : ℝ) ^ N * (1 - 33 / 34 : ℝ)⁻¹ := hnorm_le
      _ = 34 * M * (33 / 34 : ℝ) ^ N := by norm_num; ring
      _ ≤ 1 / 2 := htail_half
  -- Lower bound the finite head sum and combine with (F β).re ≤ 0
  have hhead : 1 - lam * (w₀ ^ N - 1) / (1 - β) ≤ ∑ k ∈ Finset.range N, w₀ ^ k * c k := by
    have hrew : ∑ k ∈ Finset.range N, w₀ ^ k * c k =
        (∑ k ∈ Finset.range N, w₀ ^ k * b k) - lam * (∑ k ∈ Finset.range N, w₀ ^ k) := by
      simp_rw [hc_eq_b, mul_sub]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    have hb_ge1 : 1 ≤ ∑ k ∈ Finset.range N, w₀ ^ k * b k := by
      have h0mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      calc (1 : ℝ) ≤ w₀ ^ 0 * b 0 := by simpa using hb0
        _ ≤ ∑ k ∈ Finset.range N, w₀ ^ k * b k :=
            Finset.single_le_sum (fun k _ => mul_nonneg (pow_nonneg hw₀_pos.le _) (hb_nn k)) h0mem
    have hgeom_eq : ∑ k ∈ Finset.range N, w₀ ^ k = (w₀ ^ N - 1) / (1 - β) := by
      rw [geom_sum_eq (ne_of_gt hw₀_gt1)]
      have : w₀ - 1 = 1 - β := by dsimp [w₀]; ring
      rw [this]
    rw [hrew, hgeom_eq]
    linarith [show lam * ((w₀ ^ N - 1) / (1 - β)) = lam * (w₀ ^ N - 1) / (1 - β) by ring]
  have hH_β_eq : (H (β : ℂ)).re = (F (β : ℂ)).re + lam / (1 - β) := by
    have hβ_ball : (β : ℂ) ∈ Metric.ball (2 : ℂ) (9 / 8) := by
      simp only [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_neg (by linarith)]
      linarith
    have hβ_ne1 : (β : ℂ) ≠ 1 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have heq := hH_eq (β : ℂ) hβ_ball hβ_ne1
    rw [heq, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      Complex.sub_re, Complex.ofReal_re]
    have hneg : lam / (β - 1) = -(lam / (1 - β)) := by
      rw [show β - 1 = -(1 - β) by ring, div_neg]
    linarith
  have hlam_w0 : (1 / 2 : ℝ) * (1 - β) ≤ lam * w₀ ^ N := by
    have h1β_pos : 0 < 1 - β := by linarith
    have h_ineq : 1 / 2 ≤ lam * w₀ ^ N / (1 - β) := by
      have ht_lo := (abs_le.mp htail_bd).1
      have hcomb : (lam * (w₀ ^ N - 1) / (1 - β)) + lam / (1 - β) = lam * w₀ ^ N / (1 - β) := by
        field_simp [h1β_pos.ne']; ring
      linarith only [hsplit, hhead, hH_β_eq, hFβ, ht_lo, hcomb]
    exact (le_div_iff₀ h1β_pos).mp h_ineq
  have hw0_N_le : w₀ ^ N ≤ 2 * (68 * M) ^ (35 * (1 - β)) :=
    sg_estermann_pow_bound hM hβ_lo hβ_hi
  have hlam_ge : (1 / 2 : ℝ) * (1 - β) ≤ lam * (2 * (68 * M) ^ (35 * (1 - β))) :=
    hlam_w0.trans (mul_le_mul_of_nonneg_left hw0_N_le hlam)
  rw [Real.rpow_neg (by linarith only [hM] : 0 ≤ 68 * M)]
  have hpow_pos : 0 < (68 * M) ^ (35 * (1 - β)) := Real.rpow_pos_of_pos (by linarith only [hM]) _
  have hdiv : (1 / 2 : ℝ) * (1 - β) / (2 * (68 * M) ^ (35 * (1 - β))) ≤ lam :=
    (div_le_iff₀ (by positivity)).mpr hlam_ge
  calc (1 / 4 : ℝ) * (1 - β) * ((68 * M) ^ (35 * (1 - β)))⁻¹
      = (1 / 2 : ℝ) * (1 - β) / (2 * (68 * M) ^ (35 * (1 - β))) := by ring
    _ ≤ lam := hdiv

/-! ## Section 2: Euler-Factor Lower Bound and Character-Lift Transport -/

lemma sg_finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have hft := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hft (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (hfa.trans hfga)

lemma sg_prod_norm_dvd_le {q : ℕ} [NeZero q] (S : Finset Cyc5)
    (hS : ∀ p ∈ S, IsPrimary p ∧ Prime p ∧ p ∣ (q : Cyc5)) :
    (∏ p ∈ S, cyc5Norm p) ≤ q ^ 4 := by
  have hdvd : (∏ p ∈ S, p) ∣ (q : Cyc5) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha]
      have ha_spec := hS a (Finset.mem_insert_self a T)
      have hT_dvd := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hcop : IsCoprime a (∏ p ∈ T, p) := by
        refine IsCoprime.prod_right fun p hp => ?_
        have hp_spec := hS p (Finset.mem_insert_of_mem hp)
        refine (ha_spec.2.1.irreducible.coprime_iff_not_dvd).mpr fun hd => ?_
        rcases hd with ⟨u, hu⟩
        have hu_unit : IsUnit u :=
          (hp_spec.2.1.irreducible.isUnit_or_isUnit hu).resolve_left ha_spec.2.1.not_isUnit
        have hass : Associated a p := ⟨hu_unit.unit, by simpa using hu.symm⟩
        have hEq : a = p := by
          have := toPrimary_eq_of_associated hass
          rwa [toPrimary_eq_self ha_spec.1, toPrimary_eq_self hp_spec.1] at this
        exact ha (hEq ▸ hp)
      exact hcop.mul_dvd ha_spec.2.2 hT_dvd
  have hnorm_prod : cyc5Norm (∏ p ∈ S, p) = ∏ p ∈ S, cyc5Norm p := by
    classical
    clear hdvd hS
    induction S using Finset.induction_on with
    | empty => simp [cyc5Norm_one]
    | @insert a T ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, cyc5Norm_mul, ih]
  rw [← hnorm_prod]
  rcases hdvd with ⟨d, hd⟩
  have hq_ne : (q : Cyc5) ≠ 0 := by
    intro h0
    have := congrArg Cyc5.c0 h0
    simp only [Cyc5.natCast_c0, Cyc5.zero_c0] at this
    exact NeZero.ne q (by exact_mod_cast this)
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hd; exact hq_ne hd
  have hd_pos : 1 ≤ cyc5Norm d := cyc5Norm_pos hd_ne
  have hmul : cyc5Norm (q : Cyc5) = cyc5Norm (∏ p ∈ S, p) * cyc5Norm d := by
    rw [hd, cyc5Norm_mul]
  rw [cyc5Norm_natCast] at hmul
  calc cyc5Norm (∏ p ∈ S, p) = cyc5Norm (∏ p ∈ S, p) * 1 := (mul_one _).symm
    _ ≤ cyc5Norm (∏ p ∈ S, p) * cyc5Norm d := Nat.mul_le_mul_left _ hd_pos
    _ = q ^ 4 := hmul.symm

/-- Lower bound `c_e / q^ε ≤ ∏_{p ∈ S} (1 - 1 / N(p))` for any finite set `S` of distinct
primary primes dividing `q`. -/
lemma sg_euler_prod_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ c_e : ℝ, 0 < c_e ∧
      ∀ (q : ℕ) [NeZero q] (S : Finset Cyc5),
        (∀ p ∈ S, IsPrimary p ∧ Prime p ∧ p ∣ (q : Cyc5)) →
        c_e / (q : ℝ) ^ ε ≤ ∏ p ∈ S, (1 - 1 / (cyc5Norm p : ℝ)) := by
  let K : ℕ := max 5 ⌈8 / ε⌉₊
  refine ⟨(4 / 5 : ℝ) ^ (cPrimaryBall K).card, by positivity, fun q _ S hS => ?_⟩
  classical
  let Slo := S.filter (fun p => cyc5Norm p ≤ K)
  let Shi := S.filter (fun p => ¬ cyc5Norm p ≤ K)
  have hsplit : ∏ p ∈ S, (1 - 1 / (cyc5Norm p : ℝ)) =
      (∏ p ∈ Slo, (1 - 1 / (cyc5Norm p : ℝ))) * (∏ p ∈ Shi, (1 - 1 / (cyc5Norm p : ℝ))) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p => cyc5Norm p ≤ K) _).symm
  rw [hsplit]
  -- Low primes: each factor ≥ 4/5 and Slo ⊆ cPrimaryBall K
  have hlo : (4 / 5 : ℝ) ^ (cPrimaryBall K).card ≤ ∏ p ∈ Slo, (1 - 1 / (cyc5Norm p : ℝ)) := by
    have hsub : Slo ⊆ cPrimaryBall K := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact mem_cPrimaryBall.mpr ⟨(hS p hp'.1).1, hp'.2⟩
    have hcard : Slo.card ≤ (cPrimaryBall K).card := Finset.card_le_card hsub
    have hfac : ∀ p ∈ Slo, (4 / 5 : ℝ) ≤ 1 - 1 / (cyc5Norm p : ℝ) := by
      intro p hp
      have h5 : (5 : ℝ) ≤ (cyc5Norm p : ℝ) := by
        exact_mod_cast five_le_cyc5Norm_of_prime (hS p (Finset.mem_filter.mp hp).1).2.1
      have h15 : 1 / (cyc5Norm p : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5
      linarith
    calc (4 / 5 : ℝ) ^ (cPrimaryBall K).card
        ≤ (4 / 5 : ℝ) ^ Slo.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
      _ = ∏ _p ∈ Slo, (4 / 5 : ℝ) := by simp only [Finset.prod_const]
      _ ≤ ∏ p ∈ Slo, (1 - 1 / (cyc5Norm p : ℝ)) :=
          sg_finset_prod_le_prod Slo (fun _ _ => by norm_num) hfac
  -- High primes: each factor ≥ N(p)^(-ε/4), product ≥ (q^4)^(-ε/4) = q^(-ε)
  have hhi : 1 / (q : ℝ) ^ ε ≤ ∏ p ∈ Shi, (1 - 1 / (cyc5Norm p : ℝ)) := by
    have hfac : ∀ p ∈ Shi, (cyc5Norm p : ℝ) ^ (-(ε / 4)) ≤ 1 - 1 / (cyc5Norm p : ℝ) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hK_lt : K < cyc5Norm p := not_le.mp hp'.2
      have h5 : (5 : ℝ) ≤ (cyc5Norm p : ℝ) := by
        exact_mod_cast (le_trans (le_max_left 5 _) hK_lt.le)
      have h8ε : 8 / ε ≤ (cyc5Norm p : ℝ) := by
        have h1 : (⌈8 / ε⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 5 _
        have h2 : (K : ℝ) ≤ (cyc5Norm p : ℝ) := by exact_mod_cast hK_lt.le
        exact (Nat.le_ceil (8 / ε)).trans (h1.trans h2)
      set u : ℝ := (cyc5Norm p : ℝ)
      have hu_pos : 0 < u := by linarith
      have hu1_pos : 0 < u - 1 := by linarith
      have h1u_pos : 0 < 1 - 1 / u := by
        rw [show 1 - 1 / u = (u - 1) / u by field_simp [hu_pos.ne']]; positivity
      have hlog_step : Real.exp (-2 / u) ≤ 1 - 1 / u := by
        have hlog_inv : Real.log (u / (u - 1)) ≤ 2 / u := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hu1_pos)
          have h2 : u / (u - 1) - 1 = 1 / (u - 1) := by field_simp [hu1_pos.ne']; ring
          have h3 : 1 / (u - 1) ≤ 2 / u := by
            rw [div_le_div_iff₀ hu1_pos hu_pos]; linarith
          linarith
        have hneg : -Real.log (1 - 1 / u) = Real.log (u / (u - 1)) := by
          rw [← Real.log_inv, show (1 - 1 / u)⁻¹ = u / (u - 1) by field_simp [hu_pos.ne', hu1_pos.ne']]
        rw [← Real.exp_log h1u_pos]
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        linarith
      have hlog_u : 1 ≤ Real.log u := by
        have he : Real.exp 1 ≤ u := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) he
      have hexp_cmp : -(ε / 4) * Real.log u ≤ -2 / u := by
        have h2u : 2 / u ≤ ε / 4 := by
          rw [div_le_div_iff₀ hu_pos (by norm_num : (0 : ℝ) < 4)]
          have := (div_le_iff₀ hε).mp h8ε
          linarith
        rw [neg_div]
        nlinarith
      calc u ^ (-(ε / 4)) = Real.exp (Real.log u * (-(ε / 4))) := Real.rpow_def_of_pos hu_pos _
        _ = Real.exp (-(ε / 4) * Real.log u) := by ring_nf
        _ ≤ Real.exp (-2 / u) := Real.exp_le_exp.mpr hexp_cmp
        _ ≤ 1 - 1 / u := hlog_step
    have hprod_ge : (∏ p ∈ Shi, (cyc5Norm p : ℝ) ^ (-(ε / 4))) ≤
        ∏ p ∈ Shi, (1 - 1 / (cyc5Norm p : ℝ)) :=
      sg_finset_prod_le_prod Shi (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hfac
    have hprod_rpow : (∏ p ∈ Shi, (cyc5Norm p : ℝ) ^ (-(ε / 4))) =
        ((∏ p ∈ Shi, cyc5Norm p : ℕ) : ℝ) ^ (-(ε / 4)) := by
      have hgen : ∀ T : Finset Cyc5,
          (∏ p ∈ T, (cyc5Norm p : ℝ) ^ (-(ε / 4))) =
            ((∏ p ∈ T, cyc5Norm p : ℕ) : ℝ) ^ (-(ε / 4)) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a U ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
      exact hgen Shi
    have hprod_pos : 0 < ((∏ p ∈ Shi, cyc5Norm p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun p hp => cyc5Norm_pos (hS p (Finset.mem_filter.mp hp).1).1.1
    have hprod_le_q4 : ((∏ p ∈ Shi, cyc5Norm p : ℕ) : ℝ) ≤ (q : ℝ) ^ 4 := by
      exact_mod_cast sg_prod_norm_dvd_le Shi fun p hp => hS p (Finset.mem_filter.mp hp).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hq_rpow : 1 / (q : ℝ) ^ ε = ((q : ℝ) ^ 4) ^ (-(ε / 4)) := by
      rw [← Real.rpow_natCast (q : ℝ) 4, ← Real.rpow_mul hq_pos.le, one_div, ← Real.rpow_neg hq_pos.le]
      congr 1; ring
    have hanti : ((q : ℝ) ^ 4) ^ (-(ε / 4)) ≤ ((∏ p ∈ Shi, cyc5Norm p : ℕ) : ℝ) ^ (-(ε / 4)) :=
      Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le_q4 (by linarith)
    calc 1 / (q : ℝ) ^ ε = ((q : ℝ) ^ 4) ^ (-(ε / 4)) := hq_rpow
      _ ≤ ((∏ p ∈ Shi, cyc5Norm p : ℕ) : ℝ) ^ (-(ε / 4)) := hanti
      _ = ∏ p ∈ Shi, (cyc5Norm p : ℝ) ^ (-(ε / 4)) := hprod_rpow.symm
      _ ≤ ∏ p ∈ Shi, (1 - 1 / (cyc5Norm p : ℝ)) := hprod_ge
  calc (4 / 5 : ℝ) ^ (cPrimaryBall K).card / (q : ℝ) ^ ε
      = (4 / 5 : ℝ) ^ (cPrimaryBall K).card * (1 / (q : ℝ) ^ ε) := by ring
    _ ≤ (∏ p ∈ Slo, (1 - 1 / (cyc5Norm p : ℝ))) * (∏ p ∈ Shi, (1 - 1 / (cyc5Norm p : ℝ))) :=
        mul_le_mul hlo hhi (by positivity) (Finset.prod_nonneg fun p hp => by
          have h5 : (5 : ℝ) ≤ (cyc5Norm p : ℝ) := by
            exact_mod_cast five_le_cyc5Norm_of_prime (hS p (Finset.mem_filter.mp hp).1).2.1
          have : 1 / (cyc5Norm p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith)

/-- Transport a character `χ : hecke_Char q₁` along an equality of moduli `q₁ = q₂`. -/
def sg_castChar {a b : ℕ} (h : a = b) (χ : hecke_Char a) : hecke_Char b :=
  h ▸ χ

lemma sg_castChar_ne_one {a b : ℕ} (h : a = b) {χ : hecke_Char a} (hχ : χ ≠ 1) :
    sg_castChar h χ ≠ 1 := by
  subst h; exact hχ

lemma sg_castChar_sq_eq_one {a b : ℕ} (h : a = b) {χ : hecke_Char a} (hsq : χ ^ 2 = 1) :
    (sg_castChar h χ) ^ 2 = 1 := by
  subst h; exact hsq

lemma sg_castChar_charEval {a b : ℕ} (h : a = b) (χ : hecke_Char a) (x : Cyc5) :
    hecke_charEval (sg_castChar h χ) x = hecke_charEval χ x := by
  subst h; rfl

lemma sg_castChar_LFunction {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) (χ : hecke_Char a)
    (s : ℂ) :
    hecke_LFunction b (sg_castChar h χ) 0 0 0 s = hecke_LFunction a χ 0 0 0 s := by
  subst h; rfl

/-- Lift `χ₂ : hecke_Char q₂` to modulus `q₁ * q₂`. -/
noncomputable def sg_liftRight (q₁ q₂ : ℕ) (χ₂ : hecke_Char q₂) : hecke_Char (q₁ * q₂) :=
  sg_castChar (Nat.mul_comm q₂ q₁) (hecke_liftChar q₂ q₁ χ₂)

lemma sg_liftRight_ne_one (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] {χ₂ : hecke_Char q₂}
    (hχ₂ : χ₂ ≠ 1) :
    sg_liftRight q₁ q₂ χ₂ ≠ 1 :=
  sg_castChar_ne_one _ (hecke_liftChar_ne_one q₂ q₁ hχ₂)

lemma sg_liftRight_sq_eq_one (q₁ q₂ : ℕ) {χ₂ : hecke_Char q₂} (hsq : χ₂ ^ 2 = 1) :
    (sg_liftRight q₁ q₂ χ₂) ^ 2 = 1 :=
  sg_castChar_sq_eq_one _ (hecke_liftChar_sq_eq_one q₂ q₁ hsq)

lemma sg_liftRight_unit_trivial (q₁ q₂ : ℕ) {χ₂ : hecke_Char q₂} {u : Cyc5} (hu : IsUnit u)
    (hχu : hecke_charEval χ₂ u = 1) :
    hecke_charEval (sg_liftRight q₁ q₂ χ₂) u = 1 := by
  rw [sg_liftRight, sg_castChar_charEval]
  exact hecke_liftChar_unit_trivial q₂ q₁ hu hχu

open scoped Classical in
lemma sg_liftRight_LFunction_eq (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (χ₂ : hecke_Char q₂)
    (hχ₂ : χ₂ ≠ 1) (hneg : hecke_charEval χ₂ negZeta = 1)
    (hphi : hecke_charEval χ₂ Cyc5.phiUnit = 1) {s : ℂ} (hs : 3 / 4 < s.re) :
    hecke_LFunction (q₁ * q₂) (sg_liftRight q₁ q₂ χ₂) 0 0 0 s =
      hecke_LFunction q₂ χ₂ 0 0 0 s *
        ∏ p ∈ (cPrimeDivisors (q₁ : Cyc5)).filter (fun p => ¬ p ∣ (q₂ : Cyc5)),
          (1 - hecke_charEval χ₂ p * (cyc5Norm p : ℂ) ^ (-s)) := by
  have : NeZero (q₂ * q₁) := inferInstance
  rw [sg_liftRight, sg_castChar_LFunction (Nat.mul_comm q₂ q₁)]
  exact hecke_LFunction_lift_eq q₂ q₁ χ₂ hχ₂ hneg hphi hs

/-! ## Section 3: Holomorphic Bounds on `Metric.ball 2 (9 / 8)` -/

lemma sg_ball_re_and_norm {s : ℂ} (hs : s ∈ Metric.ball (2 : ℂ) (9 / 8)) :
    7 / 8 ≤ s.re ∧ ‖s‖ ≤ 4 := by
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hre : |s.re - 2| ≤ ‖s - 2‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - 2)
  have hre_lo : 7 / 8 ≤ s.re := by linarith [(abs_le.mp (hre.trans hs.le)).1]
  have hnorm : ‖s‖ ≤ 4 := by
    have htri := norm_add_le (s - 2) (2 : ℂ)
    rw [sub_add_cancel] at htri
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  exact ⟨hre_lo, hnorm⟩

/-- Holomorphic `dslope` bound on `Metric.ball 2 (9 / 8)` via convex MVT. -/
lemma sg_dslope_ball_bound {g : ℂ → ℂ} {D_g : ℝ}
    (hg_diff : DifferentiableOn ℂ g {s : ℂ | 3 / 4 < s.re})
    (hg_deriv : ∀ s : ℂ, 7 / 8 ≤ s.re → ‖s‖ ≤ 4 → ‖deriv g s‖ ≤ D_g) :
    DifferentiableOn ℂ (dslope g 1) (Metric.ball (2 : ℂ) (9 / 8)) ∧
      ∀ s ∈ Metric.ball (2 : ℂ) (9 / 8), ‖dslope g 1 s‖ ≤ D_g := by
  have hball_sub : Metric.ball (2 : ℂ) (9 / 8) ⊆ {s : ℂ | 3 / 4 < s.re} := fun s hs =>
    lt_of_lt_of_le (by norm_num : (3 / 4 : ℝ) < 7 / 8) (sg_ball_re_and_norm hs).1
  have h1_mem : (1 : ℂ) ∈ Metric.ball (2 : ℂ) (9 / 8) := by
    rw [Metric.mem_ball, dist_eq_norm]
    norm_num
  have hdiff : DifferentiableOn ℂ (dslope g 1) (Metric.ball (2 : ℂ) (9 / 8)) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds h1_mem)).mpr
      (hg_diff.mono hball_sub)
  refine ⟨hdiff, fun s hs => ?_⟩
  by_cases hs1 : s = 1
  · subst hs1
    rw [dslope_same]
    exact hg_deriv 1 (by norm_num) (by norm_num)
  · rw [dslope_of_ne g hs1, slope_def_field]
    let K : Set ℂ := {z : ℂ | 7 / 8 ≤ z.re ∧ ‖z‖ ≤ 4}
    have hK_conv : Convex ℝ K := by
      have h1 : Convex ℝ {z : ℂ | (7 / 8 : ℝ) ≤ z.re} := by
        intro x hx y hy a b ha hb hab
        have hx' : (7 / 8 : ℝ) ≤ x.re := hx
        have hy' : (7 / 8 : ℝ) ≤ y.re := hy
        show (7 / 8 : ℝ) ≤ (a • x + b • y).re
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith only [hx', hy', ha, hb, hab]
      have h2 : Convex ℝ {z : ℂ | ‖z‖ ≤ (4 : ℝ)} := by
        simpa [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : ℂ) (4 : ℝ)
      exact h1.inter h2
    have hK_diff : ∀ z ∈ K, DifferentiableAt ℂ g z := fun z hz =>
      hg_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (lt_of_lt_of_le (by norm_num : (3 / 4 : ℝ) < 7 / 8) hz.1))
    have h1K : (1 : ℂ) ∈ K := ⟨by norm_num, by norm_num⟩
    have hsK : s ∈ K := sg_ball_re_and_norm hs
    have hmvt := hK_conv.norm_image_sub_le_of_norm_deriv_le hK_diff
      (fun z hz => hg_deriv z hz.1 hz.2) h1K hsK
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hmvt

/-- Construct the pole-subtracted holomorphic function `H` on `Metric.ball 2 (9 / 8)` for
`F(s) = hecke_LFunction Q 1 0 0 0 s * g(s)`. -/
lemma sg_product_pole_holo {Q : ℕ} [NeZero Q] {g : ℂ → ℂ} {B_g D_g C_reg : ℝ}
    (hCreg : ∀ (q : ℕ) [NeZero q] (s : ℂ), 7 / 8 ≤ s.re →
      ‖hecke_LFunction_reg q s‖ ≤ C_reg * (q : ℝ) ^ 4 * (1 + ‖s‖))
    (_hBg0 : 0 ≤ B_g) (_hDg0 : 0 ≤ D_g)
    (hg_diff : DifferentiableOn ℂ g {s : ℂ | 3 / 4 < s.re})
    (hg_im1 : (g 1).im = 0)
    (hg_bd : ∀ s : ℂ, 7 / 8 ≤ s.re → ‖s‖ ≤ 4 → ‖g s‖ ≤ B_g)
    (hg_deriv : ∀ s : ℂ, 7 / 8 ≤ s.re → ‖s‖ ≤ 4 → ‖deriv g s‖ ≤ D_g) :
    let H : ℂ → ℂ := fun s =>
      hecke_LFunction_reg Q s * g s + hecke_mainCoeff Q 1 0 0 0 * dslope g 1 s
    let lam : ℝ := (hecke_mainCoeff Q 1 0 0 0).re * (g 1).re
    DifferentiableOn ℂ H (Metric.ball (2 : ℂ) (9 / 8)) ∧
    (∀ s ∈ Metric.ball (2 : ℂ) (9 / 8),
      ‖H s‖ ≤ 5 * C_reg * (Q : ℝ) ^ 4 * B_g + cyc5Rho * D_g) ∧
    (∀ s ∈ Metric.ball (2 : ℂ) (9 / 8), s ≠ 1 →
      H s = hecke_LFunction Q 1 0 0 0 s * g s - (lam : ℂ) / (s - 1)) := by
  intro H lam
  have hball_sub : Metric.ball (2 : ℂ) (9 / 8) ⊆ {s : ℂ | 3 / 4 < s.re} := fun s hs =>
    lt_of_lt_of_le (by norm_num : (3 / 4 : ℝ) < 7 / 8) (sg_ball_re_and_norm hs).1
  have hds := sg_dslope_ball_bound hg_diff hg_deriv
  have hH_diff : DifferentiableOn ℂ H (Metric.ball (2 : ℂ) (9 / 8)) := by
    have hreg := (hecke_LFunction_reg_differentiableOn Q).mono hball_sub
    exact (hreg.mul (hg_diff.mono hball_sub)).add ((differentiableOn_const _).mul hds.1)
  have hmc_norm : ‖hecke_mainCoeff Q 1 0 0 0‖ ≤ cyc5Rho := by
    rw [hecke_mainCoeff_principal, Complex.norm_real,
      Real.norm_of_nonneg (by have := cyc5Rho_pos; positivity)]
    have htot : (cTotientNat Q : ℝ) ≤ (Q : ℝ) ^ 4 := by exact_mod_cast hecke_cTotientNat_le Q
    have hQpos : (0 : ℝ) < (Q : ℝ) ^ 4 := by
      have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
      positivity
    have hdiv : (cTotientNat Q : ℝ) / (Q : ℝ) ^ 4 ≤ 1 := (div_le_one hQpos).mpr htot
    have hrho := cyc5Rho_pos.le
    nlinarith
  have hH_bd : ∀ s ∈ Metric.ball (2 : ℂ) (9 / 8),
      ‖H s‖ ≤ 5 * C_reg * (Q : ℝ) ^ 4 * B_g + cyc5Rho * D_g := by
    intro s hs
    have hsn := sg_ball_re_and_norm hs
    have hreg_s := hCreg Q s hsn.1
    have h1s : 1 + ‖s‖ ≤ 5 := by linarith [hsn.2]
    have hreg_le : ‖hecke_LFunction_reg Q s‖ ≤ 5 * C_reg * (Q : ℝ) ^ 4 := by
      have hCreg_nn : 0 ≤ C_reg * (Q : ℝ) ^ 4 := by
        have h := hCreg Q 2 (by norm_num)
        have hpos : 0 < 1 + ‖(2 : ℂ)‖ := by positivity
        have hnn : 0 ≤ ‖hecke_LFunction_reg Q 2‖ := norm_nonneg _
        nlinarith
      calc ‖hecke_LFunction_reg Q s‖ ≤ C_reg * (Q : ℝ) ^ 4 * (1 + ‖s‖) := hreg_s
        _ ≤ C_reg * (Q : ℝ) ^ 4 * 5 := mul_le_mul_of_nonneg_left h1s hCreg_nn
        _ = 5 * C_reg * (Q : ℝ) ^ 4 := by ring
    have hg_s := hg_bd s hsn.1 hsn.2
    have hds_s := hds.2 s hs
    dsimp [H]
    calc ‖hecke_LFunction_reg Q s * g s + hecke_mainCoeff Q 1 0 0 0 * dslope g 1 s‖
        ≤ ‖hecke_LFunction_reg Q s * g s‖ + ‖hecke_mainCoeff Q 1 0 0 0 * dslope g 1 s‖ :=
          norm_add_le _ _
      _ = ‖hecke_LFunction_reg Q s‖ * ‖g s‖ + ‖hecke_mainCoeff Q 1 0 0 0‖ * ‖dslope g 1 s‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (5 * C_reg * (Q : ℝ) ^ 4) * B_g + cyc5Rho * D_g := by
          exact add_le_add
            (mul_le_mul hreg_le hg_s (norm_nonneg _) (le_trans (norm_nonneg _) hreg_le))
            (mul_le_mul hmc_norm hds_s (norm_nonneg _) cyc5Rho_pos.le)
      _ = 5 * C_reg * (Q : ℝ) ^ 4 * B_g + cyc5Rho * D_g := by ring
  have hlam_eq : (lam : ℂ) = hecke_mainCoeff Q 1 0 0 0 * g 1 := by
    dsimp [lam]
    have hg1_eq : ((g 1).re : ℂ) = g 1 := by
      apply Complex.ext <;> simp [hg_im1]
    have hmc_eq : ((hecke_mainCoeff Q 1 0 0 0).re : ℂ) = hecke_mainCoeff Q 1 0 0 0 := by
      rw [hecke_mainCoeff_principal, Complex.ofReal_re]
    rw [Complex.ofReal_mul, hmc_eq, hg1_eq]
  have hH_eq : ∀ s ∈ Metric.ball (2 : ℂ) (9 / 8), s ≠ 1 →
      H s = hecke_LFunction Q 1 0 0 0 s * g s - (lam : ℂ) / (s - 1) := by
    intro s _ hs1
    dsimp [H]
    rw [← hecke_LFunction_sub_pole_eq_reg Q hs1, dslope_of_ne g hs1, slope_def_field, hlam_eq]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hne]
    ring
  exact ⟨hH_diff, hH_bd, hH_eq⟩

/-! ## Section 4: Existence of `δ` with `ζ_K(1 - δ) < 0` and Landau-Siegel Cases -/

lemma sg_cTotientNat_one : cTotientNat 1 = 1 := by
  have h1 := hecke_cTotientNat_pos (q := 1) le_rfl
  have h2 := hecke_cTotientNat_le 1
  omega

lemma sg_mainCoeff_one : hecke_mainCoeff 1 1 0 0 0 = (cyc5Rho : ℂ) := by
  rw [hecke_mainCoeff_principal, sg_cTotientNat_one]
  simp

lemma sg_exists_delta_zeta_neg :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      (hecke_LFunction 1 1 0 0 0 ((1 - δ : ℝ) : ℂ)).re < 0 := by
  have hcont : ContinuousAt (fun x : ℝ => (hecke_LFunction_mul_sub_one 1 (x : ℂ)).re) 1 := by
    have h1_mem : ((1 : ℝ) : ℂ) ∈ {s : ℂ | (3 / 4 : ℝ) < s.re} := by
      show (3 / 4 : ℝ) < ((1 : ℝ) : ℂ).re; simp; norm_num
    have hd := (hecke_LFunction_mul_sub_one_differentiableOn 1).continuousOn.continuousAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1_mem)
    exact Complex.continuous_re.continuousAt.comp (hd.comp Complex.continuous_ofReal.continuousAt)
  have hval : (hecke_LFunction_mul_sub_one 1 ((1 : ℝ) : ℂ)).re = cyc5Rho := by
    simp [hecke_LFunction_mul_sub_one_at_one, sg_mainCoeff_one]
  have hmem : {y : ℝ | 0 < y} ∈ nhds ((hecke_LFunction_mul_sub_one 1 ((1 : ℝ) : ℂ)).re) := by
    rw [hval]; exact isOpen_lt continuous_const continuous_id |>.mem_nhds cyc5Rho_pos
  have hpre := hcont.preimage_mem_nhds hmem
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨δ₁, hδ₁, hball⟩ := hpre
  refine ⟨δ₁, hδ₁, fun δ hδ0 hδ1 => ?_⟩
  have h1δ_mem : 1 - δ ∈ Metric.ball (1 : ℝ) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ0]
    exact hδ1
  have hpos : 0 < (hecke_LFunction_mul_sub_one 1 ((1 - δ : ℝ) : ℂ)).re := hball h1δ_mem
  have hne : ((1 - δ : ℝ) : ℂ) ≠ 1 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hmul := hecke_mul_sub_one_LFunction_eq 1 hne
  rw [← hmul] at hpos
  have hsub : ((1 - δ : ℝ) : ℂ) - 1 = ((-δ : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hpos
  nlinarith

/-- Case 1 of Landau-Siegel: no real quadratic unit-trivial character has a real zero in `[1 - δ, 1)`. -/
lemma sg_case_no_zero
    (hL1pos : ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q),
      χ ≠ 1 → χ ^ 2 = 1 →
      (∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) →
      0 < (hecke_LFunction q χ 0 0 0 1).re)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ_small : δ ≤ 1 / 64) (hδ_ε : 140 * δ ≤ ε)
    (hzeta_neg : (hecke_LFunction 1 1 0 0 0 ((1 - δ : ℝ) : ℂ)).re < 0)
    (hno_zero : ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q) (β : ℝ),
      χ ≠ 1 → χ ^ 2 = 1 →
      (∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) →
      1 - δ ≤ β → β < 1 → hecke_LFunction q χ 0 0 0 (β : ℂ) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q),
        χ ≠ 1 → χ ^ 2 = 1 →
        (∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) →
        c / (q : ℝ) ^ ε ≤ ‖hecke_LFunction q χ 0 0 0 1‖ := by
  obtain ⟨C_L, hCL, hLb⟩ := hecke_LFunction_bound
  obtain ⟨C_d, hCd, hdb⟩ := hecke_LFunction_deriv_bound
  obtain ⟨C_reg, hCreg, hregb⟩ := hecke_LFunction_reg_bound
  have hrho := cyc5Rho_pos
  let C_2 : ℝ := max 1 (5 * C_reg * (25 * C_L) + cyc5Rho * (25 * C_d))
  have hC2_ge1 : 1 ≤ C_2 := le_max_left _ _
  let c : ℝ := (1 / 4 : ℝ) * δ * (68 * C_2) ^ (-(35 * δ)) / cyc5Rho
  refine ⟨c, by positivity, fun q _ χ hχ hsq hunit => ?_⟩
  have hneg : hecke_charEval χ negZeta = 1 := hunit negZeta isUnit_negZeta
  have hphi : hecke_charEval χ Cyc5.phiUnit = 1 := hunit Cyc5.phiUnit isUnit_phiUnit
  have hne : ¬(χ = 1 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) := fun h => hχ h.1
  -- Show (L_q(1 - δ, χ)).re > 0 via IVT on [1 - δ, 1]
  have hL1_pos : 0 < (hecke_LFunction q χ 0 0 0 1).re := hL1pos q χ hχ hsq hunit
  have hL_1δ_pos : 0 < (hecke_LFunction q χ 0 0 0 ((1 - δ : ℝ) : ℂ)).re := by
    by_contra hle
    push Not at hle
    have hcont : ContinuousOn (fun x : ℝ => (hecke_LFunction q χ 0 0 0 (x : ℂ)).re)
        (Set.Icc (1 - δ) 1) := by
      have hd : ContinuousOn (hecke_LFunction q χ 0 0 0) {s : ℂ | 3 / 4 < s.re} :=
        (hecke_LFunction_differentiableOn q χ 0 0 0 hne).continuousOn
      refine Complex.continuous_re.continuousOn.comp (hd.comp Complex.continuous_ofReal.continuousOn ?_)
        (fun _ _ => Set.mem_univ _)
      intro x hx
      simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
      linarith [hx.1]
    have h0mem : (0 : ℝ) ∈ Set.Icc (hecke_LFunction q χ 0 0 0 ((1 - δ : ℝ) : ℂ)).re
        (hecke_LFunction q χ 0 0 0 ((1 : ℝ) : ℂ)).re := by
      exact ⟨hle, by simpa using hL1_pos.le⟩
    obtain ⟨β, hβ_mem, hβ_re⟩ := intermediate_value_Icc (by linarith : 1 - δ ≤ 1) hcont h0mem
    have hβ_lt : β < 1 := by
      rcases lt_or_eq_of_le hβ_mem.2 with hlt | rfl
      · exact hlt
      · exfalso; simp at hβ_re; linarith
    have hβ_im : (hecke_LFunction q χ 0 0 0 (β : ℂ)).im = 0 :=
      hecke_LFunction_im_eq_zero χ hsq hneg hphi (by linarith [hβ_mem.1])
    have hβ_zero : hecke_LFunction q χ 0 0 0 (β : ℂ) = 0 :=
      Complex.ext (by simpa using hβ_re) (by simpa using hβ_im)
    exact hno_zero q χ β hχ hsq hunit hβ_mem.1 hβ_lt hβ_zero
  -- Set up 2-factor Estermann product F₀(s) = ζ_K(s) * L_q(s, χ)
  let g : ℂ → ℂ := hecke_LFunction q χ 0 0 0
  let F₀ : ℂ → ℂ := fun s => hecke_LFunction 1 1 0 0 0 s * g s
  have hg_im1 : (g 1).im = 0 := by
    simpa [g] using hecke_LFunction_im_eq_zero χ hsq hneg hphi (σ := 1) (by norm_num)
  have hg_bd : ∀ s : ℂ, 7 / 8 ≤ s.re → ‖s‖ ≤ 4 → ‖g s‖ ≤ 25 * C_L * (q : ℝ) ^ 4 := by
    intro s hs1 hs2
    have hb := hLb q χ 0 0 0 s hne hs1
    simp only [Int.cast_zero, abs_zero, add_zero] at hb
    have hP : (1 + ‖s‖) ^ 2 ≤ 25 := by nlinarith [norm_nonneg s]
    calc ‖g s‖ ≤ C_L * (q : ℝ) ^ 4 * (1 + ‖s‖) ^ 2 := hb
      _ ≤ C_L * (q : ℝ) ^ 4 * 25 := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = 25 * C_L * (q : ℝ) ^ 4 := by ring
  have hg_deriv : ∀ s : ℂ, 7 / 8 ≤ s.re → ‖s‖ ≤ 4 → ‖deriv g s‖ ≤ 25 * C_d * (q : ℝ) ^ 4 := by
    intro s hs1 hs2
    have hb := hdb q χ 0 0 0 s hne hs1
    simp only [Int.cast_zero, abs_zero, add_zero] at hb
    have hP : (1 + ‖s‖) ^ 2 ≤ 25 := by nlinarith [norm_nonneg s]
    calc ‖deriv g s‖ ≤ C_d * (q : ℝ) ^ 4 * (1 + ‖s‖) ^ 2 := hb
      _ ≤ C_d * (q : ℝ) ^ 4 * 25 := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = 25 * C_d * (q : ℝ) ^ 4 := by ring
  have hholo := sg_product_pole_holo (Q := 1) hregb (by positivity) (by positivity)
    (hecke_LFunction_differentiableOn q χ 0 0 0 hne) hg_im1 hg_bd hg_deriv
  set H₀ : ℂ → ℂ := fun s =>
    hecke_LFunction_reg 1 s * g s + hecke_mainCoeff 1 1 0 0 0 * dslope g 1 s
  set lam₀ : ℝ := (hecke_mainCoeff 1 1 0 0 0).re * (g 1).re
  have hlam₀_eq : lam₀ = cyc5Rho * (hecke_LFunction q χ 0 0 0 1).re := by
    dsimp [lam₀, g]; rw [sg_mainCoeff_one, Complex.ofReal_re]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq4_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := one_le_pow₀ hq1
  have hH₀_bd : ∀ s ∈ Metric.ball (2 : ℂ) (9 / 8), ‖H₀ s‖ ≤ C_2 * (q : ℝ) ^ 4 := by
    intro s hs
    calc ‖H₀ s‖ ≤ 5 * C_reg * (1 : ℝ) ^ 4 * (25 * C_L * (q : ℝ) ^ 4) +
            cyc5Rho * (25 * C_d * (q : ℝ) ^ 4) := hholo.2.1 s hs
      _ = (5 * C_reg * (25 * C_L) + cyc5Rho * (25 * C_d)) * (q : ℝ) ^ 4 := by ring
      _ ≤ C_2 * (q : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  -- Nonnegative Taylor coefficients at s = 2 from hecke_twoFactor_iteratedDeriv_ge
  have h2fac := hecke_twoFactor_iteratedDeriv_ge χ hsq hneg hphi
  have hF₀_ev : (fun w : ℝ => (F₀ ((2 - w : ℝ) : ℂ)).re) =ᶠ[nhds (0 : ℝ)]
      fun w : ℝ => (hecke_LSeries 1 1 0 0 0 ((2 - w : ℝ) : ℂ) *
        hecke_LSeries q χ 0 0 0 ((2 - w : ℝ) : ℂ)).re := by
    have hU : IsOpen {w : ℝ | w < 1} := isOpen_lt continuous_id continuous_const
    filter_upwards [hU.mem_nhds (by norm_num : (0 : ℝ) < 1)] with w hw
    have hw1 : (1 : ℝ) < (((2 - w : ℝ) : ℂ)).re := by simp; linarith
    dsimp [F₀, g]
    rw [hecke_LFunction_eq_LSeries 1 1 0 0 0 hw1, hecke_LFunction_eq_LSeries q χ 0 0 0 hw1]
  have hF₀_2 : 1 ≤ (F₀ (2 : ℂ)).re := by
    have h0 := hF₀_ev.eq_of_nhds
    simpa using h2fac.1.trans_eq h0.symm
  have hF₀_deriv : ∀ k : ℕ, 0 ≤ iteratedDeriv k (fun w : ℝ => (F₀ ((2 - w : ℝ) : ℂ)).re) 0 := by
    intro k
    rw [hF₀_ev.iteratedDeriv_eq]
    exact (h2fac.2.1 k).trans (h2fac.2.2 k)
  -- (F₀ (1 - δ)).re ≤ 0
  have hF₀_neg : (F₀ ((1 - δ : ℝ) : ℂ)).re ≤ 0 := by
    have him1 : (hecke_LFunction 1 1 0 0 0 ((1 - δ : ℝ) : ℂ)).im = 0 :=
      hecke_LFunction_im_eq_zero (1 : hecke_Char 1) (by simp)
        (by rw [hecke_charEval_principal]; simp [isCoprime_one_right])
        (by rw [hecke_charEval_principal]; simp [isCoprime_one_right]) (by linarith)
    have him2 : (g ((1 - δ : ℝ) : ℂ)).im = 0 :=
      hecke_LFunction_im_eq_zero χ hsq hneg hphi (by linarith)
    dsimp [F₀]
    rw [Complex.mul_re, him1, him2, mul_zero, sub_zero]
    exact (mul_neg_of_neg_of_pos hzeta_neg hL_1δ_pos).le
  have hest := sg_estermann_residue_lower (F := F₀) (H := H₀) (lam := lam₀)
    (M := C_2 * (q : ℝ) ^ 4) (β := 1 - δ)
    (by rw [hlam₀_eq]; positivity) (by nlinarith) (by linarith) (by linarith)
    hholo.1 hH₀_bd hholo.2.2 hF₀_2 hF₀_deriv hF₀_neg
  rw [hlam₀_eq, show 1 - (1 - δ) = δ by ring] at hest
  have hpow_split : (68 * (C_2 * (q : ℝ) ^ 4)) ^ (-(35 * δ)) =
      (68 * C_2) ^ (-(35 * δ)) * (q : ℝ) ^ (-(140 * δ)) := by
    rw [show 68 * (C_2 * (q : ℝ) ^ 4) = (68 * C_2) * (q : ℝ) ^ 4 by ring,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (q : ℝ) 4, ← Real.rpow_mul (by linarith)]
    congr 2; ring
  rw [hpow_split, ← mul_assoc] at hest
  have hq_exp : (q : ℝ) ^ (-ε) ≤ (q : ℝ) ^ (-(140 * δ)) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hre_ge : c / (q : ℝ) ^ ε ≤ (hecke_LFunction q χ 0 0 0 1).re := by
    dsimp [c]
    rw [div_div, div_le_iff₀ (by positivity)]
    calc (1 / 4 : ℝ) * δ * (68 * C_2) ^ (-(35 * δ))
        = ((1 / 4 : ℝ) * δ * (68 * C_2) ^ (-(35 * δ)) * (q : ℝ) ^ (-ε)) * (q : ℝ) ^ ε := by
            rw [mul_assoc ((1 / 4 : ℝ) * δ * (68 * C_2) ^ (-(35 * δ))),
              ← Real.rpow_add (by linarith : (0 : ℝ) < q), neg_add_cancel,
              Real.rpow_zero, mul_one]
      _ ≤ ((1 / 4 : ℝ) * δ * (68 * C_2) ^ (-(35 * δ)) * (q : ℝ) ^ (-(140 * δ))) * (q : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_exp (by positivity)) (by positivity)
      _ ≤ (cyc5Rho * (hecke_LFunction q χ 0 0 0 1).re) * (q : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right hest (by positivity)
      _ = (hecke_LFunction q χ 0 0 0 1).re * (cyc5Rho * (q : ℝ) ^ ε) := by ring
  exact hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

open scoped Classical in
/-- Helper for Euler product bounds at `s = 1` for lifted real quadratic characters. -/
lemma sg_lift_L1_re_bounds {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ : hecke_Char q₁)
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (hneg : hecke_charEval χ negZeta = 1)
    (hphi : hecke_charEval χ Cyc5.phiUnit = 1)
    (hL1_nn : 0 ≤ (hecke_LFunction q₁ χ 0 0 0 1).re) :
    (hecke_LFunction q₁ χ 0 0 0 1).re *
        (∏ p ∈ (cPrimeDivisors (q₂ : Cyc5)).filter (fun p => ¬ p ∣ (q₁ : Cyc5)),
          (1 - 1 / (cyc5Norm p : ℝ))) ≤
      (hecke_LFunction (q₁ * q₂) (hecke_liftChar q₁ q₂ χ) 0 0 0 1).re ∧
    (hecke_LFunction (q₁ * q₂) (hecke_liftChar q₁ q₂ χ) 0 0 0 1).re ≤
      (hecke_LFunction q₁ χ 0 0 0 1).re * (2 : ℝ) ^ (cPrimeDivisors (q₂ : Cyc5)).card := by
  let D := (cPrimeDivisors (q₂ : Cyc5)).filter (fun p => ¬ p ∣ (q₁ : Cyc5))
  have hlift := hecke_LFunction_lift_eq q₁ q₂ χ hχ hneg hphi (s := 1) (by norm_num)
  have hfac_real : ∀ p ∈ D,
      (1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-(1 : ℂ))) =
        ((1 - (hecke_charEval χ p).re / (cyc5Norm p : ℝ) : ℝ) : ℂ) := by
    intro p _
    have him : (hecke_charEval χ p).im = 0 := hecke_charEval_im_eq_zero_of_sq_eq_one hsq p
    have hre_eq : hecke_charEval χ p = ((hecke_charEval χ p).re : ℂ) :=
      Complex.ext rfl (by simpa using him)
    conv_lhs => rw [hre_eq]
    rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, div_eq_mul_inv]
  have hprod_real : (∏ p ∈ D, (1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-(1 : ℂ)))) =
      ((∏ p ∈ D, (1 - (hecke_charEval χ p).re / (cyc5Norm p : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl hfac_real
  have hL_im : (hecke_LFunction q₁ χ 0 0 0 1).im = 0 :=
    hecke_LFunction_im_eq_zero χ hsq hneg hphi (σ := 1) (by norm_num)
  have hre_eq : (hecke_LFunction (q₁ * q₂) (hecke_liftChar q₁ q₂ χ) 0 0 0 1).re =
      (hecke_LFunction q₁ χ 0 0 0 1).re *
        ∏ p ∈ D, (1 - (hecke_charEval χ p).re / (cyc5Norm p : ℝ)) := by
    rw [hlift, hprod_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre_eq]
  have hq2_ne : (q₂ : Cyc5) ≠ 0 := by
    intro h0; have := congrArg Cyc5.c0 h0
    simp only [Cyc5.natCast_c0, Cyc5.zero_c0] at this
    exact NeZero.ne q₂ (by exact_mod_cast this)
  have hfac_bds : ∀ p ∈ D,
      (0 ≤ 1 - 1 / (cyc5Norm p : ℝ)) ∧
      (1 - 1 / (cyc5Norm p : ℝ) ≤ 1 - (hecke_charEval χ p).re / (cyc5Norm p : ℝ)) ∧
      (1 - (hecke_charEval χ p).re / (cyc5Norm p : ℝ) ≤ 2) := by
    intro p hp
    have hdiv := (mem_cPrimeDivisors hq2_ne).mp (Finset.mem_filter.mp hp).1
    have h5 : (5 : ℝ) ≤ (cyc5Norm p : ℝ) := by exact_mod_cast five_le_cyc5Norm_of_prime hdiv.2.1
    have hre_mem := hecke_charEval_re_mem_of_sq_eq_one hsq p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre_mem
    have hre_bd : -1 ≤ (hecke_charEval χ p).re ∧ (hecke_charEval χ p).re ≤ 1 := by
      rcases hre_mem with h | h | h <;> rw [h] <;> norm_num
    have h1N : 1 / (cyc5Norm p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    refine ⟨by linarith, ?_, ?_⟩
    · have hdiv_le : (hecke_charEval χ p).re / (cyc5Norm p : ℝ) ≤ 1 / (cyc5Norm p : ℝ) :=
        div_le_div_of_nonneg_right hre_bd.2 (by linarith)
      linarith
    · have hdiv_ge : -(1 : ℝ) ≤ (hecke_charEval χ p).re / (cyc5Norm p : ℝ) := by
        calc -(1 : ℝ) ≤ -(1 / (cyc5Norm p : ℝ)) := by linarith
          _ = (-1) / (cyc5Norm p : ℝ) := by ring
          _ ≤ (hecke_charEval χ p).re / (cyc5Norm p : ℝ) :=
              div_le_div_of_nonneg_right hre_bd.1 (by linarith)
      linarith
  constructor
  · exact mul_le_mul_of_nonneg_left
      (sg_finset_prod_le_prod D (fun p hp => (hfac_bds p hp).1) (fun p hp => (hfac_bds p hp).2.1))
      hL1_nn
  · have hprod_le : (∏ p ∈ D, (1 - (hecke_charEval χ p).re / (cyc5Norm p : ℝ))) ≤
        (2 : ℝ) ^ (cPrimeDivisors (q₂ : Cyc5)).card := by
      have hcard : D.card ≤ (cPrimeDivisors (q₂ : Cyc5)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      calc ∏ p ∈ D, (1 - (hecke_charEval χ p).re / (cyc5Norm p : ℝ))
          ≤ ∏ _p ∈ D, (2 : ℝ) :=
            sg_finset_prod_le_prod D
              (fun p hp => (hfac_bds p hp).1.trans (hfac_bds p hp).2.1)
              (fun p hp => (hfac_bds p hp).2.2)
        _ = (2 : ℝ) ^ D.card := by simp
        _ ≤ (2 : ℝ) ^ (cPrimeDivisors (q₂ : Cyc5)).card :=
            pow_le_pow_right₀ (by norm_num) hcard
    exact mul_le_mul_of_nonneg_left hprod_le hL1_nn

open scoped Classical in
/-- Case 2 of Landau-Siegel: fixed exceptional zero `(q₁, χ₁, β₁)` with `1 - δ ≤ β₁ < 1`. -/
lemma sg_case_with_zero
    (hL1pos : ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q),
      χ ≠ 1 → χ ^ 2 = 1 →
      (∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) →
      0 < (hecke_LFunction q χ 0 0 0 1).re)
    {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ_small : δ ≤ 1 / 64) (hδ_ε : 560 * δ ≤ ε₀ / 2)
    {q₁ : ℕ} [NeZero q₁] {χ₁ : hecke_Char q₁} {β₁ : ℝ}
    (hχ₁ : χ₁ ≠ 1) (hsq₁ : χ₁ ^ 2 = 1)
    (hunit₁ : ∀ u : Cyc5, IsUnit u → hecke_charEval χ₁ u = 1)
    (hβ₁_lo : 1 - δ ≤ β₁) (hβ₁_hi : β₁ < 1)
    (hβ₁_zero : hecke_LFunction q₁ χ₁ 0 0 0 (β₁ : ℂ) = 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q₂ : ℕ) [NeZero q₂] (χ₂ : hecke_Char q₂),
        χ₂ ≠ 1 → χ₂ ^ 2 = 1 →
        (∀ u : Cyc5, IsUnit u → hecke_charEval χ₂ u = 1) →
        c / (q₂ : ℝ) ^ ε₀ ≤ ‖hecke_LFunction q₂ χ₂ 0 0 0 1‖ := by
  obtain ⟨c_e, hc_e, heuler⟩ := sg_euler_prod_lower hε₀
  obtain ⟨C_L, hCL, hLb⟩ := hecke_LFunction_bound
  obtain ⟨C_d, hCd, hdb⟩ := hecke_LFunction_deriv_bound
  obtain ⟨C_reg, hCreg, hregb⟩ := hecke_LFunction_reg_bound
  obtain ⟨C_log, hClog, hlogb⟩ := hecke_LFunction_one_log_bound
  have hneg₁ : hecke_charEval χ₁ negZeta = 1 := hunit₁ negZeta isUnit_negZeta
  have hphi₁ : hecke_charEval χ₁ Cyc5.phiUnit = 1 := hunit₁ Cyc5.phiUnit isUnit_phiUnit
  have hL1_χ₁ : 0 < (hecke_LFunction q₁ χ₁ 0 0 0 1).re := hL1pos q₁ χ₁ hχ₁ hsq₁ hunit₁
  have hrho := cyc5Rho_pos
  have h1β_pos : 0 < 1 - β₁ := by linarith
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  let P₁ : ℝ := (2 : ℝ) ^ (cPrimeDivisors (q₁ : Cyc5)).card
  have hP₁_pos : 0 < P₁ := by positivity
  -- Constant for Subcase 2a (χ₁' = χ₂')
  let c_2a : ℝ := (hecke_LFunction q₁ χ₁ 0 0 0 1).re * c_e / P₁
  have hc2a_pos : 0 < c_2a := by positivity
  -- Constants for Subcase 2b (χ₁' ≠ χ₂')
  let B_L : ℝ := 25 * C_L
  let B_d : ℝ := 25 * C_d
  let C_4 : ℝ := max 1 (5 * C_reg * B_L ^ 3 + cyc5Rho * (3 * B_L ^ 2 * B_d))
  have hC4_ge1 : 1 ≤ C_4 := le_max_left _ _
  let C_l : ℝ := (1 + Real.log (q₁ : ℝ) + 4 / ε₀) ^ 2
  have hCl_pos : 0 < C_l := by positivity
  let c_2b : ℝ := (1 / 4 : ℝ) * (1 - β₁) *
      (68 * C_4 * (q₁ : ℝ) ^ 16) ^ (-(35 * (1 - β₁))) / (cyc5Rho * C_log ^ 2 * C_l * P₁)
  have hc2b_pos : 0 < c_2b := by positivity
  refine ⟨min c_2a c_2b, lt_min hc2a_pos hc2b_pos, fun q₂ _ χ₂ hχ₂ hsq₂ hunit₂ => ?_⟩
  have hneg₂ : hecke_charEval χ₂ negZeta = 1 := hunit₂ negZeta isUnit_negZeta
  have hphi₂ : hecke_charEval χ₂ Cyc5.phiUnit = 1 := hunit₂ Cyc5.phiUnit isUnit_phiUnit
  have hL1_χ₂ : 0 < (hecke_LFunction q₂ χ₂ 0 0 0 1).re := hL1pos q₂ χ₂ hχ₂ hsq₂ hunit₂
  have hq₂_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by linarith
  let Q : ℕ := q₁ * q₂
  have : NeZero Q := inferInstance
  let χ₁' : hecke_Char Q := hecke_liftChar q₁ q₂ χ₁
  let χ₂' : hecke_Char Q := sg_liftRight q₁ q₂ χ₂
  have hχ₁'_ne : χ₁' ≠ 1 := hecke_liftChar_ne_one q₁ q₂ hχ₁
  have hχ₂'_ne : χ₂' ≠ 1 := sg_liftRight_ne_one q₁ q₂ hχ₂
  have hχ₁'_sq : χ₁' ^ 2 = 1 := hecke_liftChar_sq_eq_one q₁ q₂ hsq₁
  have hχ₂'_sq : χ₂' ^ 2 = 1 := sg_liftRight_sq_eq_one q₁ q₂ hsq₂
  have hχ₁'_unit : ∀ u : Cyc5, IsUnit u → hecke_charEval χ₁' u = 1 := fun u hu =>
    hecke_liftChar_unit_trivial q₁ q₂ hu (hunit₁ u hu)
  have hχ₂'_unit : ∀ u : Cyc5, IsUnit u → hecke_charEval χ₂' u = 1 := fun u hu =>
    sg_liftRight_unit_trivial q₁ q₂ hu (hunit₂ u hu)
  have hL_χ₂'_le : (hecke_LFunction Q χ₂' 0 0 0 1).re ≤
      (hecke_LFunction q₂ χ₂ 0 0 0 1).re * P₁ := by
    have hb := (sg_lift_L1_re_bounds (q₁ := q₂) (q₂ := q₁) χ₂ hχ₂ hsq₂ hneg₂ hphi₂ hL1_χ₂.le).2
    have htr : hecke_LFunction Q χ₂' 0 0 0 1 =
        hecke_LFunction (q₂ * q₁) (hecke_liftChar q₂ q₁ χ₂) 0 0 0 1 := by
      dsimp [Q, χ₂', sg_liftRight]
      exact sg_castChar_LFunction (Nat.mul_comm q₂ q₁) (hecke_liftChar q₂ q₁ χ₂) 1
    rw [htr]
    exact hb
  -- Case split on χ₁' = χ₂' vs χ₁' ≠ χ₂'
  have hre_bound : min c_2a c_2b / (q₂ : ℝ) ^ ε₀ ≤ (hecke_LFunction q₂ χ₂ 0 0 0 1).re := by
    by_cases heq_χ : χ₁' = χ₂'
    · -- Subcase 2a: χ₁' = χ₂'
      have hb₁ := (sg_lift_L1_re_bounds (q₁ := q₁) (q₂ := q₂) χ₁ hχ₁ hsq₁ hneg₁ hphi₁ hL1_χ₁.le).1
      have hq2_ne : (q₂ : Cyc5) ≠ 0 := by
        intro h0; have := congrArg Cyc5.c0 h0
        simp only [Cyc5.natCast_c0, Cyc5.zero_c0] at this
        exact NeZero.ne q₂ (by exact_mod_cast this)
      have heul := heuler q₂ ((cPrimeDivisors (q₂ : Cyc5)).filter (fun p => ¬ p ∣ (q₁ : Cyc5)))
        (fun p hp => (mem_cPrimeDivisors hq2_ne).mp (Finset.mem_filter.mp hp).1)
      have hlow : (hecke_LFunction q₁ χ₁ 0 0 0 1).re * (c_e / (q₂ : ℝ) ^ ε₀) ≤
          (hecke_LFunction Q χ₂' 0 0 0 1).re := by
        rw [← heq_χ]
        exact (mul_le_mul_of_nonneg_left heul hL1_χ₁.le).trans hb₁
      have h2a : c_2a / (q₂ : ℝ) ^ ε₀ ≤ (hecke_LFunction q₂ χ₂ 0 0 0 1).re := by
        dsimp [c_2a]
        rw [div_div, div_le_iff₀ (by positivity)]
        have hcomb := hlow.trans hL_χ₂'_le
        have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hq₂_pos.le ε₀)
        have hcancel : (hecke_LFunction q₁ χ₁ 0 0 0 1).re * (c_e / (q₂ : ℝ) ^ ε₀) * (q₂ : ℝ) ^ ε₀ =
            (hecke_LFunction q₁ χ₁ 0 0 0 1).re * c_e := by
          have hne : (q₂ : ℝ) ^ ε₀ ≠ 0 := (Real.rpow_pos_of_pos hq₂_pos ε₀).ne'
          field_simp [hne]
        linarith [show (hecke_LFunction q₂ χ₂ 0 0 0 1).re * P₁ * (q₂ : ℝ) ^ ε₀ =
          (hecke_LFunction q₂ χ₂ 0 0 0 1).re * (P₁ * (q₂ : ℝ) ^ ε₀) by ring]
      exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans h2a
    · -- Subcase 2b: χ₁' ≠ χ₂', apply 4-factor Estermann product at β₁
      let χ₁₂' : hecke_Char Q := χ₁' * χ₂'
      have hχ₁₂'_ne : χ₁₂' ≠ 1 := by
        intro h1
        apply heq_χ
        calc χ₁' = χ₁' * 1 := (mul_one _).symm
          _ = χ₁' * (χ₁' * χ₂') := by rw [← h1]
          _ = χ₁' ^ 2 * χ₂' := by rw [sq, mul_assoc]
          _ = χ₂' := by rw [hχ₁'_sq, one_mul]
      have hχ₁₂'_sq : χ₁₂' ^ 2 = 1 := by dsimp [χ₁₂']; rw [mul_pow, hχ₁'_sq, hχ₂'_sq, one_mul]
      have hχ₁₂'_unit : ∀ u : Cyc5, IsUnit u → hecke_charEval χ₁₂' u = 1 := fun u hu => by
        dsimp [χ₁₂']; rw [hecke_charEval_mul_char, hχ₁'_unit u hu, hχ₂'_unit u hu, mul_one]
      have hne1 : ¬(χ₁' = 1 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) := fun h => hχ₁'_ne h.1
      have hne2 : ¬(χ₂' = 1 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) := fun h => hχ₂'_ne h.1
      have hne12 : ¬(χ₁₂' = 1 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) := fun h => hχ₁₂'_ne h.1
      let g₁ : ℂ → ℂ := hecke_LFunction Q χ₁' 0 0 0
      let g₂ : ℂ → ℂ := hecke_LFunction Q χ₂' 0 0 0
      let g₃ : ℂ → ℂ := hecke_LFunction Q χ₁₂' 0 0 0
      let g : ℂ → ℂ := fun s => g₁ s * g₂ s * g₃ s
      let F : ℂ → ℂ := fun s => hecke_LFunction Q 1 0 0 0 s * g s
      have hL_bd_one : ∀ (ψ : hecke_Char Q), ψ ≠ 1 → ∀ s : ℂ, 7 / 8 ≤ s.re → ‖s‖ ≤ 4 →
          ‖hecke_LFunction Q ψ 0 0 0 s‖ ≤ B_L * (Q : ℝ) ^ 4 ∧
          ‖deriv (hecke_LFunction Q ψ 0 0 0) s‖ ≤ B_d * (Q : ℝ) ^ 4 := by
        intro ψ hψ s hs1 hs2
        have hneψ : ¬(ψ = 1 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) := fun h => hψ h.1
        have h1 := hLb Q ψ 0 0 0 s hneψ hs1
        have h2 := hdb Q ψ 0 0 0 s hneψ hs1
        simp only [Int.cast_zero, abs_zero, add_zero] at h1 h2
        have hP : (1 + ‖s‖) ^ 2 ≤ 25 := by nlinarith [norm_nonneg s]
        constructor
        · calc ‖hecke_LFunction Q ψ 0 0 0 s‖ ≤ C_L * (Q : ℝ) ^ 4 * 25 :=
                h1.trans (mul_le_mul_of_nonneg_left hP (by positivity))
            _ = B_L * (Q : ℝ) ^ 4 := by dsimp [B_L]; ring
        · calc ‖deriv (hecke_LFunction Q ψ 0 0 0) s‖ ≤ C_d * (Q : ℝ) ^ 4 * 25 :=
                h2.trans (mul_le_mul_of_nonneg_left hP (by positivity))
            _ = B_d * (Q : ℝ) ^ 4 := by dsimp [B_d]; ring
      have hg_diff : DifferentiableOn ℂ g {s : ℂ | 3 / 4 < s.re} :=
        ((hecke_LFunction_differentiableOn Q χ₁' 0 0 0 hne1).mul
          (hecke_LFunction_differentiableOn Q χ₂' 0 0 0 hne2)).mul
          (hecke_LFunction_differentiableOn Q χ₁₂' 0 0 0 hne12)
      have hg_bd : ∀ s : ℂ, 7 / 8 ≤ s.re → ‖s‖ ≤ 4 → ‖g s‖ ≤ B_L ^ 3 * (Q : ℝ) ^ 12 := by
        intro s hs1 hs2
        have b1 := (hL_bd_one χ₁' hχ₁'_ne s hs1 hs2).1
        have b2 := (hL_bd_one χ₂' hχ₂'_ne s hs1 hs2).1
        have b3 := (hL_bd_one χ₁₂' hχ₁₂'_ne s hs1 hs2).1
        dsimp [g]
        rw [norm_mul, norm_mul]
        calc ‖g₁ s‖ * ‖g₂ s‖ * ‖g₃ s‖
            ≤ (B_L * (Q : ℝ) ^ 4) * (B_L * (Q : ℝ) ^ 4) * (B_L * (Q : ℝ) ^ 4) :=
              mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) (by positivity)) b3
                (norm_nonneg _) (by positivity)
          _ = B_L ^ 3 * (Q : ℝ) ^ 12 := by ring
      have hg_deriv : ∀ s : ℂ, 7 / 8 ≤ s.re → ‖s‖ ≤ 4 →
          ‖deriv g s‖ ≤ 3 * B_L ^ 2 * B_d * (Q : ℝ) ^ 12 := by
        intro s hs1 hs2
        have hopen : IsOpen {z : ℂ | 3 / 4 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have hmem : {z : ℂ | 3 / 4 < z.re} ∈ nhds s := hopen.mem_nhds (by show (3 / 4 : ℝ) < s.re; linarith)
        have hd1 := ((hecke_LFunction_differentiableOn Q χ₁' 0 0 0 hne1).differentiableAt hmem).hasDerivAt
        have hd2 := ((hecke_LFunction_differentiableOn Q χ₂' 0 0 0 hne2).differentiableAt hmem).hasDerivAt
        have hd3 := ((hecke_LFunction_differentiableOn Q χ₁₂' 0 0 0 hne12).differentiableAt hmem).hasDerivAt
        have hdg : HasDerivAt g
            ((deriv g₁ s * g₂ s + g₁ s * deriv g₂ s) * g₃ s + (g₁ s * g₂ s) * deriv g₃ s) s :=
          (hd1.mul hd2).mul hd3
        rw [hdg.deriv]
        have b1 := hL_bd_one χ₁' hχ₁'_ne s hs1 hs2
        have b2 := hL_bd_one χ₂' hχ₂'_ne s hs1 hs2
        have b3 := hL_bd_one χ₁₂' hχ₁₂'_ne s hs1 hs2
        have ht1 : ‖deriv g₁ s * g₂ s * g₃ s‖ ≤ B_L ^ 2 * B_d * (Q : ℝ) ^ 12 := by
          rw [norm_mul, norm_mul]
          calc ‖deriv g₁ s‖ * ‖g₂ s‖ * ‖g₃ s‖
              ≤ (B_d * (Q : ℝ) ^ 4) * (B_L * (Q : ℝ) ^ 4) * (B_L * (Q : ℝ) ^ 4) :=
                mul_le_mul (mul_le_mul b1.2 b2.1 (norm_nonneg _) (by positivity)) b3.1
                  (norm_nonneg _) (by positivity)
            _ = B_L ^ 2 * B_d * (Q : ℝ) ^ 12 := by ring
        have ht2 : ‖g₁ s * deriv g₂ s * g₃ s‖ ≤ B_L ^ 2 * B_d * (Q : ℝ) ^ 12 := by
          rw [norm_mul, norm_mul]
          calc ‖g₁ s‖ * ‖deriv g₂ s‖ * ‖g₃ s‖
              ≤ (B_L * (Q : ℝ) ^ 4) * (B_d * (Q : ℝ) ^ 4) * (B_L * (Q : ℝ) ^ 4) :=
                mul_le_mul (mul_le_mul b1.1 b2.2 (norm_nonneg _) (by positivity)) b3.1
                  (norm_nonneg _) (by positivity)
            _ = B_L ^ 2 * B_d * (Q : ℝ) ^ 12 := by ring
        have ht3 : ‖g₁ s * g₂ s * deriv g₃ s‖ ≤ B_L ^ 2 * B_d * (Q : ℝ) ^ 12 := by
          rw [norm_mul, norm_mul]
          calc ‖g₁ s‖ * ‖g₂ s‖ * ‖deriv g₃ s‖
              ≤ (B_L * (Q : ℝ) ^ 4) * (B_L * (Q : ℝ) ^ 4) * (B_d * (Q : ℝ) ^ 4) :=
                mul_le_mul (mul_le_mul b1.1 b2.1 (norm_nonneg _) (by positivity)) b3.2
                  (norm_nonneg _) (by positivity)
            _ = B_L ^ 2 * B_d * (Q : ℝ) ^ 12 := by ring
        have hrew : (deriv g₁ s * g₂ s + g₁ s * deriv g₂ s) * g₃ s + (g₁ s * g₂ s) * deriv g₃ s =
            (deriv g₁ s * g₂ s * g₃ s + g₁ s * deriv g₂ s * g₃ s) + g₁ s * g₂ s * deriv g₃ s := by ring
        rw [hrew]
        calc ‖(deriv g₁ s * g₂ s * g₃ s + g₁ s * deriv g₂ s * g₃ s) + g₁ s * g₂ s * deriv g₃ s‖
            ≤ ‖deriv g₁ s * g₂ s * g₃ s + g₁ s * deriv g₂ s * g₃ s‖ +
              ‖g₁ s * g₂ s * deriv g₃ s‖ := norm_add_le _ _
          _ ≤ (‖deriv g₁ s * g₂ s * g₃ s‖ + ‖g₁ s * deriv g₂ s * g₃ s‖) +
              ‖g₁ s * g₂ s * deriv g₃ s‖ := by gcongr; exact norm_add_le _ _
          _ ≤ 3 * B_L ^ 2 * B_d * (Q : ℝ) ^ 12 := by linarith
      have him1 : (g₁ 1).im = 0 :=
        hecke_LFunction_im_eq_zero χ₁' hχ₁'_sq (hχ₁'_unit negZeta isUnit_negZeta)
          (hχ₁'_unit Cyc5.phiUnit isUnit_phiUnit) (σ := 1) (by norm_num)
      have him2 : (g₂ 1).im = 0 :=
        hecke_LFunction_im_eq_zero χ₂' hχ₂'_sq (hχ₂'_unit negZeta isUnit_negZeta)
          (hχ₂'_unit Cyc5.phiUnit isUnit_phiUnit) (σ := 1) (by norm_num)
      have him3 : (g₃ 1).im = 0 :=
        hecke_LFunction_im_eq_zero χ₁₂' hχ₁₂'_sq (hχ₁₂'_unit negZeta isUnit_negZeta)
          (hχ₁₂'_unit Cyc5.phiUnit isUnit_phiUnit) (σ := 1) (by norm_num)
      have hg_im1 : (g 1).im = 0 := by
        dsimp [g]; simp [Complex.mul_im, him1, him2, him3]
      have hg_re1 : (g 1).re = (g₁ 1).re * (g₂ 1).re * (g₃ 1).re := by
        dsimp [g]; simp [Complex.mul_re, Complex.mul_im, him1, him2, him3]
      have hholo := sg_product_pole_holo (Q := Q) hregb (by positivity) (by positivity)
        hg_diff hg_im1 hg_bd hg_deriv
      set H : ℂ → ℂ := fun s =>
        hecke_LFunction_reg Q s * g s + hecke_mainCoeff Q 1 0 0 0 * dslope g 1 s
      set lam : ℝ := (hecke_mainCoeff Q 1 0 0 0).re * (g 1).re
      have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
      have hQ4_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 4 := one_le_pow₀ hQ_ge1
      have hQ16_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 16 := one_le_pow₀ hQ_ge1
      have hH_bd : ∀ s ∈ Metric.ball (2 : ℂ) (9 / 8), ‖H s‖ ≤ C_4 * (Q : ℝ) ^ 16 := by
        intro s hs
        have h12 : (Q : ℝ) ^ 12 ≤ (Q : ℝ) ^ 16 := pow_le_pow_right₀ hQ_ge1 (by omega)
        calc ‖H s‖ ≤ 5 * C_reg * (Q : ℝ) ^ 4 * (B_L ^ 3 * (Q : ℝ) ^ 12) +
                cyc5Rho * (3 * B_L ^ 2 * B_d * (Q : ℝ) ^ 12) := hholo.2.1 s hs
          _ ≤ 5 * C_reg * B_L ^ 3 * (Q : ℝ) ^ 16 +
                cyc5Rho * (3 * B_L ^ 2 * B_d) * (Q : ℝ) ^ 16 := by
              have hA : 5 * C_reg * (Q : ℝ) ^ 4 * (B_L ^ 3 * (Q : ℝ) ^ 12) =
                  5 * C_reg * B_L ^ 3 * (Q : ℝ) ^ 16 := by ring
              have hB : cyc5Rho * (3 * B_L ^ 2 * B_d * (Q : ℝ) ^ 12) ≤
                  cyc5Rho * (3 * B_L ^ 2 * B_d) * (Q : ℝ) ^ 16 := by
                rw [show cyc5Rho * (3 * B_L ^ 2 * B_d * (Q : ℝ) ^ 12) =
                  cyc5Rho * (3 * B_L ^ 2 * B_d) * (Q : ℝ) ^ 12 by ring]
                exact mul_le_mul_of_nonneg_left h12 (by positivity)
              linarith
          _ = (5 * C_reg * B_L ^ 3 + cyc5Rho * (3 * B_L ^ 2 * B_d)) * (Q : ℝ) ^ 16 := by ring
          _ ≤ C_4 * (Q : ℝ) ^ 16 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      -- Nonnegative Taylor coefficients at s = 2 from hecke_fourFactor_iteratedDeriv_nonneg
      have h4fac := hecke_fourFactor_iteratedDeriv_nonneg χ₁' χ₂'
        hχ₁'_sq (hχ₁'_unit negZeta isUnit_negZeta) (hχ₁'_unit Cyc5.phiUnit isUnit_phiUnit)
        hχ₂'_sq (hχ₂'_unit negZeta isUnit_negZeta) (hχ₂'_unit Cyc5.phiUnit isUnit_phiUnit)
      have hF_ev : (fun w : ℝ => (F ((2 - w : ℝ) : ℂ)).re) =ᶠ[nhds (0 : ℝ)]
          fun w : ℝ => (hecke_LSeries Q 1 0 0 0 ((2 - w : ℝ) : ℂ) *
            hecke_LSeries Q χ₁' 0 0 0 ((2 - w : ℝ) : ℂ) *
            hecke_LSeries Q χ₂' 0 0 0 ((2 - w : ℝ) : ℂ) *
            hecke_LSeries Q (χ₁' * χ₂') 0 0 0 ((2 - w : ℝ) : ℂ)).re := by
        have hU : IsOpen {w : ℝ | w < 1} := isOpen_lt continuous_id continuous_const
        filter_upwards [hU.mem_nhds (by norm_num : (0 : ℝ) < 1)] with w hw
        have hw1 : (1 : ℝ) < (((2 - w : ℝ) : ℂ)).re := by simp; linarith
        dsimp [F, g, g₁, g₂, g₃, χ₁₂']
        rw [hecke_LFunction_eq_LSeries Q 1 0 0 0 hw1,
            hecke_LFunction_eq_LSeries Q χ₁' 0 0 0 hw1,
            hecke_LFunction_eq_LSeries Q χ₂' 0 0 0 hw1,
            hecke_LFunction_eq_LSeries Q (χ₁' * χ₂') 0 0 0 hw1]
        ring_nf
      have hF_2 : 1 ≤ (F (2 : ℂ)).re := by
        have h0 := hF_ev.eq_of_nhds
        simpa using h4fac.1.trans_eq h0.symm
      have hF_deriv : ∀ k : ℕ, 0 ≤ iteratedDeriv k (fun w : ℝ => (F ((2 - w : ℝ) : ℂ)).re) 0 := by
        intro k
        rw [hF_ev.iteratedDeriv_eq]
        exact h4fac.2 k
      -- F(β₁) = 0 since g₁(β₁) = 0
      have hF_β₁ : (F (β₁ : ℂ)).re ≤ 0 := by
        have hg₁_zero : g₁ (β₁ : ℂ) = 0 := by
          dsimp [g₁, Q, χ₁']
          rw [hecke_LFunction_lift_eq q₁ q₂ χ₁ hχ₁ hneg₁ hphi₁ (by simp; linarith),
            hβ₁_zero, zero_mul]
        have hF0 : F (β₁ : ℂ) = 0 := by dsimp [F, g]; rw [hg₁_zero, zero_mul, zero_mul, mul_zero]
        rw [hF0, Complex.zero_re]
      -- lam ≥ 0
      have hlam_nn : 0 ≤ lam := by
        dsimp [lam]
        rw [hg_re1, hecke_mainCoeff_principal, Complex.ofReal_re]
        have h1 := hL1pos Q χ₁' hχ₁'_ne hχ₁'_sq hχ₁'_unit
        have h2 := hL1pos Q χ₂' hχ₂'_ne hχ₂'_sq hχ₂'_unit
        have h3 := hL1pos Q χ₁₂' hχ₁₂'_ne hχ₁₂'_sq hχ₁₂'_unit
        have hmc : 0 ≤ (cTotientNat Q : ℝ) / (Q : ℝ) ^ 4 * cyc5Rho := by positivity
        exact mul_nonneg hmc (mul_nonneg (mul_nonneg h1.le h2.le) h3.le)
      have hest := sg_estermann_residue_lower (F := F) (H := H) (lam := lam)
        (M := C_4 * (Q : ℝ) ^ 16) (β := β₁)
        hlam_nn (by nlinarith only [hC4_ge1, hQ16_ge1]) (by linarith only [hδ_small, hβ₁_lo]) hβ₁_hi
        hholo.1 hH_bd hholo.2.2 hF_2 hF_deriv hF_β₁
      -- Upper bound lam using log bounds on g₁(1), g₃(1) and Euler factor bound on g₂(1)
      have hmc_le : (hecke_mainCoeff Q 1 0 0 0).re ≤ cyc5Rho := by
        rw [hecke_mainCoeff_principal, Complex.ofReal_re]
        have htot : (cTotientNat Q : ℝ) ≤ (Q : ℝ) ^ 4 := by exact_mod_cast hecke_cTotientNat_le Q
        have hdiv : (cTotientNat Q : ℝ) / (Q : ℝ) ^ 4 ≤ 1 := (div_le_one (by positivity)).mpr htot
        nlinarith only [hdiv, hrho]
      have hlogQ_sq : (1 + Real.log (Q : ℝ)) ^ 2 ≤ C_l * (q₂ : ℝ) ^ (ε₀ / 2) := by
        have hlog_q2 : Real.log (q₂ : ℝ) ≤ (4 / ε₀) * (q₂ : ℝ) ^ (ε₀ / 4) := by
          have h := sg_log_le_rpow_div (δ := ε₀ / 4) (by positivity) hq₂_ge1
          have heq : (q₂ : ℝ) ^ (ε₀ / 4) / (ε₀ / 4) = (4 / ε₀) * (q₂ : ℝ) ^ (ε₀ / 4) := by
            field_simp [hε₀.ne']
          linarith only [h, heq]
        have hq2_ge1' : (1 : ℝ) ≤ (q₂ : ℝ) ^ (ε₀ / 4) := Real.one_le_rpow hq₂_ge1 (by positivity)
        have hlogQ_eq : Real.log (Q : ℝ) = Real.log (q₁ : ℝ) + Real.log (q₂ : ℝ) := by
          dsimp [Q]; rw [Nat.cast_mul, Real.log_mul hq₁_pos.ne' hq₂_pos.ne']
        have hlin : 1 + Real.log (Q : ℝ) ≤ (1 + Real.log (q₁ : ℝ) + 4 / ε₀) * (q₂ : ℝ) ^ (ε₀ / 4) := by
          rw [hlogQ_eq]
          have h1_nn : 0 ≤ 1 + Real.log (q₁ : ℝ) := add_nonneg zero_le_one (Real.log_nonneg hq₁_ge1)
          nlinarith only [hlog_q2, hq2_ge1', h1_nn]
        have hsq_rpow : ((q₂ : ℝ) ^ (ε₀ / 4)) ^ 2 = (q₂ : ℝ) ^ (ε₀ / 2) := by
          rw [← Real.rpow_natCast ((q₂ : ℝ) ^ (ε₀ / 4)) 2, ← Real.rpow_mul hq₂_pos.le]
          congr 1; ring
        calc (1 + Real.log (Q : ℝ)) ^ 2
            ≤ ((1 + Real.log (q₁ : ℝ) + 4 / ε₀) * (q₂ : ℝ) ^ (ε₀ / 4)) ^ 2 :=
              pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hQ_ge1)) hlin 2
          _ = C_l * ((q₂ : ℝ) ^ (ε₀ / 4)) ^ 2 := by dsimp [C_l]; ring
          _ = C_l * (q₂ : ℝ) ^ (ε₀ / 2) := by rw [hsq_rpow]
      have hlam_ub : lam ≤ cyc5Rho * C_log ^ 2 * C_l * P₁ * (q₂ : ℝ) ^ (ε₀ / 2) *
          (hecke_LFunction q₂ χ₂ 0 0 0 1).re := by
        have hg1_pos := hL1pos Q χ₁' hχ₁'_ne hχ₁'_sq hχ₁'_unit
        have hg2_pos := hL1pos Q χ₂' hχ₂'_ne hχ₂'_sq hχ₂'_unit
        have hg3_pos := hL1pos Q χ₁₂' hχ₁₂'_ne hχ₁₂'_sq hχ₁₂'_unit
        have hg1_ub : (g₁ 1).re ≤ C_log * (1 + Real.log (Q : ℝ)) :=
          ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (hlogb Q χ₁' hχ₁'_ne)
        have hg3_ub : (g₃ 1).re ≤ C_log * (1 + Real.log (Q : ℝ)) :=
          ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (hlogb Q χ₁₂' hχ₁₂'_ne)
        have hmc_nn : 0 ≤ (hecke_mainCoeff Q 1 0 0 0).re := by
          rw [hecke_mainCoeff_principal, Complex.ofReal_re]; positivity
        dsimp [lam]
        rw [hg_re1]
        have h13 : (g₁ 1).re * (g₃ 1).re ≤ C_log ^ 2 * (C_l * (q₂ : ℝ) ^ (ε₀ / 2)) := by
          calc (g₁ 1).re * (g₃ 1).re
              ≤ (C_log * (1 + Real.log (Q : ℝ))) * (C_log * (1 + Real.log (Q : ℝ))) :=
                mul_le_mul hg1_ub hg3_ub hg3_pos.le (by positivity)
            _ = C_log ^ 2 * (1 + Real.log (Q : ℝ)) ^ 2 := by ring
            _ ≤ C_log ^ 2 * (C_l * (q₂ : ℝ) ^ (ε₀ / 2)) :=
                mul_le_mul_of_nonneg_left hlogQ_sq (by positivity)
        have hprod123 : (g₁ 1).re * (g₂ 1).re * (g₃ 1).re ≤
            C_log ^ 2 * C_l * P₁ * (q₂ : ℝ) ^ (ε₀ / 2) * (hecke_LFunction q₂ χ₂ 0 0 0 1).re := by
          calc (g₁ 1).re * (g₂ 1).re * (g₃ 1).re
              = ((g₁ 1).re * (g₃ 1).re) * (g₂ 1).re := by ring
            _ ≤ (C_log ^ 2 * (C_l * (q₂ : ℝ) ^ (ε₀ / 2))) * ((hecke_LFunction q₂ χ₂ 0 0 0 1).re * P₁) :=
                mul_le_mul h13 hL_χ₂'_le hg2_pos.le (by positivity)
            _ = C_log ^ 2 * C_l * P₁ * (q₂ : ℝ) ^ (ε₀ / 2) * (hecke_LFunction q₂ χ₂ 0 0 0 1).re := by
                ring
        calc (hecke_mainCoeff Q 1 0 0 0).re * ((g₁ 1).re * (g₂ 1).re * (g₃ 1).re)
            ≤ cyc5Rho * (C_log ^ 2 * C_l * P₁ * (q₂ : ℝ) ^ (ε₀ / 2) *
                (hecke_LFunction q₂ χ₂ 0 0 0 1).re) :=
              mul_le_mul hmc_le hprod123 (mul_nonneg (mul_nonneg hg1_pos.le hg2_pos.le) hg3_pos.le) hrho.le
          _ = cyc5Rho * C_log ^ 2 * C_l * P₁ * (q₂ : ℝ) ^ (ε₀ / 2) *
                (hecke_LFunction q₂ χ₂ 0 0 0 1).re := by ring
      -- Split (68 * C_4 * Q^16)^(-(35*(1-β₁))) and absorb q₂ powers into q₂^(-ε₀)
      have hpow_split : (68 * (C_4 * (Q : ℝ) ^ 16)) ^ (-(35 * (1 - β₁))) =
          (68 * C_4 * (q₁ : ℝ) ^ 16) ^ (-(35 * (1 - β₁))) * (q₂ : ℝ) ^ (-(560 * (1 - β₁))) := by
        have hQ_cast : (Q : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by dsimp [Q]; exact Nat.cast_mul q₁ q₂
        rw [hQ_cast, mul_pow,
          show 68 * (C_4 * ((q₁ : ℝ) ^ 16 * (q₂ : ℝ) ^ 16)) =
            (68 * C_4 * (q₁ : ℝ) ^ 16) * (q₂ : ℝ) ^ 16 by ring,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (q₂ : ℝ) 16, ← Real.rpow_mul hq₂_pos.le]
        congr 2; ring
      rw [hpow_split, ← mul_assoc] at hest
      have h560_le : 560 * (1 - β₁) ≤ ε₀ / 2 := by linarith only [hδ_ε, hβ₁_lo]
      have hq2_exp : (q₂ : ℝ) ^ (-(ε₀ / 2)) ≤ (q₂ : ℝ) ^ (-(560 * (1 - β₁))) :=
        Real.rpow_le_rpow_of_exponent_le hq₂_ge1 (by linarith only [h560_le])
      have h2b : c_2b / (q₂ : ℝ) ^ ε₀ ≤ (hecke_LFunction q₂ χ₂ 0 0 0 1).re := by
        have hchain : (1 / 4 : ℝ) * (1 - β₁) * (68 * C_4 * (q₁ : ℝ) ^ 16) ^ (-(35 * (1 - β₁))) *
              (q₂ : ℝ) ^ (-(ε₀ / 2)) ≤
            cyc5Rho * C_log ^ 2 * C_l * P₁ * (q₂ : ℝ) ^ (ε₀ / 2) *
              (hecke_LFunction q₂ χ₂ 0 0 0 1).re :=
          (mul_le_mul_of_nonneg_left hq2_exp (by positivity)).trans (hest.trans hlam_ub)
        dsimp [c_2b]
        rw [div_div, div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hchain (Real.rpow_nonneg hq₂_pos.le (ε₀ / 2))
        have hlhs : (1 / 4 : ℝ) * (1 - β₁) * (68 * C_4 * (q₁ : ℝ) ^ 16) ^ (-(35 * (1 - β₁))) *
              (q₂ : ℝ) ^ (-(ε₀ / 2)) * (q₂ : ℝ) ^ (ε₀ / 2) =
            (1 / 4 : ℝ) * (1 - β₁) * (68 * C_4 * (q₁ : ℝ) ^ 16) ^ (-(35 * (1 - β₁))) := by
          rw [mul_assoc ((1 / 4 : ℝ) * (1 - β₁) * (68 * C_4 * (q₁ : ℝ) ^ 16) ^ (-(35 * (1 - β₁)))),
            ← Real.rpow_add hq₂_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        have hrhs : cyc5Rho * C_log ^ 2 * C_l * P₁ * (q₂ : ℝ) ^ (ε₀ / 2) *
              (hecke_LFunction q₂ χ₂ 0 0 0 1).re * (q₂ : ℝ) ^ (ε₀ / 2) =
            (hecke_LFunction q₂ χ₂ 0 0 0 1).re * (cyc5Rho * C_log ^ 2 * C_l * P₁ * (q₂ : ℝ) ^ ε₀) := by
          have hadd : (q₂ : ℝ) ^ (ε₀ / 2) * (q₂ : ℝ) ^ (ε₀ / 2) = (q₂ : ℝ) ^ ε₀ := by
            rw [← Real.rpow_add hq₂_pos]; congr 1; ring
          calc cyc5Rho * C_log ^ 2 * C_l * P₁ * (q₂ : ℝ) ^ (ε₀ / 2) *
                (hecke_LFunction q₂ χ₂ 0 0 0 1).re * (q₂ : ℝ) ^ (ε₀ / 2)
              = (hecke_LFunction q₂ χ₂ 0 0 0 1).re * (cyc5Rho * C_log ^ 2 * C_l * P₁ *
                  ((q₂ : ℝ) ^ (ε₀ / 2) * (q₂ : ℝ) ^ (ε₀ / 2))) := by ring
            _ = (hecke_LFunction q₂ χ₂ 0 0 0 1).re * (cyc5Rho * C_log ^ 2 * C_l * P₁ * (q₂ : ℝ) ^ ε₀) := by
                rw [hadd]
        linarith only [hmul, hlhs, hrhs]
      exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans h2b
  exact hre_bound.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-! ## Section 5: Main Theorem `hecke_siegel_lower_of_L_one_pos` -/

/-- **Siegel's Lower Bound at `s = 1` for Real Quadratic Unit-Trivial Characters in `Cyc5`**,
conditional only on the positivity `(hecke_LFunction q χ 0 0 0 1).re > 0` (provided by
`theta_hecke_L_one_pos` in `Cyc5Theta.lean`). -/
theorem hecke_siegel_lower_of_L_one_pos
    (hL1pos : ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q),
      χ ≠ 1 → χ ^ 2 = 1 →
      (∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) →
      0 < (hecke_LFunction q χ 0 0 0 1).re) :
    SiegelLowerProp := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hzeta⟩ := sg_exists_delta_zeta_neg
  let ε₀ : ℝ := min ε (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  let δ : ℝ := min (min (1 / 64 : ℝ) (ε₀ / 2000)) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (by linarith)
  have hδ_small : δ ≤ 1 / 64 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_2000 : δ ≤ ε₀ / 2000 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_lt_δ₁ : δ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hzeta_neg : (hecke_LFunction 1 1 0 0 0 ((1 - δ : ℝ) : ℂ)).re < 0 :=
    hzeta δ hδ_pos hδ_lt_δ₁
  -- Classical Landau-Siegel dichotomy
  by_cases hzero : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : hecke_Char q₁) (β₁ : ℝ),
      χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧
      (∀ u : Cyc5, IsUnit u → hecke_charEval χ₁ u = 1) ∧
      1 - δ ≤ β₁ ∧ β₁ < 1 ∧ hecke_LFunction q₁ χ₁ 0 0 0 (β₁ : ℂ) = 0
  · rcases hzero with ⟨q₁, hq₁, χ₁, β₁, hχ₁, hsq₁, hunit₁, hβ₁_lo, hβ₁_hi, hβ₁_zero⟩
    obtain ⟨c, hc, hbd⟩ := sg_case_with_zero hL1pos hε₀_pos hδ_small (by linarith)
      hχ₁ hsq₁ hunit₁ hβ₁_lo hβ₁_hi hβ₁_zero
    refine ⟨c, hc, fun q _ χ hχ hsq hunit => ?_⟩
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hpow : (q : ℝ) ^ ε₀ ≤ (q : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hq1 hε₀_le
    exact (div_le_div_of_nonneg_left hc.le (by positivity) hpow).trans (hbd q χ hχ hsq hunit)
  · have hno_zero : ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q) (β : ℝ),
        χ ≠ 1 → χ ^ 2 = 1 →
        (∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) →
        1 - δ ≤ β → β < 1 → hecke_LFunction q χ 0 0 0 (β : ℂ) ≠ 0 := by
      intro q hq χ β hχ hsq hunit hβ_lo hβ_hi h0
      exact hzero ⟨q, hq, χ, β, hχ, hsq, hunit, hβ_lo, hβ_hi, h0⟩
    exact sg_case_no_zero hL1pos hδ_pos hδ_small (by linarith) hzeta_neg hno_zero

end Cyc5Mitsui
