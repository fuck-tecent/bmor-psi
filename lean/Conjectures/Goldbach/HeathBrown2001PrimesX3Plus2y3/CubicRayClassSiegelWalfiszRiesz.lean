import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassUniformLogDeriv
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassRieszMellin

/-!
# Module 69a: Siegel-Walfisz Uniform Second Riesz Mean Error Bound

Combines the modulus-uniform zero-free region and logarithmic derivative bounds from
`CubicRayClassUniformZeroFree` with the Mellin inversion framework from `CubicRayClassRieszMellin`
to prove:
1. `rayPrimeReg_holo_and_bound_uniform`: modulus-uniform holomorphicity and polynomial/log
   growth bound for `rayPrimeReg χ j k s` on the Siegel-Walfisz zero-free region.
2. `rayRiesz2_siegel_walfisz`: for arbitrary `A B : ℕ`, uniformly over all `1 ≤ M ≤ (log X)^A`,
   `χ : RayChar M`, and `|j|, |k| ≤ (log X)^A`,
   `‖rayRiesz2 χ j k X - δ_triv * (X - 1)^3 / 6‖ ≤ C_R * X^3 / (log X)^(3 * B + 8)`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators MeasureTheory
open scoped Classical Real FourierTransform Pointwise

noncomputable section

/-! ## Section 1: Modulus-Uniform Holomorphicity and Bound for `rayPrimeReg` -/

private def swTrivProd {M : ℕ} (χ : RayChar M) (w : ℂ) : ℂ :=
  if w = 1 then (rayPrincipalResidue M : ℂ) else (w - 1) * rayHeckeLExt χ 0 0 w

private lemma differentiableOn_swTrivProd {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M)
    (htriv : ¬ χ.isNontrivial) :
    DifferentiableOn ℂ (swTrivProd χ) {w : ℂ | (2 : ℝ) / 3 < w.re} := by
  have hg_diff_ne1 : DifferentiableOn ℂ (swTrivProd χ) ({w : ℂ | (2 : ℝ) / 3 < w.re} \ {1}) := by
    intro w hw
    have hw1 : w ≠ 1 := by simpa using hw.2
    have hev : swTrivProd χ =ᶠ[𝓝 w] fun z => (z - 1) * rayHeckeLExt χ 0 0 z := by
      filter_upwards [isOpen_ne.mem_nhds hw1] with z hz
      simp only [swTrivProd, hz, ↓reduceIte]
    have hd : DifferentiableAt ℂ (fun z => (z - 1) * rayHeckeLExt χ 0 0 z) w :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_rayHeckeLExt hM χ 0 0 hw.1 hw1)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hg_cont1 : ContinuousAt (swTrivProd χ) 1 := by
    have hlim_zeta : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
      riemannZeta_residue_one
    have hrem_cont : ContinuousAt (rayHeckeLRemainder χ 0 0) 1 :=
      ((differentiableOn_rayHeckeLRemainder hM χ 0 0).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num))).continuousAt
    have hlim_rem : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLRemainder χ 0 0 w) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
      have hsub : ContinuousAt (fun w : ℂ => w - 1) 1 := continuousAt_id.sub continuousAt_const
      have h1 : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLRemainder χ 0 0 w)
          (𝓝[≠] (1 : ℂ)) (𝓝 (((1 : ℂ) - 1) * rayHeckeLRemainder χ 0 0 1)) :=
        (hsub.mul hrem_cont).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    have heq : swTrivProd χ =ᶠ[𝓝[≠] (1 : ℂ)] fun w =>
        (rayPrincipalResidue M : ℂ) * ((w - 1) * riemannZeta w) + (w - 1) * rayHeckeLRemainder χ 0 0 w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 1 := hw
      have hnot : ¬ (χ.isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by simp [htriv]
      simp only [swTrivProd, hw', ↓reduceIte, rayHeckeLExt, hnot]; ring
    have ht := (hlim_zeta.const_mul (rayPrincipalResidue M : ℂ)).add hlim_rem
    rw [mul_one, add_zero] at ht
    exact continuousAt_iff_punctured_nhds.mpr (by simpa [swTrivProd] using ht.congr' heq.symm)
  have hball_sub : Metric.ball (1 : ℂ) (1 / 4) ⊆ {w : ℂ | (2 : ℝ) / 3 < w.re} := by
    intro w hw
    have h1 : |w.re - 1| ≤ ‖w - 1‖ := by simpa using Complex.abs_re_le_norm (w - 1)
    have h2 : ‖w - 1‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    change (2 : ℝ) / 3 < w.re; linarith [(abs_le.mp h1).1]
  have hg_diff1 : DifferentiableAt ℂ (swTrivProd χ) 1 := by
    have h1 : DifferentiableOn ℂ (swTrivProd χ) (Metric.ball (1 : ℂ) (1 / 4) \ {1}) :=
      hg_diff_ne1.mono fun w hw => ⟨hball_sub hw.1, hw.2⟩
    have hlo : (fun w : ℂ => swTrivProd χ w - swTrivProd χ 1) =o[𝓝[≠] (1 : ℂ)] fun w => (w - 1)⁻¹ := by
      refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw hinv
        exact absurd (inv_eq_zero.mp hinv) (sub_ne_zero.mpr hw)
      · have hlim : Tendsto (fun w : ℂ => (w - 1) * (swTrivProd χ w - swTrivProd χ 1)) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
          have hsub1 : ContinuousAt (fun w : ℂ => w - 1) 1 := continuousAt_id.sub continuousAt_const
          have hsub2 : ContinuousAt (fun w : ℂ => swTrivProd χ w - swTrivProd χ 1) 1 := hg_cont1.sub continuousAt_const
          have h2 : Tendsto (fun w : ℂ => (w - 1) * (swTrivProd χ w - swTrivProd χ 1)) (𝓝[≠] (1 : ℂ))
              (𝓝 (((1 : ℂ) - 1) * (swTrivProd χ 1 - swTrivProd χ 1))) :=
            (hsub1.mul hsub2).tendsto.mono_left nhdsWithin_le_nhds
          simpa using h2
        exact hlim.congr fun w => by rw [div_inv_eq_mul, mul_comm]
    have hupd := Complex.differentiableOn_update_limUnder_of_isLittleO
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))) h1 hlo
    have heq_upd : Function.update (swTrivProd χ) 1 (limUnder (𝓝[≠] 1) (swTrivProd χ)) = swTrivProd χ := by
      ext w; by_cases hw : w = 1
      · subst hw; rw [Function.update_self]; exact (continuousAt_iff_punctured_nhds.mp hg_cont1).limUnder_eq
      · rw [Function.update_of_ne hw]
    rw [heq_upd] at hupd
    exact hupd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
  intro w hw
  by_cases hw1 : w = 1
  · subst hw1; exact hg_diff1.differentiableWithinAt
  · exact (hg_diff_ne1 w ⟨hw, hw1⟩).differentiableAt
      (((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).mem_nhds ⟨hw, hw1⟩) |>.differentiableWithinAt

private def swPrimeReg {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) : ℂ :=
  if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then
    -(deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s) - rayLogDerivDiff χ j k s
  else
    -(deriv (swTrivProd χ) s / swTrivProd χ s) - rayLogDerivDiff χ 0 0 s

private lemma swPrimeReg_eq_rayPrimeReg_on_re_gt_one {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M)
    (j k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    swPrimeReg χ j k s = rayPrimeReg χ j k s := by
  rw [rayPrimeReg_eq_on_re_gt_one hM χ j k hs]
  unfold swPrimeReg
  have hev : rayHeckeLExt χ j k =ᶠ[𝓝 s] rayHeckeL χ j k := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds hs] with z hz
    exact rayHeckeLExt_eq_of_re_gt_one hM χ j k hz
  have hval : rayHeckeLExt χ j k s = rayHeckeL χ j k s := rayHeckeLExt_eq_of_re_gt_one hM χ j k hs
  have hder : deriv (rayHeckeLExt χ j k) s = deriv (rayHeckeL χ j k) s := hev.deriv_eq
  have hneg := neg_log_deriv_rayHeckeL χ j k hs
  split_ifs with hnt
  · rw [hder, hval]
    have h1 : -(deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s) =
        -deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s := by ring
    rw [h1, hneg]; ring
  · have hjk : j = 0 ∧ k = 0 := by
      by_contra h; exact hnt (Or.inr fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
    rcases hjk with ⟨rfl, rfl⟩
    have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; linarith
    have hev_tp : swTrivProd χ =ᶠ[𝓝 s] fun z => (z - 1) * rayHeckeLExt χ 0 0 z := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
      simp only [swTrivProd, hz, ↓reduceIte]
    have hL_diff : DifferentiableAt ℂ (rayHeckeLExt χ 0 0) s :=
      differentiableAt_rayHeckeLExt hM χ 0 0 (by linarith) hs1
    have hL_ne : rayHeckeLExt χ 0 0 s ≠ 0 := by
      rw [hval]; exact rayHeckeL_ne_zero_of_re_gt_one χ 0 0 hs
    have hder_tp : HasDerivAt (swTrivProd χ)
        (rayHeckeLExt χ 0 0 s + (s - 1) * deriv (rayHeckeLExt χ 0 0) s) s := by
      have hd1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const (1 : ℂ)
      simpa [one_mul] using (hd1.mul hL_diff.hasDerivAt).congr_of_eventuallyEq hev_tp
    rw [hder_tp.deriv]
    have hval_tp : swTrivProd χ s = (s - 1) * rayHeckeLExt χ 0 0 s := by
      simp only [swTrivProd, hs1, ↓reduceIte]
    rw [hval_tp]
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hdiv : (rayHeckeLExt χ 0 0 s + (s - 1) * deriv (rayHeckeLExt χ 0 0) s) /
        ((s - 1) * rayHeckeLExt χ 0 0 s) =
        1 / (s - 1) + deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s := by
      field_simp [hsm1, hL_ne]
    rw [hdiv, hder, hval]
    have h1 : -(1 / (s - 1) + deriv (rayHeckeL χ 0 0) s / rayHeckeL χ 0 0 s) =
        (-deriv (rayHeckeL χ 0 0) s / rayHeckeL χ 0 0 s) - 1 / (s - 1) := by ring
    rw [h1, hneg]; ring

set_option maxHeartbeats 800000 in
/-- Modulus-uniform holomorphicity and growth bound for `swPrimeReg χ j k s` on the
    Siegel-Walfisz zero-free region. -/
private theorem swPrimeReg_holo_and_bound_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ (c₀ C_ε C_reg : ℝ), 0 < c₀ ∧ c₀ ≤ 1 / 64 ∧ 0 < C_ε ∧ C_ε ≤ 1 / 64 ∧ 0 < C_reg ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (s : ℂ),
        1 - min (c₀ / Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)))
                (C_ε * (M : ℝ) ^ (-ε)) ≤ s.re →
        s.re ≤ 2 →
        DifferentiableAt ℂ (swPrimeReg χ j k) s ∧
        ‖swPrimeReg χ j k s‖ ≤
          C_reg * ((Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4))) ^ 2 +
            (M : ℝ) ^ ε * Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)) +
            (M : ℝ) ^ 3) := by
  obtain ⟨c_zf, C_zf, hczf_pos, hczf_le32, hCzf_pos, hCzf_le32, hzf⟩ :=
    rayHeckeLExt_zero_free_region_uniform ε hε
  obtain ⟨c_ld, C_ld, C_ld_b, hcld_pos, hcld_le64, hCld_pos, hCld_le64, hCldb_pos, hld_nt, hld_tr⟩ :=
    norm_logDeriv_rayHeckeLExt_uniform ε hε
  obtain ⟨C_D, hCD_pos, hCD⟩ := norm_rayLogDerivDiff_le_const
  set c₀ : ℝ := min c_ld (c_zf / 2)
  set C_ε : ℝ := min C_ld (C_zf / 2)
  have hc0_pos : 0 < c₀ := lt_min hcld_pos (by linarith)
  have hc0_le64 : c₀ ≤ 1 / 64 := le_trans (min_le_left _ _) hcld_le64
  have hCε_pos : 0 < C_ε := lt_min hCld_pos (by linarith)
  have hCε_le64 : C_ε ≤ 1 / 64 := le_trans (min_le_left _ _) hCld_le64
  refine ⟨c₀, C_ε, C_ld_b + C_D, hc0_pos, hc0_le64, hCε_pos, hCε_le64, by linarith,
    fun {M} hM χ j k s hs_lo hs_hi => ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set H : ℝ := (M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)
  have hH_ge4 : 4 ≤ H := by
    dsimp only [H]
    have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
    have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
    have h3 : (4 : ℝ) ≤ (|j| : ℝ) + (|k| : ℝ) + |s.im| + 4 := by linarith [abs_nonneg s.im]
    nlinarith
  have hlogH_ge1 : 1 ≤ Real.log H := by
    have hexp : Real.exp 1 ≤ H := (Real.exp_one_lt_d9.le).trans (by linarith)
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
  have hmin_le : min (c₀ / Real.log H) (C_ε * (M : ℝ) ^ (-ε)) ≤ 1 / 64 := by
    have h1 : c₀ / Real.log H ≤ 1 / 64 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact (min_le_left _ _).trans h1
  have hs_ge34 : (3 : ℝ) / 4 ≤ s.re := by linarith
  have hD_diff : DifferentiableAt ℂ (rayLogDerivDiff χ j k) s :=
    (differentiableOn_rayLogDerivDiff χ j k).differentiableAt
      ((isOpen_lt (continuous_const (y := (1 : ℝ) / 2)) Complex.continuous_re).mem_nhds
        (show (1 : ℝ) / 2 < s.re by linarith))
  have hD_bnd : ‖rayLogDerivDiff χ j k s‖ ≤ C_D := hCD M χ j k s hs_ge34
  have hMε_nn : 0 ≤ (M : ℝ) ^ ε := Real.rpow_nonneg (by linarith) ε
  have hM3_nn : 0 ≤ (M : ℝ) ^ 3 := by positivity
  have hlogH_sq_ge1 : 1 ≤ (Real.log H) ^ 2 := by nlinarith
  have hmin_zf : min (c₀ / Real.log H) (C_ε * (M : ℝ) ^ (-ε)) ≤
      min (c_zf / Real.log H) (C_zf * (M : ℝ) ^ (-ε)) := by
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (div_le_div_of_nonneg_right
        ((min_le_right _ _).trans (by linarith)) (by linarith))
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (by linarith)) (Real.rpow_nonneg (by linarith) _))
  have hmin_ld : min (c₀ / Real.log H) (C_ε * (M : ℝ) ^ (-ε)) ≤
      min (c_ld / Real.log H) (C_ld * (M : ℝ) ^ (-ε)) := by
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith))
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
        (min_le_left _ _) (Real.rpow_nonneg (by linarith) _))
  by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
  · have hreg_eq : swPrimeReg χ j k = fun w =>
        -(deriv (rayHeckeLExt χ j k) w / rayHeckeLExt χ j k w) - rayLogDerivDiff χ j k w := by
      funext w; unfold swPrimeReg; simp only [hnt, ↓reduceIte]
    rw [hreg_eq]
    have hL_diff_nbhd : DifferentiableOn ℂ (rayHeckeLExt χ j k) {w : ℂ | (2 : ℝ) / 3 < w.re} :=
      fun w hw => (differentiableAt_rayHeckeLExt_nontrivial hM χ j k hnt hw).differentiableWithinAt
    have hL_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} :=
      isOpen_lt (continuous_const (y := (2 : ℝ) / 3)) Complex.continuous_re
    have hL_ana : AnalyticAt ℂ (rayHeckeLExt χ j k) s :=
      hL_diff_nbhd.analyticAt (hL_open.mem_nhds (show (2 : ℝ) / 3 < s.re by linarith))
    have hL_ne : rayHeckeLExt χ j k s ≠ 0 :=
      hzf hM χ j k s (by rcases hnt with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
        (by linarith) hs_hi
    have hdiff : DifferentiableAt ℂ (fun w => -(deriv (rayHeckeLExt χ j k) w / rayHeckeLExt χ j k w) -
        rayLogDerivDiff χ j k w) s :=
      (((hL_ana.deriv.differentiableAt).div hL_ana.differentiableAt hL_ne).neg).sub hD_diff
    have hld := hld_nt hM χ j k s hnt (by linarith) hs_hi
    refine ⟨hdiff, ?_⟩
    calc ‖-(deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s) - rayLogDerivDiff χ j k s‖
        ≤ ‖-(deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s)‖ + ‖rayLogDerivDiff χ j k s‖ :=
          norm_sub_le _ _
      _ = ‖deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s‖ + ‖rayLogDerivDiff χ j k s‖ := by
          rw [norm_neg]
      _ ≤ C_ld_b * Real.log H * (Real.log H + (M : ℝ) ^ ε) + C_D := add_le_add hld hD_bnd
      _ ≤ (C_ld_b + C_D) * ((Real.log H) ^ 2 + (M : ℝ) ^ ε * Real.log H + (M : ℝ) ^ 3) := by
          have h1 : 0 ≤ (M : ℝ) ^ ε * Real.log H := by positivity
          nlinarith only [hCldb_pos, hCD_pos, hlogH_sq_ge1, h1, hM3_nn]
  · have htriv : ¬ χ.isNontrivial := fun h => hnt (Or.inl h)
    have hjk : j = 0 ∧ k = 0 := by
      by_contra h; exact hnt (Or.inr fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
    rcases hjk with ⟨rfl, rfl⟩
    have hH_ge_im : |s.im| + 4 ≤ H := by
      dsimp only [H]; simp only [abs_zero, Int.cast_zero, zero_add]
      exact le_mul_of_one_le_left (by linarith [abs_nonneg s.im]) hM1
    have hlog_im_pos : 0 < Real.log (|s.im| + 4) := Real.log_pos (by linarith [abs_nonneg s.im])
    have hlog_im_le : Real.log (|s.im| + 4) ≤ Real.log H :=
      Real.log_le_log (by linarith [abs_nonneg s.im]) hH_ge_im
    have hs_lo_triv : 1 - c_ld / Real.log (|s.im| + 4) ≤ s.re := by
      have h1 : c₀ / Real.log H ≤ c_ld / Real.log (|s.im| + 4) := by
        calc c₀ / Real.log H ≤ c_ld / Real.log H :=
              div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)
          _ ≤ c_ld / Real.log (|s.im| + 4) :=
              div_le_div_of_nonneg_left hcld_pos.le hlog_im_pos hlog_im_le
      have h2 : min (c₀ / Real.log H) (C_ε * (M : ℝ) ^ (-ε)) ≤ c₀ / Real.log H := min_le_left _ _
      linarith
    by_cases hs1 : s = 1
    · -- At `s = 1`, holomorphicity comes directly from `differentiableOn_swTrivProd`,
      -- and the uniform bound follows by continuity along `w_n = 1 + 1/(n+2)`!
      subst hs1
      have hreg_eq1 : swPrimeReg χ 0 0 = fun w =>
          -(deriv (swTrivProd χ) w / swTrivProd χ w) - rayLogDerivDiff χ 0 0 w := by
        funext w; unfold swPrimeReg; simp only [hnt, ↓reduceIte]
      have htp_ana1 : AnalyticAt ℂ (swTrivProd χ) 1 :=
        (differentiableOn_swTrivProd hM χ htriv).analyticAt
          ((isOpen_lt (continuous_const (y := (2 : ℝ) / 3)) Complex.continuous_re).mem_nhds (by norm_num))
      have htp_ne1 : swTrivProd χ 1 ≠ 0 := by
        simp only [swTrivProd, ↓reduceIte]
        exact_mod_cast (rayPrincipalResidue_pos hM).ne'
      have hdiff1 : DifferentiableAt ℂ (swPrimeReg χ 0 0) 1 := by
        rw [hreg_eq1]
        exact ((htp_ana1.deriv.differentiableAt.div htp_ana1.differentiableAt htp_ne1).neg).sub hD_diff
      refine ⟨hdiff1, ?_⟩
      have htend_seq : Tendsto (fun n : ℕ => (1 : ℂ) + Complex.ofReal (1 / ((n : ℝ) + 2))) atTop (𝓝 (1 : ℂ)) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h0c : Tendsto (fun n : ℕ => Complex.ofReal (1 / ((n : ℝ) + 2))) atTop (𝓝 (0 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).add h0c
      have htend_val := hdiff1.continuousAt.norm.tendsto.comp htend_seq
      refine le_of_tendsto htend_val (Filter.Eventually.of_forall fun n => ?_)
      dsimp only [Function.comp_apply]
      set w : ℂ := (1 : ℂ) + Complex.ofReal (1 / ((n : ℝ) + 2))
      have hw_ne1 : w ≠ 1 := by
        intro heq; have := congrArg Complex.re heq
        simp only [w, Complex.add_re, Complex.one_re, Complex.ofReal_re] at this
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have hw_im : w.im = 0 := by simp [w]
      have hw_re_gt : 1 < w.re := by
        simp only [w, Complex.add_re, Complex.one_re, Complex.ofReal_re]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have hw_re_le : w.re ≤ 2 := by
        simp only [w, Complex.add_re, Complex.one_re, Complex.ofReal_re]
        have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have hreg_w : swPrimeReg χ 0 0 w =
          -(deriv (rayHeckeLExt χ 0 0) w / rayHeckeLExt χ 0 0 w + 1 / (w - 1)) -
            rayLogDerivDiff χ 0 0 w := by
        unfold swPrimeReg; simp only [hnt, ↓reduceIte]
        have hev_w : swTrivProd χ =ᶠ[𝓝 w] fun z => (z - 1) * rayHeckeLExt χ 0 0 z := by
          filter_upwards [isOpen_ne.mem_nhds hw_ne1] with z hz; simp only [swTrivProd, hz, ↓reduceIte]
        have hL_dw : DifferentiableAt ℂ (rayHeckeLExt χ 0 0) w :=
          differentiableAt_rayHeckeLExt hM χ 0 0 (by linarith) hw_ne1
        have hL_new : rayHeckeLExt χ 0 0 w ≠ 0 := by
          rw [rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 hw_re_gt]
          exact rayHeckeL_ne_zero_of_re_gt_one χ 0 0 hw_re_gt
        have hder_w : HasDerivAt (swTrivProd χ)
            (rayHeckeLExt χ 0 0 w + (w - 1) * deriv (rayHeckeLExt χ 0 0) w) w := by
          have hd1 : HasDerivAt (fun z : ℂ => z - 1) 1 w := (hasDerivAt_id w).sub_const (1 : ℂ)
          simpa [one_mul] using (hd1.mul hL_dw.hasDerivAt).congr_of_eventuallyEq hev_w
        have hval_w : swTrivProd χ w = (w - 1) * rayHeckeLExt χ 0 0 w := by
          simp only [swTrivProd, hw_ne1, ↓reduceIte]
        rw [hder_w.deriv, hval_w]
        have hwm1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw_ne1
        congr 1; field_simp [hwm1, hL_new]; ring
      rw [hreg_w]
      have hbnd_w := hld_tr hM χ w htriv hw_ne1 (by
        rw [hw_im]
        have hpos : 0 < c_ld / Real.log 4 := div_pos hcld_pos (Real.log_pos (by norm_num))
        linarith) hw_re_le
      have hDw := hCD M χ 0 0 w (by linarith)
      have hlog4_le : Real.log (|w.im| + 4) ≤ Real.log H := by
        rw [hw_im]; simpa using hlog_im_le
      have hlog4_sq : (Real.log (|w.im| + 4)) ^ 2 ≤ (Real.log H) ^ 2 := by
        have hnn : 0 ≤ Real.log (|w.im| + 4) := by rw [hw_im]; exact Real.log_nonneg (by norm_num)
        nlinarith
      calc ‖-(deriv (rayHeckeLExt χ 0 0) w / rayHeckeLExt χ 0 0 w + 1 / (w - 1)) -
              rayLogDerivDiff χ 0 0 w‖
          ≤ ‖-(deriv (rayHeckeLExt χ 0 0) w / rayHeckeLExt χ 0 0 w + 1 / (w - 1))‖ +
              ‖rayLogDerivDiff χ 0 0 w‖ := norm_sub_le _ _
        _ = ‖deriv (rayHeckeLExt χ 0 0) w / rayHeckeLExt χ 0 0 w + 1 / (w - 1)‖ +
              ‖rayLogDerivDiff χ 0 0 w‖ := by rw [norm_neg]
        _ ≤ C_ld_b * ((Real.log (|w.im| + 4)) ^ 2 + (M : ℝ) ^ 3) + C_D := add_le_add hbnd_w hDw
        _ ≤ C_ld_b * ((Real.log H) ^ 2 + (M : ℝ) ^ 3) + C_D := by gcongr
        _ ≤ (C_ld_b + C_D) * ((Real.log H) ^ 2 + (M : ℝ) ^ ε * Real.log H + (M : ℝ) ^ 3) := by
            have h1 : 0 ≤ (M : ℝ) ^ ε * Real.log H := by positivity
            nlinarith only [hCldb_pos, hCD_pos, hlogH_sq_ge1, h1, hM3_nn]
    · -- Trivial character at `s ≠ 1`:
      have hL_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re ∧ w ≠ 1} :=
        (isOpen_lt (continuous_const (y := (2 : ℝ) / 3)) Complex.continuous_re).inter isOpen_ne
      have hL_diff_nbhd : DifferentiableOn ℂ (rayHeckeLExt χ 0 0) {w : ℂ | (2 : ℝ) / 3 < w.re ∧ w ≠ 1} :=
        fun w hw => (differentiableAt_rayHeckeLExt hM χ 0 0 hw.1 hw.2).differentiableWithinAt
      have hL_ana : AnalyticAt ℂ (rayHeckeLExt χ 0 0) s :=
        hL_diff_nbhd.analyticAt (hL_open.mem_nhds ⟨by linarith, hs1⟩)
      have hL_ne : rayHeckeLExt χ 0 0 s ≠ 0 :=
        hzf hM χ 0 0 s (Or.inr (Or.inr hs1))
          (by change 1 - min (c_zf / Real.log H) (C_zf * (M : ℝ) ^ (-ε)) ≤ s.re; linarith) hs_hi
      have hev_tp : swTrivProd χ =ᶠ[𝓝 s] fun z => (z - 1) * rayHeckeLExt χ 0 0 z := by
        filter_upwards [isOpen_ne.mem_nhds hs1] with z hz; simp only [swTrivProd, hz, ↓reduceIte]
      have htp_ana : AnalyticAt ℂ (swTrivProd χ) s :=
        ((analyticAt_id.sub analyticAt_const).mul hL_ana).congr hev_tp.symm
      have htp_ne : swTrivProd χ s ≠ 0 := by
        simp only [swTrivProd, hs1, ↓reduceIte]
        exact mul_ne_zero (sub_ne_zero.mpr hs1) hL_ne
      have hreg_eq : swPrimeReg χ 0 0 = fun w =>
          -(deriv (swTrivProd χ) w / swTrivProd χ w) - rayLogDerivDiff χ 0 0 w := by
        funext w; unfold swPrimeReg; simp only [hnt, ↓reduceIte]
      rw [hreg_eq]
      have hdiff : DifferentiableAt ℂ (fun w => -(deriv (swTrivProd χ) w / swTrivProd χ w) -
          rayLogDerivDiff χ 0 0 w) s :=
        ((htp_ana.deriv.differentiableAt.div htp_ana.differentiableAt htp_ne).neg).sub hD_diff
      have hder_s : HasDerivAt (swTrivProd χ)
          (rayHeckeLExt χ 0 0 s + (s - 1) * deriv (rayHeckeLExt χ 0 0) s) s := by
        have hd1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const (1 : ℂ)
        simpa [one_mul] using (hd1.mul hL_ana.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev_tp
      have hval_s : swTrivProd χ s = (s - 1) * rayHeckeLExt χ 0 0 s := by
        simp only [swTrivProd, hs1, ↓reduceIte]
      have heq_s : deriv (swTrivProd χ) s / swTrivProd χ s =
          deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s + 1 / (s - 1) := by
        rw [hder_s.deriv, hval_s]
        have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
        field_simp [hsm1, hL_ne]; ring
      have hbnd_s := hld_tr hM χ s htriv hs1 hs_lo_triv hs_hi
      have hlog_sq : (Real.log (|s.im| + 4)) ^ 2 ≤ (Real.log H) ^ 2 := by nlinarith
      refine ⟨hdiff, ?_⟩
      dsimp only
      rw [heq_s]
      calc ‖-(deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s + 1 / (s - 1)) -
              rayLogDerivDiff χ 0 0 s‖
          ≤ ‖-(deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s + 1 / (s - 1))‖ +
              ‖rayLogDerivDiff χ 0 0 s‖ := norm_sub_le _ _
        _ = ‖deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s + 1 / (s - 1)‖ +
              ‖rayLogDerivDiff χ 0 0 s‖ := by rw [norm_neg]
        _ ≤ C_ld_b * ((Real.log (|s.im| + 4)) ^ 2 + (M : ℝ) ^ 3) + C_D := add_le_add hbnd_s hD_bnd
        _ ≤ C_ld_b * ((Real.log H) ^ 2 + (M : ℝ) ^ 3) + C_D := by gcongr
        _ ≤ (C_ld_b + C_D) * ((Real.log H) ^ 2 + (M : ℝ) ^ ε * Real.log H + (M : ℝ) ^ 3) := by
            have h1 : 0 ≤ (M : ℝ) ^ ε * Real.log H := by positivity
            nlinarith only [hCldb_pos, hCD_pos, hlogH_sq_ge1, h1, hM3_nn]

/-! ## Section 2: Decay Helpers and Siegel-Walfisz Second Riesz Mean Bound -/

/-- Super-polynomial decay of `exp(-c * (log X)^(3/4))` against any power `(log X)^K`. -/
private lemma superpoly_decay_rpow34 {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (Real.log X) ^ K * Real.exp (-(c * (Real.log X) ^ ((3 : ℝ) / 4))) ≤ 1 := by
  have htend : Tendsto (fun u : ℝ => Real.log u / u ^ ((3 : ℝ) / 4)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    -- Compare via `t = u^(3/4)`: `log u = (4/3) * log t`, so `log u / u^(3/4) = (4/3) * log t / t`.
    have hsub : Tendsto (fun u : ℝ => u ^ ((3 : ℝ) / 4)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)
    have hcomp : Tendsto (fun u : ℝ => ((4 : ℝ) / 3) * ((Real.log (u ^ ((3 : ℝ) / 4))) ^ 1 /
        (1 * (u ^ ((3 : ℝ) / 4)) + 0))) atTop (𝓝 (((4 : ℝ) / 3) * 0)) :=
      (h1.comp hsub).const_mul ((4 : ℝ) / 3)
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    rw [Real.log_rpow (by linarith), pow_one, one_mul, add_zero]
    field_simp [show (u : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 by positivity]
  have hlt : ∀ᶠ u : ℝ in atTop, Real.log u / u ^ ((3 : ℝ) / 4) < c / ((K : ℝ) + 1) :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨U₀, hU₀⟩ := hlt.exists_forall_of_atTop
  refine ⟨max 16 (Real.exp (max U₀ 4)), le_max_left _ _, fun X hX => ?_⟩
  have hlogX_ge : max U₀ 4 ≤ Real.log X := by
    rw [← Real.log_exp (max U₀ 4)]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hX)
  set u : ℝ := Real.log X
  have hu4 : 4 ≤ u := le_trans (le_max_right _ _) hlogX_ge
  have huU : U₀ ≤ u := le_trans (le_max_left _ _) hlogX_ge
  have hdiv : Real.log u / u ^ ((3 : ℝ) / 4) < c / ((K : ℝ) + 1) := hU₀ u huU
  have hu34_pos : 0 < u ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
  have hmul : Real.log u < (c / ((K : ℝ) + 1)) * u ^ ((3 : ℝ) / 4) :=
    (div_lt_iff₀ hu34_pos).mp hdiv
  have hK_le : (K : ℝ) * Real.log u ≤ c * u ^ ((3 : ℝ) / 4) := by
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have h1 : (K : ℝ) * Real.log u ≤ (K : ℝ) * ((c / ((K : ℝ) + 1)) * u ^ ((3 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left hmul.le hK_nn
    have h2 : (K : ℝ) / ((K : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc (K : ℝ) * Real.log u
        ≤ ((K : ℝ) / ((K : ℝ) + 1)) * (c * u ^ ((3 : ℝ) / 4)) := by
          convert h1 using 1; ring
      _ ≤ 1 * (c * u ^ ((3 : ℝ) / 4)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = c * u ^ ((3 : ℝ) / 4) := one_mul _
  have hpow_eq : u ^ K = Real.exp ((K : ℝ) * Real.log u) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) K)]
  rw [hpow_eq, ← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- Eventually `log u / u^(1/4) < δ` for any `δ > 0`. -/
private lemma eventually_log_le_mul_rpow14 {δ : ℝ} (hδ : 0 < δ) :
    ∃ U₀ : ℝ, 4 ≤ U₀ ∧ ∀ u : ℝ, U₀ ≤ u → Real.log u ≤ δ * u ^ ((1 : ℝ) / 4) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  have hsub : Tendsto (fun u : ℝ => u ^ ((1 : ℝ) / 4)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  have hcomp : Tendsto (fun u : ℝ => (4 : ℝ) * ((Real.log (u ^ ((1 : ℝ) / 4))) ^ 1 /
      (1 * (u ^ ((1 : ℝ) / 4)) + 0))) atTop (𝓝 ((4 : ℝ) * 0)) :=
    (h1.comp hsub).const_mul 4
  rw [mul_zero] at hcomp
  have htend : Tendsto (fun u : ℝ => Real.log u / u ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    rw [Real.log_rpow (by linarith), pow_one, one_mul, add_zero]
    field_simp [show (u : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 by positivity]
  obtain ⟨U₁, hU₁⟩ := (htend.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨max U₁ 4, le_max_right _ _, fun u hu => ?_⟩
  have hlt := hU₁ u (le_trans (le_max_left _ _) hu)
  have hu14 : 0 < u ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith [le_max_right U₁ 4]) _
  exact ((div_lt_iff₀ hu14).mp hlt).le

/-- Uniform bound `‖rayPrimeDirichlet χ j k (c + t*I)‖ ≤ C₀ / (c - 1)` for `1 < c ≤ 2`. -/
private lemma norm_rayPrimeDirichlet_le_inv_sub_one_sw :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (M : ℕ) (χ : RayChar M) (j k : ℤ) (c t : ℝ),
      1 < c → c ≤ 2 → ‖rayPrimeDirichlet χ j k ((c : ℂ) + (t : ℂ) * I)‖ ≤ C₀ / (c - 1) := by
  obtain ⟨c1, C1, hc1_pos, _, hC1_pos, hreg1⟩ := rayPrimeReg_holo_and_bound (M := 1) le_rfl
  refine ⟨1 + C1 * (Real.log 4) ^ 2, by positivity, fun M χ j k c t hc hc2 => ?_⟩
  have hdom : Summable (fun n : ℕ => (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c)) :=
    summable_primeIdealNormCount_log_rpow hc
  have hterm : ∀ n : ℕ,
      ‖rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c) := by
    intro n
    by_cases hn1 : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · simp [rayPrimeCoeff_zero, primeIdealNormCount_zero]
      · simp [rayPrimeCoeff_one, primeIdealNormCount_one]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1_le
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
      rw [hre, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      gcongr; exact norm_rayPrimeCoeff_le χ j k n
  have hsn : Summable (fun n : ℕ =>
      ‖rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom
  have htriv_eq : ∀ n : ℕ,
      rayPrimeCoeff (RayChar.trivial 1) 0 0 n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (c : ℂ) =
      (((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c) : ℝ) : ℂ) := by
    intro n
    by_cases hn1 : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · simp [rayPrimeCoeff_zero, primeIdealNormCount_zero]
      · simp [rayPrimeCoeff_one, primeIdealNormCount_one]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hrc : rayPrimeCoeff (RayChar.trivial 1) 0 0 n = (primeIdealNormCount n : ℂ) := by
        unfold rayPrimeCoeff primeIdealNormCount
        have h1 : ∀ p ∈ primeIdealNormFinset n, rayGrossenchar (RayChar.trivial 1) 0 0 p = 1 := by
          intro p hp
          simp only [primeIdealNormFinset, Finset.mem_filter] at hp
          have hp0 : p ≠ 0 := hp.2.ne_zero
          simp [rayGrossenchar, RayChar.trivial, thetaOf, deltaOf, grossencharReal, hp0]
          intro h; norm_num at h
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hnc : ((n : ℂ) ^ (c : ℂ)) = (((n : ℝ) ^ c : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
      rw [hrc, hnc, div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.rpow_neg hn_pos.le]
      push_cast; ring
  have hsum_eq : (∑' n : ℕ, (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c)) =
      (rayPrimeDirichlet (RayChar.trivial 1) 0 0 (c : ℂ)).re := by
    unfold rayPrimeDirichlet; simp_rw [htriv_eq]; rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hreg_eq := rayPrimeReg_eq_on_re_gt_one (M := 1) le_rfl (RayChar.trivial 1) 0 0
    (s := (c : ℂ)) (by simpa using hc)
  have hnot_nt : ¬ ((RayChar.trivial 1).isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by
    simp [RayChar.isNontrivial, RayChar.trivial]
  simp only [hnot_nt, ↓reduceIte] at hreg_eq
  have htriv_re_le : (rayPrimeDirichlet (RayChar.trivial 1) 0 0 (c : ℂ)).re ≤
      1 / (c - 1) + C1 * (Real.log 4) ^ 2 := by
    have hsplit : rayPrimeDirichlet (RayChar.trivial 1) 0 0 (c : ℂ) =
        1 / ((c : ℂ) - 1) + rayPrimeReg (RayChar.trivial 1) 0 0 (c : ℂ) := by rw [hreg_eq]; ring
    rw [hsplit, Complex.add_re]
    have h1re : (1 / ((c : ℂ) - 1)).re = 1 / (c - 1) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [h1re]
    have hreg_bnd := (hreg1 (RayChar.trivial 1) 0 0 (c : ℂ) (by
      simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, zero_add, Int.cast_zero]
      have hpos : 0 < c1 / Real.log 4 := div_pos hc1_pos (Real.log_pos (by norm_num))
      linarith) (by simpa using hc2)).2
    have hre_le : (rayPrimeReg (RayChar.trivial 1) 0 0 (c : ℂ)).re ≤
        ‖rayPrimeReg (RayChar.trivial 1) 0 0 (c : ℂ)‖ := Complex.re_le_norm _
    simp only [Complex.ofReal_im, abs_zero, zero_add, Int.cast_zero] at hreg_bnd
    linarith
  have hinv_ge1 : (1 : ℝ) ≤ 1 / (c - 1) := (one_le_div (by linarith)).mpr (by linarith)
  calc ‖rayPrimeDirichlet χ j k ((c : ℂ) + (t : ℂ) * I)‖
      ≤ ∑' n : ℕ, ‖rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) /
          (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c) :=
        hsn.tsum_le_tsum hterm hdom
    _ = (rayPrimeDirichlet (RayChar.trivial 1) 0 0 (c : ℂ)).re := hsum_eq
    _ ≤ 1 / (c - 1) + C1 * (Real.log 4) ^ 2 := htriv_re_le
    _ ≤ 1 / (c - 1) + C1 * (Real.log 4) ^ 2 * (1 / (c - 1)) := by
        nlinarith [mul_nonneg hC1_pos.le (sq_nonneg (Real.log 4))]
    _ = (1 + C1 * (Real.log 4) ^ 2) / (c - 1) := by ring

/-- Tail integral bound for `1 / |t|^3` on `{|t| ≥ T}`: `∫_{|t| ≥ T} 1 / |t|^3 dt ≤ 1 / T^2`. -/
private lemma integral_inv_abs_cube_tail_sw {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) {t : ℝ | T ≤ |t|} ∧
    ∫ t in {t : ℝ | T ≤ |t|}, (1 : ℝ) / |t| ^ 3 ≤ 1 / T ^ 2 := by
  have hIoi_int : IntegrableOn (fun t : ℝ => t ^ (-(3 : ℝ))) (Set.Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hIoi_eq : ∫ t in Set.Ioi T, t ^ (-(3 : ℝ)) = 1 / (2 * T ^ 2) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hT]
    have hpow : T ^ (-(3 : ℝ) + 1) = (T ^ 2)⁻¹ := by
      have h1 : -(3 : ℝ) + 1 = -(2 : ℝ) := by norm_num
      rw [h1, Real.rpow_neg hT.le, Real.rpow_two]
    rw [hpow]; field_simp [hT.ne']; ring
  have hIci_int : IntegrableOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) (Set.Ici T) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine hIoi_int.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only; have ht_pos : 0 < t := lt_trans hT ht
    rw [abs_of_pos ht_pos, Real.rpow_neg ht_pos.le, one_div]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hIic_int : IntegrableOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) (Set.Iic (-T)) := by
    have hcomp := hIci_int.comp_neg
    have hneg_set : -Set.Ici T = Set.Iic (-T) := by
      ext t; simp only [Set.mem_neg, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
    rw [hneg_set] at hcomp
    refine hcomp.congr_fun (fun t _ => ?_) measurableSet_Iic; simp [abs_neg]
  have hset : {t : ℝ | T ≤ |t|} = Set.Iic (-T) ∪ Set.Ici T := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor
    · rintro (h | h); right; exact h; left; linarith
    · rintro (h | h); right; linarith; left; exact h
  rw [hset]
  refine ⟨hIic_int.union hIci_int, ?_⟩
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ici T) := by
    rw [Set.disjoint_left]; intro t h1 h2; simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2; linarith
  rw [setIntegral_union hdisj measurableSet_Ici hIic_int hIci_int]
  have hIci_val : ∫ t in Set.Ici T, (1 : ℝ) / |t| ^ 3 = 1 / (2 * T ^ 2) := by
    rw [integral_Ici_eq_integral_Ioi]
    have hcongr : Set.EqOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) (fun t : ℝ => t ^ (-(3 : ℝ))) (Set.Ioi T) := by
      intro t ht; dsimp only; have ht_pos : 0 < t := lt_trans hT ht
      rw [abs_of_pos ht_pos, Real.rpow_neg ht_pos.le, one_div]
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hIoi_eq]
  have hIic_val : ∫ t in Set.Iic (-T), (1 : ℝ) / |t| ^ 3 = 1 / (2 * T ^ 2) := by
    have h := integral_comp_neg_Iic (-T) (fun x : ℝ => (1 : ℝ) / |x| ^ 3)
    simp only [abs_neg, neg_neg] at h
    rw [h, ← integral_Ici_eq_integral_Ioi, hIci_val]
  rw [hIic_val, hIci_val]
  have hsum : 1 / (2 * T ^ 2) + 1 / (2 * T ^ 2) = 1 / T ^ 2 := by ring
  linarith

set_option maxHeartbeats 400000 in
/-- Express `rayRiesz2 - mainTerm` as a vertical integral of `rayPrimeReg` on `Re(s) = c > 1`. -/
private lemma rayRiesz2_sub_main_eq_integral_sw {M : ℕ} (hM : 1 ≤ M)
    {C₀ : ℝ}
    (hdir : ∀ (M' : ℕ) (χ : RayChar M') (j k : ℤ) (c t : ℝ),
      1 < c → c ≤ 2 → ‖rayPrimeDirichlet χ j k ((c : ℂ) + (t : ℂ) * I)‖ ≤ C₀ / (c - 1))
    (χ : RayChar M) (j k : ℤ) {c X : ℝ} (hc_gt1 : 1 < c) (hc_le2 : c ≤ 2) (hX1 : 1 ≤ X)
    (hreg_cont : Continuous (fun t : ℝ => rayPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I))) :
    rayRiesz2 χ j k X -
      (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (((X - 1) ^ 3 / 6 : ℝ) : ℂ)) =
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      rayPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I) *
        ((X : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 2) /
          (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1) * (((c : ℂ) + (t : ℂ) * I) + 2))) := by
  have hc_pos : 0 < c := by linarith
  have hX_pos : 0 < X := by linarith
  rw [rayRiesz2_eq_integral χ j k hc_gt1 hX1]
  by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
  · simp only [hnt, ↓reduceIte, sub_zero]
    apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [rayPrimeReg_eq_on_re_gt_one hM χ j k (by simp [hc_gt1])]
    simp only [hnt, ↓reduceIte]
    congr 1; congr 1; ring
  · simp only [hnt, ↓reduceIte]
    have hjk : j = 0 ∧ k = 0 := by
      by_contra h; exact hnt (Or.inr fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
    rcases hjk with ⟨rfl, rfl⟩
    rw [← riesz2_pole1_integral hc_gt1 hX1, ← mul_sub]
    apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
    have hf_dom : ∀ t : ℝ, ‖rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I) *
        ((X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)))‖ ≤
        (C₀ / (c - 1) * (X ^ (c + 2) / c)) * (1 / (c ^ 2 + t ^ 2)) := by
      intro t
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 := by simp
      rw [hre]
      have hd1 := hdir M χ 0 0 c t hc_gt1 hc_le2
      have hn0 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have hsq : ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn1 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
        have hsq : ‖(c : ℂ) + 1 + (t : ℂ) * I‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        calc Real.sqrt (c ^ 2 + t ^ 2) ≤ Real.sqrt ((c + 1) ^ 2 + t ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn2 : c ≤ ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((c : ℂ) + 2 + (t : ℂ) * I)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
        have h2re : ((2 : ℂ)).re = 2 := by norm_num
        rw [h2re, abs_of_nonneg (by linarith)] at this; linarith
      have hprod : (c ^ 2 + t ^ 2) * c ≤
          ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
        have h12 : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
          calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
                (Real.mul_self_sqrt (by positivity)).symm
            _ ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ :=
                mul_le_mul hn0 hn1 (Real.sqrt_nonneg _) (norm_nonneg _)
        exact mul_le_mul h12 hn2 hc_pos.le (by positivity)
      have hdiv_le : X ^ (c + 2) / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ *
          ‖(c : ℂ) + 2 + (t : ℂ) * I‖) ≤ X ^ (c + 2) / ((c ^ 2 + t ^ 2) * c) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hprod
      have hC0_nn : 0 ≤ C₀ / (c - 1) := le_trans (norm_nonneg _) hd1
      calc ‖rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I)‖ *
            (X ^ (c + 2) / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ *
              ‖(c : ℂ) + 2 + (t : ℂ) * I‖))
          ≤ (C₀ / (c - 1)) * (X ^ (c + 2) / ((c ^ 2 + t ^ 2) * c)) :=
            mul_le_mul hd1 hdiv_le (by positivity) hC0_nn
        _ = (C₀ / (c - 1) * (X ^ (c + 2) / c)) * (1 / (c ^ 2 + t ^ 2)) := by
            field_simp [(show c - 1 ≠ 0 by linarith), hc_pos.ne', (show c ^ 2 + t ^ 2 ≠ 0 by positivity)]
    have hti : Continuous (fun t : ℝ => (t : ℂ) * I) := Complex.continuous_ofReal.mul continuous_const
    have hct : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) := continuous_const.add hti
    have hct1 : Continuous (fun t : ℝ => (c : ℂ) + 1 + (t : ℂ) * I) := continuous_const.add hti
    have hct2 : Continuous (fun t : ℝ => (c : ℂ) + 2 + (t : ℂ) * I) := continuous_const.add hti
    have hcpow_c : Continuous (fun t : ℝ => (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2)) :=
      Continuous.const_cpow (hct.add continuous_const) (Or.inl (by exact_mod_cast hX_pos.ne'))
    have hcont_dir : Continuous (fun t : ℝ => rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I)) := by
      have heq_dir : (fun t : ℝ => rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I)) =
          (fun t : ℝ => rayPrimeReg χ 0 0 ((c : ℂ) + (t : ℂ) * I) + 1 / (((c : ℂ) + (t : ℂ) * I) - 1)) := by
        ext t
        have := rayPrimeReg_eq_on_re_gt_one hM χ 0 0 (s := (c : ℂ) + (t : ℂ) * I) (by simp [hc_gt1])
        simp only [hnt, ↓reduceIte] at this; rw [this]; ring
      rw [heq_dir]
      have hinv_cont : Continuous (fun t : ℝ => (1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) - 1)) := by
        simp_rw [one_div]
        refine Continuous.inv₀ (hct.sub continuous_const) fun t => ?_
        intro h; have := congrArg Complex.re h; simp at this; linarith
      exact hreg_cont.add hinv_cont
    have hdenom1_cont : Continuous (fun t : ℝ =>
        ((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)) :=
      (hct.mul hct1).mul hct2
    have hquot1_cont : Continuous (fun t : ℝ =>
        (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) := by
      refine hcpow_c.div hdenom1_cont fun t => mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hint1 : Integrable (fun t : ℝ => rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I) *
        ((X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)))) :=
      ((integrable_inv_cube_shift hc_pos).const_mul _).mono'
        (hcont_dir.mul hquot1_cont).aestronglyMeasurable (Filter.Eventually.of_forall hf_dom)
    have hdenom2_cont : Continuous (fun t : ℝ =>
        ((c : ℂ) + (t : ℂ) * I - 1) * ((c : ℂ) + (t : ℂ) * I) *
          ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)) :=
      (((hct.sub continuous_const).mul hct).mul hct1).mul hct2
    have hcont2 : Continuous (fun t : ℝ => (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
        (((c : ℂ) + (t : ℂ) * I - 1) * ((c : ℂ) + (t : ℂ) * I) *
          ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) := by
      refine hcpow_c.div hdenom2_cont fun t => mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hint2 : Integrable (fun t : ℝ => (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
        (((c : ℂ) + (t : ℂ) * I - 1) * ((c : ℂ) + (t : ℂ) * I) *
          ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) := by
      refine ((integrable_inv_cube_shift hc_pos).const_mul (X ^ (c + 2) / ((c - 1) * c))).mono'
        hcont2.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 := by simp
      rw [hre]
      have hcm1 : c - 1 ≤ ‖(c : ℂ) + (t : ℂ) * I - 1‖ := by
        have := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I - 1)
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_zero, add_zero] at this
        rw [abs_of_nonneg (by linarith)] at this; exact this
      have hn0 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have hsq : ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn1 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
        have hsq : ‖(c : ℂ) + 1 + (t : ℂ) * I‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        calc Real.sqrt (c ^ 2 + t ^ 2) ≤ Real.sqrt ((c + 1) ^ 2 + t ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn2 : c ≤ ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((c : ℂ) + 2 + (t : ℂ) * I)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
        have h2re : ((2 : ℂ)).re = 2 := by norm_num
        rw [h2re, abs_of_nonneg (by linarith)] at this; linarith
      have hprod : (c - 1) * (c ^ 2 + t ^ 2) * c ≤
          ‖(c : ℂ) + (t : ℂ) * I - 1‖ * ‖(c : ℂ) + (t : ℂ) * I‖ *
            ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
        have h12 : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
          calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
                (Real.mul_self_sqrt (by positivity)).symm
            _ ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ :=
                mul_le_mul hn0 hn1 (Real.sqrt_nonneg _) (norm_nonneg _)
        have h123 : (c - 1) * (c ^ 2 + t ^ 2) ≤
            ‖(c : ℂ) + (t : ℂ) * I - 1‖ * (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖) :=
          mul_le_mul hcm1 h12 (by positivity) (norm_nonneg _)
        have h1234 := mul_le_mul h123 hn2 hc_pos.le (by positivity)
        linarith
      calc X ^ (c + 2) / (‖(c : ℂ) + (t : ℂ) * I - 1‖ * ‖(c : ℂ) + (t : ℂ) * I‖ *
            ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖)
          ≤ X ^ (c + 2) / ((c - 1) * (c ^ 2 + t ^ 2) * c) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hprod
        _ = X ^ (c + 2) / ((c - 1) * c) * (1 / (c ^ 2 + t ^ 2)) := by
            field_simp [(show c - 1 ≠ 0 by linarith), hc_pos.ne', (show c ^ 2 + t ^ 2 ≠ 0 by positivity)]
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [rayPrimeReg_eq_on_re_gt_one hM χ 0 0 (by simp [hc_gt1])]
    simp only [hnt, ↓reduceIte]
    have hd_eq : ((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1) * (((c : ℂ) + (t : ℂ) * I) + 2) =
        ((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I) := by ring
    rw [hd_eq, sub_mul (rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I)), div_mul_div_comm, one_mul]
    congr 2; ring

set_option maxHeartbeats 1200000 in
/-- **Siegel-Walfisz Uniform Second Riesz Mean Error Bound**:
    For arbitrary `A B : ℕ`, uniformly over all `1 ≤ M ≤ (log X)^A`, `χ : RayChar M`,
    and `|j|, |k| ≤ (log X)^A`,
    `‖rayRiesz2 χ j k X - δ_triv * (X - 1)^3 / 6‖ ≤ C_R * X^3 / (log X)^(3 * B + 8)`. -/
theorem rayRiesz2_siegel_walfisz (A B : ℕ) :
    ∃ (C_R X₀ : ℝ), 0 < C_R ∧ 16 ≤ X₀ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (X : ℝ),
        X₀ ≤ X → (M : ℝ) ≤ (Real.log X) ^ A →
        (|j| : ℝ) ≤ (Real.log X) ^ A → (|k| : ℝ) ≤ (Real.log X) ^ A →
        ‖rayRiesz2 χ j k X -
          (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (((X - 1) ^ 3 / 6 : ℝ) : ℂ))‖ ≤
          C_R * X ^ 3 / (Real.log X) ^ (3 * B + 8) := by
  set ε : ℝ := 1 / (4 * ((A : ℝ) + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨c₀, C_ε, C_reg, hc0_pos, hc0_le64, hCε_pos, hCε_le64, hCreg_pos, hreg⟩ :=
    swPrimeReg_holo_and_bound_uniform ε hε
  obtain ⟨C₀, hC0_pos, hdir⟩ := norm_rayPrimeDirichlet_le_inv_sub_one_sw
  set K_T : ℕ := 2 * B + 3 * A + 10
  set N_H : ℕ := A + K_T + 4
  set P_dec : ℕ := 3 * B + 3 * A + 10
  obtain ⟨X_dec, hXdec_ge16, hdec⟩ := superpoly_decay_rpow34 hCε_pos P_dec
  have hδ_pos : 0 < c₀ / (C_ε * (N_H : ℝ)) := by
    have hNH_pos : (0 : ℝ) < (N_H : ℝ) := by exact_mod_cast (show 0 < N_H by omega)
    positivity
  obtain ⟨U_dom, hUdom_ge4, hdom⟩ := eventually_log_le_mul_rpow14 hδ_pos
  set X₀ : ℝ := max X_dec (Real.exp U_dom)
  have hX0_ge16 : 16 ≤ X₀ := le_trans hXdec_ge16 (le_max_left _ _)
  set M_reg : ℝ := C_reg * ((N_H : ℝ) ^ 2 + (N_H : ℝ) + 1)
  have hMreg_pos : 0 < M_reg := by positivity
  set C_R : ℝ := Real.exp 1 * (C₀ + 1) + 4 * Real.exp 1 * M_reg + 16 * M_reg + 1
  refine ⟨C_R, X₀, by positivity, hX0_ge16, fun {M} hM χ j k X hX hM_le hj hk => ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hX16 : 16 ≤ X := le_trans hX0_ge16 hX
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set L : ℝ := Real.log X
  have hL_ge_U : U_dom ≤ L := by
    dsimp only [L]; rw [← Real.log_exp U_dom]
    exact Real.log_le_log (Real.exp_pos U_dom) (le_trans (le_max_right _ _) hX)
  have hL_ge4 : 4 ≤ L := le_trans hUdom_ge4 hL_ge_U
  have hL_pos : 0 < L := by linarith
  set c : ℝ := 1 + 1 / L
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hL_pos]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]; have h1 : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) hL_pos.le; linarith
  have hc_pos : 0 < c := by linarith
  set T : ℝ := L ^ K_T
  have hT_pos : 0 < T := by positivity
  have hT_ge4 : 4 ≤ T := by
    calc (4 : ℝ) ≤ L := hL_ge4
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ K_T := pow_le_pow_right₀ (by linarith) (by omega)
  -- Modulus powers vs `L^(1/4)` via `ε = 1 / (4 * (A + 1))`
  have hAε_le : (A : ℝ) * ε ≤ 1 / 4 := by
    dsimp only [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hMε_le_L : (M : ℝ) ^ ε ≤ L := by
    calc (M : ℝ) ^ ε ≤ (L ^ A) ^ ε := Real.rpow_le_rpow (by linarith) hM_le hε.le
      _ = L ^ ((A : ℝ) * ε) := by rw [← Real.rpow_natCast L A, ← Real.rpow_mul hL_pos.le]
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = L := Real.rpow_one L
  have hL14_le_Mnegε : L ^ (-(1 : ℝ) / 4) ≤ (M : ℝ) ^ (-ε) := by
    calc L ^ (-(1 : ℝ) / 4) ≤ L ^ (-((A : ℝ) * ε)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (L ^ A) ^ (-ε) := by
          rw [← Real.rpow_natCast L A, ← Real.rpow_mul hL_pos.le]; congr 1; ring
      _ ≤ (M : ℝ) ^ (-ε) := Real.rpow_le_rpow_of_nonpos (by linarith) hM_le (by linarith)
  -- Bound `H_T = M * (|j| + |k| + T + 4) ≤ L ^ N_H`
  set H_T : ℝ := (M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + T + 4)
  have hHT_ge4 : 4 ≤ H_T := by
    dsimp only [H_T]
    have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
    have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
    have h3 : (4 : ℝ) ≤ (|j| : ℝ) + (|k| : ℝ) + T + 4 := by linarith
    nlinarith
  have hHT_le : H_T ≤ L ^ N_H := by
    have hjT : (|j| : ℝ) ≤ T := hj.trans (pow_le_pow_right₀ (by linarith) (by omega))
    have hkT : (|k| : ℝ) ≤ T := hk.trans (pow_le_pow_right₀ (by linarith) (by omega))
    have h4L4 : (4 : ℝ) ≤ L ^ 4 := by
      calc (4 : ℝ) ≤ L := hL_ge4
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hinner : (|j| : ℝ) + (|k| : ℝ) + T + 4 ≤ L ^ 4 * T := by nlinarith
    calc H_T ≤ L ^ A * (L ^ 4 * L ^ K_T) := by
          dsimp only [H_T]; exact mul_le_mul hM_le hinner (by positivity) (by positivity)
      _ = L ^ N_H := by dsimp only [N_H]; rw [← pow_add, ← pow_add]; congr 1; omega
  have hlogHT_le : Real.log H_T ≤ (N_H : ℝ) * Real.log L := by
    calc Real.log H_T ≤ Real.log (L ^ N_H) := Real.log_le_log (by linarith) hHT_le
      _ = (N_H : ℝ) * Real.log L := Real.log_pow L N_H
  -- Uniform left vertical abscissa `σ₁ = 1 - C_ε * L ^ (-1/4)`
  set σ₁ : ℝ := 1 - C_ε * L ^ (-(1 : ℝ) / 4)
  have hL14_pos : 0 < L ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hL_pos _
  have hL14_ge1 : 1 ≤ L ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have hLneg14_le1 : L ^ (-(1 : ℝ) / 4) ≤ 1 := by
    rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg hL_pos.le]
    exact inv_le_one_of_one_le₀ hL14_ge1
  have hσ1_ge34 : (3 : ℝ) / 4 ≤ σ₁ := by
    dsimp only [σ₁]; nlinarith [Real.rpow_nonneg hL_pos.le (-(1 : ℝ) / 4)]
  have hσ1_lt_c : σ₁ < c := by
    have h1 : 0 < C_ε * L ^ (-(1 : ℝ) / 4) := mul_pos hCε_pos (Real.rpow_pos_of_pos hL_pos _)
    dsimp only [σ₁, c]; linarith [div_pos one_pos hL_pos]
  -- Key domination: `C_ε * L^(-1/4) ≤ c₀ / log H_T` and `≤ C_ε * M^(-ε)`
  have hwidth_le_c0 : C_ε * L ^ (-(1 : ℝ) / 4) ≤ c₀ / Real.log H_T := by
    have hlogHT_pos : 0 < Real.log H_T := Real.log_pos (by linarith)
    rw [le_div_iff₀ hlogHT_pos]
    have hdomL := hdom L hL_ge_U
    have hNH_pos : (0 : ℝ) < (N_H : ℝ) := by exact_mod_cast (show 0 < N_H by omega)
    have hprod : C_ε * (N_H : ℝ) * Real.log L ≤ c₀ * L ^ ((1 : ℝ) / 4) := by
      have h1 := mul_le_mul_of_nonneg_left hdomL (by positivity : 0 ≤ C_ε * (N_H : ℝ))
      have h2 : C_ε * (N_H : ℝ) * (c₀ / (C_ε * (N_H : ℝ)) * L ^ ((1 : ℝ) / 4)) =
          c₀ * L ^ ((1 : ℝ) / 4) := by field_simp [hCε_pos.ne', hNH_pos.ne']
      linarith
    have hstep1 : C_ε * L ^ (-(1 : ℝ) / 4) * Real.log H_T ≤
        (C_ε * (N_H : ℝ) * Real.log L) * L ^ (-(1 : ℝ) / 4) := by
      have h1 : C_ε * L ^ (-(1 : ℝ) / 4) * Real.log H_T ≤
          C_ε * L ^ (-(1 : ℝ) / 4) * ((N_H : ℝ) * Real.log L) :=
        mul_le_mul_of_nonneg_left hlogHT_le (by positivity)
      linarith
    calc C_ε * L ^ (-(1 : ℝ) / 4) * Real.log H_T
        ≤ (C_ε * (N_H : ℝ) * Real.log L) * L ^ (-(1 : ℝ) / 4) := hstep1
      _ ≤ (c₀ * L ^ ((1 : ℝ) / 4)) * L ^ (-(1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hL_pos.le _)
      _ = c₀ * (L ^ ((1 : ℝ) / 4) * L ^ (-(1 : ℝ) / 4)) := by ring
      _ = c₀ := by
          rw [← Real.rpow_add hL_pos, show (1 : ℝ) / 4 + -(1 : ℝ) / 4 = 0 by ring,
            Real.rpow_zero, mul_one]
  have hwidth_le_M : C_ε * L ^ (-(1 : ℝ) / 4) ≤ C_ε * (M : ℝ) ^ (-ε) :=
    mul_le_mul_of_nonneg_left hL14_le_Mnegε hCε_pos.le
  -- Uniform bound on `rayPrimeReg χ j k s` for every `s` with `σ₁ ≤ s.re ≤ 2` and `|s.im| ≤ T`
  have hreg_rect : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      DifferentiableAt ℂ (swPrimeReg χ j k) s ∧
      ‖swPrimeReg χ j k s‖ ≤ M_reg * L ^ (3 * A + 2) := by
    intro s hs_lo hs_hi hs_im
    set Hs : ℝ := (M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)
    have hHs_ge4 : 4 ≤ Hs := by
      dsimp only [Hs]
      have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
      have h3 : (4 : ℝ) ≤ (|j| : ℝ) + (|k| : ℝ) + |s.im| + 4 := by linarith [abs_nonneg s.im]
      nlinarith
    have hHs_le : Hs ≤ H_T := by
      dsimp only [Hs, H_T]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hlogHs_pos : 0 < Real.log Hs := Real.log_pos (by linarith)
    have hlogHs_le : Real.log Hs ≤ Real.log H_T := Real.log_le_log (by linarith) hHs_le
    have hmin_ge : C_ε * L ^ (-(1 : ℝ) / 4) ≤ min (c₀ / Real.log Hs) (C_ε * (M : ℝ) ^ (-ε)) := by
      refine le_min ?_ hwidth_le_M
      exact hwidth_le_c0.trans (div_le_div_of_nonneg_left hc0_pos.le hlogHs_pos hlogHs_le)
    have ⟨hd, hb⟩ := hreg hM χ j k s (by dsimp only [σ₁] at hs_lo; linarith) hs_hi
    refine ⟨hd, hb.trans ?_⟩
    have hlogL_le : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    have hlogHs_L : Real.log Hs ≤ (N_H : ℝ) * L :=
      hlogHs_le.trans (hlogHT_le.trans (mul_le_mul_of_nonneg_left hlogL_le (Nat.cast_nonneg N_H)))
    have hlogHs_sq : (Real.log Hs) ^ 2 ≤ (N_H : ℝ) ^ 2 * L ^ 2 := by
      have h1 := mul_le_mul hlogHs_L hlogHs_L hlogHs_pos.le (by positivity)
      linarith
    have hMε_log : (M : ℝ) ^ ε * Real.log Hs ≤ (N_H : ℝ) * L ^ 2 := by
      have h1 := mul_le_mul hMε_le_L hlogHs_L hlogHs_pos.le hL_pos.le
      linarith
    have hL2_le : L ^ 2 ≤ L ^ (3 * A + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have hM3_le : (M : ℝ) ^ 3 ≤ L ^ (3 * A + 2) := by
      calc (M : ℝ) ^ 3 ≤ (L ^ A) ^ 3 := pow_le_pow_left₀ (by linarith) hM_le 3
        _ = L ^ (3 * A) := by rw [← pow_mul]; congr 1; ring
        _ ≤ L ^ (3 * A + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have hsum_le : (Real.log Hs) ^ 2 + (M : ℝ) ^ ε * Real.log Hs + (M : ℝ) ^ 3 ≤
        ((N_H : ℝ) ^ 2 + (N_H : ℝ) + 1) * L ^ (3 * A + 2) := by
      have h1 : (N_H : ℝ) ^ 2 * L ^ 2 ≤ (N_H : ℝ) ^ 2 * L ^ (3 * A + 2) :=
        mul_le_mul_of_nonneg_left hL2_le (by positivity)
      have h2 : (N_H : ℝ) * L ^ 2 ≤ (N_H : ℝ) * L ^ (3 * A + 2) :=
        mul_le_mul_of_nonneg_left hL2_le (Nat.cast_nonneg N_H)
      linarith
    dsimp only [M_reg]
    calc C_reg * ((Real.log Hs) ^ 2 + (M : ℝ) ^ ε * Real.log Hs + (M : ℝ) ^ 3)
        ≤ C_reg * (((N_H : ℝ) ^ 2 + (N_H : ℝ) + 1) * L ^ (3 * A + 2)) :=
          mul_le_mul_of_nonneg_left hsum_le hCreg_pos.le
      _ = (C_reg * ((N_H : ℝ) ^ 2 + (N_H : ℝ) + 1)) * L ^ (3 * A + 2) := by ring
  -- Define integrand `f(s) = swPrimeReg χ j k s * X^(s + 2) / (s * (s + 1) * (s + 2))`
  let f : ℂ → ℂ := fun s =>
    swPrimeReg χ j k s * ((X : ℂ) ^ (s + 2) / (s * (s + 1) * (s + 2)))
  have hreg_cont_c_sw : Continuous (fun t : ℝ => swPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun t => by
      have hdiff := (hreg hM χ j k ((c : ℂ) + (t : ℂ) * I) (by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        have hpos : 0 < min (c₀ / Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |t| + 4)))
            (C_ε * (M : ℝ) ^ (-ε)) := by
          refine lt_min ?_ (mul_pos hCε_pos (Real.rpow_pos_of_pos (by linarith) _))
          refine div_pos hc0_pos (Real.log_pos ?_)
          have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
          have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
          have h3 : (4 : ℝ) ≤ (|j| : ℝ) + (|k| : ℝ) + |t| + 4 := by linarith [abs_nonneg t]
          nlinarith
        have him : ((c : ℂ) + (t : ℂ) * I).im = t := by simp
        rw [him]; linarith) (by simp [hc_le2])).1
      have hct : Continuous (fun x : ℝ => (c : ℂ) + (x : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ContinuousAt.comp (f := fun x : ℝ => (c : ℂ) + (x : ℂ) * I)
        (g := swPrimeReg χ j k) hdiff.continuousAt hct.continuousAt
  have hreg_eq_c : ∀ t : ℝ, rayPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I) =
      swPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I) :=
    fun t => (swPrimeReg_eq_rayPrimeReg_on_re_gt_one hM χ j k (by simp [hc_gt1])).symm
  have hreg_cont_c : Continuous (fun t : ℝ => rayPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I)) :=
    hreg_cont_c_sw.congr fun t => (hreg_eq_c t).symm
  -- Step A: Express `rayRiesz2 - mainTerm` as `(1 / (2*π)) * ∫ t : ℝ, f (c + t*I)`
  have hmain_int := rayRiesz2_sub_main_eq_integral_sw hM hdir χ j k hc_gt1 hc_le2 hX1 hreg_cont_c
  simp_rw [hreg_eq_c] at hmain_int
  rw [hmain_int]
  -- Step B: Bound `f(c + t*I)` and split `∫ t : ℝ` into `[-T, T]` and `{T ≤ |t|}`
  have hXc_eq : X ^ (c + 2) = Real.exp 1 * X ^ 3 := by
    have hexp : X ^ (c + 2) = X ^ (1 / L) * X ^ (3 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; congr 1; dsimp only [c]; ring
    rw [hexp, Real.rpow_def_of_pos hX_pos, mul_one_div_cancel hL_pos.ne',
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hf_right_bnd : ∀ t : ℝ, ‖swPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I)‖ ≤ (C₀ + 1) * L := by
    intro t
    rw [swPrimeReg_eq_rayPrimeReg_on_re_gt_one hM χ j k (by simp [hc_gt1]),
      rayPrimeReg_eq_on_re_gt_one hM χ j k (by simp [hc_gt1])]
    have hcm1 : c - 1 = 1 / L := by dsimp only [c]; ring
    split_ifs with hnt
    · have hd := hdir M χ j k c t hc_gt1 hc_le2
      rw [hcm1, div_div_eq_mul_div, div_one] at hd; linarith
    · have hjk : j = 0 ∧ k = 0 := by
        by_contra h; exact hnt (Or.inr fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
      rcases hjk with ⟨rfl, rfl⟩
      have hd := hdir M χ 0 0 c t hc_gt1 hc_le2
      rw [hcm1, div_div_eq_mul_div, div_one] at hd
      have hpole : ‖(1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) - 1)‖ ≤ L := by
        rw [norm_div, norm_one]
        have hge : 1 / L ≤ ‖((c : ℂ) + (t : ℂ) * I) - 1‖ := by
          have := Complex.abs_re_le_norm (((c : ℂ) + (t : ℂ) * I) - 1)
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_zero, add_zero] at this
          rw [hcm1, abs_of_pos (by positivity)] at this; exact this
        calc 1 / ‖((c : ℂ) + (t : ℂ) * I) - 1‖ ≤ 1 / (1 / L) :=
              one_div_le_one_div_of_le (by positivity) hge
          _ = L := one_div_one_div L
      calc ‖rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I) - 1 / (((c : ℂ) + (t : ℂ) * I) - 1)‖
          ≤ ‖rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I)‖ +
            ‖(1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) - 1)‖ := norm_sub_le _ _
        _ ≤ C₀ * L + L := add_le_add hd hpole
        _ = (C₀ + 1) * L := by ring
  have hf_int_R : Integrable (fun t : ℝ => f ((c : ℂ) + (t : ℂ) * I)) := by
    have hct : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcpow_c : Continuous (fun t : ℝ => (X : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 2)) :=
      Continuous.const_cpow (hct.add continuous_const) (Or.inl (by exact_mod_cast hX_pos.ne'))
    have hdenom_c : Continuous (fun t : ℝ =>
        ((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1) * (((c : ℂ) + (t : ℂ) * I) + 2)) :=
      (hct.mul (hct.add continuous_const)).mul (hct.add continuous_const)
    have hquot_c : Continuous (fun t : ℝ =>
        (X : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 2) /
          (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1) * (((c : ℂ) + (t : ℂ) * I) + 2))) := by
      refine hcpow_c.div hdenom_c fun t => mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    refine ((integrable_inv_cube_shift hc_pos).const_mul (((C₀ + 1) * L) * (X ^ (c + 2) / c))).mono'
      (hreg_cont_c.mul hquot_c).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [f]
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre : ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 := by simp
    rw [hre]
    have hn0 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
      have hsq : ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn1 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖((c : ℂ) + (t : ℂ) * I) + 1‖ := by
      have hsq : ‖((c : ℂ) + (t : ℂ) * I) + 1‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      calc Real.sqrt (c ^ 2 + t ^ 2) ≤ Real.sqrt ((c + 1) ^ 2 + t ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = ‖((c : ℂ) + (t : ℂ) * I) + 1‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn2 : c ≤ ‖((c : ℂ) + (t : ℂ) * I) + 2‖ := by
      have := Complex.abs_re_le_norm (((c : ℂ) + (t : ℂ) * I) + 2)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
      have h2re : ((2 : ℂ)).re = 2 := by norm_num
      rw [h2re, abs_of_nonneg (by linarith)] at this; linarith
    have hprod : (c ^ 2 + t ^ 2) * c ≤
        ‖(c : ℂ) + (t : ℂ) * I‖ * ‖((c : ℂ) + (t : ℂ) * I) + 1‖ * ‖((c : ℂ) + (t : ℂ) * I) + 2‖ := by
      have h12 : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖((c : ℂ) + (t : ℂ) * I) + 1‖ := by
        calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
              (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖((c : ℂ) + (t : ℂ) * I) + 1‖ :=
              mul_le_mul hn0 hn1 (Real.sqrt_nonneg _) (norm_nonneg _)
      exact mul_le_mul h12 hn2 hc_pos.le (by positivity)
    have hdiv_le : X ^ (c + 2) / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖((c : ℂ) + (t : ℂ) * I) + 1‖ *
        ‖((c : ℂ) + (t : ℂ) * I) + 2‖) ≤ X ^ (c + 2) / ((c ^ 2 + t ^ 2) * c) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hprod
    calc ‖swPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I)‖ *
          (X ^ (c + 2) / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖((c : ℂ) + (t : ℂ) * I) + 1‖ *
            ‖((c : ℂ) + (t : ℂ) * I) + 2‖))
        ≤ ((C₀ + 1) * L) * (X ^ (c + 2) / ((c ^ 2 + t ^ 2) * c)) :=
          mul_le_mul (hf_right_bnd t) hdiv_le (by positivity) (by positivity)
      _ = ((C₀ + 1) * L) * (X ^ (c + 2) / c) * (1 / (c ^ 2 + t ^ 2)) := by
          field_simp [hc_pos.ne', (show c ^ 2 + t ^ 2 ≠ 0 by positivity)]
  have hmeas_Ioc : MeasurableSet (Set.Ioc (-T) T) := measurableSet_Ioc
  have hcompl_eq : (Set.Ioc (-T) T)ᶜ =ᵐ[volume] {t : ℝ | T ≤ |t|} := by
    have hdiff : (Set.Ioc (-T) T)ᶜ \ {t : ℝ | T ≤ |t|} ∪ {t : ℝ | T ≤ |t|} \ (Set.Ioc (-T) T)ᶜ ⊆ {T} := by
      intro t ht
      simp only [Set.mem_union, Set.mem_diff, Set.mem_compl_iff, Set.mem_Ioc, Set.mem_setOf_eq,
        Set.mem_singleton_iff, not_and_or, not_lt, not_le] at ht ⊢
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h1 with h1 | h1
        · exact absurd (by rw [abs_of_nonpos (by linarith)]; linarith) (not_le.mpr h2)
        · exact absurd (by rw [abs_of_pos (by linarith)]; linarith) (not_le.mpr h2)
      · have hle : -T < t ∧ t ≤ T := by
          by_contra h; push Not at h
          by_cases h1' : -T < t
          · exact h2 (Or.inr (h h1'))
          · exact h2 (Or.inl (not_lt.mp h1'))
        rcases le_abs.mp h1 with h1' | h1'
        · linarith
        · linarith
    exact MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null (Set.subset_union_left.trans hdiff) (by simp),
      measure_mono_null (Set.subset_union_right.trans hdiff) (by simp)⟩
  have hsplit_int : ∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) +
      ∫ t in {t : ℝ | T ≤ |t|}, f ((c : ℂ) + (t : ℂ) * I) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_congr_set hcompl_eq]
    exact (integral_add_compl hmeas_Ioc hf_int_R).symm
  -- Tail bound on `{T ≤ |t|}`:
  have htail_bnd : ‖∫ t in {t : ℝ | T ≤ |t|}, f ((c : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp 1 * (C₀ + 1) * X ^ 3 / L ^ (3 * B + 8) := by
    have ⟨hint_tail, hval_tail⟩ := integral_inv_abs_cube_tail_sw hT_pos
    have hdom_tail : ∀ t ∈ {t : ℝ | T ≤ |t|},
        ‖f ((c : ℂ) + (t : ℂ) * I)‖ ≤ (Real.exp 1 * (C₀ + 1) * L * X ^ 3) * (1 / |t| ^ 3) := by
      intro t ht
      have ht_ge : T ≤ |t| := ht
      have htabs_pos : 0 < |t| := lt_of_lt_of_le hT_pos ht_ge
      dsimp only [f]
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 := by simp
      rw [hre, hXc_eq]
      have him0 : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)
      have him1 : |t| ≤ ‖((c : ℂ) + (t : ℂ) * I) + 1‖ := by
        simpa using Complex.abs_im_le_norm (((c : ℂ) + (t : ℂ) * I) + 1)
      have him2 : |t| ≤ ‖((c : ℂ) + (t : ℂ) * I) + 2‖ := by
        simpa using Complex.abs_im_le_norm (((c : ℂ) + (t : ℂ) * I) + 2)
      have hprod : |t| ^ 3 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖((c : ℂ) + (t : ℂ) * I) + 1‖ *
          ‖((c : ℂ) + (t : ℂ) * I) + 2‖ := by
        have h12 : |t| ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖((c : ℂ) + (t : ℂ) * I) + 1‖ := by
          rw [sq]; exact mul_le_mul him0 him1 (abs_nonneg t) (norm_nonneg _)
        calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
          _ ≤ (‖(c : ℂ) + (t : ℂ) * I‖ * ‖((c : ℂ) + (t : ℂ) * I) + 1‖) *
                ‖((c : ℂ) + (t : ℂ) * I) + 2‖ :=
              mul_le_mul h12 him2 (abs_nonneg t) (by positivity)
      have hdiv_le : Real.exp 1 * X ^ 3 / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖((c : ℂ) + (t : ℂ) * I) + 1‖ *
          ‖((c : ℂ) + (t : ℂ) * I) + 2‖) ≤ Real.exp 1 * X ^ 3 / |t| ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
      calc ‖swPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I)‖ *
            (Real.exp 1 * X ^ 3 / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖((c : ℂ) + (t : ℂ) * I) + 1‖ *
              ‖((c : ℂ) + (t : ℂ) * I) + 2‖))
          ≤ ((C₀ + 1) * L) * (Real.exp 1 * X ^ 3 / |t| ^ 3) :=
            mul_le_mul (hf_right_bnd t) hdiv_le (by positivity) (by positivity)
        _ = (Real.exp 1 * (C₀ + 1) * L * X ^ 3) * (1 / |t| ^ 3) := by ring
    have hmeas_tail : MeasurableSet {t : ℝ | T ≤ |t|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hle1 : ‖∫ t in {t : ℝ | T ≤ |t|}, f ((c : ℂ) + (t : ℂ) * I)‖ ≤
        ∫ t in {t : ℝ | T ≤ |t|}, (Real.exp 1 * (C₀ + 1) * L * X ^ 3) * (1 / |t| ^ 3) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      exact MeasureTheory.setIntegral_mono_on hf_int_R.integrableOn.norm (hint_tail.const_mul _)
        hmeas_tail hdom_tail
    rw [integral_const_mul] at hle1
    have hT2_ge : L ^ (3 * B + 9) ≤ T ^ 2 := by
      dsimp only [T]; rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    calc ‖∫ t in {t : ℝ | T ≤ |t|}, f ((c : ℂ) + (t : ℂ) * I)‖
        ≤ (Real.exp 1 * (C₀ + 1) * L * X ^ 3) * (1 / T ^ 2) :=
          hle1.trans (mul_le_mul_of_nonneg_left hval_tail (by positivity))
      _ ≤ (Real.exp 1 * (C₀ + 1) * L * X ^ 3) * (1 / L ^ (3 * B + 9)) := by gcongr
      _ = Real.exp 1 * (C₀ + 1) * X ^ 3 / L ^ (3 * B + 8) := by
          rw [show 3 * B + 9 = (3 * B + 8) + 1 by omega, pow_succ]
          field_simp [hL_pos.ne']
          ring
  -- Step C: Cauchy's Rectangle Theorem on `[σ₁, c] × [-T, T]`
  have hf_rect_diff : DifferentiableOn ℂ f
      (Set.uIcc ((σ₁ : ℂ) + (-T : ℂ) * I).re ((c : ℂ) + (T : ℂ) * I).re ×ℂ
       Set.uIcc ((σ₁ : ℂ) + (-T : ℂ) * I).im ((c : ℂ) + (T : ℂ) * I).im) := by
    intro s hs
    have hs_re_mem : s.re ∈ Set.Icc σ₁ c := by
      have h1 := hs.1
      simp only [Set.mem_preimage, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, add_zero,
        Complex.neg_re, Complex.neg_im, neg_zero, sub_self] at h1
      rwa [Set.uIcc_of_le hσ1_lt_c.le] at h1
    have hs_im_mem : s.im ∈ Set.Icc (-T) T := by
      have h2 := hs.2
      simp only [Set.mem_preimage, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
        Complex.neg_re, Complex.neg_im, neg_zero] at h2
      rwa [Set.uIcc_of_le (by linarith)] at h2
    have hreg_s : DifferentiableAt ℂ (swPrimeReg χ j k) s :=
      (hreg_rect s hs_re_mem.1 (hs_re_mem.2.trans hc_le2) (abs_le.mpr hs_im_mem)).1
    have hcpow_s : DifferentiableAt ℂ (fun w : ℂ => (X : ℂ) ^ (w + 2)) s := by
      have hX_ne : (X : ℂ) ≠ 0 := by exact_mod_cast hX_pos.ne'
      have hrew : (fun w : ℂ => (X : ℂ) ^ (w + 2)) =
          fun w => Complex.exp (Complex.log (X : ℂ) * (w + 2)) := by
        ext w; rw [Complex.cpow_def_of_ne_zero hX_ne]
      rw [hrew]
      exact (differentiableAt_const _ |>.mul (differentiableAt_id.add (differentiableAt_const _))).cexp
    have hden_s : DifferentiableAt ℂ (fun w : ℂ => w * (w + 1) * (w + 2)) s :=
      (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _))).mul
        (differentiableAt_id.add (differentiableAt_const _))
    have hden_ne : s * (s + 1) * (s + 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · intro h; rw [h, Complex.zero_re] at hs_re_mem; linarith [hs_re_mem.1]
      · intro h; have := congrArg Complex.re h; simp at this; linarith [hs_re_mem.1]
      · intro h; have := congrArg Complex.re h; simp at this; linarith [hs_re_mem.1]
    exact (hreg_s.mul (hcpow_s.div hden_s hden_ne)).differentiableWithinAt
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((σ₁ : ℂ) + (-T : ℂ) * I) ((c : ℂ) + (T : ℂ) * I) hf_rect_diff
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, add_zero, Complex.neg_re, Complex.neg_im,
    neg_zero, sub_self, Complex.add_im, Complex.mul_im, zero_add] at hcauchy
  have hrect_eq : ∫ y in (-T)..T, f ((c : ℂ) + (y : ℂ) * I) =
      (∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * I)) +
      I * (∫ x in σ₁..c, f ((x : ℂ) + (-T : ℂ) * I)) -
      I * (∫ x in σ₁..c, f ((x : ℂ) + (T : ℂ) * I)) := by
    have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
    have h1 := congrArg (I * ·) hcauchy
    simp only [smul_eq_mul, mul_zero, mul_add, mul_sub, ← mul_assoc, hI2, neg_mul, sub_neg_eq_add, Complex.ofReal_neg] at h1
    simp only [neg_mul]
    linear_combination -h1
  -- Bound the horizontal segments `y = ±T, x ∈ [σ₁, c]`
  have hhoriz_bnd : ∀ y : ℝ, |y| = T →
      ‖∫ x in σ₁..c, f ((x : ℂ) + (y : ℂ) * I)‖ ≤
      2 * Real.exp 1 * M_reg * X ^ 3 / L ^ (3 * B + 8) := by
    intro y hy
    have hT3_ge : L ^ (3 * B + 3 * A + 10) ≤ T ^ 3 := by
      dsimp only [T]; rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp 1 * M_reg * X ^ 3 / L ^ (3 * B + 8))
      fun x hx => ?_).trans ?_
    · rw [Set.uIoc_of_le hσ1_lt_c.le] at hx
      set s : ℂ := (x : ℂ) + (y : ℂ) * I
      have hs_re : s.re = x := by simp [s]
      have hs_im : s.im = y := by simp [s]
      have hreg_b := (hreg_rect s (by rw [hs_re]; exact hx.1.le)
        (by rw [hs_re]; exact hx.2.trans hc_le2) (by rw [hs_im, hy])).2
      dsimp only [f]
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hs2_re : (s + 2).re = x + 2 := by simp [hs_re]
      rw [hs2_re]
      have hX_le : X ^ (x + 2) ≤ Real.exp 1 * X ^ 3 := by
        rw [← hXc_eq]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hx.2])
      have him0 : T ≤ ‖s‖ := by rw [← hy, ← hs_im]; exact Complex.abs_im_le_norm s
      have him1 : T ≤ ‖s + 1‖ := by
        have := Complex.abs_im_le_norm (s + 1); simp only [Complex.add_im, Complex.one_im, add_zero] at this
        rwa [← hy, ← hs_im]
      have him2 : T ≤ ‖s + 2‖ := by
        have := Complex.abs_im_le_norm (s + 2)
        have h2im : ((2 : ℂ)).im = 0 := by norm_num
        simp only [Complex.add_im, h2im, add_zero] at this; rwa [← hy, ← hs_im]
      have hprod : T ^ 3 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by
        have h12 : T ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
          rw [sq]; exact mul_le_mul him0 him1 hT_pos.le (norm_nonneg _)
        calc T ^ 3 = T ^ 2 * T := by ring
          _ ≤ (‖s‖ * ‖s + 1‖) * ‖s + 2‖ := mul_le_mul h12 him2 hT_pos.le (by positivity)
      have hdiv_le : X ^ (x + 2) / (‖s‖ * ‖s + 1‖ * ‖s + 2‖) ≤
          Real.exp 1 * X ^ 3 / L ^ (3 * B + 3 * A + 10) :=
        div_le_div₀ (by positivity) hX_le (by positivity) (hT3_ge.trans hprod)
      calc ‖swPrimeReg χ j k s‖ * (X ^ (x + 2) / (‖s‖ * ‖s + 1‖ * ‖s + 2‖))
          ≤ (M_reg * L ^ (3 * A + 2)) * (Real.exp 1 * X ^ 3 / L ^ (3 * B + 3 * A + 10)) :=
            mul_le_mul hreg_b hdiv_le (by positivity) (by positivity)
        _ = Real.exp 1 * M_reg * X ^ 3 / L ^ (3 * B + 8) := by
            rw [show 3 * B + 3 * A + 10 = (3 * B + 8) + (3 * A + 2) by omega, pow_add]
            field_simp [hL_pos.ne']
            ring
    · have hlen : |c - σ₁| ≤ 2 := by rw [abs_of_pos (by linarith)]; linarith
      calc (Real.exp 1 * M_reg * X ^ 3 / L ^ (3 * B + 8)) * |c - σ₁|
          ≤ (Real.exp 1 * M_reg * X ^ 3 / L ^ (3 * B + 8)) * 2 :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = 2 * Real.exp 1 * M_reg * X ^ 3 / L ^ (3 * B + 8) := by ring
  -- Bound the left vertical segment `x = σ₁, y ∈ [-T, T]`
  have hleft_bnd : ‖∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
      16 * M_reg * X ^ 3 / L ^ (3 * B + 8) := by
    have hX_sig : X ^ (σ₁ + 2) ≤ X ^ 3 / L ^ P_dec := by
      have hrew : X ^ (σ₁ + 2) = X ^ 3 * Real.exp (-(C_ε * L ^ ((3 : ℝ) / 4))) := by
        have h1 : X ^ (σ₁ + 2) = X ^ (3 : ℝ) * X ^ (-(C_ε * L ^ (-(1 : ℝ) / 4))) := by
          rw [← Real.rpow_add hX_pos]; congr 1; dsimp only [σ₁]; ring
        rw [h1, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.rpow_def_of_pos hX_pos]
        congr 2
        have hL_pow : L * L ^ (-(1 : ℝ) / 4) = L ^ ((3 : ℝ) / 4) := by
          calc L * L ^ (-(1 : ℝ) / 4) = L ^ (1 : ℝ) * L ^ (-(1 : ℝ) / 4) := by rw [Real.rpow_one]
            _ = L ^ ((1 : ℝ) + (-(1 : ℝ) / 4)) := (Real.rpow_add hL_pos _ _).symm
            _ = L ^ ((3 : ℝ) / 4) := by congr 1; norm_num
        calc L * -(C_ε * L ^ (-(1 : ℝ) / 4)) = -(C_ε * (L * L ^ (-(1 : ℝ) / 4))) := by ring
          _ = -(C_ε * L ^ ((3 : ℝ) / 4)) := by rw [hL_pow]
      rw [hrew]
      have hdec_X := hdec X (le_trans (le_max_left _ _) hX)
      have hdec_le : Real.exp (-(C_ε * L ^ ((3 : ℝ) / 4))) ≤ 1 / L ^ P_dec := by
        rw [le_div_iff₀ (by positivity), mul_comm]; exact hdec_X
      calc X ^ 3 * Real.exp (-(C_ε * L ^ ((3 : ℝ) / 4)))
          ≤ X ^ 3 * (1 / L ^ P_dec) := mul_le_mul_of_nonneg_left hdec_le (by positivity)
        _ = X ^ 3 / L ^ P_dec := by ring
    have hdom_left : ∀ y ∈ Set.Ioc (-T) T,
        ‖f ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
        (M_reg * L ^ (3 * A + 2) * (X ^ 3 / L ^ P_dec) / σ₁) * (1 / (σ₁ ^ 2 + y ^ 2)) := by
      intro y hy
      set s : ℂ := (σ₁ : ℂ) + (y : ℂ) * I
      have hs_re : s.re = σ₁ := by simp [s]
      have hs_im : s.im = y := by simp [s]
      have hreg_b := (hreg_rect s (by rw [hs_re]) (by rw [hs_re]; linarith)
        (by rw [hs_im]; exact abs_le.mpr ⟨hy.1.le, hy.2⟩)).2
      dsimp only [f]
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hs2_re : (s + 2).re = σ₁ + 2 := by simp [hs_re]
      rw [hs2_re]
      have hn0 : Real.sqrt (σ₁ ^ 2 + y ^ 2) ≤ ‖s‖ := by
        have hsq : ‖s‖ ^ 2 = σ₁ ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [s, sq]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn1 : Real.sqrt (σ₁ ^ 2 + y ^ 2) ≤ ‖s + 1‖ := by
        have hsq : ‖s + 1‖ ^ 2 = (σ₁ + 1) ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [s, sq]
        calc Real.sqrt (σ₁ ^ 2 + y ^ 2) ≤ Real.sqrt ((σ₁ + 1) ^ 2 + y ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = ‖s + 1‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn2 : σ₁ ≤ ‖s + 2‖ := by
        have := Complex.abs_re_le_norm (s + 2); simp only [Complex.add_re, hs_re] at this
        have h2re : ((2 : ℂ)).re = 2 := by norm_num
        rw [h2re, abs_of_nonneg (by linarith)] at this; linarith
      have hprod : (σ₁ ^ 2 + y ^ 2) * σ₁ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by
        have h12 : σ₁ ^ 2 + y ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
          calc σ₁ ^ 2 + y ^ 2 = Real.sqrt (σ₁ ^ 2 + y ^ 2) * Real.sqrt (σ₁ ^ 2 + y ^ 2) :=
                (Real.mul_self_sqrt (by positivity)).symm
            _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hn0 hn1 (Real.sqrt_nonneg _) (norm_nonneg _)
        exact mul_le_mul h12 hn2 (by linarith) (by positivity)
      have hdiv_le : X ^ (σ₁ + 2) / (‖s‖ * ‖s + 1‖ * ‖s + 2‖) ≤
          (X ^ 3 / L ^ P_dec) / ((σ₁ ^ 2 + y ^ 2) * σ₁) :=
        div_le_div₀ (by positivity) hX_sig (by positivity) hprod
      calc ‖swPrimeReg χ j k s‖ * (X ^ (σ₁ + 2) / (‖s‖ * ‖s + 1‖ * ‖s + 2‖))
          ≤ (M_reg * L ^ (3 * A + 2)) * ((X ^ 3 / L ^ P_dec) / ((σ₁ ^ 2 + y ^ 2) * σ₁)) :=
            mul_le_mul hreg_b hdiv_le (by positivity) (by positivity)
        _ = (M_reg * L ^ (3 * A + 2) * (X ^ 3 / L ^ P_dec) / σ₁) * (1 / (σ₁ ^ 2 + y ^ 2)) := by
            field_simp [show σ₁ ≠ 0 by linarith, show σ₁ ^ 2 + y ^ 2 ≠ 0 by positivity]
    have hcont_left : ContinuousOn (fun y : ℝ => f ((σ₁ : ℂ) + (y : ℂ) * I)) (Set.Icc (-T) T) := by
      intro y hy
      have hmaps : Set.MapsTo (fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I) (Set.Icc (-T) T)
          (Set.uIcc ((σ₁ : ℂ) + (-T : ℂ) * I).re ((c : ℂ) + (T : ℂ) * I).re ×ℂ
           Set.uIcc ((σ₁ : ℂ) + (-T : ℂ) * I).im ((c : ℂ) + (T : ℂ) * I).im) := by
        intro z hz; refine ⟨?_, ?_⟩
        · simp only [Set.mem_preimage, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, add_zero,
            Complex.neg_re, Complex.neg_im, neg_zero, sub_self]
          rw [Set.uIcc_of_le hσ1_lt_c.le]; exact ⟨le_rfl, hσ1_lt_c.le⟩
        · simp only [Set.mem_preimage, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
            Complex.neg_re, Complex.neg_im, neg_zero]
          rw [Set.uIcc_of_le (by linarith)]; exact hz
      have hline_cont : ContinuousOn (fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I) (Set.Icc (-T) T) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      exact (hf_rect_diff.continuousOn.comp hline_cont hmaps) y hy
    have hbase_int : ∫ y in Set.Ioc (-T) T, (1 : ℝ) / (σ₁ ^ 2 + y ^ 2) ≤ Real.pi / σ₁ := by
      have hint_all := integrable_inv_cube_shift (by linarith : 0 < σ₁)
      have hle_all : ∫ y in Set.Ioc (-T) T, (1 : ℝ) / (σ₁ ^ 2 + y ^ 2) ≤
          ∫ y : ℝ, (1 : ℝ) / (σ₁ ^ 2 + y ^ 2) :=
        MeasureTheory.setIntegral_le_integral hint_all (Filter.Eventually.of_forall fun y => by positivity)
      have heval : ∫ y : ℝ, (1 : ℝ) / (σ₁ ^ 2 + y ^ 2) = Real.pi / σ₁ := by
        have h1 : (fun y : ℝ => (1 : ℝ) / (σ₁ ^ 2 + y ^ 2)) =
            (fun y : ℝ => (σ₁ ^ 2)⁻¹ * (1 + (σ₁⁻¹ * y) ^ 2)⁻¹) := by
          ext y
          have hne : σ₁ ≠ 0 := by linarith
          have h1pos : 0 < σ₁ ^ 2 + y ^ 2 := by positivity
          have h2pos : 0 < 1 + (σ₁⁻¹ * y) ^ 2 := by positivity
          field_simp [hne, h1pos.ne', h2pos.ne']
        have hsub := MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) σ₁⁻¹
        rw [inv_inv, abs_of_pos (by linarith : 0 < σ₁), smul_eq_mul, integral_univ_inv_one_add_sq] at hsub
        rw [h1, integral_const_mul, hsub]; field_simp [show σ₁ ≠ 0 by linarith]
      linarith
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hle1 : ‖∫ y in Set.Ioc (-T) T, f ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
        ∫ y in Set.Ioc (-T) T,
          (M_reg * L ^ (3 * A + 2) * (X ^ 3 / L ^ P_dec) / σ₁) * (1 / (σ₁ ^ 2 + y ^ 2)) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on
        ((hcont_left.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).norm)
        (((integrable_inv_cube_shift (by linarith : 0 < σ₁)).integrableOn).const_mul _)
        measurableSet_Ioc hdom_left
    rw [integral_const_mul] at hle1
    have hpi_le4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    have hsig_inv : Real.pi / σ₁ ^ 2 ≤ 16 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    calc ‖∫ y in Set.Ioc (-T) T, f ((σ₁ : ℂ) + (y : ℂ) * I)‖
        ≤ (M_reg * L ^ (3 * A + 2) * (X ^ 3 / L ^ P_dec) / σ₁) * (Real.pi / σ₁) :=
          hle1.trans (mul_le_mul_of_nonneg_left hbase_int (by positivity))
      _ = (Real.pi / σ₁ ^ 2) * (M_reg * X ^ 3 / L ^ (3 * B + 8)) := by
          dsimp only [P_dec]
          rw [show 3 * B + 3 * A + 10 = (3 * B + 8) + (3 * A + 2) by omega, pow_add]
          field_simp [hL_pos.ne', show σ₁ ≠ 0 by linarith]
          ring
      _ ≤ 16 * (M_reg * X ^ 3 / L ^ (3 * B + 8)) :=
          mul_le_mul_of_nonneg_right hsig_inv (by positivity)
      _ = 16 * M_reg * X ^ 3 / L ^ (3 * B + 8) := by ring
  -- Step D: Combine all 4 pieces!
  have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h1_div_2pi : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hpi_ge1 (by positivity)
  have htot : ‖∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I)‖ ≤ C_R * X ^ 3 / L ^ (3 * B + 8) := by
    rw [hsplit_int, hrect_eq]
    have h1 := norm_add_le
      ((∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * I)) +
        I * (∫ x in σ₁..c, f ((x : ℂ) + (-T : ℂ) * I)) -
        I * (∫ x in σ₁..c, f ((x : ℂ) + (T : ℂ) * I)))
      (∫ t in {t : ℝ | T ≤ |t|}, f ((c : ℂ) + (t : ℂ) * I))
    have h2 := norm_sub_le
      ((∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * I)) +
        I * (∫ x in σ₁..c, f ((x : ℂ) + (-T : ℂ) * I)))
      (I * (∫ x in σ₁..c, f ((x : ℂ) + (T : ℂ) * I)))
    have h3 := norm_add_le
      (∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * I))
      (I * (∫ x in σ₁..c, f ((x : ℂ) + (-T : ℂ) * I)))
    have hbot := hhoriz_bnd (-T) (by rw [abs_neg, abs_of_pos hT_pos])
    rw [Complex.ofReal_neg] at hbot
    have htop := hhoriz_bnd T (abs_of_pos hT_pos)
    rw [norm_mul, Complex.norm_I, one_mul] at h2 h3
    have hCR_le : Real.exp 1 * (C₀ + 1) + 4 * Real.exp 1 * M_reg + 16 * M_reg ≤ C_R := by
      dsimp only [C_R]; linarith
    have hCR_sum : (Real.exp 1 * (C₀ + 1) + 4 * Real.exp 1 * M_reg + 16 * M_reg) * X ^ 3 /
        L ^ (3 * B + 8) ≤ C_R * X ^ 3 / L ^ (3 * B + 8) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCR_le (by positivity)) (by positivity)
    have hsum_eq : 16 * M_reg * X ^ 3 / L ^ (3 * B + 8) +
        2 * Real.exp 1 * M_reg * X ^ 3 / L ^ (3 * B + 8) +
        2 * Real.exp 1 * M_reg * X ^ 3 / L ^ (3 * B + 8) +
        Real.exp 1 * (C₀ + 1) * X ^ 3 / L ^ (3 * B + 8) =
        (Real.exp 1 * (C₀ + 1) + 4 * Real.exp 1 * M_reg + 16 * M_reg) * X ^ 3 / L ^ (3 * B + 8) := by ring
    linarith only [h1, h2, h3, hbot, htop, hleft_bnd, htail_bnd, hCR_sum, hsum_eq]
  rw [norm_mul]
  calc ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ * ‖∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I)‖
      ≤ 1 * (C_R * X ^ 3 / L ^ (3 * B + 8)) := mul_le_mul h1_div_2pi htot (norm_nonneg _) zero_le_one
    _ = C_R * X ^ 3 / L ^ (3 * B + 8) := one_mul _

end

end HeathBrown2001
