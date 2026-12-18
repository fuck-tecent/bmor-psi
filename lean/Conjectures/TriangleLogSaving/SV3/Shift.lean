import Conjectures.TriangleLogSaving.SV3.PerronRH
import Mathlib.Analysis.Complex.CauchyIntegral

open Complex Real Filter Finset Set MeasureTheory
open scoped Topology Classical ComplexConjugate
open LixiangAnalyticNumberTheory.RiemannZeta
open LixiangAnalyticNumberTheory.AnalyticTools
open LixiangAnalyticNumberTheory.DirichletSeries

namespace Conjectures.TriangleLogSaving.SV3Aux

noncomputable section

/-! ### Perron contour shift for `svQ u - (6/π²) u` on `Re(s) = 1/4 + η` -/

private lemma perron_sqfree_horiz_bound {σ U Y u C_h : ℝ} (hCh : 0 < C_h)
    (hY4 : 4 ≤ Y) (hYu : Y ≤ u) (hu3Y : u ≤ 3 * Y)
    (hσ1 : σ < 1) (hU_eq : U = Y ^ (6 : ℕ))
    (H_h : ∀ x t : ℝ, σ ≤ x → x ≤ 2 → 4 ≤ |t| →
      ‖svF ((x : ℂ) + (t : ℂ) * I)‖ ≤ C_h * (|t| + 2) ^ (1 / 2 : ℝ))
    (hG_contAt : ∀ s : ℂ, 1 / 4 < s.re → s ≠ 1 → ContinuousAt (fun w : ℂ => svF w * ((u : ℂ) ^ w / w)) s)
    (hσ_gt : 1 / 4 < σ) :
    ∀ t0 : ℝ, |t0| = U →
      ‖∫ x in σ..2, svF ((x : ℂ) + (t0 : ℂ) * I) *
        ((u : ℂ) ^ ((x : ℂ) + (t0 : ℂ) * I) / ((x : ℂ) + (t0 : ℂ) * I))‖ ≤
        18 * C_h * (2 * Real.pi) := by
  let G : ℂ → ℂ := fun s => svF s * ((u : ℂ) ^ s / s)
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hU_ge4 : 4 ≤ U := by
    rw [hU_eq]
    have : (4 : ℝ) ^ (6 : ℕ) ≤ Y ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) hY4 6
    norm_num at this; linarith
  intro t0 ht0
  have ht0_ge4 : 4 ≤ |t0| := by rw [ht0]; exact hU_ge4
  have h1 : ‖∫ x in σ..2, G ((x : ℂ) + (t0 : ℂ) * I)‖ ≤
      ∫ x in σ..2, ‖G ((x : ℂ) + (t0 : ℂ) * I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have hpt : ∀ x ∈ Set.Icc σ 2, ‖G ((x : ℂ) + (t0 : ℂ) * I)‖ ≤ 18 * C_h := by
    intro x hx
    dsimp only [G]
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    have hF := H_h x t0 hx.1 hx.2 ht0_ge4
    have hre_eq : ((x : ℂ) + (t0 : ℂ) * I).re = x := by simp
    rw [hre_eq]
    have hux : u ^ x ≤ 9 * Y ^ 2 := by
      calc u ^ x ≤ u ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hx.2
        _ = u ^ 2 := Real.rpow_two u
        _ ≤ 9 * Y ^ 2 := by nlinarith
    have hden : Y ^ (6 : ℕ) ≤ ‖(x : ℂ) + (t0 : ℂ) * I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + (t0 : ℂ) * I)
      simpa [ht0, hU_eq] using this
    have hU2 : (U + 2) ^ (1 / 2 : ℝ) ≤ 2 * Y ^ 3 := by
      have hY6 : (1 : ℝ) ≤ Y ^ (6 : ℕ) := one_le_pow₀ (by linarith)
      have h1' : U + 2 ≤ 4 * Y ^ (6 : ℕ) := by rw [hU_eq]; linarith
      calc (U + 2) ^ (1 / 2 : ℝ) ≤ (4 * Y ^ (6 : ℕ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by rw [hU_eq]; positivity) h1' (by norm_num)
        _ = Real.sqrt (4 * Y ^ (6 : ℕ)) := (Real.sqrt_eq_rpow _).symm
        _ = 2 * Y ^ 3 := by
            rw [show 4 * Y ^ (6 : ℕ) = (2 * Y ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [ht0] at hF
    calc ‖svF ((x : ℂ) + (t0 : ℂ) * I)‖ * (u ^ x / ‖(x : ℂ) + (t0 : ℂ) * I‖)
        ≤ (C_h * (2 * Y ^ 3)) * ((9 * Y ^ 2) / Y ^ (6 : ℕ)) := by
          refine mul_le_mul (hF.trans (mul_le_mul_of_nonneg_left hU2 hCh.le))
            (div_le_div₀ (by positivity) hux (by positivity) hden) (by positivity) (by positivity)
      _ = 18 * C_h / Y := by field_simp [hY0.ne']; ring
      _ ≤ 18 * C_h := div_le_self (by positivity) (by linarith)
  have hcG : ContinuousOn (fun x : ℝ => ‖G ((x : ℂ) + (t0 : ℂ) * I)‖) (Set.uIcc σ 2) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hre : 1 / 4 < ((x : ℂ) + (t0 : ℂ) * I).re := by simp; linarith [hx.1]
    have hne1 : (x : ℂ) + (t0 : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at ht0_ge4; linarith
    have hc_line : Continuous (fun y : ℝ => (y : ℂ) + (t0 : ℂ) * I) := by fun_prop
    have hca : ContinuousAt (fun y : ℝ => ‖G ((y : ℂ) + (t0 : ℂ) * I)‖) x :=
      (ContinuousAt.comp (g := G) (f := fun y : ℝ => (y : ℂ) + (t0 : ℂ) * I)
        (hG_contAt _ hre hne1) hc_line.continuousAt).norm
    exact hca.continuousWithinAt
  have h2 : (∫ x in σ..2, ‖G ((x : ℂ) + (t0 : ℂ) * I)‖) ≤ (2 - σ) * (18 * C_h) := by
    calc _ ≤ ∫ _x in σ..2, (18 * C_h) :=
          intervalIntegral.integral_mono_on (by linarith) hcG.intervalIntegrable intervalIntegrable_const hpt
      _ = (2 - σ) * (18 * C_h) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hpi : 2 - σ ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  calc ‖∫ x in σ..2, G ((x : ℂ) + (t0 : ℂ) * I)‖
      ≤ (2 - σ) * (18 * C_h) := h1.trans h2
    _ ≤ (2 * Real.pi) * (18 * C_h) := mul_le_mul_of_nonneg_right hpi (by positivity)
    _ = 18 * C_h * (2 * Real.pi) := by ring

lemma perron_sqfree_shift (hRH : RiemannHypothesisProp) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 8) :
    ∃ C_err : ℝ, 0 < C_err ∧ ∀ {Y u : ℝ}, 4 ≤ Y → Y ≤ u → u ≤ 3 * Y →
      (∀ n : ℕ, Y ^ (-3 : ℝ) ≤ |u - (n : ℝ)|) →
      let σ : ℝ := 1 / 4 + η
      let U : ℝ := Y ^ (6 : ℕ)
      ‖((svQ u - (6 / Real.pi ^ 2) * u : ℝ) : ℂ) -
        (1 / (2 * Real.pi : ℂ)) * ∫ t in (-U)..U,
          svF ((σ : ℂ) + (t : ℂ) * I) * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        C_err := by
  obtain ⟨C_h, hCh, H_h⟩ := norm_svF_horiz hRH hη0 hη1
  let σ : ℝ := 1 / 4 + η
  have hσ0 : 0 < σ := by dsimp only [σ]; linarith
  have hσ1 : σ < 1 := by dsimp only [σ]; linarith
  have hσ_gt : 1 / 4 < σ := by dsimp only [σ]; linarith
  let C_per : ℝ := 100
  refine ⟨C_per + 40 * C_h + 10, by positivity, ?_⟩
  intro Y u hY4 hYu hu3Y hdist
  dsimp only
  let U : ℝ := Y ^ (6 : ℕ)
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hU_pos : 0 < U := by dsimp only [U]; positivity
  -- Step 1: Truncated Perron bound on Re(s) = 2 at height U = Y^6
  have hper := perron_truncated_explicit (a := svSqC) (x := u) (c := 2) (T := U)
    hu0 (by norm_num) hU_pos (LSeriesSummable_svSqC (by norm_num))
  have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, svSqC n) = ((svQ u : ℝ) : ℂ) := by
    unfold svQ svSq svSqC
    push_cast
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  have htsum_2 : (∑' n : ℕ, ‖LSeries.term svSqC (2 : ℂ) n‖) ≤ 2 := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have h2 : ∀ n : ℕ, ‖LSeries.term svSqC (2 : ℂ) n‖ ≤ if 0 < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
      intro n
      cases n with
      | zero => simp [LSeries.term]
      | succ k =>
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_pos, norm_div, Complex.cpow_ofNat,
          norm_pow, Complex.norm_natCast]
        have hsv : ‖svSqC (k + 1)‖ ≤ 1 := by unfold svSqC; split_ifs <;> simp
        exact div_le_div_of_nonneg_right hsv (sq_nonneg _)
    have h3 : Summable (fun n : ℕ => if 0 < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs; exact le_rfl; positivity) h1
    have h4 := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h2 h3).tsum_le_tsum h2 h3
    have h5 := sum_inv_sq_tail_le 0
    simp only [↓reduceIte] at h5
    exact h4.trans h5
  have hper_bd : ‖dirichletContourIntegral svSqC u 2 U - ((svQ u : ℝ) : ℂ)‖ ≤ C_per := by
    rw [← hsum_eq]
    simp only [Complex.ofReal_ofNat] at hper
    refine hper.trans ?_
    have ht3 : (∑ n ∈ Finset.Icc 1 ⌊2 * u⌋₊, if (n : ℝ) = u then ‖svSqC n‖ * (1 / 2 + 2 / (Real.pi * U)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      split_ifs with heq
      · exfalso
        have h1 := hdist n
        rw [heq, sub_self, abs_zero] at h1
        have hpos : (0 : ℝ) < Y ^ (-3 : ℝ) := Real.rpow_pos_of_pos hY0 _
        linarith
      · rfl
    have ht2 : (∑ n ∈ Finset.Icc 1 ⌊2 * u⌋₊,
        if u / 2 ≤ n ∧ (n : ℝ) ≠ u then
          ‖svSqC n‖ * ((2 : ℝ) ^ (2 : ℝ) * (2 * u) / (Real.pi * U * |u - n|))
        else 0) ≤ 80 := by
      have hcard : ((Finset.Icc 1 ⌊2 * u⌋₊).card : ℝ) ≤ 6 * Y := by
        simp only [Nat.card_Icc, Nat.add_sub_cancel]
        exact (Nat.floor_le (by positivity)).trans (by linarith)
      have hterm : ∀ n ∈ Finset.Icc 1 ⌊2 * u⌋₊,
          (if u / 2 ≤ n ∧ (n : ℝ) ≠ u then
            ‖svSqC n‖ * ((2 : ℝ) ^ (2 : ℝ) * (2 * u) / (Real.pi * U * |u - n|))
          else 0) ≤ 24 * Y / (Real.pi * Y ^ 3) := by
        intro n _
        split_ifs with hcond
        · have hsv : ‖svSqC n‖ ≤ 1 := by unfold svSqC; split_ifs <;> simp
          have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [Real.rpow_two]; norm_num
          have hUY : Y ^ 3 ≤ U * |u - (n : ℝ)| := by
            have h1 := hdist n
            have hpow : U * Y ^ (-3 : ℝ) = Y ^ 3 := by
              dsimp only [U]
              rw [← Real.rpow_natCast Y 6, ← Real.rpow_add hY0]
              norm_num
            calc Y ^ 3 = U * Y ^ (-3 : ℝ) := hpow.symm
              _ ≤ U * |u - (n : ℝ)| := mul_le_mul_of_nonneg_left h1 hU_pos.le
          calc ‖svSqC n‖ * ((2 : ℝ) ^ (2 : ℝ) * (2 * u) / (Real.pi * U * |u - (n : ℝ)|))
              ≤ 1 * (4 * (2 * (3 * Y)) / (Real.pi * Y ^ 3)) := by
                rw [h22]
                refine mul_le_mul hsv ?_ (by positivity) zero_le_one
                exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hUY Real.pi_pos.le)
            _ = 24 * Y / (Real.pi * Y ^ 3) := by ring
        · positivity
      calc (∑ n ∈ Finset.Icc 1 ⌊2 * u⌋₊, _)
          ≤ ∑ _n ∈ Finset.Icc 1 ⌊2 * u⌋₊, (24 * Y / (Real.pi * Y ^ 3)) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 1 ⌊2 * u⌋₊).card : ℝ) * (24 * Y / (Real.pi * Y ^ 3)) := by simp
        _ ≤ (6 * Y) * (24 * Y / (Real.pi * Y ^ 3)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 144 / (Real.pi * Y) := by field_simp [hY0.ne', Real.pi_ne_zero]; ring
        _ ≤ 80 := by
            rw [div_le_iff₀ (mul_pos Real.pi_pos hY0)]
            nlinarith [Real.pi_gt_three]
    have ht1' : (u ^ (2 : ℝ) / (Real.pi * U * Real.log 2)) * ∑' n : ℕ, ‖LSeries.term svSqC (2 : ℂ) n‖ ≤ 12 := by
      have hlog2 : 1 / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hu2 : u ^ (2 : ℝ) = u ^ 2 := Real.rpow_two u
      have hu2_le : u ^ 2 ≤ 9 * Y ^ 2 := by nlinarith
      have hU_ge : Y ^ 2 ≤ U := by
        dsimp only [U]
        exact pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 6)
      have hden_le : Real.pi * Y ^ 2 * (1 / 2) ≤ Real.pi * U * Real.log 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hU_ge Real.pi_pos.le) hlog2 (by norm_num) (by positivity)
      calc (u ^ (2 : ℝ) / (Real.pi * U * Real.log 2)) * ∑' n : ℕ, ‖LSeries.term svSqC (2 : ℂ) n‖
          ≤ (9 * Y ^ 2 / (Real.pi * Y ^ 2 * (1 / 2))) * 2 := by
            rw [hu2]
            apply mul_le_mul _ htsum_2 (tsum_nonneg fun _ => norm_nonneg _) (by positivity)
            exact div_le_div₀ (by positivity) hu2_le (by positivity) hden_le
        _ = 36 / Real.pi := by field_simp [hY0.ne', Real.pi_ne_zero]; ring
        _ ≤ 12 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    dsimp only [C_per]
    linarith
  -- Step 2: Contour shift of H(s) = svF s * u^s / s - (6/π²) * u / (s - 1) on [σ, 2] × [-U, U]
  let G : ℂ → ℂ := fun s => svF s * ((u : ℂ) ^ s / s)
  let c_res : ℂ := ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (u : ℂ)
  let H : ℂ → ℂ := fun s =>
    if s = 1 then
      (riemannZeta₀ 1 * riemannZetaInv 2 * (u : ℂ)) +
      (deriv (fun w : ℂ => riemannZetaInv (2 * w) * ((u : ℂ) ^ w / w)) 1)
    else G s - c_res * (s - 1)⁻¹
  have hUo : IsOpen {s : ℂ | 1 / 4 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | 1 / 4 < s.re} := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (1 : ℂ))
      (hUo.mem_nhds (by simp; norm_num))]
    constructor
    · intro s hs
      have hs_re : 1 / 4 < s.re := hs.1
      have hs1 : s ≠ 1 := hs.2
      have hs0 : s ≠ 0 := by intro h; rw [h] at hs_re; simp at hs_re; norm_num at hs_re
      have h2s_re : 1 / 2 < (2 * s).re := by simp; linarith
      have hdiff_G : DifferentiableAt ℂ G s := by
        unfold G svF
        have hz := differentiableAt_riemannZeta hs1
        have hinv := ((riemannHypothesisProp_iff_analyticOnNhd_riemannZetaInv.mp hRH) (2 * s) h2s_re).differentiableAt.comp s
          (differentiableAt_const 2 |>.mul differentiableAt_id)
        have hcp : DifferentiableAt ℂ (fun w : ℂ => (u : ℂ) ^ w) s :=
          (differentiableAt_const (u : ℂ)).cpow differentiableAt_id (Or.inl (by simp [hu0]))
        exact (hz.mul hinv).mul (hcp.div differentiableAt_id hs0)
      have hdiff_pole : DifferentiableAt ℂ (fun w : ℂ => c_res * (w - 1)⁻¹) s :=
        differentiableAt_const _ |>.mul ((differentiableAt_id.sub (differentiableAt_const 1)).inv (sub_ne_zero.mpr hs1))
      have hev : H =ᶠ[𝓝 s] fun w => G w - c_res * (w - 1)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
        simp [H, hw]
      exact ((hdiff_G.sub hdiff_pole).congr_of_eventuallyEq hev).differentiableWithinAt
    · let φ : ℂ → ℂ := fun w => riemannZetaInv (2 * w) * ((u : ℂ) ^ w / w)
      have hφ_diff : DifferentiableAt ℂ φ 1 := by
        have h21 : 1 / 2 < (2 * (1 : ℂ)).re := by norm_num
        have hinv := ((riemannHypothesisProp_iff_analyticOnNhd_riemannZetaInv.mp hRH) (2 * 1) h21).differentiableAt.comp 1
          (differentiableAt_const 2 |>.mul differentiableAt_id)
        have hcp : DifferentiableAt ℂ (fun w : ℂ => (u : ℂ) ^ w) 1 :=
          (differentiableAt_const (u : ℂ)).cpow differentiableAt_id (Or.inl (by simp [hu0]))
        exact hinv.mul (hcp.div differentiableAt_id one_ne_zero)
      have hφ1 : φ 1 = c_res := by
        dsimp only [φ, c_res]
        rw [mul_one, Complex.cpow_one, div_one, riemannZetaInv_eq_inv_of_ne_one (by norm_num : (2 : ℂ) ≠ 1),
          riemannZeta_two]
        have hpi2 : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        push_cast
        field_simp [hpi2]
      have htend_slope : Tendsto (fun w : ℂ => (φ w - φ 1) / (w - 1)) (𝓝[≠] 1) (𝓝 (deriv φ 1)) := by
        have hd := hφ_diff.hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope] at hd
        exact hd.congr fun w => by simp [slope_def_field]
      have htend_z0 : Tendsto (fun w : ℂ => riemannZeta₀ w * φ w) (𝓝[≠] 1)
          (𝓝 (riemannZeta₀ 1 * (riemannZetaInv 2 * (u : ℂ)))) := by
        have h1 : Tendsto (fun w : ℂ => riemannZeta₀ w * φ w) (𝓝 1) (𝓝 (riemannZeta₀ 1 * φ 1)) :=
          (differentiable_riemannZeta₀_bridge.continuous.tendsto 1).mul hφ_diff.continuousAt.tendsto
        have h2 : φ 1 = riemannZetaInv 2 * (u : ℂ) := by simp [φ]
        rw [h2] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hval_eq : ∀ w : ℂ, w ≠ 1 → G w - c_res * (w - 1)⁻¹ =
          riemannZeta₀ w * φ w + (φ w - φ 1) / (w - 1) := by
        intro w hw
        have hzw := riemannZeta_sub_one_div_eq_riemannZeta₀ hw
        have hzeta : riemannZeta w = riemannZeta₀ w + (w - 1)⁻¹ := by
          have : riemannZeta w - 1 / (w - 1) = riemannZeta₀ w := hzw
          rw [one_div] at this
          linear_combination this
        dsimp only [G, svF, φ]
        rw [hzeta, ← hφ1]
        dsimp only [φ]
        rw [div_eq_mul_inv]
        ring
      have htend_H : Tendsto H (𝓝[≠] 1) (𝓝 (H 1)) := by
        have hsum := htend_z0.add htend_slope
        have hH1 : H 1 = riemannZeta₀ 1 * (riemannZetaInv 2 * (u : ℂ)) + deriv φ 1 := by
          simp only [H, ↓reduceIte, φ]; ring
        rw [hH1]
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hne : w ≠ 1 := hw
        simp only [H, hne, ↓reduceIte]
        exact (hval_eq w hne).symm
      exact continuousWithinAt_compl_self.mp htend_H
  have hG_contAt : ∀ s : ℂ, 1 / 4 < s.re → s ≠ 1 → ContinuousAt G s := by
    intro s hre hne1
    have hdiff_H := (hH_diff s hre).differentiableAt (hUo.mem_nhds hre)
    have heq : G =ᶠ[𝓝 s] fun w => H w + c_res * (w - 1)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hne1] with w hw; simp [H, hw]
    exact ((hdiff_H.continuousAt).add (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne1)))).congr heq.symm
  have hrect_zero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
    ((σ : ℂ) + ((-U : ℝ) : ℂ) * I) ((2 : ℂ) + (U : ℂ) * I)
    (hH_diff.mono fun s hs => by
      simp only [Complex.mem_reProdIm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.re_ofNat, Set.uIcc_of_le (by linarith : σ ≤ 2)] at hs
      change 1 / 4 < s.re
      linarith [hs.1.1])
  -- Extract G contour integral = c_res * 2*pi*I
  have hrect_G :
      (∫ x in σ..2, G ((x : ℂ) + ((-U : ℝ) : ℂ) * I)) -
      (∫ x in σ..2, G ((x : ℂ) + (U : ℂ) * I)) +
      I * (∫ t in (-U)..U, G ((2 : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-U)..U, G ((σ : ℂ) + (t : ℂ) * I)) =
        c_res * (2 * (Real.pi : ℂ) * I) := by
    have hH_eq_edge : ∀ s : ℂ, s ≠ 1 → H s = G s - c_res * (s - 1)⁻¹ := fun s hs => by simp [H, hs]
    have hbot : (∫ x in σ..2, H ((x : ℂ) + ((-U : ℝ) : ℂ) * I)) =
        (∫ x in σ..2, G ((x : ℂ) + ((-U : ℝ) : ℂ) * I)) -
        c_res * (∫ x in σ..2, ((x : ℂ) + ((-U : ℝ) : ℂ) * I - 1)⁻¹) := by
      have h1 : ∀ x ∈ Set.uIcc σ 2, H ((x : ℂ) + ((-U : ℝ) : ℂ) * I) =
          G ((x : ℂ) + ((-U : ℝ) : ℂ) * I) - c_res * ((x : ℂ) + ((-U : ℝ) : ℂ) * I - 1)⁻¹ :=
        fun x _ => hH_eq_edge _ (fun h => by have := congrArg Complex.im h; simp at this; linarith)
      rw [intervalIntegral.integral_congr h1]
      have hcG : ContinuousOn (fun x : ℝ => G ((x : ℂ) + ((-U : ℝ) : ℂ) * I)) (Set.uIcc σ 2) := by
        intro x hx
        have hre : 1 / 4 < ((x : ℂ) + ((-U : ℝ) : ℂ) * I).re := by
          rw [Set.uIcc_of_le (by linarith)] at hx; simp; linarith [hx.1]
        have hne1 : (x : ℂ) + ((-U : ℝ) : ℂ) * I ≠ 1 := fun h => by have := congrArg Complex.im h; simp at this; linarith
        have hc : Continuous (fun y : ℝ => (y : ℂ) + ((-U : ℝ) : ℂ) * I) := by fun_prop
        exact (ContinuousAt.comp (g := G) (f := fun y : ℝ => (y : ℂ) + ((-U : ℝ) : ℂ) * I)
          (hG_contAt _ hre hne1) hc.continuousAt).continuousWithinAt
      have hcP : ContinuousOn (fun x : ℝ => ((x : ℂ) + ((-U : ℝ) : ℂ) * I - 1)⁻¹) (Set.uIcc σ 2) :=
        ContinuousOn.inv₀ (by fun_prop) fun x _ h => by have := congrArg Complex.im h; simp at this; linarith
      rw [intervalIntegral.integral_sub hcG.intervalIntegrable (hcP.intervalIntegrable.const_mul c_res),
        intervalIntegral.integral_const_mul]
    have htop : (∫ x in σ..2, H ((x : ℂ) + (U : ℂ) * I)) =
        (∫ x in σ..2, G ((x : ℂ) + (U : ℂ) * I)) -
        c_res * (∫ x in σ..2, ((x : ℂ) + (U : ℂ) * I - 1)⁻¹) := by
      have h1 : ∀ x ∈ Set.uIcc σ 2, H ((x : ℂ) + (U : ℂ) * I) =
          G ((x : ℂ) + (U : ℂ) * I) - c_res * ((x : ℂ) + (U : ℂ) * I - 1)⁻¹ :=
        fun x _ => hH_eq_edge _ (fun h => by have := congrArg Complex.im h; simp at this; linarith)
      rw [intervalIntegral.integral_congr h1]
      have hcG : ContinuousOn (fun x : ℝ => G ((x : ℂ) + (U : ℂ) * I)) (Set.uIcc σ 2) := by
        intro x hx
        have hre : 1 / 4 < ((x : ℂ) + (U : ℂ) * I).re := by
          rw [Set.uIcc_of_le (by linarith)] at hx; simp; linarith [hx.1]
        have hne1 : (x : ℂ) + (U : ℂ) * I ≠ 1 := fun h => by have := congrArg Complex.im h; simp at this; linarith
        have hc : Continuous (fun y : ℝ => (y : ℂ) + (U : ℂ) * I) := by fun_prop
        exact (ContinuousAt.comp (g := G) (f := fun y : ℝ => (y : ℂ) + (U : ℂ) * I)
          (hG_contAt _ hre hne1) hc.continuousAt).continuousWithinAt
      have hcP : ContinuousOn (fun x : ℝ => ((x : ℂ) + (U : ℂ) * I - 1)⁻¹) (Set.uIcc σ 2) :=
        ContinuousOn.inv₀ (by fun_prop) fun x _ h => by have := congrArg Complex.im h; simp at this; linarith
      rw [intervalIntegral.integral_sub hcG.intervalIntegrable (hcP.intervalIntegrable.const_mul c_res),
        intervalIntegral.integral_const_mul]
    have hrgt : (∫ t in (-U)..U, H ((2 : ℂ) + (t : ℂ) * I)) =
        (∫ t in (-U)..U, G ((2 : ℂ) + (t : ℂ) * I)) -
        c_res * (∫ t in (-U)..U, ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹) := by
      have h1 : ∀ t ∈ Set.uIcc (-U) U, H ((2 : ℂ) + (t : ℂ) * I) =
          G ((2 : ℂ) + (t : ℂ) * I) - c_res * ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹ :=
        fun t _ => hH_eq_edge _ (fun h => by have := congrArg Complex.re h; simp at this)
      rw [intervalIntegral.integral_congr h1]
      have hcG : ContinuousOn (fun t : ℝ => G ((2 : ℂ) + (t : ℂ) * I)) (Set.uIcc (-U) U) := by
        intro t _
        have hre : 1 / 4 < ((2 : ℂ) + (t : ℂ) * I).re := by simp; norm_num
        have hne1 : (2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this
        have hc : Continuous (fun y : ℝ => (2 : ℂ) + (y : ℂ) * I) := by fun_prop
        exact (ContinuousAt.comp (g := G) (f := fun y : ℝ => (2 : ℂ) + (y : ℂ) * I)
          (hG_contAt _ hre hne1) hc.continuousAt).continuousWithinAt
      have hcP : ContinuousOn (fun t : ℝ => ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹) (Set.uIcc (-U) U) :=
        ContinuousOn.inv₀ (by fun_prop) fun t _ h => by have := congrArg Complex.re h; simp at this; norm_num at this
      rw [intervalIntegral.integral_sub hcG.intervalIntegrable (hcP.intervalIntegrable.const_mul c_res),
        intervalIntegral.integral_const_mul]
    have hlft : (∫ t in (-U)..U, H ((σ : ℂ) + (t : ℂ) * I)) =
        (∫ t in (-U)..U, G ((σ : ℂ) + (t : ℂ) * I)) -
        c_res * (∫ t in (-U)..U, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) := by
      have h1 : ∀ t ∈ Set.uIcc (-U) U, H ((σ : ℂ) + (t : ℂ) * I) =
          G ((σ : ℂ) + (t : ℂ) * I) - c_res * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹ :=
        fun t _ => hH_eq_edge _ (fun h => by have := congrArg Complex.re h; simp at this; linarith)
      rw [intervalIntegral.integral_congr h1]
      have hcG : ContinuousOn (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * I)) (Set.uIcc (-U) U) := by
        intro t _
        have hre : 1 / 4 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [σ]; linarith
        have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        have hc : Continuous (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) := by fun_prop
        exact (ContinuousAt.comp (g := G) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I)
          (hG_contAt _ hre hne1) hc.continuousAt).continuousWithinAt
      have hcP : ContinuousOn (fun t : ℝ => ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) (Set.uIcc (-U) U) :=
        ContinuousOn.inv₀ (by fun_prop) fun t _ h => by have := congrArg Complex.re h; simp at this; linarith
      rw [intervalIntegral.integral_sub hcG.intervalIntegrable (hcP.intervalIntegrable.const_mul c_res),
        intervalIntegral.integral_const_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.re_ofNat,
      Complex.add_im, Complex.mul_im, Complex.im_ofNat, zero_add, smul_eq_mul,
      Complex.ofReal_ofNat] at hrect_zero
    have hpole := rect_boundary_inv_sub_one hσ0 hσ1 hU_pos
    rw [hbot, htop, hrgt, hlft] at hrect_zero
    linear_combination hrect_zero + c_res * hpole
  -- Step 3: Relate right vertical edge to dirichletContourIntegral svSqC u 2 U and bound horizontal edges
  have hright_eq : (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-U)..U, G ((2 : ℂ) + (t : ℂ) * I)) =
      dirichletContourIntegral svSqC u 2 U := by
    unfold dirichletContourIntegral G svF
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hre : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
    simp only [Complex.ofReal_ofNat]
    rw [LSeries_svSqC_eq hre]
    ring
  have hshift_eq : dirichletContourIntegral svSqC u 2 U - c_res -
      (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-U)..U, G ((σ : ℂ) + (t : ℂ) * I)) =
      (1 / (2 * (Real.pi : ℂ) * I)) *
        ((∫ x in σ..2, G ((x : ℂ) + (U : ℂ) * I)) -
         (∫ x in σ..2, G ((x : ℂ) + ((-U : ℝ) : ℂ) * I))) := by
    rw [← hright_eq]
    set Ib := ∫ x in σ..2, G ((x : ℂ) + ((-U : ℝ) : ℂ) * I)
    set It := ∫ x in σ..2, G ((x : ℂ) + (U : ℂ) * I)
    set Ir := ∫ t in (-U)..U, G ((2 : ℂ) + (t : ℂ) * I)
    set Il := ∫ t in (-U)..U, G ((σ : ℂ) + (t : ℂ) * I)
    have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [h2piI, h2pi]
    linear_combination hrect_G
  have hhoriz_bd := perron_sqfree_horiz_bound hCh hY4 hYu hu3Y hσ1 rfl H_h hG_contAt hσ_gt
  have hshift_bd : ‖dirichletContourIntegral svSqC u 2 U - c_res -
      (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-U)..U, G ((σ : ℂ) + (t : ℂ) * I))‖ ≤ 36 * C_h := by
    rw [hshift_eq, norm_mul, one_div, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h1 := norm_sub_le (∫ x in σ..2, G ((x : ℂ) + (U : ℂ) * I))
      (∫ x in σ..2, G ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
    have h2 := hhoriz_bd U (abs_of_pos hU_pos)
    have h3 := hhoriz_bd (-U) (by rw [abs_neg, abs_of_pos hU_pos])
    calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (36 * C_h * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 36 * C_h := by field_simp [Real.pi_ne_zero]
  have hfinal_alg : ((svQ u - (6 / Real.pi ^ 2) * u : ℝ) : ℂ) -
      (1 / (2 * Real.pi : ℂ)) * ∫ t in (-U)..U, G ((σ : ℂ) + (t : ℂ) * I) =
      (dirichletContourIntegral svSqC u 2 U - c_res -
        (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-U)..U, G ((σ : ℂ) + (t : ℂ) * I)) -
      (dirichletContourIntegral svSqC u 2 U - ((svQ u : ℝ) : ℂ)) := by
    dsimp only [c_res]; push_cast; ring
  have htri := norm_sub_le
    (dirichletContourIntegral svSqC u 2 U - c_res - (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-U)..U, G ((σ : ℂ) + (t : ℂ) * I))
    (dirichletContourIntegral svSqC u 2 U - ((svQ u : ℝ) : ℂ))
  rw [show (∫ t in (-U)..U, svF ((σ : ℂ) + (t : ℂ) * I) * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))) =
      ∫ t in (-U)..U, G ((σ : ℂ) + (t : ℂ) * I) from rfl, hfinal_alg]
  linarith [htri, hshift_bd, hper_bd]

end

end Conjectures.TriangleLogSaving.SV3Aux
