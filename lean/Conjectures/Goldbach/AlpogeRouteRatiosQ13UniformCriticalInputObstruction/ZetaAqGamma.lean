import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.AnalyticCore

open scoped BigOperators

namespace Conjectures.Goldbach.AlpogeQ13

section ZetaAndConj

lemma star_nat_cpow (n : ℕ) (z : ℂ) : star ((n : ℂ) ^ z) = (n : ℂ) ^ (star z) := by
  by_cases hn : n = 0
  · subst hn
    by_cases hz : z = 0
    · subst hz; simp
    · have hsz : star z ≠ 0 := star_ne_zero.mpr hz
      rw [Nat.cast_zero, Complex.zero_cpow hz, star_zero, Complex.zero_cpow hsz]
  · have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have harg : ((n : ℂ)).arg ≠ Real.pi := by
      rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hn0.le]
      exact Real.pi_pos.ne
    have hc := (Complex.cpow_conj (n : ℂ) z harg).symm
    have hstar_n : star (n : ℂ) = (n : ℂ) := by simp
    simpa [Complex.star_def, hstar_n] using hc

lemma riemannZeta_conj_quadrant {z : ℂ} (hzre : 0 < z.re) (hzim : 0 < z.im) :
    riemannZeta (star z) = star (riemannZeta z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_re).inter
      (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_im)
  have hU_conv : Convex ℝ U :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
  have hU_ne1 : ∀ w ∈ U, w ≠ 1 := fun w hw h1 => by
    dsimp [U] at hw; rw [h1, Complex.one_im] at hw; exact lt_irrefl 0 hw.2
  have hU_star_ne1 : ∀ w ∈ U, star w ≠ 1 := fun w hw h1 => by
    have : star (star w) = star (1 : ℂ) := congrArg star h1
    rw [star_star, star_one] at this
    exact hU_ne1 w hw this
  let f : ℂ → ℂ := fun w => star (riemannZeta (star w))
  have hf_diff : DifferentiableOn ℂ f U := fun w hw => by
    have hd : DifferentiableAt ℂ riemannZeta (star w) :=
      differentiableAt_riemannZeta (hU_star_ne1 w hw)
    have hdc := hd.star_conj
    simp only [Complex.star_def, RCLike.conj_conj] at hdc
    exact hdc.differentiableWithinAt
  have hz_diff : DifferentiableOn ℂ riemannZeta U := fun w hw =>
    (differentiableAt_riemannZeta (hU_ne1 w hw)).differentiableWithinAt
  have heq_gt1 : ∀ w ∈ U, 1 < w.re → f w = riemannZeta w := by
    intro w _ hw
    have hw_star : 1 < (star w).re := by simpa using hw
    dsimp only [f]
    rw [zeta_eq_tsum_one_div_nat_cpow hw, zeta_eq_tsum_one_div_nat_cpow hw_star]
    have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (star w)) := by
      simpa [one_div] using Complex.summable_one_div_nat_cpow.mpr hw_star
    have hmap := hsum.hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
    have htsum := hmap.tsum_eq.symm
    rw [Complex.star_def]
    calc (starRingEnd ℂ) (∑' n : ℕ, 1 / (n : ℂ) ^ star w)
        = (starRingEnd ℂ).toAddMonoidHom (∑' n : ℕ, 1 / (n : ℂ) ^ star w) := rfl
      _ = ∑' n : ℕ, (starRingEnd ℂ).toAddMonoidHom (1 / (n : ℂ) ^ star w) := htsum
      _ = ∑' n : ℕ, 1 / (n : ℂ) ^ w := by
          refine tsum_congr fun n => ?_
          change (starRingEnd ℂ) (1 / (n : ℂ) ^ star w) = 1 / (n : ℂ) ^ w
          rw [map_div₀, map_one, ← Complex.star_def, star_nat_cpow, star_star]
  have hf_ana : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU_open
  have hz_ana : AnalyticOnNhd ℂ riemannZeta U := hz_diff.analyticOnNhd hU_open
  let z₀ : ℂ := 2 + Complex.I
  have hz₀ : z₀ ∈ U := by simp [U, z₀]
  have hev : f =ᶠ[nhds z₀] riemannZeta := by
    let W : Set ℂ := U ∩ {w : ℂ | 1 < w.re}
    have hW_open : IsOpen W := hU_open.inter (isOpen_lt continuous_const Complex.continuous_re)
    exact Filter.eventually_of_mem (hW_open.mem_nhds ⟨hz₀, by simp [z₀]⟩) fun w hw => heq_gt1 w hw.1 hw.2
  have heq := hf_ana.eqOn_of_preconnected_of_eventuallyEq hz_ana hU_conv.isPreconnected hz₀ hev
  have h1 := heq (show z ∈ U from ⟨hzre, hzim⟩)
  calc riemannZeta (star z) = star (star (riemannZeta (star z))) := (star_star _).symm
    _ = star (f z) := rfl
    _ = star (riemannZeta z) := by rw [h1]

lemma zeta_2s_real_bounds :
    512 ≤ (riemannZeta ((513 / 512 : ℝ) : ℂ)).re ∧
    (riemannZeta ((513 / 512 : ℝ) : ℂ)).re ≤ 513 ∧
    (riemannZeta ((513 / 512 : ℝ) : ℂ)).im = 0 := by
  let σ : ℝ := 513 / 512
  have hσ : 1 < σ := by norm_num [σ]
  have hσc : 1 < ((σ : ℝ) : ℂ).re := by simpa using hσ
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hσc
  have hcast : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (σ : ℂ) = (((((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ)) : ℂ) := by
    intro n
    have hn : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
    rw [show (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hn, one_div, ← Complex.ofReal_inv, ← Real.rpow_neg hn]
  have hsum_r : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    have h := (Real.summable_nat_rpow_inv.mpr hσ)
    have hs := (summable_nat_add_iff 1).mpr h
    refine hs.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div, one_div]
  have hhas_c : HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (σ : ℂ))
      (((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
    have hmap := hsum_r.hasSum.map Complex.ofRealHom Complex.continuous_ofReal
    refine hmap.congr_fun fun n => ?_
    rw [Function.comp_apply, Complex.ofRealHom_eq_coe, ← hcast n]
  have hz_eq : riemannZeta (σ : ℂ) = (((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) :=
    hzeta.trans hhas_c.tsum_eq
  rw [hz_eq, Complex.ofReal_re, Complex.ofReal_im]
  have hIcc_int : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun x : ℝ => x ^ (-σ)) MeasureTheory.volume (a : ℝ) (b : ℝ) := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ)) ?_
    intro x hx
    have hxpos : (0 : ℝ) < x := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith [hx.1]
    exact (Real.continuousAt_rpow_const x (-σ) (Or.inl hxpos.ne')).continuousWithinAt
  have heval : ∀ N : ℕ, ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-σ) =
      512 * (1 - ((N + 1 : ℕ) : ℝ) ^ (-(1 / 512 : ℝ))) := fun N => by
    have hD : ∀ x ∈ Set.uIcc (1 : ℝ) ((N + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => -512 * t ^ (-(1 / 512 : ℝ))) (x ^ (-σ)) x := fun x hx => by
      have hxpos : x ≠ 0 := by
        have h1N : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
        rw [Set.uIcc_of_le h1N] at hx
        linarith [hx.1]
      have hp := (Real.hasDerivAt_rpow_const (Or.inl hxpos) (p := -(1 / 512 : ℝ))).const_mul (-512 : ℝ)
      refine hp.congr_deriv ?_
      rw [show -(1 / 512 : ℝ) - 1 = -σ by norm_num [σ]]
      ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      (by simpa using hIcc_int 1 (N + 1) le_rfl (Nat.succ_pos N))
    rw [hFTC]
    simp only [Real.one_rpow]
    ring
  refine ⟨?_, ?_, rfl⟩
  · have hfin : ∀ N : ℕ, 512 * (1 - ((N + 1 : ℕ) : ℝ) ^ (-(1 / 512 : ℝ))) ≤
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
      intro N
      have hterm : ∀ n : ℕ, ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-σ) ≤
          ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
        intro n
        have hn1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
        have hle := intervalIntegral.integral_mono_on hn1
          (hIcc_int (n + 1) (n + 2) (Nat.succ_pos n) (by omega))
          (continuous_const.intervalIntegrable _ _)
          (fun x hx => Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.succ_pos n) hx.1 (by norm_num [σ]))
        simpa [sub_zero, Nat.cast_add, show (2 : ℝ) - 1 = 1 by norm_num] using hle
      have hsum_int : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-σ) ≤
          ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ]
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (a := (1 : ℝ)) (b := ((N + 1 : ℕ) : ℝ)) (c := ((N + 2 : ℕ) : ℝ))
            (by simpa using hIcc_int 1 (N + 1) le_rfl (Nat.succ_pos N))
            (hIcc_int (N + 1) (N + 2) (Nat.succ_pos N) (by omega))
          rw [show N + 1 + 1 = N + 2 by ring]
          rw [← hadd]
          exact add_le_add ih (hterm N)
      exact (heval N) ▸ hsum_int
    have htend_lhs : Filter.Tendsto (fun N : ℕ => 512 * (1 - ((N + 1 : ℕ) : ℝ) ^ (-(1 / 512 : ℝ))))
        Filter.atTop (nhds 512) := by
      have h0 : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-(1 / 512 : ℝ))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 512)).comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0))
    exact le_of_tendsto_of_tendsto' htend_lhs hsum_r.hasSum.tendsto_sum_nat hfin
  · have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤
        513 - 512 * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 512 : ℝ)) := by
      intro N
      have hterm : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤
          ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-σ) := by
        intro n
        have hn1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
        have hle := intervalIntegral.integral_mono_on hn1
          (continuous_const.intervalIntegrable _ _)
          (hIcc_int (n + 1) (n + 2) (Nat.succ_pos n) (by omega))
          (fun x hx => Real.rpow_le_rpow_of_nonpos (by
            have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
            linarith [hx.1]) hx.2 (by norm_num [σ]))
        simpa [sub_zero, Nat.cast_add, show (2 : ℝ) - 1 = 1 by norm_num] using hle
      have hsum_int : ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤
          ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-σ) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ]
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (a := (1 : ℝ)) (b := ((N + 1 : ℕ) : ℝ)) (c := ((N + 2 : ℕ) : ℝ))
            (by simpa using hIcc_int 1 (N + 1) le_rfl (Nat.succ_pos N))
            (hIcc_int (N + 1) (N + 2) (Nat.succ_pos N) (by omega))
          rw [show N + 1 + 1 = N + 2 by ring]
          rw [← hadd]
          exact add_le_add ih (hterm N)
      have hsplit : ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (-σ) =
          1 + ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-σ) := by
        rw [Finset.sum_range_succ']
        have h0 : (((0 + 1 : ℕ) : ℝ) ^ (-σ)) = 1 := by norm_num
        rw [h0, add_comm]
      rw [hsplit]
      linarith [hsum_int, heval N]
    have htend_lhs : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (-σ))
        Filter.atTop (nhds (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ))) :=
      hsum_r.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have htend_rhs : Filter.Tendsto (fun N : ℕ => 513 - 512 * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 512 : ℝ)))
        Filter.atTop (nhds 513) := by
      have h0 : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-(1 / 512 : ℝ))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 512)).comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul h0))
    exact le_of_tendsto_of_tendsto' htend_lhs htend_rhs hfin

lemma zeta_q_2s_bound :
    ‖riemannZeta ((513 / 512 : ℝ) : ℂ) * (1 - (13 : ℂ) ^ (-((513 / 512 : ℝ) : ℂ))) - (473 : ℂ)‖ ≤ 2 := by
  have hzb := zeta_2s_real_bounds
  have h13_hi : (13 : ℝ) ^ (-(513 / 512 : ℝ)) ≤ 1 / 13 := by
    rw [Real.rpow_neg (by norm_num)]
    calc ((13 : ℝ) ^ (513 / 512 : ℝ))⁻¹ ≤ ((13 : ℝ) ^ (1 : ℝ))⁻¹ :=
          inv_anti₀ (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      _ = 1 / 13 := by norm_num
  have h13_exp : 1 - 1 / 100 ≤ (13 : ℝ) ^ (-(1 / 512 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hlog13 : Real.log 13 ≤ 3 := by
      have h1 : (13 : ℝ) ≤ (Real.exp 1) ^ 3 := by
        have := Real.exp_one_gt_d9
        calc (13 : ℝ) ≤ 2.718 ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      calc Real.log 13 ≤ Real.log ((Real.exp 1) ^ 3) := Real.log_le_log (by norm_num) h1
        _ = 3 := by rw [Real.log_pow, Real.log_exp]; norm_num
    have harg : Real.log 13 * -(1 / 512 : ℝ) ≥ -(3 / 512 : ℝ) := by nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 13)]
    linarith [Real.add_one_le_exp (Real.log 13 * -(1 / 512 : ℝ))]
  have h13_lo : 1 / 13 - 1 / 1300 ≤ (13 : ℝ) ^ (-(513 / 512 : ℝ)) := by
    rw [show -(513 / 512 : ℝ) = -1 + -(1 / 512 : ℝ) by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one]
    linarith
  have hz_eq : riemannZeta ((513 / 512 : ℝ) : ℂ) = ((riemannZeta ((513 / 512 : ℝ) : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simpa using hzb.2.2)
  have h13_eq : (1 - (13 : ℂ) ^ (-((513 / 512 : ℝ) : ℂ))) =
      (((1 - (13 : ℝ) ^ (-(513 / 512 : ℝ)) : ℝ) : ℂ)) := by
    have h13c : (13 : ℂ) ^ (-((513 / 512 : ℝ) : ℂ)) = (((13 : ℝ) ^ (-(513 / 512 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, show (13 : ℂ) = ((13 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 13)]
    rw [h13c, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub]
  rw [hz_eq, h13_eq, show (473 : ℂ) = ((473 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : 1 - 1 / 13 ≤ 1 - (13 : ℝ) ^ (-(513 / 512 : ℝ)) := by linarith
  have h2 : 1 - (13 : ℝ) ^ (-(513 / 512 : ℝ)) ≤ 1 - (1 / 13 - 1 / 1300) := by linarith
  constructor <;> nlinarith [hzb.1, hzb.2.1]

lemma eta_abel2_bound {z : ℂ} (hzre : 0 < z.re) (hzim : 0 < z.im) :
    ‖(1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z -
      ((∑ n ∈ Finset.Icc (1 : ℕ) 12, (-1 : ℂ) ^ (n - 1) / (n : ℂ) ^ z) + (1 / 2 : ℂ) / (13 : ℂ) ^ z)‖ ≤
      (1 / 2 : ℝ) * ‖z * (z + 1)‖ / (z.re + 1) * (13 : ℝ) ^ (-z.re - 1) := by
  let f : ℕ → ℂ := fun n => (-1 : ℂ) ^ (n - 1)
  let L : ℂ → ℂ := fun w => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_re).inter
      (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_im)
  have hU_conv : Convex ℝ U :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
  have hf_per : ∀ n : ℕ, 1 ≤ n → f (n + 2) = f n := fun n hn => by
    dsimp only [f]
    rw [show n + 2 - 1 = (n - 1) + 2 by omega, pow_add]
    norm_num
  have hf_zero : ∑ r ∈ Finset.Icc 1 2, f r = 0 := by
    norm_num [f, Finset.sum_Icc_succ_top]
  have hL_diff : DifferentiableOn ℂ L U := fun w hw => by
    have hw1 : w ≠ 1 := fun h => by dsimp [U] at hw; rw [h, Complex.one_im] at hw; exact lt_irrefl 0 hw.2
    have h2 : DifferentiableAt ℂ (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s))) w :=
      (differentiableAt_const 1).sub
        (((differentiableAt_const 1).sub (differentiableAt_id)).const_cpow (Or.inl (by norm_num)))
    exact (h2.mul (differentiableAt_riemannZeta hw1)).differentiableWithinAt
  have hL_tsum : ∀ w ∈ U, 1 < w.re →
      HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else f n / (n : ℂ) ^ w) (L w) := by
    intro w _ hw
    have hsum_z : HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else 1 / (n : ℂ) ^ w) (riemannZeta w) := by
      have hz := zeta_eq_tsum_one_div_nat_cpow hw
      have hsumm : Summable (fun n : ℕ => 1 / (n : ℂ) ^ w) := by
        simpa [one_div] using Complex.summable_one_div_nat_cpow.mpr hw
      have h0 : (1 : ℂ) / (0 : ℂ) ^ w = 0 := by
        simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hw)]
      rw [hz]
      refine hsumm.hasSum.congr_fun fun n => ?_
      by_cases hn : n = 0 <;> simp [hn, h0]
    have h2mul : HasSum (fun n : ℕ => (2 : ℂ) ^ (1 - w) *
        (if n = 0 then (0 : ℂ) else 1 / (n : ℂ) ^ w)) ((2 : ℂ) ^ (1 - w) * riemannZeta w) :=
      hsum_z.mul_left _
    have heven : HasSum (fun n : ℕ => if Even n then (if n = 0 then (0 : ℂ) else 2 / (n : ℂ) ^ w) else 0)
        ((2 : ℂ) ^ (1 - w) * riemannZeta w) := by
      -- Map n ↦ 2 * n via Function.Injective.hasSum_iff!
      have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h =>
        Nat.eq_of_mul_eq_mul_left (by norm_num) h
      have hrange : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k) →
          (if Even n then (if n = 0 then (0 : ℂ) else 2 / (n : ℂ) ^ w) else 0) = 0 := by
        intro n hn
        have hodd : ¬ Even n := fun ⟨k, hk⟩ => hn ⟨k, by dsimp only; rw [hk, two_mul]⟩
        simp [hodd]
      rw [← hinj.hasSum_iff hrange]
      refine h2mul.congr_fun fun k => ?_
      dsimp only [Function.comp_apply]
      by_cases hk : k = 0
      · subst hk; simp
      · have h2k : 2 * k ≠ 0 := by omega
        have hev : Even (2 * k) := ⟨k, by ring⟩
        simp only [hk, ↓reduceIte, h2k, hev]
        have hmul : ((2 * k : ℕ) : ℂ) ^ w = (2 : ℂ) ^ w * (k : ℂ) ^ w := by
          rw [Nat.cast_mul, Nat.cast_two,
            show (2 : ℂ) * (k : ℂ) = ((2 : ℝ) : ℂ) * ((k : ℝ) : ℂ) by norm_num,
            Complex.mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg k)]
          norm_cast
        rw [hmul, show (1 - w : ℂ) = 1 + (-w) by ring,
          Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one, Complex.cpow_neg]
        ring
    have hsub := hsum_z.sub heven
    rw [show riemannZeta w - (2 : ℂ) ^ (1 - w) * riemannZeta w = L w by dsimp only [L]; ring] at hsub
    refine hsub.congr_fun fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, f]
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hev : Even n := ⟨k, hk⟩
        have hpow : (-1 : ℂ) ^ (n - 1) = -1 := by
          rw [show n = 2 * k by omega, show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_add, pow_mul]
          norm_num
        simp only [hev, ↓reduceIte, hpow]
        ring
      · have hodd : ¬ Even n := Nat.not_even_iff_odd.mpr ⟨k, hk⟩
        have hpow : (-1 : ℂ) ^ (n - 1) = 1 := by
          rw [hk, Nat.add_sub_cancel, pow_mul]; norm_num
        simp only [hodd, ↓reduceIte, hpow]
        ring
  have hcf : (∑ r ∈ Finset.range 2, ∑ j ∈ Finset.Icc 1 r, f j) / (2 : ℂ) = (1 / 2 : ℂ) := by
    norm_num [f, Finset.sum_range_succ, Finset.sum_Icc_succ_top]
  have hT_bd : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc 1 k, f j -
      ((∑ r ∈ Finset.range 2, ∑ j ∈ Finset.Icc 1 r, f j) / (2 : ℂ)))‖ ≤ (1 / 2 : ℝ) := by
    intro n
    rw [hcf]
    have hsum_neg1 : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, f j = if Even m then (0 : ℂ) else 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ihm]
        by_cases hm : Even m
        · have hm1 : ¬ Even (m + 1) := by
            rcases hm with ⟨r, hr⟩
            exact Nat.not_even_iff_odd.mpr ⟨r, by omega⟩
          have hpow : f (m + 1) = 1 := by
            dsimp [f]
            rcases hm with ⟨r, hr⟩
            rw [show m = 2 * r by omega, pow_mul]
            norm_num
          simp [hm, hm1, hpow]
        · have hm1 : Even (m + 1) := by
            rcases Nat.not_even_iff_odd.mp hm with ⟨r, hr⟩
            exact ⟨r + 1, by omega⟩
          have hpow : f (m + 1) = -1 := by
            dsimp [f]
            rcases Nat.not_even_iff_odd.mp hm with ⟨r, hr⟩
            rw [hr, pow_add, pow_mul]
            norm_num
          simp [hm, hm1, hpow]
    have hmod : ∑ k ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc 1 k, f j - (1 / 2 : ℂ)) =
        if Even n then 0 else (1 / 2 : ℂ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, hsum_neg1 (n + 1)]
        by_cases hn : Even n
        · have hn1 : ¬ Even (n + 1) := by
            rcases hn with ⟨r, hr⟩; exact Nat.not_even_iff_odd.mpr ⟨r, by omega⟩
          simp [hn, hn1]; norm_num
        · have hn1 : Even (n + 1) := by
            rcases Nat.not_even_iff_odd.mp hn with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
          simp [hn, hn1]
    rw [hmod]
    split_ifs <;> norm_num
  have h := periodic_abel2_bound (by norm_num : 0 < 2) f hf_per hf_zero L hU_open hU_conv
    (fun w hw => hw.1) hL_diff (show (2 + Complex.I : ℂ) ∈ U by simp [U]) (by simp)
    hL_tsum 6 (by norm_num) (1 / 2) (by norm_num) hT_bd z ⟨hzre, hzim⟩
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num] at hcf
  rw [hcf] at h
  convert h using 2

end ZetaAndConj

section AqTruncation

lemma Aq_local_factor_eq (x y : ℂ) (hx : x ≠ 1) :
    ((1 - y) * (1 - x - x + y)) / ((1 - x) * (1 - x)) = 1 - ((x - y) / (1 - x)) ^ 2 := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp [h1x]
  ring

lemma Aq_local_factor_bound {p : ℕ} (hp : Nat.Prime p) :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    let f : ℂ := ((1 - (p : ℂ) ^ (-s - s)) * (1 - (p : ℂ) ^ (-a - s) - (p : ℂ) ^ (-a - s) + (p : ℂ) ^ (-s - s))) /
      ((1 - (p : ℂ) ^ (-a - s)) * (1 - (p : ℂ) ^ (-a - s)))
    ‖f - 1‖ ≤ 4 / ((p : ℝ) - 1) ^ 2 := by
  intro a s f
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  let x : ℂ := (p : ℂ) ^ (-a - s)
  let y : ℂ := (p : ℂ) ^ (-s - s)
  have hx_norm : ‖x‖ ≤ 1 / (p : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    have hre : (-a - s).re = -(1 + 1 / 1024 : ℝ) := by simp [a, s]; norm_num
    rw [hre, Real.rpow_neg hp0.le, ← one_div]
    refine one_div_le_one_div_of_le hp0 ?_
    calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (p : ℝ) ^ (1 + 1 / 1024 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hy_norm : ‖y‖ ≤ 1 / (p : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    have hre : (-s - s).re = -(1 + 1 / 512 : ℝ) := by simp [s]; norm_num
    rw [hre, Real.rpow_neg hp0.le, ← one_div]
    refine one_div_le_one_div_of_le hp0 ?_
    calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (p : ℝ) ^ (1 + 1 / 512 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hx_lt1 : ‖x‖ < 1 := hx_norm.trans_lt (by rw [div_lt_one hp0]; linarith)
  have hx_ne1 : x ≠ 1 := fun h => by rw [h, norm_one] at hx_lt1; exact lt_irrefl 1 hx_lt1
  have h1x_lo : ((p : ℝ) - 1) / (p : ℝ) ≤ ‖1 - x‖ := by
    have h := norm_sub_norm_le (1 : ℂ) x
    rw [norm_one] at h
    calc ((p : ℝ) - 1) / (p : ℝ) = 1 - 1 / (p : ℝ) := by field_simp
      _ ≤ 1 - ‖x‖ := by linarith
      _ ≤ ‖1 - x‖ := h
  have h1x_pos : 0 < ((p : ℝ) - 1) / (p : ℝ) := div_pos (by linarith) hp0
  have hnum : ‖x - y‖ ≤ 2 / (p : ℝ) := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ 1 / (p : ℝ) + 1 / (p : ℝ) := add_le_add hx_norm hy_norm
      _ = 2 / (p : ℝ) := by ring
  have hq : ‖(x - y) / (1 - x)‖ ≤ 2 / ((p : ℝ) - 1) := by
    rw [norm_div]
    calc ‖x - y‖ / ‖1 - x‖ ≤ (2 / (p : ℝ)) / (((p : ℝ) - 1) / (p : ℝ)) :=
          div_le_div₀ (by positivity) hnum h1x_pos h1x_lo
      _ = 2 / ((p : ℝ) - 1) := by field_simp [hp0.ne']
  rw [show f = 1 - ((x - y) / (1 - x)) ^ 2 from Aq_local_factor_eq x y hx_ne1,
    sub_sub_cancel_left, norm_neg, norm_pow]
  calc ‖(x - y) / (1 - x)‖ ^ 2 ≤ (2 / ((p : ℝ) - 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hq 2
    _ = 4 / ((p : ℝ) - 1) ^ 2 := by rw [div_pow]; norm_num

lemma tsum_odd_prime_tail_le :
    Summable (fun p : {p : ℕ // Nat.Prime p ∧ ¬ p ∣ 13 ∧ 97 ≤ p} => 4 / ((p.1 : ℝ) - 1) ^ 2) ∧
      ∑' p : {p : ℕ // Nat.Prime p ∧ ¬ p ∣ 13 ∧ 97 ≤ p}, 4 / ((p.1 : ℝ) - 1) ^ 2 ≤ 1 / 47 := by
  have htel : HasSum (fun n : ℕ => ((n + 47 : ℕ) : ℝ)⁻¹ - ((n + 48 : ℕ) : ℝ)⁻¹) (1 / 47 : ℝ) := by
    have h := sum_telescope_rpow_inv_le 47 (by norm_num) (σ := 1) (by norm_num)
    have heq : (fun n : ℕ => ((n + 47 : ℕ) : ℝ)⁻¹ - ((n + 48 : ℕ) : ℝ)⁻¹) =
        (fun n : ℕ => ((n + 47 : ℕ) : ℝ) ^ (-1 : ℝ) - ((n + 47 + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) := by
      funext n
      rw [show n + 47 + 1 = n + 48 by omega, Real.rpow_neg_one, Real.rpow_neg_one]
    rw [heq]
    have hval : (47 : ℝ) ^ (-1 : ℝ) = 1 / 47 := by rw [Real.rpow_neg_one, one_div]
    rw [← hval]
    exact (h.2 ▸ h.1.hasSum)
  have hmaj : ∀ n : ℕ, 1 / (((n + 48 : ℕ) : ℝ) ^ 2) ≤
      ((n + 47 : ℕ) : ℝ)⁻¹ - ((n + 48 : ℕ) : ℝ)⁻¹ := fun n => by
    have h1 : (0 : ℝ) < (n + 47 : ℕ) := by positivity
    have h2 : (0 : ℝ) < (n + 48 : ℕ) := by positivity
    rw [inv_sub_inv h1.ne' h2.ne']
    have hnum : ((n + 48 : ℕ) : ℝ) - ((n + 47 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hnum]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; nlinarith)
  have hsub : Summable (fun n : ℕ => 1 / (((n + 48 : ℕ) : ℝ) ^ 2)) :=
    htel.summable.of_nonneg_of_le (fun _ => by positivity) hmaj
  have hsum_k : Summable (fun k : ℕ => if 48 ≤ k then 1 / ((k : ℝ) ^ 2) else 0) := by
    rw [← summable_nat_add_iff 48]
    refine hsub.congr fun n => ?_
    have hk : 48 ≤ n + 48 := by omega
    simp [hk]
  have hsum_k_le : ∑' k : ℕ, (if 48 ≤ k then 1 / ((k : ℝ) ^ 2) else 0) ≤ 1 / 47 := by
    rw [← hsum_k.sum_add_tsum_nat_add 48]
    have hzero : ∑ k ∈ Finset.range 48, (if 48 ≤ k then (1 / ((k : ℝ) ^ 2) : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk' : ¬ 48 ≤ k := by have := Finset.mem_range.mp hk; omega
        simp [hk']
    rw [hzero, zero_add]
    have heq_sub : (∑' n : ℕ, if 48 ≤ n + 48 then 1 / ((↑(n + 48) : ℝ) ^ 2) else 0) =
        ∑' n : ℕ, 1 / (((n + 48 : ℕ) : ℝ) ^ 2) := by
      refine tsum_congr fun n => ?_
      have hk : 48 ≤ n + 48 := by omega
      simp [hk]
    rw [heq_sub]
    calc ∑' n : ℕ, 1 / (((n + 48 : ℕ) : ℝ) ^ 2)
        ≤ ∑' n : ℕ, (((n + 47 : ℕ) : ℝ)⁻¹ - ((n + 48 : ℕ) : ℝ)⁻¹) :=
          hsub.tsum_le_tsum hmaj htel.summable
      _ = 1 / 47 := htel.tsum_eq
  let emb : {p : ℕ // Nat.Prime p ∧ ¬ p ∣ 13 ∧ 97 ≤ p} ↪ ℕ :=
    ⟨fun p => (p.1 - 1) / 2, fun p q h => by
      have hp97 : 97 ≤ p.1 := p.2.2.2
      have hq97 : 97 ≤ q.1 := q.2.2.2
      have hp_odd : p.1 % 2 = 1 := (p.2.1.eq_two_or_odd).resolve_left (by omega)
      have hq_odd : q.1 % 2 = 1 := (q.2.1.eq_two_or_odd).resolve_left (by omega)
      dsimp only at h
      ext; omega⟩
  have hcomp : ∀ p : {p : ℕ // Nat.Prime p ∧ ¬ p ∣ 13 ∧ 97 ≤ p},
      (if 48 ≤ emb p then (1 / ((emb p : ℝ) ^ 2)) else 0) = 4 / ((p.1 : ℝ) - 1) ^ 2 := fun p => by
    have hp97 : 97 ≤ p.1 := p.2.2.2
    have hp_ge : 48 ≤ emb p := by change 48 ≤ (p.1 - 1) / 2; omega
    have hp_odd : p.1 % 2 = 1 := (p.2.1.eq_two_or_odd).resolve_left (by omega)
    have hcast : (emb p : ℝ) = ((p.1 : ℝ) - 1) / 2 := by
      have hmul : 2 * ((p.1 - 1) / 2) = p.1 - 1 := by omega
      have h2 : 2 * (emb p : ℝ) = (p.1 : ℝ) - 1 := by
        dsimp [emb]
        calc (2 : ℝ) * (((p.1 - 1) / 2 : ℕ) : ℝ)
            = ((2 * ((p.1 - 1) / 2) : ℕ) : ℝ) := by push_cast; ring
          _ = ((p.1 - 1 : ℕ) : ℝ) := by rw [hmul]
          _ = (p.1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hp1 : (p.1 : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p.1 ≠ 1))
    simp only [hp_ge, ↓reduceIte, hcast]
    field_simp [hp1]
    ring
  have hsum_emb : Summable (fun p : {p : ℕ // Nat.Prime p ∧ ¬ p ∣ 13 ∧ 97 ≤ p} => 4 / ((p.1 : ℝ) - 1) ^ 2) := by
    have h1 := hsum_k.comp_injective emb.injective
    exact h1.congr hcomp
  refine ⟨hsum_emb, ?_⟩
  have htsum_emb : ∑' p : {p : ℕ // Nat.Prime p ∧ ¬ p ∣ 13 ∧ 97 ≤ p}, 4 / ((p.1 : ℝ) - 1) ^ 2 ≤
      ∑' k : ℕ, (if 48 ≤ k then 1 / ((k : ℝ) ^ 2) else 0) := by
    rw [← tsum_congr hcomp]
    exact (hsum_k.comp_injective emb.injective).tsum_le_tsum_of_inj emb emb.injective
      (fun _ _ => by split_ifs <;> positivity) (fun _ => le_rfl) hsum_k
  exact htsum_emb.trans hsum_k_le

lemma tprod_one_add_sub_one_le {ι : Type*} (u : ι → ℂ) (hu : Summable (fun i => ‖u i‖)) :
    ‖∏' i, (1 + u i) - 1‖ ≤ Real.exp (∑' i, ‖u i‖) - 1 := by
  have hm := multipliable_one_add_of_summable hu
  have htend_lhs : Filter.Tendsto (fun t : Finset ι => ‖∏ i ∈ t, (1 + u i) - 1‖) Filter.atTop
      (nhds ‖∏' i, (1 + u i) - 1‖) :=
    (hm.hasProd.sub_const 1).norm
  have htend_rhs : Filter.Tendsto (fun t : Finset ι => Real.exp (∑ i ∈ t, ‖u i‖) - 1) Filter.atTop
      (nhds (Real.exp (∑' i, ‖u i‖) - 1)) :=
    ((Real.continuous_exp.continuousAt.tendsto.comp hu.hasSum).sub_const 1)
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (Filter.Eventually.of_forall fun t => t.norm_prod_one_add_sub_one_le u)

end AqTruncation

section GammaShiftO1u

lemma sq_log_le_symm {r : ℝ} (hr : 0 < r) :
    (Real.log r) ^ 2 ≤ (r - 1) ^ 2 + (r⁻¹ - 1) ^ 2 := by
  by_cases hr1 : 1 ≤ r
  · have h0 : 0 ≤ Real.log r := Real.log_nonneg hr1
    have h1 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr
    have hsq : (Real.log r) ^ 2 ≤ (r - 1) ^ 2 := by nlinarith
    linarith [sq_nonneg (r⁻¹ - 1)]
  · have hr_lt : r < 1 := lt_of_not_ge hr1
    have hr_inv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr_lt.le
    have h0 : 0 ≤ Real.log r⁻¹ := Real.log_nonneg hr_inv
    have h1 : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    have hsq : (Real.log r) ^ 2 ≤ (r⁻¹ - 1) ^ 2 := by
      rw [← neg_sq (Real.log r), ← Real.log_inv]
      nlinarith
    linarith [sq_nonneg (r - 1)]

lemma norm_exp_I_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  let g : ℝ → ℂ := fun s => Complex.exp (Complex.I * (s : ℂ))
  have hg : ∀ s : ℝ, HasDerivAt g (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := fun s => by
    have hs : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I s := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
    simpa [g, mul_comm] using hs.cexp
  have hnorm : ∀ s : ℝ, ‖Complex.I * Complex.exp (Complex.I * (s : ℂ))‖ ≤ 1 := fun s => by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => (hg s).differentiableAt)
    (fun s _ => by rw [(hg s).deriv]; exact hnorm s) convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  simpa [g, Real.norm_eq_abs] using hmv

lemma norm_exp_I_sub_one_sub_I_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 / 2 := by
  let f : ℝ → ℂ := fun t => Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)
  have hf_star : ∀ t : ℝ, f (-t) = star (f t) := fun t => by
    apply Complex.ext <;>
      simp [f, Complex.ofReal_neg, mul_comm Complex.I _, Complex.exp_mul_I]
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ t ^ 2 / 2 by
    by_cases h : 0 ≤ θ
    · exact hnonneg θ h
    · have hlt : 0 ≤ -θ := by linarith
      have h1 : f θ = f (-(-θ)) := by rw [neg_neg]
      change ‖f θ‖ ≤ θ ^ 2 / 2
      rw [h1, hf_star, norm_star]
      have h2 := hnonneg (-θ) hlt
      rwa [neg_sq] at h2
  intro t ht
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)) s := fun s => by
    have h1 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
      have hs : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I s := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
      simpa [mul_comm] using hs.cexp
    have h2 : HasDerivAt (fun x : ℝ => (1 : ℂ) + Complex.I * (x : ℂ)) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).const_add (1 : ℂ)
    convert h1.sub h2 using 1
    · ext x; simp [f]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)) := by
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf_deriv s)
    (hcont.intervalIntegrable 0 t)
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero] at hFTC
  rw [← hFTC]
  have hle_int : ‖∫ s in (0 : ℝ)..t, Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)‖ ≤
      ∫ s in (0 : ℝ)..t, s := by
    have h1 : ‖∫ s in (0 : ℝ)..t, Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)‖ ≤
        ∫ s in (0 : ℝ)..t, ‖Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    have h2 : ∫ s in (0 : ℝ)..t, ‖Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)‖ ≤
        ∫ s in (0 : ℝ)..t, s := by
      refine intervalIntegral.integral_mono_on ht ?_ (continuous_id.intervalIntegrable 0 t) ?_
      · exact (hcont.norm).intervalIntegrable 0 t
      · intro s hs
        rw [norm_mul, Complex.norm_I, one_mul]
        calc ‖Complex.exp (Complex.I * (s : ℂ)) - 1‖ ≤ |s| := norm_exp_I_sub_one_le s
          _ = s := abs_of_nonneg hs.1
    exact h1.trans h2
  have heval_s : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
    have hD : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := fun s _ => by
      simpa using ((hasDerivAt_pow 2 s).div_const 2)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (continuous_id.intervalIntegrable 0 t)
    simp [hi]
  exact hle_int.trans_eq heval_s

lemma one_sub_cos_bounds (θ : ℝ) : 0 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  refine ⟨sub_nonneg.mpr (Real.cos_le_one θ), ?_⟩
  have h := norm_exp_I_sub_one_sub_I_le θ
  have hre : 1 - Real.cos θ = -(Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)).re := by
    rw [Complex.sub_re, Complex.sub_re, Complex.one_re]
    have hexp : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
      rw [mul_comm, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him0 : (Complex.I * (θ : ℂ)).re = 0 := by simp
    rw [hexp, him0]; ring
  rw [hre]
  calc -(Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)).re
      ≤ ‖-(Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ))‖ :=
        Complex.re_le_norm _
    _ = ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ := norm_neg _
    _ ≤ θ ^ 2 / 2 := h

lemma gamma_basis_integrable {s : ℝ} (hs : 0 < s) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (s - 1)) (Set.Ioi 0) :=
  Real.GammaIntegral_convergent hs

lemma gamma_ratio_o1u (u : ℝ) (hu : 2 < u) (y : ℝ)
    (herr : y ^ 2 / 2 * (1 / u + (u + 2) / ((u - 1) * (u - 2))) < 1) :
    let I_sq_bd : ℝ := 1 / u + (u + 2) / ((u - 1) * (u - 2))
    let errA : ℝ := y ^ 2 / 2 * I_sq_bd
    let errB : ℝ := |y| / (u - 1) + y ^ 2 / 2 * I_sq_bd
    ‖Complex.Gamma ((u : ℂ) - Complex.I * (y : ℂ)) / Complex.Gamma ((u : ℂ) + Complex.I * (y : ℂ)) -
      (u : ℂ) ^ (-2 * Complex.I * (y : ℂ))‖ ≤ 2 * errB / (1 - errA) := by
  intro I_sq_bd errA errB
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  have hu2 : 0 < u - 2 := by linarith
  have hΓ_pos : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu0
  let splus : ℂ := (u : ℂ) + Complex.I * (y : ℂ)
  let sminus : ℂ := (u : ℂ) - Complex.I * (y : ℂ)
  have hsplus_re : 0 < splus.re := by simp [splus]; linarith
  have hsminus_conj : sminus = starRingEnd ℂ splus := by
    apply Complex.ext <;> simp [sminus, splus]
  have hΓ_conj : Complex.Gamma sminus = starRingEnd ℂ (Complex.Gamma splus) := by
    rw [hsminus_conj, Complex.Gamma_conj]
  let z : ℂ := (u : ℂ) ^ (-(Complex.I * (y : ℂ))) * Complex.Gamma splus
  have hz_int : z = ∫ t in Set.Ioi (0 : ℝ),
      ((Real.exp (-t) * t ^ (u - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * Real.log (t / u) : ℝ) : ℂ)) := by
    dsimp only [z]
    rw [Complex.Gamma_eq_integral hsplus_re]
    dsimp only [Complex.GammaIntegral]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
      ← Complex.ofReal_log hu0.le, ← Complex.ofReal_log ht0.le]
    have hlog : Real.log (t / u) = Real.log t - Real.log u := Real.log_div ht0.ne' hu0.ne'
    have hrpow : ((t ^ (u - 1) : ℝ) : ℂ) = Complex.exp (↑(Real.log t) * ((u : ℂ) - 1)) := by
      rw [Complex.ofReal_cpow ht0.le, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
        ← Complex.ofReal_log ht0.le, Complex.ofReal_sub, Complex.ofReal_one]
    rw [Complex.ofReal_mul, hrpow]
    calc (Complex.exp (↑(Real.log u) * -(Complex.I * ↑y)) *
          (↑(Real.exp (-t)) * Complex.exp (↑(Real.log t) * (splus - 1))))
        = ↑(Real.exp (-t)) * (Complex.exp (↑(Real.log t) * (splus - 1)) *
            Complex.exp (↑(Real.log u) * -(Complex.I * ↑y))) := by ring
      _ = ↑(Real.exp (-t)) * Complex.exp (↑(Real.log t) * ((u : ℂ) - 1 + Complex.I * ↑y) +
            ↑(Real.log u) * -(Complex.I * ↑y)) := by
          rw [← Complex.exp_add]; dsimp only [splus]; ring_nf
      _ = ↑(Real.exp (-t)) * (Complex.exp (↑(Real.log t) * ((u : ℂ) - 1)) *
            Complex.exp (Complex.I * ↑(y * Real.log (t / u)))) := by
          rw [← Complex.exp_add]; congr 2; rw [hlog]; push_cast; ring
      _ = (↑(Real.exp (-t)) * Complex.exp (↑(Real.log t) * ((u : ℂ) - 1))) *
            Complex.exp (Complex.I * ↑(y * Real.log (t / u))) := by ring
  let w : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (u - 1)
  have hw_int : MeasureTheory.IntegrableOn w (Set.Ioi 0) := gamma_basis_integrable hu0
  have hw_eq : ∫ t in Set.Ioi 0, w t = Real.Gamma u := (Real.Gamma_eq_integral hu0).symm
  have hwt_int : MeasureTheory.IntegrableOn (fun t => w t * (t / u)) (Set.Ioi 0) := by
    refine ((gamma_basis_integrable (by linarith : 0 < u + 1)).const_mul (1 / u)).congr
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    dsimp [w]
    rw [show (1 / u) * (Real.exp (-t) * t ^ (u + 1 - 1)) = (1 / u) * (Real.exp (-t) * t ^ u) by ring_nf]
    rw [show Real.exp (-t) * t ^ (u - 1) * (t / u) = (1 / u) * (Real.exp (-t) * (t ^ (u - 1) * t)) by ring]
    rw [← Real.rpow_add_one ht0.ne', sub_add_cancel]
  have hwt_val : ∫ t in Set.Ioi 0, w t * (t / u) = Real.Gamma u := by
    have heq : Set.EqOn (fun t => w t * (t / u)) (fun t => (1 / u) * (Real.exp (-t) * t ^ ((u + 1) - 1))) (Set.Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      dsimp [w]
      rw [show (1 / u) * (Real.exp (-t) * t ^ (u + 1 - 1)) = (1 / u) * (Real.exp (-t) * t ^ u) by ring_nf]
      rw [show Real.exp (-t) * t ^ (u - 1) * (t / u) = (1 / u) * (Real.exp (-t) * (t ^ (u - 1) * t)) by ring]
      rw [← Real.rpow_add_one ht0.ne', sub_add_cancel]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
      ← Real.Gamma_eq_integral (by linarith : 0 < u + 1), Real.Gamma_add_one hu0.ne']
    field_simp [hu0.ne']
  have hwu_int : MeasureTheory.IntegrableOn (fun t => w t * (u / t)) (Set.Ioi 0) := by
    refine ((gamma_basis_integrable hu1).const_mul u).congr
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    dsimp [w]
    rw [show u - 1 - 1 = (u - 1) + (-1) by ring, Real.rpow_add ht0, Real.rpow_neg_one]
    ring
  have hwu_val : ∫ t in Set.Ioi 0, w t * (u / t) = u / (u - 1) * Real.Gamma u := by
    have heq : Set.EqOn (fun t => w t * (u / t)) (fun t => u * (Real.exp (-t) * t ^ ((u - 1) - 1))) (Set.Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      dsimp [w]
      rw [show u - 1 - 1 = (u - 1) + (-1) by ring, Real.rpow_add ht0, Real.rpow_neg_one]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
      ← Real.Gamma_eq_integral hu1]
    have hrec : Real.Gamma u = (u - 1) * Real.Gamma (u - 1) := by
      simpa using Real.Gamma_add_one hu1.ne'
    rw [hrec]
    field_simp [hu1.ne']
  have hwt2_int : MeasureTheory.IntegrableOn (fun t => w t * (t / u) ^ 2) (Set.Ioi 0) := by
    refine ((gamma_basis_integrable (by linarith : 0 < u + 2)).const_mul (1 / u ^ 2)).congr
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    dsimp [w]
    rw [show (u + 2) - 1 = (u - 1) + 2 by ring, Real.rpow_add ht0, Real.rpow_two]
    ring
  have hwt2_val : ∫ t in Set.Ioi 0, w t * (t / u) ^ 2 = (u + 1) / u * Real.Gamma u := by
    have heq : Set.EqOn (fun t => w t * (t / u) ^ 2) (fun t => (1 / u ^ 2) * (Real.exp (-t) * t ^ ((u + 2) - 1))) (Set.Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      dsimp [w]
      rw [show (u + 2) - 1 = (u - 1) + 2 by ring, Real.rpow_add ht0, Real.rpow_two]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
      ← Real.Gamma_eq_integral (by linarith : 0 < u + 2),
      show u + 2 = (u + 1) + 1 by ring, Real.Gamma_add_one (by linarith : u + 1 ≠ 0),
      Real.Gamma_add_one hu0.ne']
    field_simp [hu0.ne']
  have hwu2_int : MeasureTheory.IntegrableOn (fun t => w t * (u / t) ^ 2) (Set.Ioi 0) := by
    refine ((gamma_basis_integrable hu2).const_mul (u ^ 2)).congr
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    dsimp [w]
    rw [show (u - 2) - 1 = (u - 1) + (-2) by ring, Real.rpow_add ht0, Real.rpow_neg ht0.le, Real.rpow_two]
    ring
  have hwu2_val : ∫ t in Set.Ioi 0, w t * (u / t) ^ 2 = u ^ 2 / ((u - 1) * (u - 2)) * Real.Gamma u := by
    have heq : Set.EqOn (fun t => w t * (u / t) ^ 2) (fun t => u ^ 2 * (Real.exp (-t) * t ^ ((u - 2) - 1))) (Set.Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      dsimp [w]
      rw [show (u - 2) - 1 = (u - 1) + (-2) by ring, Real.rpow_add ht0, Real.rpow_neg ht0.le, Real.rpow_two]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
      ← Real.Gamma_eq_integral hu2]
    have hrec1 : Real.Gamma u = (u - 1) * Real.Gamma (u - 1) := by simpa using Real.Gamma_add_one hu1.ne'
    have hrec2 : Real.Gamma (u - 1) = (u - 2) * Real.Gamma (u - 2) := by
      simpa [show u - 2 + 1 = u - 1 by ring] using Real.Gamma_add_one hu2.ne'
    rw [hrec1, hrec2]
    field_simp [hu1.ne', hu2.ne']
  let maj_sq : ℝ → ℝ := fun t => w t * ((t / u) ^ 2 - 2 * (t / u) + 1 + (u / t) ^ 2 - 2 * (u / t) + 1)
  have hmaj_sq_eq : ∀ t : ℝ, maj_sq t = w t * ((t / u - 1) ^ 2 + (u / t - 1) ^ 2) := fun t => by
    dsimp [maj_sq]; ring
  have hmaj_sq_int : MeasureTheory.IntegrableOn maj_sq (Set.Ioi 0) := by
    have hdecomp : maj_sq = fun t => w t * (t / u) ^ 2 - 2 * (w t * (t / u)) + w t +
        w t * (u / t) ^ 2 - 2 * (w t * (u / t)) + w t := by
      funext t; dsimp [maj_sq]; ring
    rw [hdecomp]
    exact (((((hwt2_int.sub (hwt_int.const_mul 2)).add hw_int).add hwu2_int).sub
      (hwu_int.const_mul 2)).add hw_int)
  have hmaj_sq_val : ∫ t in Set.Ioi 0, maj_sq t = I_sq_bd * Real.Gamma u := by
    let f1 : ℝ → ℝ := fun t => w t * (t / u) ^ 2
    let f2 : ℝ → ℝ := fun t => 2 * (w t * (t / u))
    let f3 : ℝ → ℝ := fun t => w t * (u / t) ^ 2
    let f4 : ℝ → ℝ := fun t => 2 * (w t * (u / t))
    have hf2 : MeasureTheory.IntegrableOn f2 (Set.Ioi 0) := hwt_int.const_mul 2
    have hf4 : MeasureTheory.IntegrableOn f4 (Set.Ioi 0) := hwu_int.const_mul 2
    have h12 : MeasureTheory.IntegrableOn (fun t => f1 t - f2 t) (Set.Ioi 0) := hwt2_int.sub hf2
    have h12w : MeasureTheory.IntegrableOn (fun t => f1 t - f2 t + w t) (Set.Ioi 0) := h12.add hw_int
    have h12w3 : MeasureTheory.IntegrableOn (fun t => f1 t - f2 t + w t + f3 t) (Set.Ioi 0) := h12w.add hwu2_int
    have h12w34 : MeasureTheory.IntegrableOn (fun t => f1 t - f2 t + w t + f3 t - f4 t) (Set.Ioi 0) := h12w3.sub hf4
    have hdecomp : maj_sq = fun t => (f1 t - f2 t + w t + f3 t - f4 t) + w t := by
      funext t; dsimp [maj_sq, f1, f2, f3, f4]; ring
    have he1 := MeasureTheory.integral_add h12w34 hw_int
    have he2 := MeasureTheory.integral_sub h12w3 hf4
    have he3 := MeasureTheory.integral_add h12w hwu2_int
    have he4 := MeasureTheory.integral_add h12 hw_int
    have he5 := MeasureTheory.integral_sub hwt2_int hf2
    change ∫ t in Set.Ioi 0, maj_sq t = I_sq_bd * Real.Gamma u
    rw [hdecomp]
    calc ∫ t in Set.Ioi 0, (f1 t - f2 t + w t + f3 t - f4 t + w t)
        = (∫ t in Set.Ioi 0, (f1 t - f2 t + w t + f3 t - f4 t)) + ∫ t in Set.Ioi 0, w t := he1
      _ = (∫ t in Set.Ioi 0, (f1 t - f2 t + w t + f3 t)) - (∫ t in Set.Ioi 0, f4 t) + ∫ t in Set.Ioi 0, w t := by rw [he2]
      _ = (∫ t in Set.Ioi 0, (f1 t - f2 t + w t)) + (∫ t in Set.Ioi 0, f3 t) - (∫ t in Set.Ioi 0, f4 t) + ∫ t in Set.Ioi 0, w t := by rw [he3]
      _ = (∫ t in Set.Ioi 0, (f1 t - f2 t)) + (∫ t in Set.Ioi 0, w t) + (∫ t in Set.Ioi 0, f3 t) - (∫ t in Set.Ioi 0, f4 t) + ∫ t in Set.Ioi 0, w t := by rw [he4]
      _ = (∫ t in Set.Ioi 0, f1 t) - (∫ t in Set.Ioi 0, f2 t) + (∫ t in Set.Ioi 0, w t) + (∫ t in Set.Ioi 0, f3 t) - (∫ t in Set.Ioi 0, f4 t) + ∫ t in Set.Ioi 0, w t := by rw [he5]
      _ = I_sq_bd * Real.Gamma u := by
          dsimp only [f1, f2, f3, f4, I_sq_bd]
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            hwt2_val, hwt_val, hw_eq, hwu2_val, hwu_val]
          field_simp [hu0.ne', hu1.ne', hu2.ne']
          ring
  let maj_lin : ℝ → ℝ := fun t => w t * (t / u - 2 + u / t)
  have hmaj_lin_int : MeasureTheory.IntegrableOn maj_lin (Set.Ioi 0) := by
    have hdecomp : maj_lin = fun t => w t * (t / u) - 2 * w t + w t * (u / t) := by
      funext t; dsimp [maj_lin]; ring
    rw [hdecomp]
    exact (hwt_int.sub (hw_int.const_mul 2)).add hwu_int
  have hmaj_lin_val : ∫ t in Set.Ioi 0, maj_lin t = 1 / (u - 1) * Real.Gamma u := by
    have hsum1 := MeasureTheory.integral_sub hwt_int (hw_int.const_mul 2)
    have hsum2 := MeasureTheory.integral_add (hwt_int.sub (hw_int.const_mul 2)) hwu_int
    simp only [Pi.sub_apply] at hsum1 hsum2
    have hdecomp : maj_lin = fun t => (w t * (t / u) - 2 * w t) + w t * (u / t) := by
      funext t; dsimp [maj_lin]; ring
    rw [hdecomp, hsum2, hsum1,
      MeasureTheory.integral_const_mul,
      hwt_val, hw_eq, hwu_val]
    field_simp [hu1.ne']
    ring
  let g_full : ℝ → ℂ := fun t => (w t : ℂ) * Complex.exp (Complex.I * ((y * Real.log (t / u) : ℝ) : ℂ))
  have hg_full_int : MeasureTheory.IntegrableOn g_full (Set.Ioi 0) := by
    refine ((Complex.GammaIntegral_convergent hsplus_re).const_mul ((u : ℂ) ^ (-(Complex.I * (y : ℂ))))).congr
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    dsimp only [g_full, w, splus]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
      ← Complex.ofReal_log hu0.le, ← Complex.ofReal_log ht0.le]
    have hlog : Real.log (t / u) = Real.log t - Real.log u := Real.log_div ht0.ne' hu0.ne'
    have hrpow : ((t ^ (u - 1) : ℝ) : ℂ) = Complex.exp (↑(Real.log t) * ((u : ℂ) - 1)) := by
      rw [Complex.ofReal_cpow ht0.le, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
        ← Complex.ofReal_log ht0.le, Complex.ofReal_sub, Complex.ofReal_one]
    rw [Complex.ofReal_mul, hrpow]
    calc (Complex.exp (↑(Real.log u) * -(Complex.I * ↑y)) *
          (↑(Real.exp (-t)) * Complex.exp (↑(Real.log t) * (↑u + Complex.I * ↑y - 1))))
        = ↑(Real.exp (-t)) * (Complex.exp (↑(Real.log t) * (↑u + Complex.I * ↑y - 1)) *
            Complex.exp (↑(Real.log u) * -(Complex.I * ↑y))) := by ring
      _ = ↑(Real.exp (-t)) * Complex.exp (↑(Real.log t) * (↑u + Complex.I * ↑y - 1) +
            ↑(Real.log u) * -(Complex.I * ↑y)) := by rw [← Complex.exp_add]
      _ = ↑(Real.exp (-t)) * Complex.exp (↑(Real.log t) * (↑u - 1) +
            Complex.I * ↑(y * Real.log (t / u))) := by
          congr 2; rw [hlog]; push_cast; ring
      _ = (↑(Real.exp (-t)) * Complex.exp (↑(Real.log t) * (↑u - 1))) *
            Complex.exp (Complex.I * ↑(y * Real.log (t / u))) := by
          rw [Complex.exp_add, mul_assoc]
  have hw_c_int : MeasureTheory.IntegrableOn (fun t => (w t : ℂ)) (Set.Ioi 0) :=
    hw_int.ofReal
  have hwt_c_int : MeasureTheory.IntegrableOn (fun t => ((w t * (t / u - 1) : ℝ) : ℂ)) (Set.Ioi 0) :=
    ((hwt_int.sub hw_int).congr ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t _ => by
        change w t * (t / u) - w t = w t * (t / u - 1); ring))).ofReal
  have hz_re_lo : Real.Gamma u * (1 - errA) ≤ z.re := by
    have hre_int : z.re = ∫ t in Set.Ioi 0, w t * Real.cos (y * Real.log (t / u)) := by
      rw [hz_int, ← RCLike.re_eq_complex_re,
        ← integral_re (f := g_full) (by exact hg_full_int)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp [g_full, RCLike.re]
      rw [Complex.re_ofReal_mul, mul_comm (Complex.I) _, Complex.exp_mul_I,
        Complex.add_re, Complex.mul_I_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hcos_int : MeasureTheory.IntegrableOn (fun t => w t * (1 - Real.cos (y * Real.log (t / u)))) (Set.Ioi 0) := by
      have h1 : (fun t => w t * (1 - Real.cos (y * Real.log (t / u)))) =
          fun t => w t - (g_full t).re := by
        funext t
        dsimp [g_full]
        rw [Complex.re_ofReal_mul, mul_comm Complex.I _, Complex.exp_mul_I,
          Complex.add_re, Complex.mul_I_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h1]
      exact hw_int.sub hg_full_int.re
    have hgap : Real.Gamma u - z.re = ∫ t in Set.Ioi 0, w t * (1 - Real.cos (y * Real.log (t / u))) := by
      have h1 : (fun t => w t * (1 - Real.cos (y * Real.log (t / u)))) =
          fun t => w t - w t * Real.cos (y * Real.log (t / u)) := funext fun t => by ring
      have hwc_int : MeasureTheory.IntegrableOn (fun t => w t * Real.cos (y * Real.log (t / u))) (Set.Ioi 0) :=
        (hw_int.sub hcos_int).congr ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
          (Filter.Eventually.of_forall fun t _ => by
            change w t - w t * (1 - Real.cos (y * Real.log (t / u))) = w t * Real.cos (y * Real.log (t / u)); ring))
      rw [h1, MeasureTheory.integral_sub hw_int hwc_int, hw_eq, hre_int]
    have hbound : ∫ t in Set.Ioi 0, w t * (1 - Real.cos (y * Real.log (t / u))) ≤
        ∫ t in Set.Ioi 0, (y ^ 2 / 2) * maj_sq t := by
      refine MeasureTheory.setIntegral_mono_on hcos_int (hmaj_sq_int.const_mul _) measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hw0 : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
      have hcos := (one_sub_cos_bounds (y * Real.log (t / u))).2
      have hsq := sq_log_le_symm (div_pos ht0 hu0)
      rw [inv_div] at hsq
      rw [hmaj_sq_eq t]
      calc w t * (1 - Real.cos (y * Real.log (t / u)))
          ≤ w t * ((y * Real.log (t / u)) ^ 2 / 2) := mul_le_mul_of_nonneg_left hcos hw0
        _ = (y ^ 2 / 2) * (w t * (Real.log (t / u)) ^ 2) := by ring
        _ ≤ (y ^ 2 / 2) * (w t * ((t / u - 1) ^ 2 + (u / t - 1) ^ 2)) := by
            gcongr
    rw [MeasureTheory.integral_const_mul, hmaj_sq_val] at hbound
    have hdiff : Real.Gamma u - z.re ≤ (y ^ 2 / 2) * (I_sq_bd * Real.Gamma u) := hgap ▸ hbound
    dsimp [errA]
    linarith
  have hdiff_bd : ‖z - (Real.Gamma u : ℂ)‖ ≤ Real.Gamma u * errB := by
    let term1 : ℝ → ℂ := fun t => (w t : ℂ) *
      (Complex.exp (Complex.I * ((y * Real.log (t / u) : ℝ) : ℂ)) - 1 - Complex.I * ((y * Real.log (t / u) : ℝ) : ℂ))
    let term2 : ℝ → ℂ := fun t => Complex.I * (y : ℂ) *
      ((w t * (Real.log (t / u) - (t / u - 1)) : ℝ) : ℂ)
    let term3 : ℝ → ℂ := fun t => Complex.I * (y : ℂ) * ((w t * (t / u - 1) : ℝ) : ℂ)
    have hlog_int : MeasureTheory.IntegrableOn (fun t => w t * (Real.log (t / u) - (t / u - 1))) (Set.Ioi 0) := by
      refine hmaj_lin_int.mono' ?_ ?_
      · exact ((hw_int.aestronglyMeasurable.mul
          (((Real.measurable_log.comp (measurable_id.div_const u)).sub
            ((measurable_id.div_const u).sub measurable_const))).aestronglyMeasurable))
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have hr : 0 < t / u := div_pos ht0 hu0
        have hw0 : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
        have hlo : 1 - (t / u)⁻¹ ≤ Real.log (t / u) := by
          have := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
          rw [Real.log_inv] at this; linarith
        have hhi : Real.log (t / u) ≤ t / u - 1 := Real.log_le_sub_one_of_pos hr
        have habs : |Real.log (t / u) - (t / u - 1)| ≤ t / u - 2 + u / t := by
          rw [abs_le, inv_div] at *
          constructor <;> linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
        calc w t * |Real.log (t / u) - (t / u - 1)|
            ≤ w t * (t / u - 2 + u / t) := mul_le_mul_of_nonneg_left habs hw0
          _ = maj_lin t := rfl
    have hterm2_int : MeasureTheory.IntegrableOn term2 (Set.Ioi 0) :=
      (hlog_int.ofReal).const_mul (Complex.I * (y : ℂ))
    have hterm3_int : MeasureTheory.IntegrableOn term3 (Set.Ioi 0) :=
      hwt_c_int.const_mul (Complex.I * (y : ℂ))
    have hterm1_int : MeasureTheory.IntegrableOn term1 (Set.Ioi 0) := by
      have heq : term1 = fun t => g_full t - (w t : ℂ) - term2 t - term3 t := by
        funext t
        dsimp [term1, term2, term3, g_full]
        push_cast; ring
      rw [heq]
      exact ((hg_full_int.sub hw_c_int).sub hterm2_int).sub hterm3_int
    have hterm3_zero : ∫ t in Set.Ioi 0, term3 t = 0 := by
      have hre : ∫ t in Set.Ioi 0, (w t * (t / u - 1) : ℝ) = 0 := by
        have h1 : (fun t => w t * (t / u - 1)) = fun t => w t * (t / u) - w t := funext fun t => by ring
        rw [h1, MeasureTheory.integral_sub hwt_int hw_int, hwt_val, hw_eq, sub_self]
      dsimp [term3]
      have hcoe : ∀ r : ℝ, (r : ℂ) = RCLike.ofReal r := fun _ => rfl
      simp_rw [hcoe]
      rw [MeasureTheory.integral_const_mul, integral_ofReal, hre, RCLike.ofReal_zero, mul_zero]
    have hsplit : z - (Real.Gamma u : ℂ) = (∫ t in Set.Ioi 0, term1 t) + ∫ t in Set.Ioi 0, term2 t := by
      have hγc : (Real.Gamma u : ℂ) = ∫ t in Set.Ioi 0, (w t : ℂ) := by
        have hcoe : ∀ r : ℝ, (r : ℂ) = RCLike.ofReal r := fun _ => rfl
        simp_rw [hcoe]
        rw [← hw_eq, integral_ofReal]
      rw [hz_int, hγc, ← MeasureTheory.integral_sub hg_full_int hw_c_int]
      have hadd : (∫ t in Set.Ioi 0, term1 t) + (∫ t in Set.Ioi 0, term2 t) +
          (∫ t in Set.Ioi 0, term3 t) = ∫ t in Set.Ioi 0, (g_full t - (w t : ℂ)) := by
        have hadd1 := MeasureTheory.integral_add hterm1_int hterm2_int
        have hadd2 := MeasureTheory.integral_add (hterm1_int.add hterm2_int) hterm3_int
        simp only [Pi.add_apply] at hadd1 hadd2
        rw [← hadd1, ← hadd2]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        dsimp [term1, term2, term3, g_full]; push_cast; ring
      rw [hterm3_zero, add_zero] at hadd
      exact hadd.symm
    have ht1_bd : ‖∫ t in Set.Ioi 0, term1 t‖ ≤ Real.Gamma u * (y ^ 2 / 2 * I_sq_bd) := by
      have h1 := MeasureTheory.norm_integral_le_integral_norm term1
        (μ := MeasureTheory.volume.restrict (Set.Ioi 0))
      have h2 : ∫ t in Set.Ioi 0, ‖term1 t‖ ≤ ∫ t in Set.Ioi 0, (y ^ 2 / 2) * maj_sq t := by
        refine MeasureTheory.setIntegral_mono_on hterm1_int.norm (hmaj_sq_int.const_mul _)
          measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have hw0 : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
        dsimp [term1]
        have hsq := sq_log_le_symm (div_pos ht0 hu0)
        rw [inv_div] at hsq
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0, hmaj_sq_eq t]
        calc w t * ‖Complex.exp (Complex.I * ((y * Real.log (t / u) : ℝ) : ℂ)) - 1 -
              Complex.I * ((y * Real.log (t / u) : ℝ) : ℂ)‖
            ≤ w t * ((y * Real.log (t / u)) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (norm_exp_I_sub_one_sub_I_le _) hw0
          _ = (y ^ 2 / 2) * (w t * (Real.log (t / u)) ^ 2) := by ring
          _ ≤ (y ^ 2 / 2) * (w t * ((t / u - 1) ^ 2 + (u / t - 1) ^ 2)) := by
              gcongr
      rw [MeasureTheory.integral_const_mul, hmaj_sq_val] at h2
      calc ‖∫ t in Set.Ioi 0, term1 t‖ ≤ ∫ t in Set.Ioi 0, ‖term1 t‖ := h1
        _ ≤ (y ^ 2 / 2) * (I_sq_bd * Real.Gamma u) := h2
        _ = Real.Gamma u * (y ^ 2 / 2 * I_sq_bd) := by ring
    have ht2_bd : ‖∫ t in Set.Ioi 0, term2 t‖ ≤ Real.Gamma u * (|y| / (u - 1)) := by
      have h1 := MeasureTheory.norm_integral_le_integral_norm term2
        (μ := MeasureTheory.volume.restrict (Set.Ioi 0))
      have h2 : ∫ t in Set.Ioi 0, ‖term2 t‖ ≤ ∫ t in Set.Ioi 0, |y| * maj_lin t := by
        refine MeasureTheory.setIntegral_mono_on hterm2_int.norm (hmaj_lin_int.const_mul _)
          measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have hr : 0 < t / u := div_pos ht0 hu0
        have hw0 : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
        have hlo : 1 - (t / u)⁻¹ ≤ Real.log (t / u) := by
          have := Real.log_le_sub_one_of_pos (inv_pos.mpr hr); rw [Real.log_inv] at this; linarith
        have hhi : Real.log (t / u) ≤ t / u - 1 := Real.log_le_sub_one_of_pos hr
        have habs : |Real.log (t / u) - (t / u - 1)| ≤ t / u - 2 + u / t := by
          rw [abs_le, inv_div] at *; constructor <;> linarith
        dsimp [term2]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
        calc |y| * (w t * |Real.log (t / u) - (t / u - 1)|)
            ≤ |y| * (w t * (t / u - 2 + u / t)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs hw0) (abs_nonneg y)
          _ = |y| * maj_lin t := rfl
      rw [MeasureTheory.integral_const_mul, hmaj_lin_val] at h2
      calc ‖∫ t in Set.Ioi 0, term2 t‖ ≤ ∫ t in Set.Ioi 0, ‖term2 t‖ := h1
        _ ≤ |y| * (1 / (u - 1) * Real.Gamma u) := h2
        _ = Real.Gamma u * (|y| / (u - 1)) := by ring
    rw [hsplit]
    calc ‖(∫ t in Set.Ioi 0, term1 t) + ∫ t in Set.Ioi 0, term2 t‖
        ≤ ‖∫ t in Set.Ioi 0, term1 t‖ + ‖∫ t in Set.Ioi 0, term2 t‖ := norm_add_le _ _
      _ ≤ Real.Gamma u * (y ^ 2 / 2 * I_sq_bd) + Real.Gamma u * (|y| / (u - 1)) := add_le_add ht1_bd ht2_bd
      _ = Real.Gamma u * errB := by dsimp [errB]; ring
  have herr_lt : errA < 1 := herr
  have hz_norm_lo : Real.Gamma u * (1 - errA) ≤ ‖z‖ :=
    hz_re_lo.trans (Complex.re_le_norm z)
  have hz_norm_pos : 0 < ‖z‖ := lt_of_lt_of_le (mul_pos hΓ_pos (by linarith)) hz_norm_lo
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_norm_pos.ne'
  have hΓp_ne : Complex.Gamma splus ≠ 0 := fun h => by
    dsimp only [z] at hz_ne
    rw [h, mul_zero] at hz_ne; exact hz_ne rfl
  have hu2_norm : ‖(u : ℂ) ^ (-2 * Complex.I * (y : ℂ))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    simp
  have hpow_2 : (u : ℂ) ^ (-2 * Complex.I * (y : ℂ)) * (u : ℂ) ^ (Complex.I * (y : ℂ)) =
      (u : ℂ) ^ (-(Complex.I * (y : ℂ))) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu0.ne')]
    congr 1; ring
  have hstar_z : star z = (u : ℂ) ^ (Complex.I * (y : ℂ)) * Complex.Gamma sminus := by
    dsimp [z]
    rw [map_mul, ← hΓ_conj,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne'),
      ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hu0.le, Complex.conj_ofReal,
      map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_log hu0.le,
      ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne')]
    congr 2; ring
  have hratio_id : Complex.Gamma sminus / Complex.Gamma splus - (u : ℂ) ^ (-2 * Complex.I * (y : ℂ)) =
      (u : ℂ) ^ (-2 * Complex.I * (y : ℂ)) * ((star z - z) / z) := by
    have hu_m_ne : (u : ℂ) ^ (-(Complex.I * (y : ℂ))) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hu0.ne'))
    have hz_st : star z / z = (u : ℂ) ^ (Complex.I * (y : ℂ)) * Complex.Gamma sminus /
        ((u : ℂ) ^ (-(Complex.I * (y : ℂ))) * Complex.Gamma splus) := by
      rw [hstar_z]
    calc Complex.Gamma sminus / Complex.Gamma splus - (u : ℂ) ^ (-2 * Complex.I * (y : ℂ))
        = (u : ℂ) ^ (-2 * Complex.I * (y : ℂ)) *
            (((u : ℂ) ^ (Complex.I * (y : ℂ)) * Complex.Gamma sminus) /
              ((u : ℂ) ^ (-(Complex.I * (y : ℂ))) * Complex.Gamma splus) - 1) := by
          field_simp [hΓp_ne, hu_m_ne]
          rw [← hpow_2]
          ring
      _ = (u : ℂ) ^ (-2 * Complex.I * (y : ℂ)) * (star z / z - 1) := by rw [← hz_st]
      _ = (u : ℂ) ^ (-2 * Complex.I * (y : ℂ)) * ((star z - z) / z) := by
          congr 1; field_simp [hz_ne]
  rw [show ((u : ℂ) - Complex.I * (y : ℂ)) = sminus from rfl,
    show ((u : ℂ) + Complex.I * (y : ℂ)) = splus from rfl, hratio_id, norm_mul, hu2_norm, one_mul, norm_div]
  have hnum : ‖star z - z‖ ≤ 2 * (Real.Gamma u * errB) := by
    calc ‖star z - z‖ = ‖(star z - (Real.Gamma u : ℂ)) - (z - (Real.Gamma u : ℂ))‖ := by ring_nf
      _ ≤ ‖star z - (Real.Gamma u : ℂ)‖ + ‖z - (Real.Gamma u : ℂ)‖ := norm_sub_le _ _
      _ = ‖star (z - (Real.Gamma u : ℂ))‖ + ‖z - (Real.Gamma u : ℂ)‖ := by simp
      _ = 2 * ‖z - (Real.Gamma u : ℂ)‖ := by rw [norm_star]; ring
      _ ≤ 2 * (Real.Gamma u * errB) := by gcongr
  calc ‖star z - z‖ / ‖z‖ ≤ (2 * (Real.Gamma u * errB)) / (Real.Gamma u * (1 - errA)) :=
        div_le_div₀ (by positivity) hnum (mul_pos hΓ_pos (by linarith)) hz_norm_lo
    _ = 2 * errB / (1 - errA) := by
        field_simp [hΓ_pos.ne']

lemma gamma_ratio_shift20 (u₀ : ℝ) (hu₀ : 0 < u₀) (y : ℝ) :
    Complex.Gamma ((u₀ : ℂ) - Complex.I * (y : ℂ)) / Complex.Gamma ((u₀ : ℂ) + Complex.I * (y : ℂ)) =
      (∏ k ∈ Finset.range 20,
        (((u₀ + (k : ℝ)) : ℂ) + Complex.I * (y : ℂ)) / (((u₀ + (k : ℝ)) : ℂ) - Complex.I * (y : ℂ))) *
      (Complex.Gamma (((u₀ + 20 : ℝ) : ℂ) - Complex.I * (y : ℂ)) /
        Complex.Gamma (((u₀ + 20 : ℝ) : ℂ) + Complex.I * (y : ℂ))) := by
  have hstep : ∀ k : ℕ,
      Complex.Gamma (((u₀ + (k : ℝ)) : ℂ) - Complex.I * (y : ℂ)) /
        Complex.Gamma (((u₀ + (k : ℝ)) : ℂ) + Complex.I * (y : ℂ)) =
      ((((u₀ + (k : ℝ)) : ℂ) + Complex.I * (y : ℂ)) / (((u₀ + (k : ℝ)) : ℂ) - Complex.I * (y : ℂ))) *
      (Complex.Gamma (((u₀ + ((k + 1 : ℕ) : ℝ)) : ℂ) - Complex.I * (y : ℂ)) /
        Complex.Gamma (((u₀ + ((k + 1 : ℕ) : ℝ)) : ℂ) + Complex.I * (y : ℂ))) := by
    intro k
    have hre : 0 < u₀ + (k : ℝ) := by positivity
    have hne_minus : ((u₀ + (k : ℝ) : ℝ) : ℂ) - Complex.I * (y : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hne_plus : ((u₀ + (k : ℝ) : ℝ) : ℂ) + Complex.I * (y : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hm := Complex.Gamma_add_one (((u₀ + (k : ℝ) : ℝ) : ℂ) - Complex.I * (y : ℂ)) hne_minus
    have hp := Complex.Gamma_add_one (((u₀ + (k : ℝ) : ℝ) : ℂ) + Complex.I * (y : ℂ)) hne_plus
    have hm' : Complex.Gamma (((u₀ + ((k + 1 : ℕ) : ℝ)) : ℂ) - Complex.I * (y : ℂ)) =
        (((u₀ + (k : ℝ) : ℝ) : ℂ) - Complex.I * (y : ℂ)) *
        Complex.Gamma (((u₀ + (k : ℝ) : ℝ) : ℂ) - Complex.I * (y : ℂ)) := by
      convert hm using 2; push_cast; ring
    have hp' : Complex.Gamma (((u₀ + ((k + 1 : ℕ) : ℝ)) : ℂ) + Complex.I * (y : ℂ)) =
        (((u₀ + (k : ℝ) : ℝ) : ℂ) + Complex.I * (y : ℂ)) *
        Complex.Gamma (((u₀ + (k : ℝ) : ℝ) : ℂ) + Complex.I * (y : ℂ)) := by
      convert hp using 2; push_cast; ring
    rw [hm', hp']
    push_cast
    field_simp [show (u₀ : ℂ) + (k : ℂ) - Complex.I * (y : ℂ) ≠ 0 by
      convert hne_minus using 1; push_cast; ring,
      show (u₀ : ℂ) + (k : ℂ) + Complex.I * (y : ℂ) ≠ 0 by
      convert hne_plus using 1; push_cast; ring]
  have hind : ∀ N : ℕ,
      Complex.Gamma ((u₀ : ℂ) - Complex.I * (y : ℂ)) / Complex.Gamma ((u₀ : ℂ) + Complex.I * (y : ℂ)) =
      (∏ k ∈ Finset.range N,
        (((u₀ + (k : ℝ)) : ℂ) + Complex.I * (y : ℂ)) / (((u₀ + (k : ℝ)) : ℂ) - Complex.I * (y : ℂ))) *
      (Complex.Gamma (((u₀ + (N : ℝ)) : ℂ) - Complex.I * (y : ℂ)) /
        Complex.Gamma (((u₀ + (N : ℝ)) : ℂ) + Complex.I * (y : ℂ))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, hstep N]
      push_cast; ring
  simpa using hind 20

end GammaShiftO1u

end Conjectures.Goldbach.AlpogeQ13
