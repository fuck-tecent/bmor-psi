import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

open Filter Topology

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.log_rpow hs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt hx.le]
  linarith

private lemma sq_div_exp_le {x : ℝ} (hx : 0 < x) : x ^ 2 / Real.exp x ≤ 27 / x := by
  have h1 : x / 3 ≤ Real.exp (x / 3) := by
    linarith [Real.add_one_le_exp (x / 3)]
  have h2 : (x / 3) ^ 3 ≤ (Real.exp (x / 3)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have h3 : (Real.exp (x / 3)) ^ 3 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [h3] at h2
  have hexp : 0 < Real.exp x := Real.exp_pos x
  rw [div_le_div_iff₀ hexp hx]
  nlinarith

theorem Conjectures.Tfc.V2L3 : (by
    classical
    exact
      ∀ (u d : ℕ → ℝ) (K : ℝ), 0 < K →
        (∀ n, 0 < u n ∧ 0 < d n) → Filter.Tendsto u Filter.atTop (nhds 0) → Filter.Tendsto d Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => u n * Real.log (1/u n) / d n) Filter.atTop (nhds K) →
        Filter.Tendsto (fun n => Real.log (1/u n) / |Real.log (d n)|) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun n => u n * |Real.log (d n)| / d n) Filter.atTop (nhds K) ∧
        Filter.Tendsto (fun n => (u n) ^ (-2 / (2 + d n)) * u n) Filter.atTop (nhds 1)) := by
  classical
  intro u d K hK hpos hu hd hratio
  let L : ℕ → ℝ := fun n => Real.log (1 / u n)
  let r : ℕ → ℝ := fun n => u n * L n / d n
  have hL_atTop : Tendsto L atTop atTop := by
    rw [tendsto_atTop]
    intro B
    have hev : ∀ᶠ n in atTop, u n < Real.exp (-B) :=
      (tendsto_order.mp hu).2 (Real.exp (-B)) (Real.exp_pos _)
    filter_upwards [hev] with n hn
    have hun : 0 < u n := (hpos n).1
    have hinv : Real.exp B < 1 / u n := by
      rw [lt_div_iff₀ hun]
      have hmul := mul_lt_mul_of_pos_left hn (Real.exp_pos B)
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hlog := Real.log_lt_log (Real.exp_pos B) hinv
    rw [Real.log_exp] at hlog
    exact hlog.le
  have hinvL : Tendsto (fun n => 1 / L n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hL_atTop
  have hlogL_div_L : Tendsto (fun n => Real.log (L n) / L n) atTop (nhds 0) := by
    have hsqrt_atTop : Tendsto (fun n => Real.sqrt (L n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hL_atTop
    have hup : Tendsto (fun n => 2 / Real.sqrt (L n)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hL_atTop.eventually_ge_atTop 1] with n hn
      exact div_nonneg (Real.log_nonneg hn) (by linarith)
    · filter_upwards [hL_atTop.eventually_ge_atTop 1] with n hn
      have hLn : 0 < L n := by linarith
      have h1 : Real.log (L n) ≤ 2 * Real.sqrt (L n) := log_le_two_sqrt hLn
      have h2 : Real.sqrt (L n) ≠ 0 := (Real.sqrt_pos.mpr hLn).ne'
      calc Real.log (L n) / L n
          ≤ (2 * Real.sqrt (L n)) / L n := div_le_div_of_nonneg_right h1 hLn.le
        _ = 2 / Real.sqrt (L n) := by
            rw [div_eq_div_iff hLn.ne' h2]
            linarith [Real.mul_self_sqrt hLn.le, show 2 * Real.sqrt (L n) * Real.sqrt (L n) = 2 * (Real.sqrt (L n) * Real.sqrt (L n)) by ring]
  have hlogr_div_L : Tendsto (fun n => Real.log (r n) / L n) atTop (nhds 0) := by
    have hlogr : Tendsto (fun n => Real.log (r n)) atTop (nhds (Real.log K)) :=
      (Real.continuousAt_log hK.ne').tendsto.comp hratio
    simpa using hlogr.div_atTop hL_atTop
  have hquot_inv : Tendsto (fun n => |Real.log (d n)| / L n) atTop (nhds 1) := by
    have hsub : Tendsto (fun n => 1 - Real.log (L n) / L n + Real.log (r n) / L n) atTop (nhds (1 - 0 + 0)) :=
      (tendsto_const_nhds.sub hlogL_div_L).add hlogr_div_L
    rw [sub_zero, add_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hL_atTop.eventually_ge_atTop 1, (tendsto_order.mp hd).2 1 one_pos,
      (tendsto_order.mp hratio).1 (K / 2) (by linarith)] with n hLn hd1 hrn
    have hun : 0 < u n := (hpos n).1
    have hdn : 0 < d n := (hpos n).2
    have hLn0 : 0 < L n := by linarith
    have hr0 : 0 < r n := by linarith
    have hd_eq : d n = u n * L n / r n := by
      dsimp only [r]
      field_simp [hdn.ne', hun.ne', hLn0.ne']
    have hlogd_neg : Real.log (d n) < 0 := Real.log_neg hdn hd1
    have habs : |Real.log (d n)| = -Real.log (d n) := abs_of_neg hlogd_neg
    have hlogd : Real.log (d n) = -L n + Real.log (L n) - Real.log (r n) := by
      rw [hd_eq, Real.log_div (mul_pos hun hLn0).ne' hr0.ne', Real.log_mul hun.ne' hLn0.ne']
      have hLu : Real.log (u n) = -L n := by
        dsimp only [L]
        rw [one_div, Real.log_inv, neg_neg]
      rw [hLu]
    rw [habs, hlogd]
    field_simp [hLn0.ne']
    ring
  have hgoal1 : Tendsto (fun n => L n / |Real.log (d n)|) atTop (nhds 1) := by
    have hinv := hquot_inv.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [hL_atTop.eventually_ge_atTop 1, (tendsto_order.mp hd).2 1 one_pos] with n hLn hd1
    rw [inv_div]
  have hgoal2 : Tendsto (fun n => u n * |Real.log (d n)| / d n) atTop (nhds K) := by
    have hmul := hratio.mul hquot_inv
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hL_atTop.eventually_ge_atTop 1] with n hLn
    have hLn0 : L n ≠ 0 := by linarith
    change (u n * L n / d n) * (|Real.log (d n)| / L n) = u n * |Real.log (d n)| / d n
    field_simp [hLn0]
  have hgoal3 : Tendsto (fun n => (u n) ^ (-2 / (2 + d n)) * u n) atTop (nhds 1) := by
    have huL2 : Tendsto (fun n => u n * (L n) ^ 2) atTop (nhds 0) := by
      have hup : Tendsto (fun n => 27 / L n) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hL_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards with n
        exact mul_nonneg (hpos n).1.le (sq_nonneg _)
      · filter_upwards [hL_atTop.eventually_ge_atTop 1] with n hLn
        have hun : 0 < u n := (hpos n).1
        have hLn0 : 0 < L n := by linarith
        have hexpL : Real.exp (L n) = 1 / u n := by
          dsimp only [L]
          exact Real.exp_log (one_div_pos.mpr hun)
        have heq : u n * (L n) ^ 2 = (L n) ^ 2 / Real.exp (L n) := by
          rw [hexpL]
          field_simp [hun.ne']
        rw [heq]
        exact sq_div_exp_le hLn0
    have hdL : Tendsto (fun n => d n * L n) atTop (nhds 0) := by
      have hdiv := huL2.div hratio hK.ne'
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hL_atTop.eventually_ge_atTop 1, (tendsto_order.mp hratio).1 (K / 2) (by linarith)] with n hLn hrn
      have hun0 : u n ≠ 0 := (hpos n).1.ne'
      have hdn : (d n) ≠ 0 := (hpos n).2.ne'
      have hLn0 : L n ≠ 0 := by linarith
      change (u n * (L n) ^ 2) / (u n * L n / d n) = d n * L n
      field_simp [hun0, hdn, hLn0]
    have hexp_arg : Tendsto (fun n => -(d n * L n) / (2 + d n)) atTop (nhds 0) := by
      have hden : Tendsto (fun n => 2 + d n) atTop (nhds (2 + 0)) := tendsto_const_nhds.add hd
      rw [add_zero] at hden
      have hq : Tendsto (fun n => -(d n * L n) / (2 + d n)) atTop (nhds (-(0 : ℝ) / 2)) :=
        hdL.neg.div hden (by norm_num : (2 : ℝ) ≠ 0)
      simpa using hq
    have hexp := (Real.continuous_exp.tendsto 0).comp hexp_arg
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards with n
    have hun : 0 < u n := (hpos n).1
    have hdn : 0 < d n := (hpos n).2
    have h2d : 2 + d n ≠ 0 := by linarith
    have h1 : (u n) ^ (-2 / (2 + d n)) * u n = (u n) ^ (d n / (2 + d n)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (u n)]
      rw [← Real.rpow_add hun]
      congr 1
      field_simp [h2d]
      ring
    simp only [Function.comp_apply]
    rw [h1, Real.rpow_def_of_pos hun]
    congr 1
    have hLu : Real.log (u n) = -L n := by
      dsimp only [L]
      rw [one_div, Real.log_inv, neg_neg]
    rw [hLu]
    ring
  exact ⟨hgoal1, hgoal2, hgoal3⟩
