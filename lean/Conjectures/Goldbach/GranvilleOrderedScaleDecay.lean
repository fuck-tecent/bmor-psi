import Mathlib

open Filter Topology

theorem Conjectures.Goldbach.GranvilleOrderedScaleDecay : (by
  classical
  exact ∀ (W C B : ℝ) (F : ℝ → ℂ), 10 ≤ W → 0 ≤ C → 0 ≤ B →
    Real.exp 6 * C ≤ Real.sqrt W →
    let δ := fun L : ℕ =>
      let J : ℕ := ⌊Real.log (L : ℝ) / (1200 * W)⌋₊
      let η := Real.exp (-(J : ℝ))
      let K := Real.exp (4 * (J : ℝ))
      η + (2 : ℝ) ^ J * η⁻¹ * (L : ℝ) ^ (-(1 / 20 : ℝ)) +
        (2 : ℝ) ^ J * (K⁻¹ + (L : ℝ) ^ (-(100 : ℝ)) + Real.exp (-2 * W * J)) +
        Real.exp (-((L : ℝ) ^ (9 / 10 : ℝ))) +
        K * η⁻¹ * (C / Real.sqrt W) ^ J
    (Filter.Eventually (fun L : ℕ =>
      ∀ ε : ℝ, 0 < ε → Filter.Eventually (fun U : ℝ =>
        ‖F U‖ ≤ B * δ L + ε) Filter.atTop) Filter.atTop) →
    Filter.Tendsto F Filter.atTop (nhds 0)) := by
  intro W C B F hw hc hb hC δ H
  let J (L : ℕ) := ⌊Real.log (L:ℝ) / (1200 * W)⌋₊
  have wp : 0 < W := by linarith
  have wn : 0 < Real.sqrt W := by positivity
  have tl : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tj : Tendsto J atTop atTop := tendsto_nat_floor_atTop.comp
    ((Real.tendsto_log_atTop.comp tl).atTop_div_const (by positivity : 0 < 1200*W))
  have tx := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tl.comp tj)
  have ty := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).comp tl)
  have lim : Tendsto (fun L : ℕ => B*(6*Real.exp (-(J L:ℝ))+
      Real.exp (-((L:ℝ)^(9/10:ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,Function.comp_def] using
      (((tx.const_mul (6:ℝ)).add ty).const_mul B)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨L,hL,hR,hP⟩ := (H.and ((lim.eventually (gt_mem_nhds (half_pos he))).and
    (eventually_ge_atTop 1))).exists
  have lp : (1:ℝ) ≤ L := by exact_mod_cast hP
  have lp' : (0:ℝ) < L := by linarith
  have j := (le_div_iff₀ (by positivity : (0:ℝ) < 1200*W)).mp
    (Nat.floor_le (div_nonneg (Real.log_nonneg lp) (by positivity : (0:ℝ) ≤ 1200*W)))
  change (J L:ℝ)*(1200*W) ≤ Real.log (L:ℝ) at j
  have jp : (0:ℝ) ≤ J L := by positivity
  have slow : 60*(J L:ℝ) ≤ Real.log (L:ℝ) := by nlinarith
  have two : (2:ℝ)^J L ≤ Real.exp (J L:ℝ) := by
    have b : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) b (J L)
  have a : (2:ℝ)^J L * (Real.exp (-(J L:ℝ)))⁻¹ * (L:ℝ)^(-(1/20:ℝ)) ≤
      Real.exp (-(J L:ℝ)) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right two (by positivity)) (by positivity))
    rw [Real.rpow_def_of_pos lp',← Real.exp_neg,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have aux (x : ℝ) (hx : x ≤ -2*(J L:ℝ)) :
      (2:ℝ)^J L * Real.exp x ≤ Real.exp (-(J L:ℝ)) := by
    apply le_trans (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have c : C / Real.sqrt W ≤ Real.exp (-6) := by
    rw [Real.exp_neg,div_le_iff₀ wn,← div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _)]
    rwa [mul_comm]
  have last : Real.exp (4*(J L:ℝ)) * (Real.exp (-(J L:ℝ)))⁻¹ *
      (C/Real.sqrt W)^J L ≤ Real.exp (-(J L:ℝ)) := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c (J L)) (by positivity))
    rw [← Real.exp_nat_mul,← Real.exp_neg,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have bd : δ L ≤ 6*Real.exp (-(J L:ℝ)) + Real.exp (-((L:ℝ)^(9/10:ℝ))) := by
    have u := aux (-(4*(J L:ℝ))) (by linarith)
    rw [Real.exp_neg] at u
    have v := aux (Real.log (L:ℝ)*(-(100:ℝ))) (by linarith)
    rw [← Real.rpow_def_of_pos lp'] at v
    have w := aux (-2*W*(J L:ℝ)) (by nlinarith)
    dsimp only [δ]
    unfold J at a u v w last ⊢
    rw [mul_add (2^_),mul_add (2^_)]
    linarith only [a,u,v,w,last]
  filter_upwards [hL (ε/2) (half_pos he)] with U hU
  rw [dist_zero_right]
  linarith only [hU,hR,mul_le_mul_of_nonneg_left bd hb]
