import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSmoothHypCore

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Main-Term Invariance & Smooth Averaged Hyperbola Reduction (`ScsSmoothHypAvg`).

Exports:
1. `scs_main_sharp_U_diff`: main-term invariance `|Main_sharp(x, U, h) - Main_Q| ≤ C * x^(3/4 + 4δ)`.
2. `scsSmoothSum1`, `scsSmoothSum2`, and `scs_smooth_avg_hyperbola`.
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology ContDiff


set_option maxHeartbeats 3000000 in
/-- **Main-Term Invariance under `U`**: for all `0 < δ ≤ 1/100`, `2^18 ≤ x`, `1 ≤ h ≤ x^(2/3)`,
and ANY `U` with `√x / 4 ≤ U ≤ Q = ⌊√x⌋₊`, `Main_sharp(x, U, h)` agrees with `Main_Q` up to `O_δ(x^(3/4 + 4δ))`! -/
theorem scs_main_sharp_U_diff {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 100) :
    ∃ C_mu : ℝ, 0 < C_mu ∧ ∀ (x : ℝ) (h U : ℕ), 2 ^ 18 ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
      Real.sqrt x / 4 ≤ (U : ℝ) → U ≤ ⌊Real.sqrt x⌋₊ →
      let Q : ℕ := ⌊Real.sqrt x⌋₊
      |(∑ q ∈ Finset.Icc 1 U, scsMainAP x q h +
        ∑ d ∈ Finset.Icc 1 ⌊x / (U : ℝ)⌋₊, (scsMainAP x d h - scsMainAP ((d * U : ℕ) : ℝ) d h)) -
       (∑ q ∈ Finset.Icc 1 Q, (2 * scsMainAP x q h - scsMainAP ((q * Q : ℕ) : ℝ) q h))| ≤
        C_mu * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
  obtain ⟨C_ap, hCap_pos, hCap⟩ := scsMainAP_asymp
  obtain ⟨C_ew, hCew_pos, hCew⟩ := scsApErrWeight_le (δ := δ) hδ
  obtain ⟨C_B, hCB_pos, hCB⟩ := summable_and_tsum_t3Norm_scsBhT3 (δ := δ) hδ
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := δ) hδ
  have hlog3_bd : ∃ C_log : ℝ, 0 < C_log ∧ ∀ x : ℝ, 2 ≤ x → (1 + Real.log x) ^ 3 ≤ C_log * x ^ δ := by
    refine ⟨(1 + 3 / δ) ^ 3, by positivity, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith
    have h1 : 1 + Real.log x ≤ (1 + 3 / δ) * x ^ (δ / 3) := by
      have hlg := Real.log_le_sub_one_of_pos (show 0 < x ^ (δ / 3) by positivity)
      rw [Real.log_rpow hx_pos] at hlg
      have hge1 : (1 : ℝ) ≤ x ^ (δ / 3) := Real.one_le_rpow (by linarith) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hlg (show 0 ≤ 3 / δ by positivity)
      have hcan : (3 / δ) * (δ / 3 * Real.log x) = Real.log x := by field_simp [hδ.ne']
      have hpos : 0 < 3 / δ := by positivity
      nlinarith
    calc (1 + Real.log x) ^ 3 ≤ ((1 + 3 / δ) * x ^ (δ / 3)) ^ 3 :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]) h1 3
      _ = (1 + 3 / δ) ^ 3 * (x ^ (δ / 3)) ^ 3 := mul_pow _ _ 3
      _ = (1 + 3 / δ) ^ 3 * x ^ δ := by
          rw [← Real.rpow_natCast (x ^ (δ / 3)) 3, ← Real.rpow_mul hx_pos.le]; congr 2; push_cast; ring
  obtain ⟨C_log, hClog_pos, hClog⟩ := hlog3_bd
  refine ⟨10 ^ 7 * C_log ^ 2 * (C_ap * C_ew * C_d + C_B + 1), by positivity, fun x h U hx18 hh hhx hU_lo hU_hi => ?_⟩
  intro Q
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hLx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hsqrt_ge : (512 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 512)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsqrt_pos : 0 < Real.sqrt x := by linarith
  have hQ1 : 1 ≤ Q := Nat.le_floor (by norm_num; linarith)
  have hQ_le : (Q : ℝ) ≤ Real.sqrt x := Nat.floor_le hsqrt_pos.le
  have hQ_gt : Real.sqrt x - 1 < (Q : ℝ) := by linarith [Nat.lt_floor_add_one (Real.sqrt x)]
  have hU1 : 1 ≤ U := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (U : ℝ))
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU1
  have hU_le : (U : ℝ) ≤ Real.sqrt x := (by exact_mod_cast hU_hi : (U : ℝ) ≤ (Q : ℝ)).trans hQ_le
  set V : ℕ := ⌊x / (U : ℝ)⌋₊
  have hV_ge_Q : Q ≤ V := Nat.floor_mono (by
    rw [le_div_iff₀ hU_pos]
    calc Real.sqrt x * (U : ℝ) ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hU_le hsqrt_pos.le
      _ = x := Real.mul_self_sqrt hx_pos.le)
  have hV1 : 1 ≤ V := hQ1.trans hV_ge_Q
  have hV_le : (V : ℝ) ≤ 4 * Real.sqrt x := by
    calc (V : ℝ) ≤ x / (U : ℝ) := Nat.floor_le (by positivity)
      _ ≤ x / (Real.sqrt x / 4) := div_le_div_of_nonneg_left hx_pos.le (by positivity) hU_lo
      _ = 4 * Real.sqrt x := by
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
          field_simp [hsqrt_pos.ne']; linarith
  have hUV_hi : (U : ℝ) * (V : ℝ) ≤ x := by
    have h1 : (V : ℝ) ≤ x / (U : ℝ) := Nat.floor_le (by positivity)
    linarith [(le_div_iff₀ hU_pos).mp h1]
  have hUV_lo : x - 2 * Real.sqrt x ≤ (U : ℝ) * (V : ℝ) := by
    have h1 : x / (U : ℝ) - 1 < (V : ℝ) := by linarith [Nat.lt_floor_add_one (x / (U : ℝ))]
    have h2 : x - (U : ℝ) < (U : ℝ) * (V : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 hU_pos
      rwa [mul_sub, mul_div_cancel₀ _ hU_pos.ne', mul_one] at this
    linarith
  have hQQ_hi : (Q : ℝ) * (Q : ℝ) ≤ x := by
    calc (Q : ℝ) * (Q : ℝ) ≤ Real.sqrt x * Real.sqrt x := mul_le_mul hQ_le hQ_le (Nat.cast_nonneg _) hsqrt_pos.le
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hQQ_lo : x - 2 * Real.sqrt x ≤ (Q : ℝ) * (Q : ℝ) := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    nlinarith [hQ_gt, hQ_le]
  have hlog3_x : (1 + Real.log x) ^ 3 ≤ C_log * x ^ δ := hClog x hx2
  have hlog2_x : (1 + Real.log x) ^ 2 ≤ C_log * x ^ δ := by
    calc (1 + Real.log x) ^ 2 ≤ (1 + Real.log x) ^ 3 := by nlinarith
      _ ≤ C_log * x ^ δ := hlog3_x
  have hlog1_x : 1 + Real.log x ≤ C_log * x ^ δ := by
    have hsq1 : (1 : ℝ) ≤ (1 + Real.log x) ^ 2 := by nlinarith
    calc 1 + Real.log x ≤ (1 + Real.log x) ^ 3 := by nlinarith
      _ ≤ C_log * x ^ δ := hlog3_x
  have hh_rpow : (h : ℝ) ^ δ ≤ x ^ δ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (hhx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))) hδ.le
  -- Step 1: Replace EVERY `scsMainAP Y q h` (`Y ≤ x`, `q ≤ V`) by its polynomial `P_ap Y q`!
  let P_ap (Y : ℝ) (q : ℕ) : ℝ := Y * (scsApA2 q h * (Real.log Y) ^ 2 + scsApA1 q h * Real.log Y + scsApA0 q h)
  have hsum_ap_err : ∀ (N : ℕ) (Yf : ℕ → ℝ), N ≤ V → (∀ q ∈ Finset.Icc 1 N, 1 ≤ Yf q ∧ Yf q ≤ x) →
      |(∑ q ∈ Finset.Icc 1 N, scsMainAP (Yf q) q h) - (∑ q ∈ Finset.Icc 1 N, P_ap (Yf q) q)| ≤
        8 * C_ap * C_ew * C_d * C_log ^ 2 * x ^ ((2 : ℝ) / 3 + 4 * δ) := fun N Yf hNV hY => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ q ∈ Finset.Icc 1 N,
        |scsMainAP (Yf q) q h - P_ap (Yf q) q| ≤
          C_ap * C_ew * x ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * x ^ δ *
            (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ)) := fun q hq => by
      have hq1 := (Finset.mem_Icc.mp hq).1
      have hq_le_x : (q : ℝ) ≤ x := by
        have h1 : (q : ℝ) ≤ 4 * Real.sqrt x := (by exact_mod_cast (Finset.mem_Icc.mp hq).2.trans hNV : (q : ℝ) ≤ (V : ℝ)).trans hV_le
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        nlinarith
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have h1 := hCap (Yf q) q h (hY q hq).1 hq1 hh
      have h2 := hCew q h hq1 hh
      have hY_pow : (Yf q) ^ ((2 : ℝ) / 3) ≤ x ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by linarith [(hY q hq).1]) (hY q hq).2 (by norm_num)
      have hY_log : (1 + Real.log (Yf q)) ^ 2 ≤ (1 + Real.log x) ^ 2 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg (hY q hq).1]) (by linarith [Real.log_le_log (by linarith [(hY q hq).1]) (hY q hq).2]) 2
      have hqδ : (q : ℝ) ^ (δ - 1) ≤ x ^ δ / (q : ℝ) := by
        rw [Real.rpow_sub hq_pos, Real.rpow_one]
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hq_pos.le hq_le_x hδ.le) hq_pos.le
      calc |scsMainAP (Yf q) q h - P_ap (Yf q) q|
          ≤ C_ap * (Yf q) ^ ((2 : ℝ) / 3) * (1 + Real.log (Yf q)) ^ 2 * (C_ew * ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (q : ℝ) ^ (δ - 1)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hCap_pos.le (Real.rpow_nonneg (by linarith [(hY q hq).1]) _)) (sq_nonneg _)))
        _ ≤ C_ap * x ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * (C_ew * ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (x ^ δ / (q : ℝ))) := by gcongr
        _ = _ := by ring
    have hsum_q : (∑ q ∈ Finset.Icc 1 N, (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ))) ≤
        2 * C_d * x ^ δ * (1 + Real.log x) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (t := h.divisors)
        (g := fun q => Nat.gcd h q)
        (fun q _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left h q, by omega⟩)
        (f := fun q => (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ)))
      rw [← hfib]
      have hsub_g : ∀ g ∈ h.divisors,
          (∑ q ∈ (Finset.Icc 1 N).filter (fun q => Nat.gcd h q = g), (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ))) ≤
            (1 + Real.log x) := fun g hg => by
        have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
        have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
        have hrew : (∑ q ∈ (Finset.Icc 1 N).filter (fun q => Nat.gcd h q = g), (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ))) ≤
            ((g : ℝ) ^ ((1 : ℝ) / 3) / (g : ℝ)) * ∑ m ∈ Finset.Icc 1 (N / g), (1 : ℝ) / (m : ℝ) := by
          have h1 : (∑ q ∈ (Finset.Icc 1 N).filter (fun q => Nat.gcd h q = g), (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ))) =
              ∑ q ∈ (Finset.Icc 1 N).filter (fun q => Nat.gcd h q = g), ((g : ℝ) ^ ((1 : ℝ) / 3) / (g : ℝ)) * (1 / ((q / g : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hgcd := (Finset.mem_filter.mp hq).2
            have hgq : g ∣ q := hgcd ▸ Nat.gcd_dvd_right h q
            have hq_eq : (q : ℝ) = (g : ℝ) * ((q / g : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hgq).symm
            rw [hgcd, hq_eq]; ring
          rw [h1, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hmaps : ∀ q ∈ (Finset.Icc 1 N).filter (fun q => Nat.gcd h q = g), q / g ∈ Finset.Icc 1 (N / g) := fun q hq => by
            have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
            have hgq : g ∣ q := (Finset.mem_filter.mp hq).2 ▸ Nat.gcd_dvd_right h q
            exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hqI.1 hgq) hg1, Nat.div_le_div_right hqI.2⟩
          have hinj : Set.InjOn (fun q : ℕ => q / g) ((Finset.Icc 1 N).filter (fun q => Nat.gcd h q = g)) := fun q₁ hq₁ q₂ hq₂ heq => by
            have h1 : g ∣ q₁ := (Finset.mem_filter.mp hq₁).2 ▸ Nat.gcd_dvd_right h q₁
            have h2 : g ∣ q₂ := (Finset.mem_filter.mp hq₂).2 ▸ Nat.gcd_dvd_right h q₂
            dsimp only at heq
            rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
          have himg : (∑ q ∈ (Finset.Icc 1 N).filter (fun q => Nat.gcd h q = g), (1 : ℝ) / ((q / g : ℕ) : ℝ)) =
              ∑ m ∈ ((Finset.Icc 1 N).filter (fun q => Nat.gcd h q = g)).image (fun q => q / g), (1 : ℝ) / (m : ℝ) :=
            (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) (g := fun q : ℕ => q / g) hinj).symm
          rw [himg]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
        have hgr : (g : ℝ) ^ ((1 : ℝ) / 3) / (g : ℝ) ≤ 1 := by
          rw [div_le_one hg_pos]
          calc (g : ℝ) ^ ((1 : ℝ) / 3) ≤ (g : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hg1) (by norm_num)
            _ = (g : ℝ) := Real.rpow_one _
        have hharm_m : (∑ m ∈ Finset.Icc 1 (N / g), (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log x := by
          rcases eq_or_ne (N / g) 0 with h0 | hne
          · rw [h0]; simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]; linarith
          · have h1 := Nat.pos_of_ne_zero hne
            have hbound : (∑ m ∈ Finset.Icc 1 (N / g), (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log ((N / g : ℕ) : ℝ) := by
              have hdiff := (harmonic_sub_log_diff_bounds le_rfl h1).1
              simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one, sub_zero] at hdiff
              linarith
            have hle_x : ((N / g : ℕ) : ℝ) ≤ x := by
              have h1' : (N / g : ℕ) ≤ V := (Nat.div_le_self N g).trans hNV
              have h2' : ((N / g : ℕ) : ℝ) ≤ 4 * Real.sqrt x := (by exact_mod_cast h1' : ((N / g : ℕ) : ℝ) ≤ (V : ℝ)).trans hV_le
              have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
              nlinarith
            exact hbound.trans (by linarith [Real.log_le_log (by exact_mod_cast h1 : (0 : ℝ) < ((N / g : ℕ) : ℝ)) hle_x])
        exact hrew.trans ((mul_le_mul hgr hharm_m (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one).trans_eq (one_mul _))
      calc _ ≤ ∑ _g ∈ h.divisors, (1 + Real.log x) := Finset.sum_le_sum hsub_g
        _ = (h.divisors.card : ℝ) * (1 + Real.log x) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_d * (h : ℝ) ^ δ) * (1 + Real.log x) := mul_le_mul_of_nonneg_right (hCd h hh) (by linarith)
        _ ≤ (C_d * x ^ δ) * (1 + Real.log x) := by gcongr
        _ ≤ 2 * C_d * x ^ δ * (1 + Real.log x) := by nlinarith [show 0 ≤ C_d * x ^ δ * (1 + Real.log x) by positivity]
    calc _ ≤ (C_ap * C_ew * x ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * x ^ δ) *
              ∑ q ∈ Finset.Icc 1 N, (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ (C_ap * C_ew * x ^ ((2 : ℝ) / 3) * (C_log * x ^ δ) * x ^ δ) * (2 * C_d * x ^ δ * (C_log * x ^ δ)) := by
            refine mul_le_mul (by gcongr) (hsum_q.trans (by gcongr)) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 2 * C_ap * C_ew * C_d * C_log ^ 2 * (x ^ ((2 : ℝ) / 3) * x ^ δ * x ^ δ * x ^ δ * x ^ δ) := by ring
      _ = 2 * C_ap * C_ew * C_d * C_log ^ 2 * x ^ ((2 : ℝ) / 3 + 4 * δ) := by
            congr 1; rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            congr 1; ring
      _ ≤ 8 * C_ap * C_ew * C_d * C_log ^ 2 * x ^ ((2 : ℝ) / 3 + 4 * δ) := by
            nlinarith [show 0 ≤ C_ap * C_ew * C_d * C_log ^ 2 * x ^ ((2 : ℝ) / 3 + 4 * δ) by positivity]
  -- Step 2: Bound the polynomial difference `M_poly(U) - M_poly(Q)` by splitting into the 3 coefficients `B_2, B_1, B_0`!
  -- Helper: bound `∑_{r ≤ V} |B r| ≤ 100 * C_B * (4 √x)^(1/2 + δ) * x^δ ≤ 400 * C_B * x^(1/4 + 2δ)`
  -- AND tail `∑_{√x/8 < r ≤ V} |B r| / r ≤ 800 * C_B * x^(-1/4 + 2δ)`!
  have hB_bounds : ∀ (B : ℕ → ℝ), (∀ r, |B r| ≤ 100 * t3Norm (scsBhT3 h r)) →
      (∑ r ∈ Finset.Icc 1 V, |B r|) ≤ 400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ) ∧
      (∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => ¬ (r : ℝ) ≤ Real.sqrt x / 8), |B r| / (r : ℝ)) ≤
        1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ) := fun B hB => by
    have hsum_tsum : (∑ r ∈ Finset.Icc 1 V, t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ)) ≤ C_B * x ^ δ := by
      have h0 : (∑ r ∈ Finset.Icc 1 V, t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ)) ≤
          ∑ r ∈ Finset.Icc 1 V, t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((5 : ℝ) / 12) :=
        Finset.sum_le_sum fun r hr => div_le_div_of_nonneg_left (t3Norm_nonneg _)
          (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < r from (Finset.mem_Icc.mp hr).1)) _)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Finset.mem_Icc.mp hr).1) (by linarith))
      have h1 := (hCB h hh).1.sum_le_tsum (Finset.Icc 1 V) (fun n _ => div_nonneg (t3Norm_nonneg _) (by positivity))
      exact h0.trans (h1.trans ((hCB h hh).2.trans (mul_le_mul_of_nonneg_left hh_rpow hCB_pos.le)))
    constructor
    · calc (∑ r ∈ Finset.Icc 1 V, |B r|)
          ≤ ∑ r ∈ Finset.Icc 1 V, (100 * (4 * Real.sqrt x) ^ ((1 : ℝ) / 2 + δ)) * (t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
            have hr_le : (r : ℝ) ≤ 4 * Real.sqrt x := (by exact_mod_cast (Finset.mem_Icc.mp hr).2 : (r : ℝ) ≤ (V : ℝ)).trans hV_le
            have hpow : (r : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ (4 * Real.sqrt x) ^ ((1 : ℝ) / 2 + δ) :=
              Real.rpow_le_rpow hr_pos.le hr_le (by positivity)
            have hcan : (r : ℝ) ^ ((1 : ℝ) / 2 + δ) * (t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ)) = t3Norm (scsBhT3 h r) := by
              field_simp [(Real.rpow_pos_of_pos hr_pos _).ne']
            have ht_nn : 0 ≤ t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ) := div_nonneg (t3Norm_nonneg _) (by positivity)
            calc |B r| ≤ 100 * t3Norm (scsBhT3 h r) := hB r
              _ = 100 * ((r : ℝ) ^ ((1 : ℝ) / 2 + δ) * (t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ))) := by rw [hcan]
              _ ≤ 100 * ((4 * Real.sqrt x) ^ ((1 : ℝ) / 2 + δ) * (t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow ht_nn) (by norm_num)
              _ = _ := by ring
        _ = 100 * (4 * Real.sqrt x) ^ ((1 : ℝ) / 2 + δ) * ∑ r ∈ Finset.Icc 1 V, t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
            rw [← Finset.mul_sum]
        _ ≤ 100 * (4 * x ^ ((1 : ℝ) / 4 + δ)) * (C_B * x ^ δ) := by
            have h4 : (4 * Real.sqrt x) ^ ((1 : ℝ) / 2 + δ) ≤ 4 * x ^ ((1 : ℝ) / 4 + δ) := by
              rw [Real.mul_rpow (by norm_num) hsqrt_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
              have h4p : (4 : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ 4 := by
                calc (4 : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                  _ = 4 := Real.rpow_one 4
              have hxp : x ^ ((1 : ℝ) / 2 * ((1 : ℝ) / 2 + δ)) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
              exact mul_le_mul h4p hxp (by positivity) (by norm_num)
            exact mul_le_mul (by gcongr) hsum_tsum (Finset.sum_nonneg fun _ _ => div_nonneg (t3Norm_nonneg _) (by positivity)) (by positivity)
        _ = 400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ) := by
            rw [show 100 * (4 * x ^ ((1 : ℝ) / 4 + δ)) * (C_B * x ^ δ) = 400 * C_B * (x ^ ((1 : ℝ) / 4 + δ) * x ^ δ) by ring,
              ← Real.rpow_add hx_pos]; congr 2; ring
    · calc (∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => ¬ (r : ℝ) ≤ Real.sqrt x / 8), |B r| / (r : ℝ))
          ≤ ∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => ¬ (r : ℝ) ≤ Real.sqrt x / 8),
              (100 * (Real.sqrt x / 8) ^ (δ - (1 : ℝ) / 2)) * (t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr_gt : Real.sqrt x / 8 < (r : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hr).2
            have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
            have hexp : (r : ℝ) ^ (δ - (1 : ℝ) / 2) ≤ (Real.sqrt x / 8) ^ (δ - (1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hr_gt.le (by linarith)
            have hcan : (r : ℝ) ^ (δ - (1 : ℝ) / 2) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ) = 1 / (r : ℝ) := by
              rw [← Real.rpow_sub hr_pos, show δ - (1 : ℝ) / 2 - ((1 : ℝ) / 2 + δ) = -1 by ring, Real.rpow_neg_one, one_div]
            have ht_nn : 0 ≤ t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ) := div_nonneg (t3Norm_nonneg _) (by positivity)
            calc |B r| / (r : ℝ) ≤ 100 * t3Norm (scsBhT3 h r) * (1 / (r : ℝ)) := by
                  rw [mul_one_div]; exact div_le_div_of_nonneg_right (hB r) hr_pos.le
              _ = 100 * (r : ℝ) ^ (δ - (1 : ℝ) / 2) * (t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by
                  rw [← hcan]; ring
              _ ≤ 100 * (Real.sqrt x / 8) ^ (δ - (1 : ℝ) / 2) * (t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) ht_nn
        _ ≤ (100 * (Real.sqrt x / 8) ^ (δ - (1 : ℝ) / 2)) * ∑ r ∈ Finset.Icc 1 V, t3Norm (scsBhT3 h r) / (r : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => div_nonneg (t3Norm_nonneg _) (by positivity)) (by positivity)
        _ ≤ (100 * (16 * x ^ (-(1 : ℝ) / 4 + δ))) * (C_B * x ^ δ) := by
            have h8 : (Real.sqrt x / 8) ^ (δ - (1 : ℝ) / 2) ≤ 16 * x ^ (-(1 : ℝ) / 4 + δ) := by
              rw [Real.div_rpow hsqrt_pos.le (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
              have hinv : (8 : ℝ) ^ (δ - (1 : ℝ) / 2) ≥ 1 / 16 := by
                have h1 : (8 : ℝ) ^ (-(1 : ℝ)) ≤ (8 : ℝ) ^ (δ - (1 : ℝ) / 2) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                rw [Real.rpow_neg_one] at h1; linarith
              have hxp : x ^ ((1 : ℝ) / 2 * (δ - (1 : ℝ) / 2)) ≤ x ^ (-(1 : ℝ) / 4 + δ) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
              calc x ^ ((1 : ℝ) / 2 * (δ - (1 : ℝ) / 2)) / (8 : ℝ) ^ (δ - (1 : ℝ) / 2)
                  ≤ x ^ (-(1 : ℝ) / 4 + δ) / (1 / 16) := div_le_div₀ (by positivity) hxp (by norm_num) hinv
                _ = 16 * x ^ (-(1 : ℝ) / 4 + δ) := by ring
            exact mul_le_mul (by gcongr) hsum_tsum (Finset.sum_nonneg fun _ _ => div_nonneg (t3Norm_nonneg _) (by positivity)) (by positivity)
        _ = 1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ) := by
            rw [show 100 * (16 * x ^ (-(1 : ℝ) / 4 + δ)) * (C_B * x ^ δ) = 1600 * C_B * (x ^ (-(1 : ℝ) / 4 + δ) * x ^ δ) by ring,
              ← Real.rpow_add hx_pos]; congr 2; ring
  -- Helper: for ANY `(A, B)` with `q * A q = ∑_{r ∣ q} B r` and `|B r| ≤ 100 * t3Norm (scsBhT3 h r)`,
  -- bound BOTH the harmonic difference `|(∑_{q ≤ U} + ∑_{d ≤ V} - 2 ∑_{q ≤ Q}) A q|` AND the `P_ap (d*W)` difference!
  have hharm_diff : ∀ (A B : ℕ → ℝ), (∀ q : ℕ, 1 ≤ q → (q : ℝ) * A q = ∑ r ∈ q.divisors, B r) →
      (∀ r : ℕ, |B r| ≤ 100 * t3Norm (scsBhT3 h r)) →
      |(∑ q ∈ Finset.Icc 1 U, A q) + (∑ d ∈ Finset.Icc 1 V, A d) - 2 * (∑ q ∈ Finset.Icc 1 Q, A q)| ≤
        10 ^ 5 * C_B * C_log * x ^ (-(1 : ℝ) / 4 + 3 * δ) := fun A B hAB hB => by
    have hU_eq := (sum_div_coeff_reindexing (N := U) hAB (W := 1) zero_lt_one 0).1
    have hV_eq := (sum_div_coeff_reindexing (N := V) hAB (W := 1) zero_lt_one 0).1
    have hQ_eq := (sum_div_coeff_reindexing (N := Q) hAB (W := 1) zero_lt_one 0).1
    let H (K : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ)
    -- Extend `U` and `Q` sums to `Icc 1 V` (for `r > N`, `N / r = 0`, so `H (N / r) = 0`!):
    have hext : ∀ N : ℕ, N ≤ V →
        (∑ r ∈ Finset.Icc 1 N, (B r / (r : ℝ)) * H (N / r)) = ∑ r ∈ Finset.Icc 1 V, (B r / (r : ℝ)) * H (N / r) := fun N hNV => by
      refine Finset.sum_subset (fun r hr => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans hNV⟩) fun r hr hnot => ?_
      have hgt : N < r := by have := Finset.mem_Icc.mp hr; by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this.1, not_lt.mp hle⟩)
      have h0 : N / r = 0 := Nat.div_eq_of_lt hgt
      dsimp only [H]; rw [h0]; simp
    rw [hU_eq, hV_eq, hQ_eq, hext U (hU_hi.trans hV_ge_Q), hext Q hV_ge_Q, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hrew : (∑ r ∈ Finset.Icc 1 V, ((B r / (r : ℝ)) * H (U / r) + (B r / (r : ℝ)) * H (V / r) - 2 * ((B r / (r : ℝ)) * H (Q / r)))) =
        ∑ r ∈ Finset.Icc 1 V, (B r / (r : ℝ)) * (H (U / r) + H (V / r) - 2 * H (Q / r)) :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [hrew, ← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 V) (p := fun r : ℕ => (r : ℝ) ≤ Real.sqrt x / 8)]
    refine (abs_add_le _ _).trans ?_
    -- Small `r ≤ √x / 8`: `|H(U/r) + H(V/r) - 2 H(Q/r)| ≤ 72 * r / √x`!
    have hsm : |∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => (r : ℝ) ≤ Real.sqrt x / 8), (B r / (r : ℝ)) * (H (U / r) + H (V / r) - 2 * H (Q / r))| ≤
        72 * (400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ)) / Real.sqrt x := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => (r : ℝ) ≤ Real.sqrt x / 8),
          |(B r / (r : ℝ)) * (H (U / r) + H (V / r) - 2 * H (Q / r))| ≤ (72 / Real.sqrt x) * |B r| := fun r hr => by
        have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        have hr_le : (r : ℝ) ≤ Real.sqrt x / 8 := (Finset.mem_filter.mp hr).2
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hmU : 2 ≤ U / r := (Nat.le_div_iff_mul_le hr1).mpr (by exact_mod_cast (by linarith : (2 : ℝ) * (r : ℝ) ≤ (U : ℝ)))
        have hmU_Q : U / r ≤ Q / r := Nat.div_le_div_right hU_hi
        have hmQ_V : Q / r ≤ V / r := Nat.div_le_div_right hV_ge_Q
        have hd1 := harmonic_sub_log_diff_bounds (by omega : 1 ≤ U / r) hmU_Q
        have hd2 := harmonic_sub_log_diff_bounds (by omega : 1 ≤ Q / r) hmQ_V
        have hH_log : |(H (U / r) + H (V / r) - 2 * H (Q / r)) -
            (Real.log ((U / r : ℕ) : ℝ) + Real.log ((V / r : ℕ) : ℝ) - 2 * Real.log ((Q / r : ℕ) : ℝ))| ≤
            2 / ((U / r : ℕ) : ℝ) := by
          have h1 : (H (U / r) + H (V / r) - 2 * H (Q / r)) -
              (Real.log ((U / r : ℕ) : ℝ) + Real.log ((V / r : ℕ) : ℝ) - 2 * Real.log ((Q / r : ℕ) : ℝ)) =
              ((H (U / r) - Real.log ((U / r : ℕ) : ℝ)) - (H (Q / r) - Real.log ((Q / r : ℕ) : ℝ))) -
              ((H (Q / r) - Real.log ((Q / r : ℕ) : ℝ)) - (H (V / r) - Real.log ((V / r : ℕ) : ℝ))) := by ring
          rw [h1]
          have hinv_le : 1 / ((Q / r : ℕ) : ℝ) ≤ 1 / ((U / r : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < U / r)) (by exact_mod_cast hmU_Q)
          have hd1' : 0 ≤ (H (U / r) - Real.log ((U / r : ℕ) : ℝ)) - (H (Q / r) - Real.log ((Q / r : ℕ) : ℝ)) ∧
              (H (U / r) - Real.log ((U / r : ℕ) : ℝ)) - (H (Q / r) - Real.log ((Q / r : ℕ) : ℝ)) ≤ 1 / ((U / r : ℕ) : ℝ) := hd1
          have hd2' : 0 ≤ (H (Q / r) - Real.log ((Q / r : ℕ) : ℝ)) - (H (V / r) - Real.log ((V / r : ℕ) : ℝ)) ∧
              (H (Q / r) - Real.log ((Q / r : ℕ) : ℝ)) - (H (V / r) - Real.log ((V / r : ℕ) : ℝ)) ≤ 1 / ((Q / r : ℕ) : ℝ) := hd2
          have h2div : 2 / ((U / r : ℕ) : ℝ) = 2 * (1 / ((U / r : ℕ) : ℝ)) := by ring
          rw [abs_le]; constructor <;> linarith only [hd1'.1, hd1'.2, hd2'.1, hd2'.2, hinv_le, h2div]
        have hU_r_ge : Real.sqrt x / (8 * (r : ℝ)) ≤ ((U / r : ℕ) : ℝ) := by
          have h1 : (U : ℝ) < (r : ℝ) * ((U / r : ℕ) : ℝ) + (r : ℝ) := by
            exact_mod_cast (show U < r * (U / r) + r by have := Nat.lt_div_mul_add (a := U) hr1; linarith)
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have h2U : 2 / ((U / r : ℕ) : ℝ) ≤ 16 * (r : ℝ) / Real.sqrt x := by
          rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < U / r)) hsqrt_pos]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (r : ℝ))).mp hU_r_ge
          linarith
        -- Log ratio: compare `r^2 * (U/r) * (V/r)` and `r^2 * (Q/r)^2` to `x`!
        have hrat_bd : |Real.log ((U / r : ℕ) : ℝ) + Real.log ((V / r : ℕ) : ℝ) - 2 * Real.log ((Q / r : ℕ) : ℝ)| ≤
            56 * (r : ℝ) / Real.sqrt x := by
          have h1 : Real.log ((U / r : ℕ) : ℝ) + Real.log ((V / r : ℕ) : ℝ) - 2 * Real.log ((Q / r : ℕ) : ℝ) =
              (Real.log x - Real.log (((r : ℝ) * ((Q / r : ℕ) : ℝ)) * ((r : ℝ) * ((Q / r : ℕ) : ℝ)))) -
              (Real.log x - Real.log (((r : ℝ) * ((U / r : ℕ) : ℝ)) * ((r : ℝ) * ((V / r : ℕ) : ℝ)))) := by
            have hu_p : (0 : ℝ) < ((U / r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < U / r)
            have hv_p : (0 : ℝ) < ((V / r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < V / r)
            have hq_p : (0 : ℝ) < ((Q / r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Q / r)
            have hL1 : Real.log (((r : ℝ) * ((Q / r : ℕ) : ℝ)) * ((r : ℝ) * ((Q / r : ℕ) : ℝ))) =
                2 * Real.log (r : ℝ) + 2 * Real.log ((Q / r : ℕ) : ℝ) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hr_pos.ne' hq_p.ne']; ring
            have hL2 : Real.log (((r : ℝ) * ((U / r : ℕ) : ℝ)) * ((r : ℝ) * ((V / r : ℕ) : ℝ))) =
                2 * Real.log (r : ℝ) + Real.log ((U / r : ℕ) : ℝ) + Real.log ((V / r : ℕ) : ℝ) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hr_pos.ne' hu_p.ne',
                Real.log_mul hr_pos.ne' hv_p.ne']; ring
            rw [hL1, hL2]; ring
          rw [h1]
          have hlog_close : ∀ (p : ℝ), x - 7 * (r : ℝ) * Real.sqrt x ≤ p → p ≤ x →
              0 ≤ Real.log x - Real.log p ∧ Real.log x - Real.log p ≤ 56 * (r : ℝ) / Real.sqrt x := fun p hlo hhi => by
            have hp_ge : x / 8 ≤ p := by
              have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
              nlinarith
            have hp_pos : 0 < p := by linarith
            refine ⟨sub_nonneg.mpr (Real.log_le_log hp_pos hhi), ?_⟩
            rw [← Real.log_div hx_pos.ne' hp_pos.ne']
            calc Real.log (x / p) ≤ x / p - 1 := Real.log_le_sub_one_of_pos (by positivity)
              _ = (x - p) / p := by field_simp [hp_pos.ne']
              _ ≤ (7 * (r : ℝ) * Real.sqrt x) / (x / 8) := div_le_div₀ (by positivity) (by linarith) (by positivity) hp_ge
              _ = 56 * (r : ℝ) / Real.sqrt x := by
                  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
                  field_simp [hsqrt_pos.ne', hx_pos.ne']; nlinarith
          have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          have hmul_div : ∀ (N : ℕ), (N : ℝ) - (r : ℝ) ≤ (r : ℝ) * ((N / r : ℕ) : ℝ) ∧
              (r : ℝ) * ((N / r : ℕ) : ℝ) ≤ (N : ℝ) := fun N => by
            refine ⟨?_, by exact_mod_cast Nat.mul_div_le N r⟩
            have hlt : N < r * (N / r) + r := by have := Nat.lt_div_mul_add (a := N) hr1; linarith
            have : (N : ℝ) < (r : ℝ) * ((N / r : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hlt
            linarith
          have hV_ge_Q' : (Q : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_ge_Q
          have hUV_p := hlog_close (((r : ℝ) * ((U / r : ℕ) : ℝ)) * ((r : ℝ) * ((V / r : ℕ) : ℝ)))
            (by
              have hU_m := hmul_div U; have hV_m := hmul_div V
              have h1' : ((U : ℝ) - (r : ℝ)) * ((V : ℝ) - (r : ℝ)) ≤
                  ((r : ℝ) * ((U / r : ℕ) : ℝ)) * ((r : ℝ) * ((V / r : ℕ) : ℝ)) :=
                mul_le_mul hU_m.1 hV_m.1 (by linarith) (by positivity)
              nlinarith only [h1', hUV_lo, hU_le, hV_le, hr_ge1, hsqrt_pos, sq_nonneg (r : ℝ)])
            ((mul_le_mul (hmul_div U).2 (hmul_div V).2 (by positivity) (Nat.cast_nonneg U)).trans hUV_hi)
          have hQQ_p := hlog_close (((r : ℝ) * ((Q / r : ℕ) : ℝ)) * ((r : ℝ) * ((Q / r : ℕ) : ℝ)))
            (by
              have hQ_m := hmul_div Q
              have h1' : ((Q : ℝ) - (r : ℝ)) * ((Q : ℝ) - (r : ℝ)) ≤
                  ((r : ℝ) * ((Q / r : ℕ) : ℝ)) * ((r : ℝ) * ((Q / r : ℕ) : ℝ)) :=
                mul_le_mul hQ_m.1 hQ_m.1 (by linarith) (by positivity)
              nlinarith only [h1', hQQ_lo, hQ_le, hr_ge1, hsqrt_pos, sq_nonneg (r : ℝ)])
            ((mul_le_mul (hmul_div Q).2 (hmul_div Q).2 (by positivity) (Nat.cast_nonneg Q)).trans hQQ_hi)
          rw [abs_le]; constructor <;> linarith [hUV_p.1, hUV_p.2, hQQ_p.1, hQQ_p.2]
        rw [abs_mul, abs_div, abs_of_pos hr_pos]
        have htot_r : |H (U / r) + H (V / r) - 2 * H (Q / r)| ≤ 72 * (r : ℝ) / Real.sqrt x := by
          have htri := abs_sub_le (H (U / r) + H (V / r) - 2 * H (Q / r))
            (Real.log ((U / r : ℕ) : ℝ) + Real.log ((V / r : ℕ) : ℝ) - 2 * Real.log ((Q / r : ℕ) : ℝ)) 0
          simp only [sub_zero] at htri
          calc |H (U / r) + H (V / r) - 2 * H (Q / r)|
              ≤ 2 / ((U / r : ℕ) : ℝ) + 56 * (r : ℝ) / Real.sqrt x := by linarith [htri, hH_log, hrat_bd]
            _ ≤ 16 * (r : ℝ) / Real.sqrt x + 56 * (r : ℝ) / Real.sqrt x := by linarith [h2U]
            _ = 72 * (r : ℝ) / Real.sqrt x := by ring
        calc (|B r| / (r : ℝ)) * |H (U / r) + H (V / r) - 2 * H (Q / r)|
            ≤ (|B r| / (r : ℝ)) * (72 * (r : ℝ) / Real.sqrt x) := mul_le_mul_of_nonneg_left htot_r (by positivity)
          _ = (72 / Real.sqrt x) * |B r| := by field_simp [hr_pos.ne', hsqrt_pos.ne']
      calc _ ≤ ∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => (r : ℝ) ≤ Real.sqrt x / 8), (72 / Real.sqrt x) * |B r| := Finset.sum_le_sum hpt
        _ = (72 / Real.sqrt x) * ∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => (r : ℝ) ≤ Real.sqrt x / 8), |B r| := (Finset.mul_sum _ _ _).symm
        _ ≤ (72 / Real.sqrt x) * ∑ r ∈ Finset.Icc 1 V, |B r| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _) (by positivity)
        _ ≤ (72 / Real.sqrt x) * (400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ)) :=
            mul_le_mul_of_nonneg_left (hB_bounds B hB).1 (by positivity)
        _ = 72 * (400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ)) / Real.sqrt x := by ring
    -- Large `r > √x / 8`: `|H(U/r) + H(V/r) - 2 H(Q/r)| ≤ 4 * (1 + log x)`!
    have hlrg : |∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => ¬ (r : ℝ) ≤ Real.sqrt x / 8), (B r / (r : ℝ)) * (H (U / r) + H (V / r) - 2 * H (Q / r))| ≤
        4 * (1 + Real.log x) * (1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hH_le : ∀ K : ℕ, K ≤ V → 0 ≤ H K ∧ H K ≤ 1 + Real.log x := fun K hKV => by
        refine ⟨Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
        rcases eq_or_ne K 0 with rfl | hKne
        · dsimp only [H]; simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]; linarith
        · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hKne
          have hdiff := (harmonic_sub_log_diff_bounds le_rfl hK1).1
          simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one, sub_zero] at hdiff
          have hKx : (K : ℝ) ≤ x := by
            have h1 : (K : ℝ) ≤ 4 * Real.sqrt x := (by exact_mod_cast hKV : (K : ℝ) ≤ (V : ℝ)).trans hV_le
            have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
            nlinarith
          have hlg := Real.log_le_log (by exact_mod_cast hK1 : (0 : ℝ) < (K : ℝ)) hKx
          dsimp only [H]; linarith
      have hpt : ∀ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => ¬ (r : ℝ) ≤ Real.sqrt x / 8),
          |(B r / (r : ℝ)) * (H (U / r) + H (V / r) - 2 * H (Q / r))| ≤ (4 * (1 + Real.log x)) * (|B r| / (r : ℝ)) := fun r hr => by
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        have h1 := hH_le (U / r) ((Nat.div_le_self U r).trans (hU_hi.trans hV_ge_Q))
        have h2 := hH_le (V / r) (Nat.div_le_self V r)
        have h3 := hH_le (Q / r) ((Nat.div_le_self Q r).trans hV_ge_Q)
        have habs : |H (U / r) + H (V / r) - 2 * H (Q / r)| ≤ 4 * (1 + Real.log x) := by
          rw [abs_le]; constructor <;> linarith
        rw [abs_mul, abs_div, abs_of_pos hr_pos, mul_comm]
        exact mul_le_mul_of_nonneg_right habs (by positivity)
      calc _ ≤ ∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => ¬ (r : ℝ) ≤ Real.sqrt x / 8), (4 * (1 + Real.log x)) * (|B r| / (r : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = (4 * (1 + Real.log x)) * ∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => ¬ (r : ℝ) ≤ Real.sqrt x / 8), |B r| / (r : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (4 * (1 + Real.log x)) * (1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ)) :=
            mul_le_mul_of_nonneg_left (hB_bounds B hB).2 (by positivity)
    have hsm_le : 72 * (400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ)) / Real.sqrt x ≤ 28800 * C_B * C_log * x ^ (-(1 : ℝ) / 4 + 3 * δ) := by
      have hdiv : x ^ ((1 : ℝ) / 4 + 2 * δ) / Real.sqrt x = x ^ (-(1 : ℝ) / 4 + 2 * δ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos]; congr 1; ring
      have h1_le : (1 : ℝ) ≤ C_log * x ^ δ := (show (1 : ℝ) ≤ 1 + Real.log x by linarith).trans hlog1_x
      calc 72 * (400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ)) / Real.sqrt x
          = 28800 * C_B * (x ^ ((1 : ℝ) / 4 + 2 * δ) / Real.sqrt x) := by ring
        _ = 28800 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ) * 1 := by rw [hdiv, mul_one]
        _ ≤ 28800 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ) * (C_log * x ^ δ) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = 28800 * C_B * C_log * (x ^ (-(1 : ℝ) / 4 + 2 * δ) * x ^ δ) := by ring
        _ = 28800 * C_B * C_log * x ^ (-(1 : ℝ) / 4 + 3 * δ) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
    have hlrg_le : 4 * (1 + Real.log x) * (1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ)) ≤
        6400 * C_B * C_log * x ^ (-(1 : ℝ) / 4 + 3 * δ) := by
      calc 4 * (1 + Real.log x) * (1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ))
          ≤ 4 * (C_log * x ^ δ) * (1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ)) := by gcongr
        _ = 6400 * C_B * C_log * (x ^ δ * x ^ (-(1 : ℝ) / 4 + 2 * δ)) := by ring
        _ = 6400 * C_B * C_log * x ^ (-(1 : ℝ) / 4 + 3 * δ) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
    have hpos_rhs : 0 ≤ C_B * C_log * x ^ (-(1 : ℝ) / 4 + 3 * δ) := by positivity
    linarith [hsm, hlrg, hsm_le, hlrg_le]
  -- Helper: difference of `(d * W) * A d * (log (d * W))^k` between `(U, V)` and `(Q, Q)` for `k ∈ {0, 1, 2}`!
  have hpoly_W_diff : ∀ (A B : ℕ → ℝ) (k : ℕ), k ≤ 2 →
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) * A q = ∑ r ∈ q.divisors, B r) →
      (∀ r : ℕ, |B r| ≤ 100 * t3Norm (scsBhT3 h r)) →
      |(∑ d ∈ Finset.Icc 1 V, ((d * U : ℕ) : ℝ) * A d * (Real.log ((d * U : ℕ) : ℝ)) ^ k) -
       (∑ q ∈ Finset.Icc 1 Q, ((q * Q : ℕ) : ℝ) * A q * (Real.log ((q * Q : ℕ) : ℝ)) ^ k)| ≤
        10 ^ 6 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 3 * δ) := fun A B k hk hAB hB => by
    have hpull_W : ∀ (W N : ℕ), 1 ≤ W →
        (∑ d ∈ Finset.Icc 1 N, ((d * W : ℕ) : ℝ) * A d * (Real.log ((d * W : ℕ) : ℝ)) ^ k) =
        ∑ r ∈ Finset.Icc 1 N, B r * ((W : ℝ) * ∑ m ∈ Finset.Icc 1 (N / r), (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ)) ^ k) := fun W N hW1 => by
      have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW1
      have hrew1 : (∑ d ∈ Finset.Icc 1 N, ((d * W : ℕ) : ℝ) * A d * (Real.log ((d * W : ℕ) : ℝ)) ^ k) =
          (W : ℝ) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ) * A d * (Real.log ((d : ℝ) * (W : ℝ))) ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by push_cast; ring
      rw [hrew1, (sum_div_coeff_reindexing (N := N) hAB hW_pos k).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hpull_W U V hU1, hpull_W Q Q hQ1]
    have hext_Q : (∑ r ∈ Finset.Icc 1 Q, B r * ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)) ^ k)) =
        ∑ r ∈ Finset.Icc 1 V, B r * ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)) ^ k) := by
      refine Finset.sum_subset (fun r hr => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans hV_ge_Q⟩) fun r hr hnot => ?_
      have hgt : Q < r := by have := Finset.mem_Icc.mp hr; by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this.1, not_lt.mp hle⟩)
      rw [Nat.div_eq_of_lt hgt]; simp
    rw [hext_Q, ← Finset.sum_sub_distrib]
    have hfac : (∑ r ∈ Finset.Icc 1 V,
          (B r * ((U : ℝ) * ∑ m ∈ Finset.Icc 1 (V / r), (Real.log ((r : ℝ) * (U : ℝ)) + Real.log (m : ℝ)) ^ k) -
           B r * ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)) ^ k))) =
        ∑ r ∈ Finset.Icc 1 V, B r *
          (((U : ℝ) * ∑ m ∈ Finset.Icc 1 (V / r), (Real.log ((r : ℝ) * (U : ℝ)) + Real.log (m : ℝ)) ^ k) -
           ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)) ^ k)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac, ← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 V) (p := fun r : ℕ => (r : ℝ) ≤ Real.sqrt x / 8)]
    refine (abs_add_le _ _).trans ?_
    -- Small `r ≤ √x / 8`: `scs_poly_W_single_r_bound` cancels `(x / r) * M_k`!
    have hsm : |∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => (r : ℝ) ≤ Real.sqrt x / 8), B r *
          (((U : ℝ) * ∑ m ∈ Finset.Icc 1 (V / r), (Real.log ((r : ℝ) * (U : ℝ)) + Real.log (m : ℝ)) ^ k) -
           ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)) ^ k))| ≤
        512 * Real.sqrt x * (1 + Real.log x) ^ 2 * (400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => (r : ℝ) ≤ Real.sqrt x / 8),
          |B r * (((U : ℝ) * ∑ m ∈ Finset.Icc 1 (V / r), (Real.log ((r : ℝ) * (U : ℝ)) + Real.log (m : ℝ)) ^ k) -
                  ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)) ^ k))| ≤
            (512 * Real.sqrt x * (1 + Real.log x) ^ 2) * |B r| := fun r hr => by
        have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        have hr_le : (r : ℝ) ≤ Real.sqrt x / 8 := (Finset.mem_filter.mp hr).2
        have hbUV := scs_poly_W_single_r_bound hx18 hU1 hU_le hUV_lo hUV_hi hr1 hr_le
        have hbQQ := scs_poly_W_single_r_bound hx18 hQ1 hQ_le hQQ_lo hQQ_hi hr1 hr_le
        have hdiff : |((U : ℝ) * ∑ m ∈ Finset.Icc 1 (V / r), (Real.log ((r : ℝ) * (U : ℝ)) + Real.log (m : ℝ)) ^ k) -
            ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)) ^ k)| ≤
            512 * Real.sqrt x * (1 + Real.log x) ^ 2 := by
          interval_cases k
          · simp only [pow_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
            have htri := abs_sub_le ((U : ℝ) * ((V / r : ℕ) : ℝ)) (x / (r : ℝ)) ((Q : ℝ) * ((Q / r : ℕ) : ℝ))
            rw [abs_sub_comm (x / (r : ℝ)) _] at htri
            have h1 : (1 : ℝ) ≤ (1 + Real.log x) ^ 2 := by nlinarith only [hLx_nn]
            nlinarith only [htri, hbUV.1, hbQQ.1, h1, hsqrt_pos]
          · simp only [pow_one]
            have htri := abs_sub_le
              ((U : ℝ) * ∑ m ∈ Finset.Icc 1 (V / r), (Real.log ((r : ℝ) * (U : ℝ)) + Real.log (m : ℝ)))
              ((x / (r : ℝ)) * (Real.log x - 1))
              ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)))
            rw [abs_sub_comm ((x / (r : ℝ)) * (Real.log x - 1)) _] at htri
            have h1 : 1 + Real.log x ≤ (1 + Real.log x) ^ 2 := by nlinarith only [hLx_nn]
            nlinarith only [htri, hbUV.2.1, hbQQ.2.1, h1, hsqrt_pos]
          · have htri := abs_sub_le
              ((U : ℝ) * ∑ m ∈ Finset.Icc 1 (V / r), (Real.log ((r : ℝ) * (U : ℝ)) + Real.log (m : ℝ)) ^ 2)
              ((x / (r : ℝ)) * ((Real.log x) ^ 2 - 2 * Real.log x + 2))
              ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)) ^ 2)
            rw [abs_sub_comm ((x / (r : ℝ)) * ((Real.log x) ^ 2 - 2 * Real.log x + 2)) _] at htri
            linarith [htri, hbUV.2.2, hbQQ.2.2]
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
      calc _ ≤ ∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => (r : ℝ) ≤ Real.sqrt x / 8), (512 * Real.sqrt x * (1 + Real.log x) ^ 2) * |B r| :=
            Finset.sum_le_sum hpt
        _ = (512 * Real.sqrt x * (1 + Real.log x) ^ 2) * ∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => (r : ℝ) ≤ Real.sqrt x / 8), |B r| :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (512 * Real.sqrt x * (1 + Real.log x) ^ 2) * ∑ r ∈ Finset.Icc 1 V, |B r| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _) (by positivity)
        _ ≤ (512 * Real.sqrt x * (1 + Real.log x) ^ 2) * (400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ)) :=
            mul_le_mul_of_nonneg_left (hB_bounds B hB).1 (by positivity)
    -- Large `r > √x / 8`: each sum is in `[0, (x / r) * (1 + log x)^2]`!
    have hlrg : |∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => ¬ (r : ℝ) ≤ Real.sqrt x / 8), B r *
          (((U : ℝ) * ∑ m ∈ Finset.Icc 1 (V / r), (Real.log ((r : ℝ) * (U : ℝ)) + Real.log (m : ℝ)) ^ k) -
           ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)) ^ k))| ≤
        (2 * x * (1 + Real.log x) ^ 2) * (1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_bd : ∀ (W N r : ℕ), 1 ≤ W → 1 ≤ r → (W : ℝ) * (N : ℝ) ≤ x →
          0 ≤ (W : ℝ) * ∑ m ∈ Finset.Icc 1 (N / r), (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ)) ^ k ∧
          (W : ℝ) * ∑ m ∈ Finset.Icc 1 (N / r), (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ)) ^ k ≤
            (x / (r : ℝ)) * (1 + Real.log x) ^ 2 := fun W N r hW1 hr1 hWN => by
        have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW1
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hnn : ∀ m ∈ Finset.Icc 1 (N / r), 0 ≤ Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ) := fun m hm => by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          have hW1' : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
          linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ (r : ℝ) * (W : ℝ)), Real.log_nonneg hm1]
        have hub : ∀ m ∈ Finset.Icc 1 (N / r), (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ)) ^ k ≤ (1 + Real.log x) ^ 2 := fun m hm => by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          have hrm_le : (r : ℝ) * (m : ℝ) ≤ (N : ℝ) := by
            have h1 : r * m ≤ r * (N / r) := Nat.mul_le_mul_left r (Finset.mem_Icc.mp hm).2
            exact_mod_cast (h1.trans (Nat.mul_div_le N r))
          have hrmW_le : (r : ℝ) * (W : ℝ) * (m : ℝ) ≤ x := by nlinarith
          have hsum_le : Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ) ≤ Real.log x := by
            rw [← Real.log_mul (by positivity) (by positivity)]
            exact Real.log_le_log (by positivity) hrmW_le
          have h0 := hnn m hm
          calc (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ)) ^ k
              ≤ (1 + Real.log x) ^ k := pow_le_pow_left₀ h0 (by linarith) k
            _ ≤ (1 + Real.log x) ^ 2 := pow_le_pow_right₀ (by linarith) hk
        refine ⟨mul_nonneg hW_pos.le (Finset.sum_nonneg fun m hm => pow_nonneg (hnn m hm) k), ?_⟩
        calc (W : ℝ) * ∑ m ∈ Finset.Icc 1 (N / r), (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ)) ^ k
            ≤ (W : ℝ) * (((N / r : ℕ) : ℝ) * (1 + Real.log x) ^ 2) :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hub).trans_eq (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])) hW_pos.le
          _ ≤ (W : ℝ) * (((N : ℝ) / (r : ℝ)) * (1 + Real.log x) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)) hW_pos.le
          _ = (((W : ℝ) * (N : ℝ)) / (r : ℝ)) * (1 + Real.log x) ^ 2 := by ring
          _ ≤ (x / (r : ℝ)) * (1 + Real.log x) ^ 2 := by gcongr
      have hpt : ∀ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => ¬ (r : ℝ) ≤ Real.sqrt x / 8),
          |B r * (((U : ℝ) * ∑ m ∈ Finset.Icc 1 (V / r), (Real.log ((r : ℝ) * (U : ℝ)) + Real.log (m : ℝ)) ^ k) -
                  ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)) ^ k))| ≤
            (2 * x * (1 + Real.log x) ^ 2) * (|B r| / (r : ℝ)) := fun r hr => by
        have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        have h1 := hterm_bd U V r hU1 hr1 hUV_hi
        have h2 := hterm_bd Q Q r hQ1 hr1 hQQ_hi
        have habs : |((U : ℝ) * ∑ m ∈ Finset.Icc 1 (V / r), (Real.log ((r : ℝ) * (U : ℝ)) + Real.log (m : ℝ)) ^ k) -
            ((Q : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / r), (Real.log ((r : ℝ) * (Q : ℝ)) + Real.log (m : ℝ)) ^ k)| ≤
            2 * (x / (r : ℝ)) * (1 + Real.log x) ^ 2 := by
          have h2eq : 2 * (x / (r : ℝ)) * (1 + Real.log x) ^ 2 = 2 * ((x / (r : ℝ)) * (1 + Real.log x) ^ 2) := by ring
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h2eq]
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left habs (abs_nonneg _)).trans_eq (by ring)
      calc _ ≤ ∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => ¬ (r : ℝ) ≤ Real.sqrt x / 8), (2 * x * (1 + Real.log x) ^ 2) * (|B r| / (r : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = (2 * x * (1 + Real.log x) ^ 2) * ∑ r ∈ (Finset.Icc 1 V).filter (fun r : ℕ => ¬ (r : ℝ) ≤ Real.sqrt x / 8), |B r| / (r : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * x * (1 + Real.log x) ^ 2) * (1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ)) :=
            mul_le_mul_of_nonneg_left (hB_bounds B hB).2 (mul_nonneg (by linarith) (sq_nonneg _))
    have hsm_le : 512 * Real.sqrt x * (1 + Real.log x) ^ 2 * (400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ)) ≤
        204800 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 3 * δ) := by
      calc 512 * Real.sqrt x * (1 + Real.log x) ^ 2 * (400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ))
          ≤ 512 * Real.sqrt x * (C_log * x ^ δ) * (400 * C_B * x ^ ((1 : ℝ) / 4 + 2 * δ)) := by gcongr
        _ = 204800 * C_B * C_log * (Real.sqrt x * x ^ δ * x ^ ((1 : ℝ) / 4 + 2 * δ)) := by ring
        _ = 204800 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 3 * δ) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
    have hlrg_le : 2 * x * (1 + Real.log x) ^ 2 * (1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ)) ≤
        3200 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 3 * δ) := by
      calc 2 * x * (1 + Real.log x) ^ 2 * (1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ))
          ≤ 2 * x * (C_log * x ^ δ) * (1600 * C_B * x ^ (-(1 : ℝ) / 4 + 2 * δ)) := by gcongr
        _ = 3200 * C_B * C_log * (x * x ^ δ * x ^ (-(1 : ℝ) / 4 + 2 * δ)) := by ring
        _ = 3200 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 3 * δ) := by
            have hpow : x * x ^ δ * x ^ (-(1 : ℝ) / 4 + 2 * δ) = x ^ ((3 : ℝ) / 4 + 3 * δ) := by
              calc x * x ^ δ * x ^ (-(1 : ℝ) / 4 + 2 * δ)
                  = x ^ (1 : ℝ) * (x ^ δ * x ^ (-(1 : ℝ) / 4 + 2 * δ)) := by rw [Real.rpow_one]; ring
                _ = x ^ (1 : ℝ) * x ^ (δ + (-(1 : ℝ) / 4 + 2 * δ)) := by rw [← Real.rpow_add hx_pos]
                _ = x ^ (1 + (δ + (-(1 : ℝ) / 4 + 2 * δ))) := by rw [← Real.rpow_add hx_pos]
                _ = x ^ ((3 : ℝ) / 4 + 3 * δ) := by congr 1; ring
            rw [hpow]
    have hpos_rhs : 0 ≤ C_B * C_log * x ^ ((3 : ℝ) / 4 + 3 * δ) := by positivity
    linarith [hsm, hlrg, hsm_le, hlrg_le]
  -- Step 3: Assemble ALL pieces!
  have hU_le_V : U ≤ V := hU_hi.trans hV_ge_Q
  have he1 := hsum_ap_err U (fun _ => x) hU_le_V (fun _ _ => ⟨hx1, le_rfl⟩)
  have he2 := hsum_ap_err V (fun _ => x) le_rfl (fun _ _ => ⟨hx1, le_rfl⟩)
  have he3 := hsum_ap_err Q (fun _ => x) hV_ge_Q (fun _ _ => ⟨hx1, le_rfl⟩)
  have he4 := hsum_ap_err V (fun d => ((d * U : ℕ) : ℝ)) le_rfl (fun d hd => by
    have hd1 := (Finset.mem_Icc.mp hd).1; have hdV := (Finset.mem_Icc.mp hd).2
    refine ⟨by exact_mod_cast Nat.mul_pos hd1 hU1, ?_⟩
    push_cast; exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hdV : (d : ℝ) ≤ (V : ℝ)) hU_pos.le).trans (by linarith only [hUV_hi]))
  have he5 := hsum_ap_err Q (fun q => ((q * Q : ℕ) : ℝ)) hV_ge_Q (fun q hq => by
    have hq1 := (Finset.mem_Icc.mp hq).1; have hqQ := (Finset.mem_Icc.mp hq).2
    refine ⟨by exact_mod_cast Nat.mul_pos hq1 hQ1, ?_⟩
    push_cast; exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) (Nat.cast_nonneg Q)).trans hQQ_hi)
  -- Polynomial main-term difference:
  have hP_diff :
      |((∑ q ∈ Finset.Icc 1 U, P_ap x q) + (∑ d ∈ Finset.Icc 1 V, P_ap x d) - 2 * (∑ q ∈ Finset.Icc 1 Q, P_ap x q)) -
       ((∑ d ∈ Finset.Icc 1 V, P_ap ((d * U : ℕ) : ℝ) d) - (∑ q ∈ Finset.Icc 1 Q, P_ap ((q * Q : ℕ) : ℝ) q))| ≤
      4 * 10 ^ 6 * C_B * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
    have h1_eq : (∑ q ∈ Finset.Icc 1 U, P_ap x q) + (∑ d ∈ Finset.Icc 1 V, P_ap x d) - 2 * (∑ q ∈ Finset.Icc 1 Q, P_ap x q) =
        x * (Real.log x) ^ 2 * ((∑ q ∈ Finset.Icc 1 U, scsApA2 q h) + (∑ d ∈ Finset.Icc 1 V, scsApA2 d h) - 2 * (∑ q ∈ Finset.Icc 1 Q, scsApA2 q h)) +
        x * Real.log x * ((∑ q ∈ Finset.Icc 1 U, scsApA1 q h) + (∑ d ∈ Finset.Icc 1 V, scsApA1 d h) - 2 * (∑ q ∈ Finset.Icc 1 Q, scsApA1 q h)) +
        x * ((∑ q ∈ Finset.Icc 1 U, scsApA0 q h) + (∑ d ∈ Finset.Icc 1 V, scsApA0 d h) - 2 * (∑ q ∈ Finset.Icc 1 Q, scsApA0 q h)) := by
      have hsp : ∀ N : ℕ, (∑ q ∈ Finset.Icc 1 N, P_ap x q) =
          x * (Real.log x) ^ 2 * (∑ q ∈ Finset.Icc 1 N, scsApA2 q h) +
          x * Real.log x * (∑ q ∈ Finset.Icc 1 N, scsApA1 q h) +
          x * (∑ q ∈ Finset.Icc 1 N, scsApA0 q h) := fun N => by
        dsimp only [P_ap]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hsp U, hsp V, hsp Q]; ring
    have h2_eq : (∑ d ∈ Finset.Icc 1 V, P_ap ((d * U : ℕ) : ℝ) d) - (∑ q ∈ Finset.Icc 1 Q, P_ap ((q * Q : ℕ) : ℝ) q) =
        ((∑ d ∈ Finset.Icc 1 V, ((d * U : ℕ) : ℝ) * scsApA2 d h * (Real.log ((d * U : ℕ) : ℝ)) ^ 2) -
         (∑ q ∈ Finset.Icc 1 Q, ((q * Q : ℕ) : ℝ) * scsApA2 q h * (Real.log ((q * Q : ℕ) : ℝ)) ^ 2)) +
        ((∑ d ∈ Finset.Icc 1 V, ((d * U : ℕ) : ℝ) * scsApA1 d h * (Real.log ((d * U : ℕ) : ℝ)) ^ 1) -
         (∑ q ∈ Finset.Icc 1 Q, ((q * Q : ℕ) : ℝ) * scsApA1 q h * (Real.log ((q * Q : ℕ) : ℝ)) ^ 1)) +
        ((∑ d ∈ Finset.Icc 1 V, ((d * U : ℕ) : ℝ) * scsApA0 d h * (Real.log ((d * U : ℕ) : ℝ)) ^ 0) -
         (∑ q ∈ Finset.Icc 1 Q, ((q * Q : ℕ) : ℝ) * scsApA0 q h * (Real.log ((q * Q : ℕ) : ℝ)) ^ 0)) := by
      have hsp : ∀ (N W : ℕ), (∑ d ∈ Finset.Icc 1 N, P_ap ((d * W : ℕ) : ℝ) d) =
          (∑ d ∈ Finset.Icc 1 N, ((d * W : ℕ) : ℝ) * scsApA2 d h * (Real.log ((d * W : ℕ) : ℝ)) ^ 2) +
          (∑ d ∈ Finset.Icc 1 N, ((d * W : ℕ) : ℝ) * scsApA1 d h * (Real.log ((d * W : ℕ) : ℝ)) ^ 1) +
          (∑ d ∈ Finset.Icc 1 N, ((d * W : ℕ) : ℝ) * scsApA0 d h * (Real.log ((d * W : ℕ) : ℝ)) ^ 0) := fun N W => by
        dsimp only [P_ap]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [hsp V U, hsp Q Q]; ring
    have ha2 := hharm_diff (fun q => scsApA2 q h) (scsBh2 h) (fun q hq => (mul_scsApA_eq_sum_scsBh hq).1) (fun r => (abs_scsBh_le_t3Norm h r).1)
    have ha1 := hharm_diff (fun q => scsApA1 q h) (scsBh1 h) (fun q hq => (mul_scsApA_eq_sum_scsBh hq).2.1) (fun r => (abs_scsBh_le_t3Norm h r).2.1)
    have ha0 := hharm_diff (fun q => scsApA0 q h) (scsBh0 h) (fun q hq => (mul_scsApA_eq_sum_scsBh hq).2.2) (fun r => (abs_scsBh_le_t3Norm h r).2.2)
    have hp2 := hpoly_W_diff (fun q => scsApA2 q h) (scsBh2 h) 2 le_rfl (fun q hq => (mul_scsApA_eq_sum_scsBh hq).1) (fun r => (abs_scsBh_le_t3Norm h r).1)
    have hp1 := hpoly_W_diff (fun q => scsApA1 q h) (scsBh1 h) 1 (by omega) (fun q hq => (mul_scsApA_eq_sum_scsBh hq).2.1) (fun r => (abs_scsBh_le_t3Norm h r).2.1)
    have hp0 := hpoly_W_diff (fun q => scsApA0 q h) (scsBh0 h) 0 (by omega) (fun q hq => (mul_scsApA_eq_sum_scsBh hq).2.2) (fun r => (abs_scsBh_le_t3Norm h r).2.2)
    have h1_bd : |(∑ q ∈ Finset.Icc 1 U, P_ap x q) + (∑ d ∈ Finset.Icc 1 V, P_ap x d) - 2 * (∑ q ∈ Finset.Icc 1 Q, P_ap x q)| ≤
        3 * 10 ^ 5 * C_B * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
      rw [h1_eq]
      have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c => by linarith [abs_add_le (a + b) c, abs_add_le a b]
      have ht_bd : ∀ (w S : ℝ), 0 ≤ w → w ≤ (1 + Real.log x) ^ 2 → |S| ≤ 10 ^ 5 * C_B * C_log * x ^ (-(1 : ℝ) / 4 + 3 * δ) →
          |x * w * S| ≤ 10 ^ 5 * C_B * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := fun w S hw hwl hS => by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hx_pos.le hw)]
        calc x * w * |S| ≤ x * (C_log * x ^ δ) * (10 ^ 5 * C_B * C_log * x ^ (-(1 : ℝ) / 4 + 3 * δ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hwl.trans hlog2_x) hx_pos.le) hS (abs_nonneg _) (by positivity)
          _ = 10 ^ 5 * C_B * C_log ^ 2 * (x * x ^ δ * x ^ (-(1 : ℝ) / 4 + 3 * δ)) := by ring
          _ = 10 ^ 5 * C_B * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
              have hpow : x * x ^ δ * x ^ (-(1 : ℝ) / 4 + 3 * δ) = x ^ ((3 : ℝ) / 4 + 4 * δ) := by
                calc x * x ^ δ * x ^ (-(1 : ℝ) / 4 + 3 * δ)
                    = x ^ (1 : ℝ) * (x ^ δ * x ^ (-(1 : ℝ) / 4 + 3 * δ)) := by rw [Real.rpow_one]; ring
                  _ = x ^ (1 : ℝ) * x ^ (δ + (-(1 : ℝ) / 4 + 3 * δ)) := by rw [← Real.rpow_add hx_pos]
                  _ = x ^ (1 + (δ + (-(1 : ℝ) / 4 + 3 * δ))) := by rw [← Real.rpow_add hx_pos]
                  _ = x ^ ((3 : ℝ) / 4 + 4 * δ) := by congr 1; ring
              rw [hpow]
      have hb2 := ht_bd ((Real.log x) ^ 2) _ (by positivity) (by nlinarith) ha2
      have hb1 := ht_bd (Real.log x) _ hLx_nn (by nlinarith) ha1
      have hb0 := ht_bd 1 _ zero_le_one (by nlinarith) ha0
      rw [mul_one] at hb0
      refine (htri _ _ _).trans ?_
      linarith [hb2, hb1, hb0]
    have h2_bd : |(∑ d ∈ Finset.Icc 1 V, P_ap ((d * U : ℕ) : ℝ) d) - (∑ q ∈ Finset.Icc 1 Q, P_ap ((q * Q : ℕ) : ℝ) q)| ≤
        3 * 10 ^ 6 * C_B * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
      rw [h2_eq]
      have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c => by linarith [abs_add_le (a + b) c, abs_add_le a b]
      have h1_le : (1 : ℝ) ≤ C_log * x ^ δ := (show (1 : ℝ) ≤ 1 + Real.log x by linarith).trans hlog1_x
      have hsc : 10 ^ 6 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 3 * δ) ≤ 10 ^ 6 * C_B * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
        calc 10 ^ 6 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 3 * δ)
            = 10 ^ 6 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 3 * δ) * 1 := (mul_one _).symm
          _ ≤ 10 ^ 6 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 3 * δ) * (C_log * x ^ δ) :=
              mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = 10 ^ 6 * C_B * C_log ^ 2 * (x ^ ((3 : ℝ) / 4 + 3 * δ) * x ^ δ) := by ring
          _ = 10 ^ 6 * C_B * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
      refine (htri _ _ _).trans ?_
      linarith [hp2, hp1, hp0, hsc]
    have hpos_r : 0 ≤ C_B * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := by positivity
    refine (abs_sub _ _).trans ?_
    linarith [h1_bd, h2_bd, hpos_r]
  -- Final triangle inequality between `scsMainAP` sums and `P_ap` sums:
  have hrew_main :
      ((∑ q ∈ Finset.Icc 1 U, scsMainAP x q h +
        ∑ d ∈ Finset.Icc 1 V, (scsMainAP x d h - scsMainAP ((d * U : ℕ) : ℝ) d h)) -
       (∑ q ∈ Finset.Icc 1 Q, (2 * scsMainAP x q h - scsMainAP ((q * Q : ℕ) : ℝ) q h))) =
      ((∑ q ∈ Finset.Icc 1 U, scsMainAP x q h) - (∑ q ∈ Finset.Icc 1 U, P_ap x q)) +
      ((∑ d ∈ Finset.Icc 1 V, scsMainAP x d h) - (∑ d ∈ Finset.Icc 1 V, P_ap x d)) -
      2 * ((∑ q ∈ Finset.Icc 1 Q, scsMainAP x q h) - (∑ q ∈ Finset.Icc 1 Q, P_ap x q)) -
      ((∑ d ∈ Finset.Icc 1 V, scsMainAP ((d * U : ℕ) : ℝ) d h) - (∑ d ∈ Finset.Icc 1 V, P_ap ((d * U : ℕ) : ℝ) d)) +
      ((∑ q ∈ Finset.Icc 1 Q, scsMainAP ((q * Q : ℕ) : ℝ) q h) - (∑ q ∈ Finset.Icc 1 Q, P_ap ((q * Q : ℕ) : ℝ) q)) +
      (((∑ q ∈ Finset.Icc 1 U, P_ap x q) + (∑ d ∈ Finset.Icc 1 V, P_ap x d) - 2 * (∑ q ∈ Finset.Icc 1 Q, P_ap x q)) -
       ((∑ d ∈ Finset.Icc 1 V, P_ap ((d * U : ℕ) : ℝ) d) - (∑ q ∈ Finset.Icc 1 Q, P_ap ((q * Q : ℕ) : ℝ) q))) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  dsimp only [Q] at hrew_main ⊢
  rw [hrew_main]
  have htri6 : ∀ a b c d e f : ℝ, |a + b - 2 * c - d + e + f| ≤ |a| + |b| + 2 * |c| + |d| + |e| + |f| := fun a b c d e f => by
    have h1 := abs_add_le (a + b - 2 * c - d + e) f
    have h2 := abs_add_le (a + b - 2 * c - d) e
    have h3 := abs_sub (a + b - 2 * c) d
    have h4 := abs_sub (a + b) (2 * c)
    have h5 := abs_add_le a b
    have h6 : |2 * c| = 2 * |c| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hx23_34 : x ^ ((2 : ℝ) / 3 + 4 * δ) ≤ x ^ ((3 : ℝ) / 4 + 4 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have he_all : 6 * (8 * C_ap * C_ew * C_d * C_log ^ 2 * x ^ ((2 : ℝ) / 3 + 4 * δ)) ≤
      48 * C_ap * C_ew * C_d * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
    calc _ = 48 * C_ap * C_ew * C_d * C_log ^ 2 * x ^ ((2 : ℝ) / 3 + 4 * δ) := by ring
      _ ≤ 48 * C_ap * C_ew * C_d * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := by gcongr
  have hpos_x : 0 ≤ C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := by positivity
  have hpos_c : 0 ≤ C_ap * C_ew * C_d := by positivity
  refine (htri6 _ _ _ _ _ _).trans ?_
  have hsum_le : |∑ q ∈ Finset.Icc 1 U, scsMainAP x q h - ∑ q ∈ Finset.Icc 1 U, P_ap x q| +
      |∑ d ∈ Finset.Icc 1 V, scsMainAP x d h - ∑ d ∈ Finset.Icc 1 V, P_ap x d| +
      2 * |∑ q ∈ Finset.Icc 1 Q, scsMainAP x q h - ∑ q ∈ Finset.Icc 1 Q, P_ap x q| +
      |∑ d ∈ Finset.Icc 1 V, scsMainAP ((d * U : ℕ) : ℝ) d h - ∑ d ∈ Finset.Icc 1 V, P_ap ((d * U : ℕ) : ℝ) d| +
      |∑ q ∈ Finset.Icc 1 Q, scsMainAP ((q * Q : ℕ) : ℝ) q h - ∑ q ∈ Finset.Icc 1 Q, P_ap ((q * Q : ℕ) : ℝ) q| +
      |((∑ q ∈ Finset.Icc 1 U, P_ap x q) + (∑ d ∈ Finset.Icc 1 V, P_ap x d) - 2 * (∑ q ∈ Finset.Icc 1 Q, P_ap x q)) -
       ((∑ d ∈ Finset.Icc 1 V, P_ap ((d * U : ℕ) : ℝ) d) - (∑ q ∈ Finset.Icc 1 Q, P_ap ((q * Q : ℕ) : ℝ) q))| ≤
      48 * C_ap * C_ew * C_d * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) +
        4 * 10 ^ 6 * C_B * C_log ^ 2 * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
    linarith only [he1, he2, he3, he4, he5, hP_diff, he_all]
  refine hsum_le.trans ?_
  nlinarith only [hpos_x, hpos_c, hCB_pos]

/-! ### 4. Smooth-`q'` Averaged Hyperbola Reduction (`scs_smooth_avg_hyperbola`) -/

/-- Smooth-`q` first hyperbola error sum (`q ≤ ⌊√x⌋₊`, weight `scsHypW (q / √x)`). -/
def scsSmoothSum1 (x : ℝ) (h : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
    scsHypW ((q : ℝ) / Real.sqrt x) * (scsAP x q h - scsMainAP x q h)

/-- Smooth-`d` second hyperbola error sum (`d ≤ ⌊4 √x⌋₊`, weight `scsDyadStep (2 * n / (d * √x))`). -/
def scsSmoothSum2 (x : ℝ) (h : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 ⌊4 * Real.sqrt x⌋₊,
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) *
        ((if d ∣ n + h then (1 : ℝ) else 0) -
         (if Nat.gcd n d = Nat.gcd h d then 1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ) else 0))

set_option maxHeartbeats 1200000 in
/-- **Smooth Averaged Hyperbola Reduction**: eliminates the sharp cutoff at `√x` completely by
averaging `scs_hyperbola_at_U` and `scs_main_sharp_U_diff` with `scsHypWeight x U`! -/
theorem scs_smooth_avg_hyperbola {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 100) :
    ∃ C_sa : ℝ, 0 < C_sa ∧ ∀ (x : ℝ) (h : ℕ), 2 ^ 18 ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
      let Q : ℕ := ⌊Real.sqrt x⌋₊
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)) -
       (∑ q ∈ Finset.Icc 1 Q, (2 * scsMainAP x q h - scsMainAP ((q * Q : ℕ) : ℝ) q h))| ≤
        |scsSmoothSum1 x h| + |scsSmoothSum2 x h| + C_sa * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
  obtain ⟨C_hy, hChy_pos, hChy⟩ := scs_hyperbola_at_U (δ := δ) hδ
  obtain ⟨C_mu, hCmu_pos, hCmu⟩ := scs_main_sharp_U_diff (δ := δ) hδ hδ_le
  obtain ⟨L, hL_pos, hL_step, hL_hyp⟩ := scs_step_lipschitz
  obtain ⟨C_t, hCt_pos, hCt⟩ := scsTau3_le_rpow (δ := δ) hδ
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := δ) hδ
  have hlog_bd : ∃ C_l : ℝ, 0 < C_l ∧ ∀ x : ℝ, 2 ≤ x → 1 + Real.log (4 * Real.sqrt x) ≤ C_l * x ^ δ := by
    refine ⟨4 + 1 / δ, by positivity, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith
    have h1 : Real.log (4 * Real.sqrt x) ≤ Real.log 4 + Real.log x := by
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hx_pos).ne', Real.log_sqrt hx_pos.le]
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    have h2 : Real.log x ≤ (1 / δ) * x ^ δ := by
      have hlg := Real.log_le_sub_one_of_pos (show 0 < x ^ δ by positivity)
      rw [Real.log_rpow hx_pos] at hlg
      have hmul := mul_le_mul_of_nonneg_left hlg (show 0 ≤ 1 / δ by positivity)
      have hcan : (1 / δ) * (δ * Real.log x) = Real.log x := by field_simp [hδ.ne']
      have hpos : 0 < 1 / δ := by positivity
      linarith
    have hge1 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
    have hpos : 0 < 1 / δ := by positivity
    calc 1 + Real.log (4 * Real.sqrt x) ≤ 4 + (1 / δ) * x ^ δ := by linarith
      _ ≤ (4 + 1 / δ) * x ^ δ := by rw [add_mul]; nlinarith
  obtain ⟨C_l, hCl_pos, hCl⟩ := hlog_bd
  refine ⟨C_hy + C_mu + 64 * L * C_t * C_d * C_l + 1, by positivity, fun x h hx18 hh hhx => ?_⟩
  intro Q
  have hx4 : (4 : ℝ) ≤ x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hsqrt_ge : (512 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 512)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsqrt_pos : 0 < Real.sqrt x := by linarith
  have hQ_le : (Q : ℝ) ≤ Real.sqrt x := Nat.floor_le hsqrt_pos.le
  set D4 : ℕ := ⌊4 * Real.sqrt x⌋₊
  have hQ_le_D4 : Q ≤ D4 := Nat.floor_mono (by linarith)
  -- Define shorthand for LHS, Sharp_U, Main_U, Main_Q:
  let LHS : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)
  let SharpU (U : ℕ) : ℝ :=
    (∑ q ∈ Finset.Icc 1 U, scsAP x q h) +
    ∑ d ∈ Finset.Icc 1 ⌊x / (U : ℝ)⌋₊, (scsAP x d h - scsAP ((d * U : ℕ) : ℝ) d h)
  let MainU (U : ℕ) : ℝ :=
    (∑ q ∈ Finset.Icc 1 U, scsMainAP x q h) +
    ∑ d ∈ Finset.Icc 1 ⌊x / (U : ℝ)⌋₊, (scsMainAP x d h - scsMainAP ((d * U : ℕ) : ℝ) d h)
  let MainQ : ℝ := ∑ q ∈ Finset.Icc 1 Q, (2 * scsMainAP x q h - scsMainAP ((q * Q : ℕ) : ℝ) q h)
  -- Step 1: Average `LHS - MainQ = ∑_{U ≤ Q} w_U * ((LHS - SharpU U) + (SharpU U - MainU U) + (MainU U - MainQ))`!
  have havg_eq : LHS - MainQ =
      (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (LHS - SharpU U)) +
      (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (SharpU U - MainU U)) +
      (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (MainU U - MainQ)) := by
    have h1 : (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (LHS - SharpU U)) +
        (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (SharpU U - MainU U)) +
        (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (MainU U - MainQ)) =
        ∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (LHS - MainQ) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun U _ => by ring
    rw [h1, ← Finset.sum_mul, sum_scsHypWeight_eq_one hx4, one_mul]
  have hpart1 : |∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (LHS - SharpU U)| ≤ C_hy * x ^ ((2 : ℝ) / 3 + δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ U ∈ Finset.Icc 1 Q, |scsHypWeight x U * (LHS - SharpU U)| ≤ scsHypWeight x U * (C_hy * x ^ ((2 : ℝ) / 3 + δ)) := fun U hU => by
      have hw_nn := scsHypWeight_nonneg hx_pos U
      rw [abs_mul, abs_of_nonneg hw_nn]
      by_cases hw0 : scsHypWeight x U = 0
      · rw [hw0, zero_mul, zero_mul]
      · have hsup := scsHypWeight_support hx4 (Finset.mem_Icc.mp hU).1 hw0
        exact mul_le_mul_of_nonneg_left (hChy x h U hx18 hh hhx hsup.1.le (Finset.mem_Icc.mp hU).2) hw_nn
    exact (Finset.sum_le_sum hpt).trans_eq (by rw [← Finset.sum_mul, sum_scsHypWeight_eq_one hx4, one_mul])
  have hpart3 : |∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (MainU U - MainQ)| ≤ C_mu * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ U ∈ Finset.Icc 1 Q, |scsHypWeight x U * (MainU U - MainQ)| ≤ scsHypWeight x U * (C_mu * x ^ ((3 : ℝ) / 4 + 4 * δ)) := fun U hU => by
      have hw_nn := scsHypWeight_nonneg hx_pos U
      rw [abs_mul, abs_of_nonneg hw_nn]
      by_cases hw0 : scsHypWeight x U = 0
      · rw [hw0, zero_mul, zero_mul]
      · have hsup := scsHypWeight_support hx4 (Finset.mem_Icc.mp hU).1 hw0
        exact mul_le_mul_of_nonneg_left (hCmu x h U hx18 hh hhx hsup.1.le (Finset.mem_Icc.mp hU).2) hw_nn
    exact (Finset.sum_le_sum hpt).trans_eq (by rw [← Finset.sum_mul, sum_scsHypWeight_eq_one hx4, one_mul])
  -- Step 2: Telescope the middle sum `∑_U w_U * (SharpU U - MainU U)` into `T1_raw + T2_raw`!
  let errTerm (d n : ℕ) : ℝ :=
    scsTau3 n * ((if d ∣ n + h then (1 : ℝ) else 0) -
      (if Nat.gcd n d = Nat.gcd h d then 1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ) else 0))
  have hdiff_d : ∀ U ∈ Finset.Icc 1 Q, scsHypWeight x U ≠ 0 →
      (∑ d ∈ Finset.Icc 1 ⌊x / (U : ℝ)⌋₊, ((scsAP x d h - scsAP ((d * U : ℕ) : ℝ) d h) - (scsMainAP x d h - scsMainAP ((d * U : ℕ) : ℝ) d h))) =
      ∑ d ∈ Finset.Icc 1 D4, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if d * U < n then errTerm d n else 0 := fun U hU hw0 => by
    have hsup := scsHypWeight_support hx4 (Finset.mem_Icc.mp hU).1 hw0
    have hU_pos : (0 : ℝ) < (U : ℝ) := by linarith
    have hV_le_D4 : ⌊x / (U : ℝ)⌋₊ ≤ D4 := Nat.floor_mono (by
      calc x / (U : ℝ) ≤ x / (Real.sqrt x / 4) := div_le_div_of_nonneg_left hx_pos.le (by positivity) hsup.1.le
        _ = 4 * Real.sqrt x := by
            have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
            field_simp [hsqrt_pos.ne']; linarith)
    have hterm_eq : ∀ d ∈ Finset.Icc 1 ⌊x / (U : ℝ)⌋₊,
        (scsAP x d h - scsAP ((d * U : ℕ) : ℝ) d h) - (scsMainAP x d h - scsMainAP ((d * U : ℕ) : ℝ) d h) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if d * U < n then errTerm d n else 0 := fun d hd => by
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hdU_le : d * U ≤ ⌊x⌋₊ := Nat.le_floor (by
        have h1 : (d : ℝ) ≤ x / (U : ℝ) := (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ (⌊x / (U : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        have h2 := (le_div_iff₀ hU_pos).mp h1
        exact_mod_cast h2)
      have hsub_ind : ∀ (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ),
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter P, f n) - (∑ n ∈ (Finset.Icc 1 (d * U)).filter P, f n) =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if d * U < n then (if P n then f n else 0) else 0 := fun P _ f => by
        have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.Icc 1 ⌊x⌋₊).filter P) (p := fun n => d * U < n) (f := f)
        have hle_eq : ((Finset.Icc 1 ⌊x⌋₊).filter P).filter (fun n => ¬ d * U < n) = (Finset.Icc 1 (d * U)).filter P := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨⟨⟨h1, _⟩, hP⟩, hle⟩ => ⟨⟨h1, by omega⟩, hP⟩, fun ⟨⟨h1, h2⟩, hP⟩ => ⟨⟨⟨h1, by omega⟩, hP⟩, by omega⟩⟩
        rw [hle_eq] at hpart
        have hgt_eq : (∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter P).filter (fun n => d * U < n), f n) =
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if d * U < n then (if P n then f n else 0) else 0 := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => by split_ifs <;> rfl
        linarith
      have hAP_diff : scsAP x d h - scsAP ((d * U : ℕ) : ℝ) d h =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if d * U < n then (if d ∣ n + h then scsTau3 n else 0) else 0 := by
        unfold scsAP; rw [Nat.floor_natCast]; exact hsub_ind (fun n => d ∣ n + h) scsTau3
      have hMT_diff : scsMainAP x d h - scsMainAP ((d * U : ℕ) : ℝ) d h =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if d * U < n then
            (if Nat.gcd n d = Nat.gcd h d then scsTau3 n * (1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ)) else 0)
          else 0 := by
        unfold scsMainAP; simp only [show d ≠ 0 by omega, ↓reduceIte, Nat.floor_natCast, ← mul_sub]
        rw [hsub_ind (fun n => Nat.gcd n d = Nat.gcd h d) scsTau3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
      rw [hAP_diff, hMT_diff, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by dsimp only [errTerm]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm_eq]
    refine Finset.sum_subset (fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2.trans hV_le_D4⟩) fun d hd hnot => ?_
    have hd_gt : ⌊x / (U : ℝ)⌋₊ < d := by have := Finset.mem_Icc.mp hd; by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this.1, not_lt.mp hle⟩)
    have hdU_gt : ⌊x⌋₊ < d * U := by
      have h1 : x / (U : ℝ) < (d : ℝ) := by
        have := Nat.lt_floor_add_one (x / (U : ℝ))
        have : (⌊x / (U : ℝ)⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd_gt
        linarith
      have h2 : x < (d : ℝ) * (U : ℝ) := (div_lt_iff₀ hU_pos).mp h1
      exact_mod_cast ((Nat.floor_le hx_pos.le).trans_lt h2)
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn_le := (Finset.mem_Icc.mp hn).2
    simp only [show ¬ d * U < n by omega, ↓reduceIte]
  let T1_raw : ℝ := ∑ q ∈ Finset.Icc 1 Q, scsHypW (((q - 1 : ℕ) : ℝ) / Real.sqrt x) * (scsAP x q h - scsMainAP x q h)
  let T2_raw : ℝ := ∑ d ∈ Finset.Icc 1 D4, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    scsDyadStep (2 * (((n - 1) / d : ℕ) : ℝ) / Real.sqrt x) * errTerm d n
  have hmid_eq : (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (SharpU U - MainU U)) = T1_raw + T2_raw := by
    have hsplit : ∀ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (SharpU U - MainU U) =
        scsHypWeight x U * (∑ q ∈ Finset.Icc 1 U, (scsAP x q h - scsMainAP x q h)) +
        scsHypWeight x U * (∑ d ∈ Finset.Icc 1 D4, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if d * U < n then errTerm d n else 0) := fun U hU => by
      by_cases hw0 : scsHypWeight x U = 0
      · rw [hw0, zero_mul, zero_mul, zero_mul, add_zero]
      · dsimp only [SharpU, MainU]
        rw [show (∑ q ∈ Finset.Icc 1 U, scsAP x q h) + (∑ d ∈ Finset.Icc 1 ⌊x / (U : ℝ)⌋₊, (scsAP x d h - scsAP ((d * U : ℕ) : ℝ) d h)) -
            ((∑ q ∈ Finset.Icc 1 U, scsMainAP x q h) + (∑ d ∈ Finset.Icc 1 ⌊x / (U : ℝ)⌋₊, (scsMainAP x d h - scsMainAP ((d * U : ℕ) : ℝ) d h))) =
            (∑ q ∈ Finset.Icc 1 U, (scsAP x q h - scsMainAP x q h)) +
            (∑ d ∈ Finset.Icc 1 ⌊x / (U : ℝ)⌋₊, ((scsAP x d h - scsAP ((d * U : ℕ) : ℝ) d h) - (scsMainAP x d h - scsMainAP ((d * U : ℕ) : ℝ) d h))) by
              simp only [Finset.sum_sub_distrib]; ring,
          hdiff_d U hU hw0, mul_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · exact sum_scsHypWeight_prefix hx4 (fun q => scsAP x q h - scsMainAP x q h)
    · -- Swap `U` inside `d` and `n` and apply `sum_scsHypWeight_gt`!
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hrew : (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (if d * U < n then errTerm d n else 0)) =
          (∑ U ∈ (Finset.Icc 1 Q).filter (fun U => d * U < n), scsHypWeight x U) * errTerm d n := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
      rw [hrew, sum_scsHypWeight_gt hx4 hd1 hn1]
  -- Step 3: Elementary `L¹` bound `∑_{d ≤ D4} (scsAP x d h + scsMainAP x d h) ≤ 16 * C_t * C_d * C_l * x^(1 + 3δ)`!
  have hsum_AP_le : (∑ d ∈ Finset.Icc 1 D4, scsAP x d h) ≤ 2 * C_t * C_d * x ^ (1 + 2 * δ) := by
    have hrew : (∑ d ∈ Finset.Icc 1 D4, scsAP x d h) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((Finset.Icc 1 D4).filter (fun d => d ∣ n + h)).card : ℝ) := by
      unfold scsAP
      have h1 : ∀ d ∈ Finset.Icc 1 D4, (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h), scsTau3 n) =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if d ∣ n + h then scsTau3 n else 0 := fun _ _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hrew]
    have hpt : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((Finset.Icc 1 D4).filter (fun d => d ∣ n + h)).card : ℝ) ≤
        2 * C_t * C_d * x ^ (2 * δ) := fun n hn => by
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hn_le : (n : ℝ) ≤ x := (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
      have hnh_le : ((n + h : ℕ) : ℝ) ≤ 2 * x := by
        have hh_le : (h : ℝ) ≤ x := hhx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))
        push_cast; linarith
      have hcard_le : ((Finset.Icc 1 D4).filter (fun d => d ∣ n + h)).card ≤ (n + h).divisors.card :=
        Finset.card_le_card fun d hd => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, by omega⟩
      have h2δ : (2 : ℝ) ^ δ ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
      calc scsTau3 n * (((Finset.Icc 1 D4).filter (fun d => d ∣ n + h)).card : ℝ)
          ≤ (C_t * (n : ℝ) ^ δ) * (C_d * ((n + h : ℕ) : ℝ) ^ δ) :=
            mul_le_mul (hCt n hn1) ((by exact_mod_cast hcard_le : (((Finset.Icc 1 D4).filter (fun d => d ∣ n + h)).card : ℝ) ≤ ((n + h).divisors.card : ℝ)).trans (hCd (n + h) (by omega))) (Nat.cast_nonneg _) (by positivity)
        _ ≤ (C_t * x ^ δ) * (C_d * (2 * x) ^ δ) := by gcongr
        _ = C_t * C_d * (2 : ℝ) ^ δ * (x ^ δ * x ^ δ) := by rw [Real.mul_rpow (by norm_num) hx_pos.le]; ring
        _ ≤ C_t * C_d * 2 * x ^ (2 * δ) := by
            rw [← Real.rpow_add hx_pos, show δ + δ = 2 * δ by ring]; gcongr
        _ = 2 * C_t * C_d * x ^ (2 * δ) := by ring
    calc _ ≤ (⌊x⌋₊ : ℝ) * (2 * C_t * C_d * x ^ (2 * δ)) :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
      _ ≤ x * (2 * C_t * C_d * x ^ (2 * δ)) := mul_le_mul_of_nonneg_right (Nat.floor_le hx_pos.le) (by positivity)
      _ = 2 * C_t * C_d * x ^ (1 + 2 * δ) := by rw [Real.rpow_add hx_pos, Real.rpow_one]; ring
  have hsum_MT_le : (∑ d ∈ Finset.Icc 1 D4, scsMainAP x d h) ≤ 4 * C_t * C_d * C_l * x ^ (1 + 3 * δ) := by
    have hpt : ∀ d ∈ Finset.Icc 1 D4, scsMainAP x d h ≤ 4 * C_t * C_d * x ^ (1 + 2 * δ) * (1 / (d : ℝ)) := fun d hd => by
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      set g := Nat.gcd h d
      have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left d hh
      have hgd : g ∣ d := Nat.gcd_dvd_right h d
      set r := d / g
      have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hd1 hgd) hg1
      have hgr : g * r = d := Nat.mul_div_cancel' hgd
      unfold scsMainAP; simp only [show d ≠ 0 by omega, ↓reduceIte]
      have hcnt : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.gcd n d = g)).card ≤ ⌊x⌋₊ / g := by
        have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.gcd n d = g) ⊆ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => g ∣ n) :=
          fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2 ▸ Nat.gcd_dvd_left n d⟩
        refine (Finset.card_le_card hsub).trans ?_
        have hinj : Set.InjOn (fun n => n / g) ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => g ∣ n)) := fun n₁ h₁ n₂ h₂ heq => by
          dsimp only at heq
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2, heq]
        have hmaps : ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => g ∣ n), n / g ∈ Finset.Icc 1 (⌊x⌋₊ / g) := fun n hn =>
          Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1 (Finset.mem_filter.mp hn).2) hg1,
            Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
        exact (Finset.card_le_card_of_injOn (fun n => n / g) hmaps hinj).trans_eq (by rw [Nat.card_Icc]; simp)
      have hsum_n : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.gcd n d = g), scsTau3 n) ≤
          (x / (g : ℝ)) * (C_t * x ^ δ) := by
        have h1 : ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.gcd n d = g), scsTau3 n ≤ C_t * x ^ δ := fun n hn => by
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have hn_le : (n : ℝ) ≤ x := (by exact_mod_cast hnI.2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
          exact (hCt n hnI.1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le hδ.le) hCt_pos.le)
        calc _ ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.gcd n d = g)).card : ℝ) * (C_t * x ^ δ) :=
              (Finset.sum_le_sum h1).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ ((⌊x⌋₊ / g : ℕ) : ℝ) * (C_t * x ^ δ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
          _ ≤ ((⌊x⌋₊ : ℝ) / (g : ℝ)) * (C_t * x ^ δ) := mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
          _ ≤ (x / (g : ℝ)) * (C_t * x ^ δ) := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.floor_le hx_pos.le) (Nat.cast_nonneg g)) (by positivity)
      have hphi_inv : (1 : ℝ) / ((r.totient : ℕ) : ℝ) ≤ (r.divisors.card : ℝ) / (r : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hr1) (by exact_mod_cast hr1), one_mul, mul_comm]
        exact_mod_cast le_totient_mul_card_divisors hr1
      have hr_le_x : (r : ℝ) ≤ x := by
        have h1 : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.div_le_self d g
        have h2 : (d : ℝ) ≤ 4 * Real.sqrt x := (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ (D4 : ℝ)).trans (Nat.floor_le (by positivity))
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        nlinarith
      have hdiv_r : (r.divisors.card : ℝ) ≤ C_d * x ^ δ := (hCd r hr1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hr_le_x hδ.le) hCd_pos.le)
      calc (1 / ((r.totient : ℕ) : ℝ)) * (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.gcd n d = g), scsTau3 n)
          ≤ ((r.divisors.card : ℝ) / (r : ℝ)) * ((x / (g : ℝ)) * (C_t * x ^ δ)) :=
            mul_le_mul hphi_inv hsum_n (Finset.sum_nonneg fun _ _ => scsTau3_nonneg _) (by positivity)
        _ ≤ ((C_d * x ^ δ) / (r : ℝ)) * ((x / (g : ℝ)) * (C_t * x ^ δ)) := by gcongr
        _ = C_t * C_d * (x * x ^ δ * x ^ δ) * (1 / ((g : ℝ) * (r : ℝ))) := by ring
        _ = C_t * C_d * x ^ (1 + 2 * δ) * (1 / (d : ℝ)) := by
            have hpow : x * x ^ δ * x ^ δ = x ^ (1 + 2 * δ) := by
              rw [mul_assoc, ← Real.rpow_add hx_pos, show δ + δ = 2 * δ by ring, Real.rpow_add hx_pos, Real.rpow_one]
            rw [show (g : ℝ) * (r : ℝ) = (d : ℝ) by exact_mod_cast hgr, hpow]
        _ ≤ 4 * C_t * C_d * x ^ (1 + 2 * δ) * (1 / (d : ℝ)) := by
            have : 0 ≤ C_t * C_d * x ^ (1 + 2 * δ) * (1 / (d : ℝ)) := by positivity
            linarith
    have hharm_D4 : (∑ d ∈ Finset.Icc 1 D4, (1 : ℝ) / (d : ℝ)) ≤ C_l * x ^ δ := by
      have hD4_1 : 1 ≤ D4 := Nat.le_floor (by norm_num; linarith)
      have hdiff := (harmonic_sub_log_diff_bounds le_rfl hD4_1).1
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one, sub_zero] at hdiff
      have hle := Real.log_le_log (by exact_mod_cast hD4_1 : (0 : ℝ) < (D4 : ℝ)) (Nat.floor_le (by positivity : 0 ≤ 4 * Real.sqrt x))
      linarith [hCl x hx2]
    calc _ ≤ (4 * C_t * C_d * x ^ (1 + 2 * δ)) * ∑ d ∈ Finset.Icc 1 D4, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ (4 * C_t * C_d * x ^ (1 + 2 * δ)) * (C_l * x ^ δ) := mul_le_mul_of_nonneg_left hharm_D4 (by positivity)
      _ = 4 * C_t * C_d * C_l * x ^ (1 + 3 * δ) := by
          rw [show 4 * C_t * C_d * x ^ (1 + 2 * δ) * (C_l * x ^ δ) = 4 * C_t * C_d * C_l * (x ^ (1 + 2 * δ) * x ^ δ) by ring,
            ← Real.rpow_add hx_pos]; congr 2; ring
  -- Step 4: Lipschitz shifts `|T1_raw - scsSmoothSum1| + |T2_raw - scsSmoothSum2| ≤ 64 * L * C_t * C_d * C_l * x^(1/2 + 3δ)`!
  have h1_le_Cl : (1 : ℝ) ≤ C_l * x ^ δ := by
    have h1 : (1 : ℝ) ≤ 4 * Real.sqrt x := by linarith
    linarith [Real.log_nonneg h1, hCl x hx2]
  have hshift1 : |T1_raw - scsSmoothSum1 x h| ≤ (2 * L / Real.sqrt x) * (6 * C_t * C_d * C_l * x ^ (1 + 3 * δ)) := by
    dsimp only [T1_raw, scsSmoothSum1]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ q ∈ Finset.Icc 1 Q,
        |scsHypW (((q - 1 : ℕ) : ℝ) / Real.sqrt x) * (scsAP x q h - scsMainAP x q h) -
         scsHypW ((q : ℝ) / Real.sqrt x) * (scsAP x q h - scsMainAP x q h)| ≤
        (2 * L / Real.sqrt x) * (scsAP x q h + scsMainAP x q h) := fun q hq => by
      have hq1 := (Finset.mem_Icc.mp hq).1
      rw [← sub_mul, abs_mul]
      have hlip : |scsHypW (((q - 1 : ℕ) : ℝ) / Real.sqrt x) - scsHypW ((q : ℝ) / Real.sqrt x)| ≤ 2 * L / Real.sqrt x := by
        have h1 := hL_hyp (((q - 1 : ℕ) : ℝ) / Real.sqrt x) ((q : ℝ) / Real.sqrt x)
        have hd : |((q - 1 : ℕ) : ℝ) / Real.sqrt x - (q : ℝ) / Real.sqrt x| = 1 / Real.sqrt x := by
          rw [Nat.cast_sub hq1, Nat.cast_one, ← sub_div, show (q : ℝ) - 1 - (q : ℝ) = -1 by ring, abs_div, abs_neg, abs_one, abs_of_pos hsqrt_pos]
        rw [hd] at h1; linarith [show 2 * L * (1 / Real.sqrt x) = 2 * L / Real.sqrt x by ring]
      have hAP_nn : 0 ≤ scsAP x q h := Finset.sum_nonneg fun _ _ => scsTau3_nonneg _
      have hMT_nn : 0 ≤ scsMainAP x q h := by
        unfold scsMainAP; split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => scsTau3_nonneg _)
      have habs : |scsAP x q h - scsMainAP x q h| ≤ scsAP x q h + scsMainAP x q h := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul hlip habs (abs_nonneg _) (by positivity)
    calc _ ≤ (2 * L / Real.sqrt x) * ∑ q ∈ Finset.Icc 1 Q, (scsAP x q h + scsMainAP x q h) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ (2 * L / Real.sqrt x) * ∑ d ∈ Finset.Icc 1 D4, (scsAP x d h + scsMainAP x d h) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun q hq => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2.trans hQ_le_D4⟩)
            fun d _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => scsTau3_nonneg _)
              (by unfold scsMainAP; split_ifs; exact le_rfl; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => scsTau3_nonneg _))) (by positivity)
      _ = (2 * L / Real.sqrt x) * ((∑ d ∈ Finset.Icc 1 D4, scsAP x d h) + (∑ d ∈ Finset.Icc 1 D4, scsMainAP x d h)) := by
          rw [Finset.sum_add_distrib]
      _ ≤ (2 * L / Real.sqrt x) * (6 * C_t * C_d * C_l * x ^ (1 + 3 * δ)) := by
          have h1 : 2 * C_t * C_d * x ^ (1 + 2 * δ) ≤ 2 * C_t * C_d * C_l * x ^ (1 + 3 * δ) := by
            calc 2 * C_t * C_d * x ^ (1 + 2 * δ) = 2 * C_t * C_d * x ^ (1 + 2 * δ) * 1 := (mul_one _).symm
              _ ≤ 2 * C_t * C_d * x ^ (1 + 2 * δ) * (C_l * x ^ δ) := mul_le_mul_of_nonneg_left h1_le_Cl (by positivity)
              _ = 2 * C_t * C_d * C_l * (x ^ (1 + 2 * δ) * x ^ δ) := by ring
              _ = 2 * C_t * C_d * C_l * x ^ (1 + 3 * δ) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
          exact mul_le_mul_of_nonneg_left (by linarith [hsum_AP_le, hsum_MT_le, h1]) (by positivity)
  have hshift2 : |T2_raw - scsSmoothSum2 x h| ≤ (2 * L / Real.sqrt x) * (6 * C_t * C_d * C_l * x ^ (1 + 3 * δ)) := by
    dsimp only [T2_raw, scsSmoothSum2]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt_d : ∀ d ∈ Finset.Icc 1 D4,
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsDyadStep (2 * (((n - 1) / d : ℕ) : ℝ) / Real.sqrt x) * errTerm d n) -
         (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) *
            ((if d ∣ n + h then (1 : ℝ) else 0) -
             (if Nat.gcd n d = Nat.gcd h d then 1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ) else 0)))| ≤
        (2 * L / Real.sqrt x) * (scsAP x d h + scsMainAP x d h) := fun d hd => by
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt_n : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
          |scsDyadStep (2 * (((n - 1) / d : ℕ) : ℝ) / Real.sqrt x) * errTerm d n -
           scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) *
              ((if d ∣ n + h then (1 : ℝ) else 0) -
               (if Nat.gcd n d = Nat.gcd h d then 1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ) else 0))| ≤
          (2 * L / Real.sqrt x) * ((if d ∣ n + h then scsTau3 n else 0) +
            (if Nat.gcd n d = Nat.gcd h d then scsTau3 n * (1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ)) else 0)) := fun n hn => by
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hfac : scsDyadStep (2 * (((n - 1) / d : ℕ) : ℝ) / Real.sqrt x) * errTerm d n -
            scsTau3 n * scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)) *
              ((if d ∣ n + h then (1 : ℝ) else 0) -
               (if Nat.gcd n d = Nat.gcd h d then 1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ) else 0)) =
            (scsDyadStep (2 * (((n - 1) / d : ℕ) : ℝ) / Real.sqrt x) - scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x))) * errTerm d n := by
          dsimp only [errTerm]; ring
        rw [hfac, abs_mul]
        have hlip : |scsDyadStep (2 * (((n - 1) / d : ℕ) : ℝ) / Real.sqrt x) - scsDyadStep (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x))| ≤
            2 * L / Real.sqrt x := by
          have h1 := hL_step (2 * (((n - 1) / d : ℕ) : ℝ) / Real.sqrt x) (2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x))
          have hlo : (((n - 1) / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hd_pos]; exact_mod_cast ((Nat.div_mul_le_self (n - 1) d).trans (Nat.sub_le n 1))
          have hhi : (n : ℝ) / (d : ℝ) ≤ (((n - 1) / d : ℕ) : ℝ) + 1 := by
            rw [div_le_iff₀ hd_pos]
            have : n ≤ ((n - 1) / d) * d + d := by
              have hmod := Nat.div_add_mod (n - 1) d
              have hlt := Nat.mod_lt (n - 1) hd1
              rw [mul_comm] at hmod; omega
            have h2 : (n : ℝ) ≤ (((n - 1) / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast this
            linarith
          have hdist : |2 * (((n - 1) / d : ℕ) : ℝ) / Real.sqrt x - 2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x)| ≤ 2 / Real.sqrt x := by
            have hrew : 2 * (((n - 1) / d : ℕ) : ℝ) / Real.sqrt x - 2 * (n : ℝ) / ((d : ℝ) * Real.sqrt x) =
                (2 / Real.sqrt x) * ((((n - 1) / d : ℕ) : ℝ) - (n : ℝ) / (d : ℝ)) := by
              field_simp [hd_pos.ne', hsqrt_pos.ne']
            rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt x)]
            have hab : |(((n - 1) / d : ℕ) : ℝ) - (n : ℝ) / (d : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
            calc (2 / Real.sqrt x) * |_ - _| ≤ (2 / Real.sqrt x) * 1 := mul_le_mul_of_nonneg_left hab (by positivity)
              _ = 2 / Real.sqrt x := mul_one _
          calc _ ≤ L * (2 / Real.sqrt x) := h1.trans (mul_le_mul_of_nonneg_left hdist hL_pos.le)
            _ = 2 * L / Real.sqrt x := by ring
        have herr : |errTerm d n| ≤ (if d ∣ n + h then scsTau3 n else 0) +
            (if Nat.gcd n d = Nat.gcd h d then scsTau3 n * (1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ)) else 0) := by
          dsimp only [errTerm]
          have htn := scsTau3_nonneg n
          rw [abs_mul, abs_of_nonneg htn]
          split_ifs
          · have h1 : (0 : ℝ) ≤ 1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ) := by positivity
            have h2 : |1 - 1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ)| ≤ 1 + 1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ) := by
              rw [abs_le]; constructor <;> linarith
            calc scsTau3 n * |1 - 1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ)|
                ≤ scsTau3 n * (1 + 1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h2 htn
              _ = scsTau3 n + scsTau3 n * (1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ)) := by ring
          · simp
          · simp [abs_neg]
          · simp
        exact mul_le_mul hlip herr (abs_nonneg _) (by positivity)
      calc _ ≤ (2 * L / Real.sqrt x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              ((if d ∣ n + h then scsTau3 n else 0) +
               (if Nat.gcd n d = Nat.gcd h d then scsTau3 n * (1 / ((Nat.totient (d / Nat.gcd h d) : ℕ) : ℝ)) else 0)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_n
        _ = (2 * L / Real.sqrt x) * (scsAP x d h + scsMainAP x d h) := by
            congr 1; rw [Finset.sum_add_distrib]
            congr 1
            · unfold scsAP; rw [Finset.sum_filter]
            · unfold scsMainAP; simp only [show d ≠ 0 by omega, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    calc _ ≤ (2 * L / Real.sqrt x) * ((∑ d ∈ Finset.Icc 1 D4, scsAP x d h) + (∑ d ∈ Finset.Icc 1 D4, scsMainAP x d h)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum hpt_d
      _ ≤ (2 * L / Real.sqrt x) * (6 * C_t * C_d * C_l * x ^ (1 + 3 * δ)) := by
          have h1 : 2 * C_t * C_d * x ^ (1 + 2 * δ) ≤ 2 * C_t * C_d * C_l * x ^ (1 + 3 * δ) := by
            calc 2 * C_t * C_d * x ^ (1 + 2 * δ) = 2 * C_t * C_d * x ^ (1 + 2 * δ) * 1 := (mul_one _).symm
              _ ≤ 2 * C_t * C_d * x ^ (1 + 2 * δ) * (C_l * x ^ δ) := mul_le_mul_of_nonneg_left h1_le_Cl (by positivity)
              _ = 2 * C_t * C_d * C_l * (x ^ (1 + 2 * δ) * x ^ δ) := by ring
              _ = 2 * C_t * C_d * C_l * x ^ (1 + 3 * δ) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
          exact mul_le_mul_of_nonneg_left (by linarith [hsum_AP_le, hsum_MT_le, h1]) (by positivity)
  -- Final assembly!
  have hmid_bd : |∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (SharpU U - MainU U)| ≤
      |scsSmoothSum1 x h| + |scsSmoothSum2 x h| + 24 * L * C_t * C_d * C_l * x ^ ((1 : ℝ) / 2 + 3 * δ) := by
    rw [hmid_eq]
    have hrew : T1_raw + T2_raw = scsSmoothSum1 x h + scsSmoothSum2 x h + (T1_raw - scsSmoothSum1 x h) + (T2_raw - scsSmoothSum2 x h) := by ring
    rw [hrew]
    have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
      linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
    have hdiv : (2 * L / Real.sqrt x) * (6 * C_t * C_d * C_l * x ^ (1 + 3 * δ)) =
        12 * L * C_t * C_d * C_l * x ^ ((1 : ℝ) / 2 + 3 * δ) := by
      rw [Real.sqrt_eq_rpow]
      have : x ^ (1 + 3 * δ) / x ^ ((1 : ℝ) / 2) = x ^ ((1 : ℝ) / 2 + 3 * δ) := by
        rw [← Real.rpow_sub hx_pos]; congr 1; ring
      calc (2 * L / x ^ ((1 : ℝ) / 2)) * (6 * C_t * C_d * C_l * x ^ (1 + 3 * δ))
          = 12 * L * C_t * C_d * C_l * (x ^ (1 + 3 * δ) / x ^ ((1 : ℝ) / 2)) := by ring
        _ = 12 * L * C_t * C_d * C_l * x ^ ((1 : ℝ) / 2 + 3 * δ) := by rw [this]
    refine (htri _ _ _ _).trans ?_
    linarith [hshift1, hshift2, hdiv]
  have hx_23 : x ^ ((2 : ℝ) / 3 + δ) ≤ x ^ ((3 : ℝ) / 4 + 4 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx_12 : x ^ ((1 : ℝ) / 2 + 3 * δ) ≤ x ^ ((3 : ℝ) / 4 + 4 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have htri_top : |LHS - MainQ| ≤
      |∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (LHS - SharpU U)| +
      |∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (SharpU U - MainU U)| +
      |∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (MainU U - MainQ)| := by
    rw [havg_eq]; linarith [abs_add_le ((∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (LHS - SharpU U)) +
      (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (SharpU U - MainU U)))
      (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (MainU U - MainQ)),
      abs_add_le (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (LHS - SharpU U))
        (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (SharpU U - MainU U))]
  have hpos_x : 0 ≤ x ^ ((3 : ℝ) / 4 + 4 * δ) := by positivity
  have hpart1' : |∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (LHS - SharpU U)| ≤ C_hy * x ^ ((3 : ℝ) / 4 + 4 * δ) :=
    hpart1.trans (mul_le_mul_of_nonneg_left hx_23 hChy_pos.le)
  have hprod_pos : 0 ≤ L * C_t * C_d * C_l := by positivity
  have hmid_bd' : |∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (SharpU U - MainU U)| ≤
      |scsSmoothSum1 x h| + |scsSmoothSum2 x h| + 24 * L * C_t * C_d * C_l * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
    have hmul : 24 * L * C_t * C_d * C_l * x ^ ((1 : ℝ) / 2 + 3 * δ) ≤
        24 * L * C_t * C_d * C_l * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
      have : 0 ≤ 24 * L * C_t * C_d * C_l := by linarith
      exact mul_le_mul_of_nonneg_left hx_12 this
    linarith
  have hgoal : |LHS - MainQ| ≤ |scsSmoothSum1 x h| + |scsSmoothSum2 x h| +
      (C_hy + C_mu + 64 * L * C_t * C_d * C_l + 1) * x ^ ((3 : ℝ) / 4 + 4 * δ) := by
    nlinarith only [htri_top, hpart1', hmid_bd', hpart3, hpos_x, hprod_pos]
  exact hgoal

end Bfi47Scs
