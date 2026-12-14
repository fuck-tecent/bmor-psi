import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Kuznetsov
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Stage2Regime3
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2KuzSmallN

/-!
`Part2Stage2Assemble`: Complete Stage-2 assembly chaining
`Part2DispStage2A` + `Part2DispStage2B` + `Part2Kuznetsov` + `Part2KuzSmallN`
into a single uniform power-saving theorem `stage1S1OffSmoothRecip_power_bound`
over ALL `Q ∈ [x^{1/2 - ε/4}, x^{5/8 - ε}]` and interval-constrained `(U, V, M)`.
-/

noncomputable section

namespace MaynardPascadi.Part2Stage2Assemble

open MeasureTheory Complex Filter Set
open scoped ComplexConjugate Real BigOperators
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Factor
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage1C
open MaynardPascadi.Part2Stage2Smooth
open MaynardPascadi.Part2DispStage2A
open MaynardPascadi.Part2DispStage2B
open MaynardPascadi.Part2Kuznetsov
open MaynardPascadi.Part2Stage2Regime3

/-! ### 1. Exact `Y_rem` algebraic identities, odd-filter reduction, and clog helper -/

private theorem stage2GeomBlockGrouped_odd_filter_eq
    {g_k g_kv r_eff scale : ℕ} {b_eff ε_kuz : ℤ} {B M_dy N_dy X_geom η ζ V_eff : ℝ}
    {W₁ W₂ : ℝ → ℂ} {V₁set Gset : Finset ℕ} {α_gp : ℕ → (ℕ × ℕ) → ℂ}
    (hV₁_odd : ∀ v ∈ V₁set, Odd v) :
    stage2GeomBlockGrouped g_k g_kv r_eff scale b_eff ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
      Gset (fun g_vv => stage2Pairs V₁set V_eff g_vv) α_gp =
    stage2GeomBlockGrouped g_k g_kv r_eff scale b_eff ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
      (Gset.filter Odd) (fun g_vv => stage2Pairs V₁set V_eff g_vv) α_gp := by
  unfold stage2GeomBlockGrouped
  refine congrArg (HMul.hMul _) ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun g_vv _ => ?_
  by_cases hodd : Odd g_vv
  · rw [ite_eq_left hodd]
  · rw [ite_eq_right hodd]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hv1 : g_vv * p.1 ∈ V₁set := (Finset.mem_filter.mp hp).2.2.1
    exact absurd ((Nat.odd_mul.mp (hV₁_odd _ hv1)).1) hodd

private theorem card_stage2GSet_le (r_eff : ℕ) {V_eff G_hi : ℝ} {j_G b_G g_0 : ℕ}
    (hG_hi_eq : G_hi = if b_G = 0 then (3 / 2 : ℝ) * (2 : ℝ) ^ j_G else 2 * (2 : ℝ) ^ j_G)
    (hGhi_ge1 : 1 ≤ G_hi) :
    ((stage2GSet r_eff V_eff j_G b_G g_0).card : ℝ) ≤ 2 * G_hi := by
  have hsub : stage2GSet r_eff V_eff j_G b_G g_0 ⊆ Finset.Icc 1 ⌊G_hi⌋₊ := fun g hg => by
    have hf := Finset.mem_filter.mp hg
    refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hf.1).1, Nat.le_floor ?_⟩
    rw [hG_hi_eq]
    split_ifs with hb0
    · have h2g : 2 * g < 3 * 2 ^ j_G := by simpa [hb0] using hf.2.2.2.1
      have h2gR : (2 : ℝ) * (g : ℝ) ≤ 3 * (2 : ℝ) ^ j_G := by exact_mod_cast h2g.le
      linarith
    · have hglt : g < 2 ^ (j_G + 1) := hf.2.2.1
      have hgltR : (g : ℝ) ≤ (2 : ℝ) ^ (j_G + 1) := by exact_mod_cast hglt.le
      rw [pow_succ'] at hgltR; exact hgltR
  calc ((stage2GSet r_eff V_eff j_G b_G g_0).card : ℝ)
      ≤ ((Finset.Icc 1 ⌊G_hi⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (⌊G_hi⌋₊ : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ G_hi := Nat.floor_le (by linarith)
    _ ≤ 2 * G_hi := by linarith

private theorem clog_two_add_one_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (hn : (n : ℝ) ≤ R) :
    ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ 4 * (1 + Real.log R) := by
  by_cases hn1 : n ≤ 1
  · have hc0 : Nat.clog 2 n = 0 := Nat.clog_of_right_le_one hn1 2
    rw [hc0]; push_cast
    have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
    linarith
  · push Not at hn1
    have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
      have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn1
      by_contra hle; push Not at hle
      have hc := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
      omega
    have hpow_R : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ≤ R :=
      (by exact_mod_cast hpow_lt.le : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ≤ (n : ℝ)).trans hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlog_le : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log R := by
      have h1 := Real.log_le_log (by positivity) hpow_R
      rwa [Real.log_pow] at h1
    have hc_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) hn1
    have hc_sub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    rw [hc_sub] at hlog_le
    have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR
    have h1 : (Nat.clog 2 n : ℝ) - 1 ≤ 2 * Real.log R := by nlinarith
    push_cast; linarith

private theorem pow_clog_two_le (n : ℕ) (hn : 1 ≤ n) : (2 : ℝ) ^ (Nat.clog 2 n) ≤ 2 * (n : ℝ) := by
  by_cases hn1 : n ≤ 1
  · have : n = 1 := by omega
    subst this; simp
  · push Not at hn1
    have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) hn1
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle; push Not at hle
      have hc := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
      omega
    have hle : 2 ^ (Nat.clog 2 n) ≤ 2 * n := by
      calc 2 ^ (Nat.clog 2 n) = 2 * 2 ^ (Nat.clog 2 n - 1) := by
            conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ']
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hlt.le
    exact_mod_cast hle

/-! ### 2. Per-tuple power bound on `stage2Off2Main` -/

set_option maxHeartbeats 2400000 in
theorem stage2_off2Main_power_bound (a : ℤ) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ {x Q U V M B ξ : ℝ} {d_a r_nat g_k g_u g_kv v_0 b_k : ℕ} {s_r s_h : ℤ}
        {V₁set : Finset ℕ} {c_V : ℕ → ℂ},
        let κ : ℝ := ε / 1000
        let w : ℝ := ε / 1000
        let K : ℝ := U * V
        let W_pow : ℕ := ⌊x ^ (2 * w)⌋₊
        let r_eff : ℕ := r_nat * d_a
        let g_v : ℕ := g_k / g_u
        let r' : ℕ := r_eff / g_k
        let U_eff : ℝ := U / (g_u : ℝ)
        let V_eff : ℝ := V / ((g_v * g_kv : ℕ) : ℝ)
        let K_j : ℝ := (K / (g_k : ℝ)) * (2 : ℝ) ^ b_k
        let J_M : ℕ := Nat.clog 2 ⌈x ^ ((1 : ℝ) / 2)⌉₊
        X₀ ≤ x →
        x ^ ((1 : ℝ) / 2 - ε / 4) ≤ Q → Q ≤ x ^ ((5 : ℝ) / 8 - ε) →
        x ^ ((3 : ℝ) / 8 + κ) ≤ U → U ≤ x ^ ((3 : ℝ) / 8 + 2 * κ) →
        Q / x ^ ((3 : ℝ) / 8) ≤ V → V ≤ (Q / x ^ ((3 : ℝ) / 8)) * x ^ κ →
        (x / K) * x ^ (-2 * w) ≤ M → M ≤ x / K →
        1 ≤ B → B ≤ 4 * max 1 (Q / M) * x ^ (2 * κ) →
        d_a ∈ a.natAbs.divisors → (s_r = 1 ∨ s_r = -1) → (s_h = 1 ∨ s_h = -1) →
        1 ≤ r_nat → r_nat ≤ ⌊8 * K / Q⌋₊ →
        g_k ∈ r_nat.divisors → g_u ∈ g_k.divisors →
        1 ≤ g_kv → g_kv ≤ r_eff * W_pow →
        (hv0_cop : v_0.Coprime r_eff) → (hr_eff : 1 ≤ r_eff) →
        (b_k = 0 ∨ b_k = 1) → Odd g_k → Odd g_kv →
        (∀ v ∈ V₁set, Odd v ∧ V_eff ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V_eff) →
        (∀ v ∈ V₁set, ‖c_V v‖ ≤ 1) →
        ‖stage2Off2Main J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff
            (a / (d_a : ℤ)) s_h B ξ U_eff K_j V₁set c_V‖ ≤
          C * (1 + |ξ|) ^ 8 * (K ^ 3 / U) * x ^ (-ε / 2) := by
  set κ : ℝ := ε / 1000
  set w : ℝ := ε / 1000
  set δ : ℝ := ε / 20000
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have ha_posR : (0 : ℝ) < (a.natAbs : ℝ) := Nat.cast_pos.mpr ha_pos
  have ha_ge1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
  obtain ⟨C_2B, hC2B, h2B⟩ := norm_stage2Off2Main_le_of_grouped_geom_bound
  obtain ⟨C_kuz, hCkuz, hkuz⟩ := stage2GeomBlockGrouped_kuznetsov_bound hδ_pos
  obtain ⟨C_sm, hCsm, hsmN⟩ := stage2GeomBlockGrouped_smallN_weil_bound hδ_pos
  set C_a : ℝ := 8 * (a.natAbs : ℝ)
  have hCa1 : 1 ≤ C_a := by dsimp only [C_a]; linarith
  -- Threshold `X₀(a, ε)`:
  have hev : ∀ᶠ x : ℝ in atTop,
      (16 : ℝ) ≤ x ∧
      (1000 * (a.natAbs : ℝ) * C_a ^ 4 : ℝ) * x ^ (12 * κ + 8 * w) ≤ x ^ ((1 : ℝ) / 20) ∧
      (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) ^ 5 ≤ x ^ κ ∧
      (10000 * Real.pi ^ 2 * (a.natAbs : ℝ) * C_a : ℝ) * x ^ (3 * κ + 2 * w) ≤ x ^ ((1 : ℝ) / 2) := by
    have h1 : ∀ᶠ x : ℝ in atTop,
        (1000 * (a.natAbs : ℝ) * C_a ^ 4 : ℝ) * x ^ (12 * κ + 8 * w) ≤ x ^ ((1 : ℝ) / 20) := by
      have hexp : 0 < (1 : ℝ) / 20 - (12 * κ + 8 * w) := by dsimp only [κ, w]; linarith
      filter_upwards [(tendsto_rpow_atTop hexp).eventually_ge_atTop (1000 * (a.natAbs : ℝ) * C_a ^ 4),
        eventually_ge_atTop (16 : ℝ)] with x hx hx16
      calc (1000 * (a.natAbs : ℝ) * C_a ^ 4 : ℝ) * x ^ (12 * κ + 8 * w)
          ≤ x ^ ((1 : ℝ) / 20 - (12 * κ + 8 * w)) * x ^ (12 * κ + 8 * w) := by gcongr
        _ = x ^ ((1 : ℝ) / 20) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have h2 : ∀ᶠ x : ℝ in atTop, (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) ^ 5 ≤ x ^ κ := by
      have hlo := (isLittleO_log_rpow_rpow_atTop 5 (show (0 : ℝ) < κ / 2 by positivity)).bound
        (show (0 : ℝ) < 1 by norm_num)
      have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < κ / 2 by positivity)).eventually_ge_atTop
        ((3 + Real.log (1000 * (a.natAbs : ℝ))) ^ 5)
      filter_upwards [hlo, hpow, eventually_ge_atTop (3 : ℝ)] with x hx1 hx2 hx3
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hlog1 : 1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ)) ≤
          (3 + Real.log (1000 * (a.natAbs : ℝ))) * Real.log x := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith)]
        have h1log : (1 : ℝ) ≤ Real.log x := by
          have := Real.exp_one_lt_d9
          linarith [Real.log_lt_log (Real.exp_pos 1) (by linarith : Real.exp 1 < x), Real.log_exp 1]
        have h1000 : 0 ≤ Real.log (1000 * (a.natAbs : ℝ)) := Real.log_nonneg (by linarith)
        nlinarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx1
      have h5 : (Real.log x) ^ (5 : ℕ) ≤ x ^ (κ / 2) := by simpa [Real.rpow_natCast] using hx1
      calc (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) ^ 5
          ≤ ((3 + Real.log (1000 * (a.natAbs : ℝ))) * Real.log x) ^ 5 :=
            pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
              (by linarith only [ha_ge1]) (Real.one_le_rpow (by linarith only [hx3]) (by norm_num))))) hlog1 5
        _ = (3 + Real.log (1000 * (a.natAbs : ℝ))) ^ 5 * (Real.log x) ^ 5 := mul_pow _ _ _
        _ ≤ x ^ (κ / 2) * x ^ (κ / 2) := mul_le_mul hx2 h5 (by positivity) (by positivity)
        _ = x ^ κ := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have h3 : ∀ᶠ x : ℝ in atTop,
        (10000 * Real.pi ^ 2 * (a.natAbs : ℝ) * C_a : ℝ) * x ^ (3 * κ + 2 * w) ≤ x ^ ((1 : ℝ) / 2) := by
      have hexp : 0 < (1 : ℝ) / 2 - (3 * κ + 2 * w) := by dsimp only [κ, w]; linarith
      filter_upwards [(tendsto_rpow_atTop hexp).eventually_ge_atTop (10000 * Real.pi ^ 2 * (a.natAbs : ℝ) * C_a),
        eventually_ge_atTop (16 : ℝ)] with x hx hx16
      calc (10000 * Real.pi ^ 2 * (a.natAbs : ℝ) * C_a : ℝ) * x ^ (3 * κ + 2 * w)
          ≤ x ^ ((1 : ℝ) / 2 - (3 * κ + 2 * w)) * x ^ (3 * κ + 2 * w) := by gcongr
        _ = x ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
    filter_upwards [eventually_ge_atTop (16 : ℝ), h1, h2, h3] with x hx16 h1x h2x h3x
    exact ⟨hx16, h1x, h2x, h3x⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀_raw, hX₀_raw⟩ := hev
  set X₀ : ℝ := max 16 X₀_raw
  set C_kuz_eff : ℝ := 100000 * C_kuz * (a.natAbs : ℝ) ^ 3 * C_a ^ 8
  set C_sm_eff : ℝ := 10000 * C_sm * (a.natAbs : ℝ) ^ 2 * C_a ^ 6
  set C_triv_eff : ℝ := 2000000 * 162 * 64 * 32 * C_a ^ 5
  set C_tot : ℝ := C_2B * 1024 * C_a * (C_kuz_eff + C_sm_eff + C_triv_eff)
  refine ⟨C_tot, by dsimp only [C_tot, C_kuz_eff, C_sm_eff, C_triv_eff]; positivity, X₀, le_max_left 16 _, ?_⟩
  intro x Q U V M B ξ d_a r_nat g_k g_u g_kv v_0 b_k s_r s_h V₁set c_V
    _ _ K W_pow r_eff g_v r' U_eff V_eff K_j J_M
    hxX0 hQ_lo hQ_hi hU_lo hU_hi hV_lo hV_hi hM_lo hM_hi hB1 hB_hi
    hd_a hs_r hs_h hr_nat1 hr_nat_hi hg_k hg_u hg_kv1 hg_kv_hi hv0_cop hr_eff hbk hgk_odd hgkv_odd hV₁ hcV
  obtain ⟨hx16, hX_big1, hX_log5, hX_geom_big⟩ := hX₀_raw x ((le_max_right 16 _).trans hxX0)
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set E_g : ℝ := x ^ (3 * κ + 2 * w)
  have hEg1 : 1 ≤ E_g := Real.one_le_rpow hx1 (by positivity)
  have hEg_pos : 0 < E_g := by linarith
  -- Basic parameter inequalities:
  have hQ_pos : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hQ_lo
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hU_lo
  have hV_lo_x : x ^ ((1 : ℝ) / 10) ≤ V := by
    have h1 : x ^ ((1 : ℝ) / 10) ≤ x ^ ((1 : ℝ) / 2 - ε / 4) / x ^ ((3 : ℝ) / 8) := by
      rw [← Real.rpow_sub hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact h1.trans ((div_le_div_of_nonneg_right hQ_lo (by positivity)).trans hV_lo)
  have hV_hi_x : V ≤ x ^ ((1 : ℝ) / 4 - ε + κ) := by
    refine hV_hi.trans ?_
    calc Q / x ^ ((3 : ℝ) / 8) * x ^ κ ≤ x ^ ((5 : ℝ) / 8 - ε) / x ^ ((3 : ℝ) / 8) * x ^ κ := by gcongr
      _ = x ^ ((1 : ℝ) / 4 - ε + κ) := by
          rw [← Real.rpow_sub hxpos, ← Real.rpow_add hxpos]; congr 1; ring
  have hV_pos : 0 < V := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hV_lo_x
  have hK_lo_Q : Q * x ^ κ ≤ K := by
    dsimp only [K]
    calc Q * x ^ κ = x ^ ((3 : ℝ) / 8 + κ) * (Q / x ^ ((3 : ℝ) / 8)) := by
          rw [Real.rpow_add hxpos]; field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
      _ ≤ U * V := mul_le_mul hU_lo hV_lo (by positivity) (by positivity)
  have hK_hi_Q : K ≤ Q * x ^ (3 * κ) := by
    dsimp only [K]
    calc U * V ≤ x ^ ((3 : ℝ) / 8 + 2 * κ) * ((Q / x ^ ((3 : ℝ) / 8)) * x ^ κ) :=
          mul_le_mul hU_hi hV_hi (by positivity) (by positivity)
      _ = Q * x ^ (3 * κ) := by
          rw [Real.rpow_add hxpos, show (3 : ℝ) * κ = 2 * κ + κ by ring, Real.rpow_add hxpos]
          field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
  have hK_pos : 0 < K := mul_pos hU_pos hV_pos
  have hK_le_x : K ≤ x := by
    calc K ≤ Q * x ^ (3 * κ) := hK_hi_Q
      _ ≤ x ^ ((5 : ℝ) / 8 - ε) * x ^ (3 * κ) := by gcongr
      _ = x ^ ((5 : ℝ) / 8 - ε + 3 * κ) := by rw [← Real.rpow_add hxpos]
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith)
      _ = x := Real.rpow_one x
  have hB_le_V : B ≤ 4 * V * x ^ (-ε + 5 * κ + 2 * w) := by
    refine hB_hi.trans ?_
    have hmax_le : max (1 : ℝ) (Q / M) ≤ V * x ^ (-ε + 3 * κ + 2 * w) := by
      refine max_le ?_ ?_
      · calc (1 : ℝ) = x ^ (0 : ℝ) := (Real.rpow_zero x).symm
          _ ≤ x ^ ((1 : ℝ) / 10 + (-ε + 3 * κ + 2 * w)) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith)
          _ = x ^ ((1 : ℝ) / 10) * x ^ (-ε + 3 * κ + 2 * w) := Real.rpow_add hxpos _ _
          _ ≤ V * x ^ (-ε + 3 * κ + 2 * w) := by gcongr
      · have hQM : Q / M ≤ Q ^ 2 * x ^ (3 * κ + 2 * w) / x := by
          have hMpos : 0 < (x / K) * x ^ (-2 * w) := by positivity
          calc Q / M ≤ Q / ((x / K) * x ^ (-2 * w)) := div_le_div_of_nonneg_left hQ_pos.le hMpos hM_lo
            _ = Q * K / x * x ^ (2 * w) := by
                rw [show (-2 : ℝ) * w = -(2 * w) by ring, Real.rpow_neg hxpos.le]
                field_simp [hxpos.ne', hK_pos.ne', (Real.rpow_pos_of_pos hxpos _).ne']
            _ ≤ Q * (Q * x ^ (3 * κ)) / x * x ^ (2 * w) := by gcongr
            _ = Q ^ 2 * (x ^ (3 * κ) * x ^ (2 * w)) / x := by ring
            _ = Q ^ 2 * x ^ (3 * κ + 2 * w) / x := by rw [← Real.rpow_add hxpos]
        refine hQM.trans ?_
        have hQ58 : Q / x ^ ((5 : ℝ) / 8) ≤ x ^ (-ε) := by
          calc Q / x ^ ((5 : ℝ) / 8) ≤ x ^ ((5 : ℝ) / 8 - ε) / x ^ ((5 : ℝ) / 8) := by gcongr
            _ = x ^ (-ε) := by rw [← Real.rpow_sub hxpos]; congr 1; ring
        have hsplit : Q ^ 2 * x ^ (3 * κ + 2 * w) / x =
            (Q / x ^ ((3 : ℝ) / 8)) * (Q / x ^ ((5 : ℝ) / 8)) * x ^ (3 * κ + 2 * w) := by
          have h3858 : x ^ ((3 : ℝ) / 8) * x ^ ((5 : ℝ) / 8) = x := by
            rw [← Real.rpow_add hxpos, show (3 : ℝ) / 8 + (5 : ℝ) / 8 = 1 by norm_num, Real.rpow_one]
          rw [div_mul_div_comm, ← sq, h3858, div_mul_eq_mul_div]
        rw [hsplit]
        calc (Q / x ^ ((3 : ℝ) / 8)) * (Q / x ^ ((5 : ℝ) / 8)) * x ^ (3 * κ + 2 * w)
            ≤ V * x ^ (-ε) * x ^ (3 * κ + 2 * w) := by gcongr
          _ = V * (x ^ (-ε) * x ^ (3 * κ + 2 * w)) := by ring
          _ = V * x ^ (-ε + 3 * κ + 2 * w) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    calc 4 * max 1 (Q / M) * x ^ (2 * κ)
        ≤ 4 * (V * x ^ (-ε + 3 * κ + 2 * w)) * x ^ (2 * κ) := by gcongr
      _ = 4 * V * (x ^ (-ε + 3 * κ + 2 * w) * x ^ (2 * κ)) := by ring
      _ = 4 * V * x ^ (-ε + 5 * κ + 2 * w) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hB_le_4V : B ≤ 4 * V := by
    refine hB_le_V.trans ?_
    have h1 : x ^ (-ε + 5 * κ + 2 * w) ≤ 1 := by
      calc x ^ (-ε + 5 * κ + 2 * w) ≤ x ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith)
        _ = 1 := Real.rpow_zero x
    nlinarith
  -- Divisor/cofactor bounds (`≤ C_a * E_g`):
  have hda_pos : 1 ≤ d_a := Nat.pos_of_mem_divisors hd_a
  have hda_le : (d_a : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd ha_pos (Nat.dvd_of_mem_divisors hd_a)
  have hrnat_le : (r_nat : ℝ) ≤ 8 * x ^ (3 * κ) := by
    calc (r_nat : ℝ) ≤ (⌊8 * K / Q⌋₊ : ℝ) := by exact_mod_cast hr_nat_hi
      _ ≤ 8 * K / Q := Nat.floor_le (by positivity)
      _ ≤ 8 * (Q * x ^ (3 * κ)) / Q := by gcongr
      _ = 8 * x ^ (3 * κ) := by field_simp [hQ_pos.ne']
  have hreff_le : (r_eff : ℝ) ≤ C_a * E_g := by
    dsimp only [r_eff, C_a, E_g]; rw [Nat.cast_mul]
    calc (r_nat : ℝ) * (d_a : ℝ) ≤ (8 * x ^ (3 * κ)) * (a.natAbs : ℝ) := by gcongr
      _ = 8 * (a.natAbs : ℝ) * x ^ (3 * κ) := by ring
      _ ≤ 8 * (a.natAbs : ℝ) * x ^ (3 * κ + 2 * w) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity)
  have hgk_dvd_r : g_k ∣ r_nat := Nat.dvd_of_mem_divisors hg_k
  have hgk_pos : 1 ≤ g_k := Nat.pos_of_mem_divisors hg_k
  have hgu_dvd_gk : g_u ∣ g_k := Nat.dvd_of_mem_divisors hg_u
  have hgu_pos : 1 ≤ g_u := Nat.pos_of_mem_divisors hg_u
  have hgv_mul : g_u * g_v = g_k := Nat.mul_div_cancel' hgu_dvd_gk
  have hgv_pos : 1 ≤ g_v := Nat.div_pos (Nat.le_of_dvd hgk_pos hgu_dvd_gk) hgu_pos
  have hgk_dvd_reff : g_k ∣ r_eff := hgk_dvd_r.trans (dvd_mul_right r_nat d_a)
  have hgr'_mul : g_k * r' = r_eff := Nat.mul_div_cancel' hgk_dvd_reff
  have hr'_pos : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd hr_eff hgk_dvd_reff) hgk_pos
  have hgk_le : (g_k : ℝ) ≤ C_a * E_g :=
    ((by exact_mod_cast (Nat.le_of_dvd hr_nat1 hgk_dvd_r).trans (Nat.le_mul_of_pos_right r_nat hda_pos) : (g_k : ℝ) ≤ (r_eff : ℝ))).trans hreff_le
  have hgu_le : (g_u : ℝ) ≤ C_a * E_g :=
    ((by exact_mod_cast Nat.le_of_dvd hgk_pos hgu_dvd_gk : (g_u : ℝ) ≤ (g_k : ℝ))).trans hgk_le
  have hgv_le : (g_v : ℝ) ≤ C_a * E_g :=
    ((by exact_mod_cast Nat.div_le_self g_k g_u : (g_v : ℝ) ≤ (g_k : ℝ))).trans hgk_le
  have hgkv_le : (g_kv : ℝ) ≤ C_a * E_g := by
    have h1 : (g_kv : ℝ) ≤ (r_eff : ℝ) * (W_pow : ℝ) := by exact_mod_cast hg_kv_hi
    have hW_le : (W_pow : ℝ) ≤ x ^ (2 * w) := Nat.floor_le (by positivity)
    have hr_3k : (r_eff : ℝ) ≤ C_a * x ^ (3 * κ) := by
      dsimp only [r_eff, C_a]; rw [Nat.cast_mul]
      calc (r_nat : ℝ) * (d_a : ℝ) ≤ (8 * x ^ (3 * κ)) * (a.natAbs : ℝ) := by gcongr
        _ = 8 * (a.natAbs : ℝ) * x ^ (3 * κ) := by ring
    calc (g_kv : ℝ) ≤ (r_eff : ℝ) * (W_pow : ℝ) := h1
      _ ≤ (C_a * x ^ (3 * κ)) * x ^ (2 * w) := mul_le_mul hr_3k hW_le (Nat.cast_nonneg _) (by positivity)
      _ = C_a * (x ^ (3 * κ) * x ^ (2 * w)) := by ring
      _ = C_a * E_g := by dsimp only [E_g]; rw [← Real.rpow_add hxpos]
  -- Effective `U_eff`, `V_eff`, `K_j / r'`:
  have hUeff_lo : U / (C_a * E_g) ≤ U_eff :=
    div_le_div_of_nonneg_left hU_pos.le (Nat.cast_pos.mpr hgu_pos) hgu_le
  have hUeff_hi : U_eff ≤ U := div_le_self hU_pos.le (by exact_mod_cast hgu_pos)
  have hUeff_ge1 : 1 ≤ U_eff := by
    have h1 : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 8 + κ) / (C_a * E_g) := by
      rw [one_le_div (by positivity)]
      calc C_a * E_g ≤ (1000 * (a.natAbs : ℝ) * C_a ^ 4) * x ^ (12 * κ + 8 * w) := by
            have hC1 : C_a ≤ 1000 * (a.natAbs : ℝ) * C_a ^ 4 := by
              have hC4 : C_a ≤ C_a ^ 4 := le_self_pow₀ hCa1 (by decide)
              nlinarith only [hC4, ha_ge1, hCa1]
            have hE1 : E_g ≤ x ^ (12 * κ + 8 * w) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith)
            exact mul_le_mul hC1 hE1 hEg_pos.le (by positivity)
        _ ≤ x ^ ((1 : ℝ) / 20) := hX_big1
        _ ≤ x ^ ((3 : ℝ) / 8 + κ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact h1.trans ((div_le_div_of_nonneg_right hU_lo (by positivity)).trans hUeff_lo)
  have hVeff_lo : V / (C_a ^ 2 * E_g ^ 2) ≤ V_eff := by
    dsimp only [V_eff]; rw [Nat.cast_mul]
    have hprod : (g_v : ℝ) * (g_kv : ℝ) ≤ C_a ^ 2 * E_g ^ 2 := by
      calc (g_v : ℝ) * (g_kv : ℝ) ≤ (C_a * E_g) * (C_a * E_g) := by gcongr
        _ = C_a ^ 2 * E_g ^ 2 := by ring
    exact div_le_div_of_nonneg_left hV_pos.le (by positivity) hprod
  have hVeff_hi : V_eff ≤ V := div_le_self hV_pos.le (by exact_mod_cast Nat.mul_pos hgv_pos hg_kv1)
  have hVeff_ge_big : 16 * C_a * E_g ≤ V_eff := by
    have h1 : 16 * C_a * E_g * (C_a ^ 2 * E_g ^ 2) ≤ x ^ ((1 : ℝ) / 10) := by
      calc 16 * C_a * E_g * (C_a ^ 2 * E_g ^ 2) = 16 * C_a ^ 3 * (E_g ^ 3) := by ring
        _ ≤ (1000 * (a.natAbs : ℝ) * C_a ^ 4) * x ^ (12 * κ + 8 * w) := by
            have hE3 : E_g ^ 3 ≤ x ^ (12 * κ + 8 * w) := by
              dsimp only [E_g]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hxpos.le]
              exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
            have hC3 : 16 * C_a ^ 3 ≤ 1000 * (a.natAbs : ℝ) * C_a ^ 4 := by
              have h34 : C_a ^ 3 ≤ C_a ^ 4 := pow_le_pow_right₀ hCa1 (by decide)
              nlinarith only [h34, ha_ge1, pow_nonneg (by linarith only [hCa1] : 0 ≤ C_a) 3]
            exact mul_le_mul hC3 hE3 (by positivity) (by positivity)
        _ ≤ x ^ ((1 : ℝ) / 20) := hX_big1
        _ ≤ x ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    exact ((le_div_iff₀ (by positivity)).mpr (h1.trans hV_lo_x)).trans hVeff_lo
  have hVeff_ge1 : 1 ≤ V_eff := by nlinarith
  have hKj_pos : 0 < K_j := by dsimp only [K_j]; positivity
  have hKjr'_eq : K_j / (r' : ℝ) = K * (2 : ℝ) ^ b_k / (r_eff : ℝ) := by
    dsimp only [K_j]
    have hcast : (g_k : ℝ) * (r' : ℝ) = (r_eff : ℝ) := by exact_mod_cast hgr'_mul
    rw [div_mul_eq_mul_div, div_div, hcast]
  have hKjr'_hi : K_j / (r' : ℝ) ≤ 2 * K := by
    rw [hKjr'_eq]
    have h2bk : (2 : ℝ) ^ b_k ≤ 2 := by rcases hbk with rfl | rfl <;> norm_num
    have hr1 : (1 : ℝ) ≤ (r_eff : ℝ) := by exact_mod_cast hr_eff
    calc K * (2 : ℝ) ^ b_k / (r_eff : ℝ) ≤ K * 2 / 1 := div_le_div₀ (by positivity) (by gcongr) zero_lt_one hr1
      _ = 2 * K := by ring
  have hKjr'_lo : K / (C_a * E_g) ≤ K_j / (r' : ℝ) := by
    rw [hKjr'_eq]
    have h2bk : (1 : ℝ) ≤ (2 : ℝ) ^ b_k := one_le_pow₀ (by norm_num)
    exact div_le_div₀ (by positivity) (le_mul_of_one_le_right hK_pos.le h2bk) (Nat.cast_pos.mpr hr_eff) hreff_le
  -- `a' = a / d_a`:
  let a' : ℤ := a / (d_a : ℤ)
  have hda_dvd_a : (d_a : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hd_a)
  have ha'_ne : a' ≠ 0 := by
    intro h0; apply ha
    have := Int.mul_ediv_cancel' hda_dvd_a
    dsimp only [a'] at h0; rw [h0, mul_zero] at this; exact this.symm
  have ha'_pos : 1 ≤ a'.natAbs := Int.natAbs_pos.mpr ha'_ne
  have ha'_le : (a'.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by
    have hmul : (d_a : ℤ) * a' = a := Int.mul_ediv_cancel' hda_dvd_a
    have habs : d_a * a'.natAbs = a.natAbs := by
      have := congrArg Int.natAbs hmul; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact_mod_cast (show a'.natAbs ≤ a.natAbs by nlinarith)
  -- Apply `norm_stage2Off2Main_le_of_grouped_geom_bound` with uniform `E_blk`!
  set E_unif : ℝ := (1 + |ξ|) ^ 8 * (C_kuz_eff + C_sm_eff + C_triv_eff) *
    (K ^ 2 / U) * x ^ (-ε + 20 * κ + 12 * w + 4 * δ)
  have hEunif_nn : 0 ≤ E_unif := by dsimp only [E_unif, C_kuz_eff, C_sm_eff, C_triv_eff]; positivity
  -- Actually in `norm_stage2Off2Main_le_of_grouped_geom_bound`, `(1 + |y₀|)^{-4}` is OUTSIDE `E_blk`!
  -- So put `(1 + |y₀|)^4 * E_unif` inside `E_blk` and let `(1 + |y₀|)^{-4}` cancel it cleanly!
  let E_blk_fn : ℕ → ℕ → ℕ → ℤ → ℕ → ℤ → ℕ → ℝ := fun j_G b_G _ _ j_M _ _ =>
    let G_hi : ℝ := if b_G = 0 then (3 / 2 : ℝ) * (2 : ℝ) ^ j_G else 2 * (2 : ℝ) ^ j_G
    let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
    (1 + 4 * ((2 : ℝ) ^ j_M) * (K_j / (r' : ℝ)) / (S_ref * U_eff)) ^ 4 * E_unif
  refine (h2B (J_M := J_M) hv0_cop hr_eff hs_r hs_h hgk_pos hr'_pos hg_kv1 ha'_ne
    hUeff_ge1 hVeff_ge1 hB1 hKj_pos (fun v hv => ⟨(hV₁ v hv).2.1, (hV₁ v hv).2.2⟩) hcV E_blk_fn
    (fun j_G b_G g_0 s_m j_M s_n j_N => by dsimp only [E_blk_fn]; positivity) ?_).trans ?_
  swap
  · -- Finish outer sum bound from `h2B`:
    have hinner_cancel : ∀ j_G b_G g_0 s_m j_M s_n j_N,
        let G_hi : ℝ := if b_G = 0 then (3 / 2 : ℝ) * (2 : ℝ) ^ j_G else 2 * (2 : ℝ) ^ j_G
        let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
        (1 + 4 * ((2 : ℝ) ^ j_M) * (K_j / (r' : ℝ)) / (S_ref * U_eff))⁻¹ ^ 4 *
          E_blk_fn j_G b_G g_0 s_m j_M s_n j_N = E_unif := fun j_G b_G g_0 s_m j_M s_n j_N => by
      dsimp only [E_blk_fn]
      have hGhi_pos : 0 < (if b_G = 0 then (3 / 2 : ℝ) * (2 : ℝ) ^ j_G else 2 * (2 : ℝ) ^ j_G) := by
        split_ifs <;> positivity
      have hSref_pos : 0 < ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 /
          (if b_G = 0 then (3 / 2 : ℝ) * (2 : ℝ) ^ j_G else 2 * (2 : ℝ) ^ j_G) := by positivity
      have hpos : 0 < 1 + 4 * ((2 : ℝ) ^ j_M) * (K_j / (r' : ℝ)) /
          (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 /
            (if b_G = 0 then (3 / 2 : ℝ) * (2 : ℝ) ^ j_G else 2 * (2 : ℝ) ^ j_G) * U_eff) := by positivity
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hpos.ne', one_pow, one_mul]
    simp_rw [hinner_cancel]
    have hlog_bd : ∀ j_G ∈ Finset.range (Nat.clog 2 (max 1 ⌊2 * V_eff⌋₊) + 1),
        ∀ b_G ∈ ({(0 : ℕ), 1} : Finset ℕ),
        let G_lo : ℝ := if b_G = 0 then (2 : ℝ) ^ j_G else (3 / 2 : ℝ) * (2 : ℝ) ^ j_G
        let U₀_hi : ℕ := max 1 ⌊2 * V_eff / G_lo⌋₊
        let J_N : ℕ := Nat.clog 2 (max 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊)
        ((J_N + 1 : ℕ) : ℝ) ≤ 4 * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) := by
      intro j_G _ b_G _ G_lo U₀_hi J_N
      have hGlo_ge1 : 1 ≤ G_lo := by dsimp only [G_lo]; split_ifs <;> linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j_G)]
      have hU0_le : (U₀_hi : ℝ) ≤ 2 * V := by
        dsimp only [U₀_hi]; rcases le_total 1 ⌊2 * V_eff / G_lo⌋₊ with h | h
        · rw [max_eq_right h]
          exact (Nat.floor_le (by positivity)).trans ((div_le_self (by positivity) hGlo_ge1).trans (by linarith))
        · rw [max_eq_left h]; push_cast; linarith
      have harg_le : ((max 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊ : ℕ) : ℝ) ≤ 1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ) := by
        rcases le_total 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊ with h | h
        · rw [max_eq_right h]
          refine (Nat.floor_le (by positivity)).trans ?_
          have hVx : V ≤ x := hV_hi_x.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith)).trans_eq (Real.rpow_one x))
          calc 4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)
              ≤ 4 * (a.natAbs : ℝ) * (4 * V) * (2 * V) := by gcongr
            _ = 32 * (a.natAbs : ℝ) * V ^ 2 := by ring
            _ ≤ 1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ) := by
                rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                gcongr; norm_num
        · rw [max_eq_left h]; push_cast
          exact one_le_mul_of_one_le_of_one_le (by linarith only [ha_ge1]) (Real.one_le_rpow hx1 (by norm_num))
      exact clog_two_add_one_le _ (one_le_mul_of_one_le_of_one_le (by linarith only [ha_ge1]) (Real.one_le_rpow hx1 (by norm_num))) harg_le
    have hJG_le : ((Nat.clog 2 (max 1 ⌊2 * V_eff⌋₊) + 1 : ℕ) : ℝ) ≤
        4 * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) := by
      have harg : ((max 1 ⌊2 * V_eff⌋₊ : ℕ) : ℝ) ≤ 1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ) := by
        have hVx : V ≤ x := hV_hi_x.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith)).trans_eq (Real.rpow_one x))
        have hx2 : x ≤ x ^ (2 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one x]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have hx2ge : (1 : ℝ) ≤ x ^ (2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
        have h1000 : x ^ (2 : ℝ) ≤ 1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ) :=
          le_mul_of_one_le_left (by positivity) (by linarith only [ha_ge1])
        rcases le_total 1 ⌊2 * V_eff⌋₊ with h | h
        · rw [max_eq_right h]
          exact (Nat.floor_le (by positivity)).trans (by
            have h2V : 2 * V_eff ≤ 2 * x ^ (2 : ℝ) := by linarith only [hVeff_hi, hVx, hx2]
            have h2a : 2 * x ^ (2 : ℝ) ≤ 1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [ha_ge1]) (by positivity)
            linarith only [h2V, h2a])
        · rw [max_eq_left h]; push_cast; linarith only [hx2ge, h1000]
      exact clog_two_add_one_le _ (one_le_mul_of_one_le_of_one_le (by linarith only [ha_ge1]) (Real.one_le_rpow hx1 (by norm_num))) harg
    have hJM_le : ((J_M + 1 : ℕ) : ℝ) ≤ 4 * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) := by
      have harg : (⌈x ^ ((1 : ℝ) / 2)⌉₊ : ℝ) ≤ 1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ) := by
        have h1 : (⌈x ^ ((1 : ℝ) / 2)⌉₊ : ℝ) ≤ x ^ ((1 : ℝ) / 2) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have h2 : x ^ ((1 : ℝ) / 2) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have h3 : (1 : ℝ) ≤ x ^ (2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
        have h2a : 2 * x ^ (2 : ℝ) ≤ 1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [ha_ge1]) (by positivity)
        linarith only [h1, h2, h3, h2a]
      exact clog_two_add_one_le _ (one_le_mul_of_one_le_of_one_le (by linarith only [ha_ge1]) (Real.one_le_rpow hx1 (by norm_num))) harg
    have hlog_ge1 : 1 ≤ 1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ)) := by
      have h1000 : (1 : ℝ) ≤ 1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [ha_ge1]) (Real.one_le_rpow hx1 (by norm_num))
      linarith only [Real.log_nonneg h1000]
    have hlog_nn : 0 ≤ 1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ)) := by linarith only [hlog_ge1]
    have hsum_bd :
        (∑ j_G ∈ Finset.range (Nat.clog 2 (max 1 ⌊2 * V_eff⌋₊) + 1),
         ∑ b_G ∈ ({(0 : ℕ), 1} : Finset ℕ),
         ∑ _g_0 ∈ Finset.range r_eff,
           let G_lo : ℝ := if b_G = 0 then (2 : ℝ) ^ j_G else (3 / 2 : ℝ) * (2 : ℝ) ^ j_G
           let U₀_hi : ℕ := max 1 ⌊2 * V_eff / G_lo⌋₊
           let J_N : ℕ := Nat.clog 2 (max 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊)
           ∑ _s_m ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ _j_M ∈ Finset.range (J_M + 1),
           ∑ _s_n ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ _j_N ∈ Finset.range (J_N + 1), E_unif) ≤
        512 * (r_eff : ℝ) * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) ^ 3 * E_unif := by
      have hcard2Z : (({(1 : ℤ), -1} : Finset ℤ).card : ℝ) = 2 := by norm_num
      have hcard2N : (({(0 : ℕ), 1} : Finset ℕ).card : ℝ) = 2 := by norm_num
      have hinner : ∀ j_G ∈ Finset.range (Nat.clog 2 (max 1 ⌊2 * V_eff⌋₊) + 1),
          ∀ b_G ∈ ({(0 : ℕ), 1} : Finset ℕ),
          let G_lo : ℝ := if b_G = 0 then (2 : ℝ) ^ j_G else (3 / 2 : ℝ) * (2 : ℝ) ^ j_G
          let U₀_hi : ℕ := max 1 ⌊2 * V_eff / G_lo⌋₊
          let J_N : ℕ := Nat.clog 2 (max 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊)
          (∑ _g_0 ∈ Finset.range r_eff,
            ∑ _s_m ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ _j_M ∈ Finset.range (J_M + 1),
            ∑ _s_n ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ _j_N ∈ Finset.range (J_N + 1), E_unif) ≤
          64 * (r_eff : ℝ) * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) ^ 2 * E_unif := by
        intro j_G hj_G b_G hb_G G_lo U₀_hi J_N
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, hcard2Z]
        have hJN := hlog_bd j_G hj_G b_G hb_G
        calc (r_eff : ℝ) * (2 * (((J_M + 1 : ℕ) : ℝ) * (2 * (((J_N + 1 : ℕ) : ℝ) * E_unif))))
            = 4 * (r_eff : ℝ) * ((J_M + 1 : ℕ) : ℝ) * ((J_N + 1 : ℕ) : ℝ) * E_unif := by ring
          _ ≤ 4 * (r_eff : ℝ) * (4 * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ)))) *
                (4 * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ)))) * E_unif := by gcongr
          _ = 64 * (r_eff : ℝ) * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) ^ 2 * E_unif := by ring
      refine (Finset.sum_le_sum fun j_G hj_G => Finset.sum_le_sum fun b_G hb_G => hinner j_G hj_G b_G hb_G).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, hcard2N]
      calc ((Nat.clog 2 (max 1 ⌊2 * V_eff⌋₊) + 1 : ℕ) : ℝ) *
            (2 * (64 * (r_eff : ℝ) * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) ^ 2 * E_unif))
          ≤ (4 * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ)))) *
            (2 * (64 * (r_eff : ℝ) * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) ^ 2 * E_unif)) := by gcongr
        _ = 512 * (r_eff : ℝ) * (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) ^ 3 * E_unif := by ring
    have hlog3 : (1 + Real.log (1000 * (a.natAbs : ℝ) * x ^ (2 : ℝ))) ^ 3 ≤ x ^ κ :=
      (pow_le_pow_right₀ hlog_ge1 (by decide : 3 ≤ 5)).trans hX_log5
    have hexp_fin : x ^ (3 * κ + 2 * w) * x ^ κ * x ^ (-ε + 20 * κ + 12 * w + 4 * δ) ≤ x ^ (-ε / 2) := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w, δ]; linarith)
    calc C_2B * (K_j / (r' : ℝ)) * _
        ≤ C_2B * (2 * K) * (512 * (C_a * E_g) * (x ^ κ) * E_unif) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hKjr'_hi hC2B.le) (hsum_bd.trans ?_)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => hEunif_nn) (by positivity)
          gcongr
      _ = C_tot * (1 + |ξ|) ^ 8 * (K ^ 3 / U) * (x ^ (3 * κ + 2 * w) * x ^ κ * x ^ (-ε + 20 * κ + 12 * w + 4 * δ)) := by
          dsimp only [C_tot, E_unif, E_g]; ring
      _ ≤ C_tot * (1 + |ξ|) ^ 8 * (K ^ 3 / U) * x ^ (-ε / 2) := by gcongr
  -- Now prove the per-`(j_G, b_G, g_0, s_m, j_M, s_n, j_N)` block bound!
  intro j_G hj_G b_G hb_G g_0 hg_0 Gset hGne G_lo G_hi S_ref U₀_hi J_N
    s_m _ j_M hj_M s_n _ j_N hj_N M_dy N_dy X_geom b_eff ε_kuz W₁ W₂ α_gp η ζ hε_abs hWcases hα_bd
  obtain ⟨g_wit, hg_wit⟩ := hGne
  have hg_wit_G : g_wit ∈ Gset := (Finset.mem_filter.mp hg_wit).1
  have hbG_cases : b_G = 0 ∨ b_G = 1 := by simpa using hb_G
  have hgp_wit := stage2GSet_props hbG_cases hg_wit_G
  have hGlo_pos : 0 < G_lo := by dsimp only [G_lo]; split_ifs <;> positivity
  have hG_le : G_lo ≤ G_hi := by dsimp only [G_lo, G_hi]; split_ifs <;> linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j_G)]
  have hG_rat : G_hi ≤ (3 / 2 : ℝ) * G_lo := by
    dsimp only [G_lo, G_hi]; split_ifs <;> linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j_G)]
  have hG_3V : G_hi ≤ 3 * V_eff := by
    have h1 : (g_wit : ℝ) ≤ 2 * V_eff := (Nat.le_floor_iff (by positivity)).mp hgp_wit.2.1
    linarith [hgp_wit.2.2.1]
  have hGhi_ge1 : 1 ≤ G_hi := by dsimp only [G_hi]; split_ifs <;> linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j_G)]
  have hGhi_pos : 0 < G_hi := by linarith
  have hSref_pos : 0 < S_ref := by dsimp only [S_ref]; positivity
  have hM1 : 1 ≤ M_dy := one_le_pow₀ (by norm_num)
  have hN1 : 1 ≤ N_dy := one_le_pow₀ (by norm_num)
  have hMpos : 0 < M_dy := by linarith
  have hNpos : 0 < N_dy := by linarith
  have hXpos : 0 < X_geom := by dsimp only [X_geom]; positivity
  set U_ref : ℝ := max 1 (V_eff / G_hi)
  have hUref1 : 1 ≤ U_ref := le_max_left 1 _
  have hUref_le_Veff : U_ref ≤ V_eff := max_le hVeff_ge1 (div_le_self (by linarith) hGhi_ge1)
  have hUref_le_V : U_ref ≤ V := hUref_le_Veff.trans hVeff_hi
  have hVG_ge_third : U_ref / 3 ≤ V_eff / G_hi := by
    dsimp only [U_ref]
    rcases le_total 1 (V_eff / G_hi) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, le_div_iff₀ hGhi_pos]; linarith
  -- Exact cancellation `S_ref * U_eff = K * (V_eff / G_hi)`!
  have hSU_eq : S_ref * U_eff = K * (V_eff / G_hi) := by
    dsimp only [S_ref, U_eff, V_eff, K]
    have hcast_gk : (g_u : ℝ) * (g_v : ℝ) = (g_k : ℝ) := by exact_mod_cast hgv_mul
    rw [Nat.cast_mul, Nat.cast_mul, ← hcast_gk]
    field_simp [(Nat.cast_pos.mpr hgu_pos).ne', (Nat.cast_pos.mpr hgv_pos).ne',
      (Nat.cast_pos.mpr hg_kv1).ne', hGhi_pos.ne']
  have hSU_lo : K * U_ref / 3 ≤ S_ref * U_eff := by rw [hSU_eq]; nlinarith only [hVG_ge_third, hK_pos]
  have hSU_hi : S_ref * U_eff ≤ K * U_ref := by
    rw [hSU_eq]; exact mul_le_mul_of_nonneg_left (le_max_right 1 _) hK_pos.le
  -- `S_ref` upper & lower bounds:
  have hSref_lo_Veff : V_eff / 3 ≤ S_ref := by
    dsimp only [S_ref]
    have h1 : (1 : ℝ) ≤ ((g_k * g_kv : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hgk_pos hg_kv1
    have h2 : (1 / 3 : ℝ) ≤ V_eff / G_hi := (le_div_iff₀ hGhi_pos).mpr (by linarith)
    calc V_eff / 3 = 1 * V_eff * (1 / 3) := by ring
      _ ≤ ((g_k * g_kv : ℕ) : ℝ) * V_eff * (V_eff / G_hi) := by gcongr
      _ = ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi := by ring
  have hSref_lo_VU : V_eff * U_ref / 3 ≤ S_ref := by
    dsimp only [S_ref]
    have h1 : (1 : ℝ) ≤ ((g_k * g_kv : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hgk_pos hg_kv1
    calc V_eff * U_ref / 3 = 1 * V_eff * (U_ref / 3) := by ring
      _ ≤ ((g_k * g_kv : ℕ) : ℝ) * V_eff * (V_eff / G_hi) := by gcongr
      _ = ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi := by ring
  have hSref_Ghi : S_ref * G_hi ≤ C_a * E_g * V ^ 2 := by
    dsimp only [S_ref, V_eff]
    rw [div_mul_cancel₀ _ hGhi_pos.ne', Nat.cast_mul, Nat.cast_mul]
    have hcast_gk : (g_u : ℝ) * (g_v : ℝ) = (g_k : ℝ) := by exact_mod_cast hgv_mul
    rw [← hcast_gk]
    have h1 : (g_u : ℝ) * (g_v : ℝ) * (g_kv : ℝ) * (V / ((g_v : ℝ) * (g_kv : ℝ))) ^ 2 =
        (g_u : ℝ) / ((g_v : ℝ) * (g_kv : ℝ)) * V ^ 2 := by
      field_simp [(Nat.cast_pos.mpr hgv_pos).ne', (Nat.cast_pos.mpr hg_kv1).ne']
    rw [h1]
    have hdiv : (g_u : ℝ) / ((g_v : ℝ) * (g_kv : ℝ)) ≤ C_a * E_g :=
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.mul_pos hgv_pos hg_kv1)).trans hgu_le
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg V)
  have hSref_le_x : S_ref ≤ C_a * E_g * V ^ 2 := by
    calc S_ref ≤ S_ref * G_hi := le_mul_of_one_le_right hSref_pos.le hGhi_ge1
      _ ≤ C_a * E_g * V ^ 2 := hSref_Ghi
  have hSref_ge4 : 4 ≤ S_ref := by
    have h16 : 16 ≤ V_eff := (by nlinarith only [hCa1, hEg1] : (16 : ℝ) ≤ 16 * C_a * E_g).trans hVeff_ge_big
    linarith only [hSref_lo_Veff, h16]
  set Q_min : ℝ := max 1 (S_ref / 4)
  have hQmin_eq : Q_min = S_ref / 4 := max_eq_right (by linarith)
  have hrQ : (r_eff : ℝ) ≤ Q_min := by rw [hQmin_eq]; linarith [hSref_lo_Veff, hVeff_ge_big, hreff_le]
  -- `Gset.card ≤ 2 * G_hi` and `Gset.card * U_ref ≤ 6 * V`:
  have hGcard_le : (Gset.card : ℝ) ≤ 2 * G_hi := card_stage2GSet_le r_eff rfl hGhi_ge1
  have hGcard_Sref : S_ref * (Gset.card : ℝ) ≤ 2 * C_a * E_g * V ^ 2 := by
    calc S_ref * (Gset.card : ℝ) ≤ S_ref * (2 * G_hi) := by gcongr
      _ = 2 * (S_ref * G_hi) := by ring
      _ ≤ 2 * (C_a * E_g * V ^ 2) := by gcongr
      _ = 2 * C_a * E_g * V ^ 2 := by ring
  have hGcard_Uref : (Gset.card : ℝ) * U_ref ≤ 6 * V := by
    calc (Gset.card : ℝ) * U_ref ≤ (2 * G_hi) * (3 * (V_eff / G_hi)) := by gcongr; linarith
      _ = 6 * V_eff := by field_simp [hGhi_pos.ne']; ring
      _ ≤ 6 * V := by linarith
  -- `K_B` and `N_dy` bounds:
  set U0_den : ℕ := max 1 ⌊V_eff / G_hi⌋₊
  set K_B : ℝ := max 1 (B / (U0_den : ℝ))
  have hKB1 : 1 ≤ K_B := le_max_left 1 _
  have hB_le_KB : B ≤ K_B * (U0_den : ℝ) := by
    have hU0pos : (0 : ℝ) < (U0_den : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    exact (div_le_iff₀ hU0pos).mp (le_max_right 1 _)
  have hU0_ge_half : U_ref / 2 ≤ (U0_den : ℝ) := by
    dsimp only [U_ref, U0_den]
    rcases le_total 1 (V_eff / G_hi) with h | h
    · rw [max_eq_right h]
      have hfl1 : (1 : ℝ) ≤ (⌊V_eff / G_hi⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast h)
      have hlt : V_eff / G_hi < (⌊V_eff / G_hi⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : (⌊V_eff / G_hi⌋₊ : ℝ) ≤ ((max 1 ⌊V_eff / G_hi⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith
    · rw [max_eq_left h]
      have hge1 : (1 : ℝ) ≤ ((max 1 ⌊V_eff / G_hi⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 _
      linarith
  have hKB_Uref : K_B * U_ref ≤ 8 * V := by
    dsimp only [K_B]
    rw [max_mul_of_nonneg _ _ (by positivity), one_mul]
    refine max_le (by linarith) ?_
    calc B / (U0_den : ℝ) * U_ref ≤ B / (U_ref / 2) * U_ref := by gcongr
      _ = 2 * B := by field_simp [(by linarith : (0 : ℝ) < U_ref).ne']
      _ ≤ 8 * V := by linarith
  have hNdy_le : N_dy ≤ 32 * (a.natAbs : ℝ) * B * U_ref := by
    have hU0hi_le : (U₀_hi : ℝ) ≤ 3 * U_ref := by
      dsimp only [U₀_hi]; rcases le_total 1 ⌊2 * V_eff / G_lo⌋₊ with h | h
      · rw [max_eq_right h]
        refine (Nat.floor_le (by positivity)).trans ?_
        have h1 : 2 * V_eff / G_lo ≤ 3 * (V_eff / G_hi) := by
          rw [show 3 * (V_eff / G_hi) = 3 * V_eff / G_hi by ring, div_le_div_iff₀ hGlo_pos hGhi_pos]
          nlinarith only [hG_rat, hVeff_ge1]
        exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by norm_num))
      · rw [max_eq_left h]; push_cast; linarith
    have hjN_le : j_N ≤ J_N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_N)
    calc N_dy = (2 : ℝ) ^ j_N := rfl
      _ ≤ (2 : ℝ) ^ J_N := pow_le_pow_right₀ (by norm_num) hjN_le
      _ ≤ 2 * ((max 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊ : ℕ) : ℝ) :=
          pow_clog_two_le _ (le_max_left 1 _)
      _ ≤ 2 * (12 * (a.natAbs : ℝ) * B * U_ref) := by
          gcongr
          rcases le_total 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊ with h | h
          · rw [max_eq_right h]
            refine (Nat.floor_le (by positivity)).trans ?_
            calc 4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)
                ≤ 4 * (a.natAbs : ℝ) * B * (3 * U_ref) := by gcongr
              _ = 12 * (a.natAbs : ℝ) * B * U_ref := by ring
          · rw [max_eq_left h]; push_cast
            have h1 : (1 : ℝ) ≤ (a.natAbs : ℝ) * B * U_ref :=
              one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha_ge1 hB1) hUref1
            linarith
      _ ≤ 32 * (a.natAbs : ℝ) * B * U_ref := by
          have hnn : (0 : ℝ) ≤ (a.natAbs : ℝ) * B * U_ref := by positivity
          linarith only [hnn]
  -- Decay factor `y_val := 4 * M_dy * (K_j / r') / (S_ref * U_eff)`:
  set y_val : ℝ := 4 * M_dy * (K_j / (r' : ℝ)) / (S_ref * U_eff)
  have hy_nn : 0 ≤ y_val := by dsimp only [y_val]; positivity
  have hy_lo : 4 * M_dy / (C_a * E_g * U_ref) ≤ y_val := by
    dsimp only [y_val]
    calc 4 * M_dy / (C_a * E_g * U_ref) = 4 * M_dy * (K / (C_a * E_g)) / (K * U_ref) := by
          field_simp [hK_pos.ne', hEg_pos.ne', (by linarith : (0 : ℝ) < C_a).ne', (by linarith : (0 : ℝ) < U_ref).ne']
      _ ≤ 4 * M_dy * (K_j / (r' : ℝ)) / (S_ref * U_eff) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hKjr'_lo (by positivity)) (by positivity) hSU_hi
  have hM_dec : M_dy / (1 + y_val) ≤ C_a * E_g * U_ref := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : M_dy / (C_a * E_g * U_ref) ≤ y_val :=
      (div_le_div_of_nonneg_right (by linarith only [hMpos]) (by positivity)).trans hy_lo
    have h2 : M_dy ≤ y_val * (C_a * E_g * U_ref) := (div_le_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hy_nn, show (0 : ℝ) ≤ C_a * E_g * U_ref by positivity]
  have h1y_ge1 : 1 ≤ 1 + y_val := by linarith
  -- Weight `‖W₁‖ ≤ 1, ‖W₂‖ ≤ 1` helper (for trivial & small-N cases):
  have hW_unit : ∀ W : ℝ → ℂ,
      (W = stage2WeightB B ξ ∨ W = fun t => starRingEnd ℂ (stage2WeightB B ξ t)) →
      ∀ t, ‖W t‖ ≤ 1 := by
    intro W hW t
    have h0 : ‖stage2WeightB B ξ t‖ ≤ 1 := by
      unfold stage2WeightB stage2WeightUnit
      rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_dyadicBump_le_one _
    rcases hW with rfl | rfl
    · exact h0
    · simpa only [RCLike.norm_conj] using h0
  have hW1_bd : ∀ t, ‖W₁ t‖ ≤ 1 := hW_unit W₁ (by rcases hWcases with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h])
  have hW2_bd : ∀ t, ‖W₂ t‖ ≤ 1 := hW_unit W₂ (by rcases hWcases with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h])
  -- Common goal shape: bound `‖stage2GeomBlockGrouped ...‖ ≤ (1 + |η|)^8 * (1 + |ζ|)^10 * ((1 + y_val)^4 * E_unif)`!
  dsimp only [E_blk_fn]
  have hη1 : 1 ≤ (1 + |η|) ^ 8 := one_le_pow₀ (by linarith [abs_nonneg η])
  have hζ1 : 1 ≤ (1 + |ζ|) ^ 10 := one_le_pow₀ (by linarith [abs_nonneg ζ])
  have hξ1 : 1 ≤ (1 + |ξ|) ^ 8 := one_le_pow₀ (by linarith [abs_nonneg ξ])
  -- Split into 3 clean regimes: (1) `M_dy > Q_min`, (2) `N_dy < a'.natAbs`, (3) `M_dy ≤ Q_min ∧ a'.natAbs ≤ N_dy`!
  have hCkuz_nn : 0 ≤ C_kuz_eff := by dsimp only [C_kuz_eff]; positivity
  have hCsm_nn : 0 ≤ C_sm_eff := by dsimp only [C_sm_eff]; positivity
  have hCtriv_nn : 0 ≤ C_triv_eff := by dsimp only [C_triv_eff]; positivity
  by_cases hM_big : Q_min < M_dy
  · -- REGIME 1: `M_dy > Q_min = S_ref / 4` → `stage2GeomBlockGrouped_trivial_bound` + `stage2_regime1_algebra`!
    have htriv := stage2GeomBlockGrouped_trivial_bound hgk_pos hg_kv1 hUeff_ge1 hVeff_ge1
      hGlo_pos hG_le hG_rat hB1 hM1 hN1 hW1_bd hW2_bd
      (fun g hg => let h := stage2GSet_props hbG_cases hg; ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
      (fun g _ p hp => by
        have hf := (Finset.mem_filter.mp hp).2
        exact ⟨(hV₁ _ hf.2.1).2.1, (hV₁ _ hf.2.1).2.2, (hV₁ _ hf.2.2).2.1, (hV₁ _ hf.2.2).2.2⟩)
      hα_bd (r_eff := r_eff) (scale := a'.natAbs) (b_eff := b_eff) (ε_kuz := ε_kuz) (η := η) (ζ := ζ)
    exact htriv.trans (stage2_regime1_algebra hε hε1 rfl rfl rfl hx1 hU_pos hV_pos hB1 hUeff_hi hUeff_ge1
      hGhi_pos hSref_pos hMpos hUref1 hUref_le_Veff hVG_ge_third hSref_lo_VU hQmin_eq hM_big
      (Nat.cast_nonneg _) hGcard_le hCa1 rfl hEg_pos hB_le_V hy_nn hM_dec hCkuz_nn hCsm_nn rfl)
  · push Not at hM_big
    by_cases hN_small : N_dy < (a'.natAbs : ℝ)
    · -- REGIME 2: `N_dy < scale = a'.natAbs` → `stage2GeomBlockGrouped_smallN_weil_bound` + `stage2_regime2_algebra`!
      have hweil := hsmN hgk_pos hg_kv1 ha'_pos hUeff_ge1 hVeff_ge1 hGlo_pos hG_le hG_rat hG_3V
        hKB1 hB1 (by simpa [U0_den, Nat.cast_max] using hB_le_KB) hM1 hN1 hN_small hε_abs hW1_bd hW2_bd
        (fun g hg => let h := stage2GSet_props hbG_cases hg; ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
        (fun g _ p hp => by
          have hf := (Finset.mem_filter.mp hp).2
          exact ⟨hf.1, (hV₁ _ hf.2.1).2.1, (hV₁ _ hf.2.1).2.2, (hV₁ _ hf.2.2).2.1, (hV₁ _ hf.2.2).2.2⟩)
        hα_bd (r_eff := r_eff) (b_eff := b_eff) (η := η) (ζ := ζ)
      exact hweil.trans (stage2_regime2_algebra hε hε1 rfl rfl rfl hx1 hU_lo hU_hi hV_lo_x hV_hi_x
        hUeff_hi hUeff_ge1 hGhi_pos hSref_pos hMpos hUref1 hUref_le_Veff hUref_le_V hVG_ge_third hSref_lo_VU
        hSref_le_x hSU_hi (Nat.cast_nonneg _) hGcard_le hKB1 hKB_Uref hCa1 rfl hEg1
        ha_ge1 (Nat.cast_nonneg _) ha'_le hCsm hy_nn hM_dec hCkuz_nn hCtriv_nn rfl)
    · -- REGIME 3: `M_dy ≤ Q_min` AND `a'.natAbs ≤ N_dy` → `stage2GeomBlockGrouped_kuznetsov_bound` + `stage2_regime3_algebra`!
      push Not at hN_small
      rw [stage2GeomBlockGrouped_odd_filter_eq (fun v hv => (hV₁ v hv).1)]
      have hkuz_app := hkuz (Gset := Gset.filter Odd) (PairsOf := stage2Pairs V₁set V_eff)
        hgk_odd hgkv_odd hgk_pos hg_kv1 hr_eff ha'_pos hVeff_ge1
        hGlo_pos hG_le hG_rat hG_3V hKB1 hB1 (by simpa [U0_den, Nat.cast_max] using hB_le_KB) hrQ hM1 hM_big hN1 hXpos hε_abs hWcases
        (fun g hg => by
          have hf := Finset.mem_filter.mp hg
          have hp := stage2GSet_props hbG_cases hf.1
          exact ⟨hf.2, hp.1, hp.2.2.1, hp.2.2.2.1⟩)
        (fun g _ p hp => by
          have hf := (Finset.mem_filter.mp hp).2
          have hv1 := hV₁ _ hf.2.1; have hv2 := hV₁ _ hf.2.2
          exact ⟨(Nat.odd_mul.mp hv1.1).2, (Nat.odd_mul.mp hv2.1).2, hf.1,
            hv1.2.1, hv1.2.2, hv2.2.1, hv2.2.2⟩)
        (fun g hg p hp => hα_bd g (Finset.mem_filter.mp hg).1 p hp)
        (b_eff := b_eff) (η := η) (ζ := ζ)
      refine hkuz_app.trans ?_
      rw [ite_eq_left hN_small]
      have hGfilt_card : (((Gset.filter Odd).card : ℕ) : ℝ) ≤ (Gset.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact stage2_regime3_algebra hε hε1 rfl rfl rfl hx16 hU_lo hV_lo_x hV_hi_x hK_le_x
        hB1 hB_le_V hB_le_4V hUeff_lo hUeff_ge1 hVeff_lo hSref_pos hSref_lo_VU hSref_le_x
        hQmin_eq (le_max_left 1 _) hM1 hM_big hN1 rfl hUref1 hUref_le_V hSU_lo hSU_hi
        hKB1 hKB_Uref (Nat.cast_nonneg _) (Nat.cast_nonneg _) hGfilt_card hGcard_Sref hGcard_Uref
        (Nat.cast_nonneg _) hreff_le hNdy_le rfl rfl hEg1 ha_ge1 (by exact_mod_cast ha'_pos) ha'_le
        hX_geom_big hX_log5 hCkuz hy_nn hM_dec hCsm_nn hCtriv_nn rfl rfl rfl rfl rfl rfl rfl rfl rfl

end MaynardPascadi.Part2Stage2Assemble
end
