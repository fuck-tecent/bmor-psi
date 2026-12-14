import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage2A
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Stage2MainBound

/-!
`Part2Stage2Assemble`: Master Stage-2 power-saving bound `stage1S1OffSmoothRecip_power_bound`,
combining `stage1S1OffSmoothRecip_le_of_squared_bound`, `stage2Diag2_bound`,
`stage2Off2Zero_bound`, `stage2Off2Tail_bound`, and `stage2_off2Main_power_bound`.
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

set_option maxHeartbeats 2400000 in
/-- Master Stage-2 power-saving bound for `stage1S1OffSmoothRecip`:
combines Stage 2A (`stage1S1OffSmoothRecip_le_of_squared_bound`), `stage2Diag2_bound`,
`stage2Off2Zero_bound`, `stage2Off2Tail_bound` (`N = 20`), and `stage2_off2Main_power_bound`
(Stage 2B + Kuznetsov + small-`N` Weil). -/
theorem stage1S1OffSmoothRecip_power_bound (a : ℤ) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ {R_Q J_H : ℕ} {x Q M U V : ℝ} {Ubox Vbox Kset : Finset ℕ} {α α_U α_V : ℕ → ℝ},
        let κ : ℝ := ε / 1000
        let w : ℝ := ε / 1000
        let K : ℝ := U * V
        let W_pow : ℕ := ⌊x ^ (2 * w)⌋₊
        X₀ ≤ x →
        x ^ ((1 : ℝ) / 2 - ε / 4) ≤ Q → Q ≤ x ^ ((5 : ℝ) / 8 - ε) →
        x ^ ((3 : ℝ) / 8 + κ) ≤ U → U ≤ x ^ ((3 : ℝ) / 8 + 2 * κ) →
        Q / x ^ ((3 : ℝ) / 8) ≤ V → V ≤ (Q / x ^ ((3 : ℝ) / 8)) * x ^ κ →
        (x / K) * x ^ (-2 * w) ≤ M → M ≤ x / K →
        ⌊3 * Q⌋₊ ≤ R_Q →
        (2 : ℝ) ^ J_H ≤ 4 * max 1 (Q / M) * x ^ (2 * κ) →
        (∀ u ∈ Ubox, Odd u ∧ U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U ∧ |α_U u| ≤ 1) →
        (∀ v ∈ Vbox, Odd v ∧ V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V ∧ powPart v ≤ W_pow ∧ |α_V v| ≤ 1) →
        (∀ k ∈ Kset, Odd k ∧ K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * K ∧ |α k| ≤ 1) →
        (∀ p ∈ Ubox ×ˢ Vbox, p.1 * p.2 ∈ Kset) →
        (∀ k ∈ Kset, α k = ∑ p ∈ Ubox ×ˢ Vbox, if p.1 * p.2 = k then α_U p.1 * α_V p.2 else 0) →
        ‖stage1S1OffSmoothRecip R_Q J_H Q M Kset α a‖ ≤
          C * (M / Q) * K ^ 2 * x ^ (-ε / 5) := by
  set κ : ℝ := ε / 1000
  set w : ℝ := ε / 1000
  set δ : ℝ := ε / 20000
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have ha_ge1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
  obtain ⟨C_2A, hC2A, h2A⟩ := stage1S1OffSmoothRecip_le_of_squared_bound
  obtain ⟨C_z, hCz, hzero⟩ := stage2Off2Zero_bound hδ_pos
  obtain ⟨C_tail, hCtail, htail⟩ := stage2Off2Tail_bound (N := 20) (by decide)
  obtain ⟨C_main, hCmain, X₀_main, hX0_main16, hmain⟩ := stage2_off2Main_power_bound a ha hε hε1
  have hev : ∀ᶠ x : ℝ in atTop,
      X₀_main ≤ x ∧
      (64 * (a.natAbs : ℝ)) * x ^ (6 * κ + 2 * w) ≤ x ^ ((1 : ℝ) / 10) ∧
      2 * (1 + Real.log (16 * x ^ (2 : ℝ))) ≤ x ^ κ := by
    have h1 : ∀ᶠ x : ℝ in atTop, (64 * (a.natAbs : ℝ)) * x ^ (6 * κ + 2 * w) ≤ x ^ ((1 : ℝ) / 10) := by
      have hexp : 0 < (1 : ℝ) / 10 - (6 * κ + 2 * w) := by dsimp only [κ, w]; linarith
      filter_upwards [(tendsto_rpow_atTop hexp).eventually_ge_atTop (64 * (a.natAbs : ℝ)),
        eventually_ge_atTop (16 : ℝ)] with x hx hx16
      calc (64 * (a.natAbs : ℝ)) * x ^ (6 * κ + 2 * w)
          ≤ x ^ ((1 : ℝ) / 10 - (6 * κ + 2 * w)) * x ^ (6 * κ + 2 * w) := by gcongr
        _ = x ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have h2 : ∀ᶠ x : ℝ in atTop, 2 * (1 + Real.log (16 * x ^ (2 : ℝ))) ≤ x ^ κ := by
      have hlo := (isLittleO_log_rpow_rpow_atTop 1 (show (0 : ℝ) < κ / 2 by positivity)).bound
        (show (0 : ℝ) < 1 by norm_num)
      have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < κ / 2 by positivity)).eventually_ge_atTop
        (2 * (3 + Real.log 16))
      filter_upwards [hlo, hpow, eventually_ge_atTop (3 : ℝ)] with x hx1 hx2 hx3
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have h1log : (1 : ℝ) ≤ Real.log x := by
        have := Real.exp_one_lt_d9
        linarith [Real.log_lt_log (Real.exp_pos 1) (by linarith : Real.exp 1 < x), Real.log_exp 1]
      have hlog1 : 2 * (1 + Real.log (16 * x ^ (2 : ℝ))) ≤ (2 * (3 + Real.log 16)) * Real.log x := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith)]
        have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
        nlinarith
      rw [Real.rpow_one, Real.norm_of_nonneg hlog_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx1
      calc 2 * (1 + Real.log (16 * x ^ (2 : ℝ)))
          ≤ (2 * (3 + Real.log 16)) * Real.log x := hlog1
        _ ≤ x ^ (κ / 2) * x ^ (κ / 2) := mul_le_mul hx2 hx1 hlog_pos.le (by positivity)
        _ = x ^ κ := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
    filter_upwards [eventually_ge_atTop X₀_main, h1, h2] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀_raw, hX₀_raw⟩ := hev
  set X₀ : ℝ := max 16 (max X₀_main X₀_raw)
  obtain ⟨C_sq, hCsq_eq⟩ : ∃ c : ℝ, c = 16128 + 128 * C_z * (a.natAbs : ℝ) ^ 2 + C_main +
    C_tail * 1024 * (a.natAbs : ℝ) * (96 * (a.natAbs : ℝ)) ^ 19 := ⟨_, rfl⟩
  have hCsq_pos : 0 < C_sq := by rw [hCsq_eq]; positivity
  obtain ⟨C_fin, hCfin_eq⟩ : ∃ c : ℝ, c = C_2A * 4 * (8 * (a.natAbs : ℝ) * 2 * 8 * 8 * 8 * (8 * (a.natAbs : ℝ)) *
    (8 * (a.natAbs : ℝ)) * 2 * 2) * Real.sqrt C_sq := ⟨_, rfl⟩
  have hCfin_pos : 0 < C_fin := by rw [hCfin_eq]; positivity
  refine ⟨C_fin, hCfin_pos, X₀, le_max_left 16 _, ?_⟩
  intro R_Q J_H x Q M U V Ubox Vbox Kset α α_U α_V _ _ K W_pow
    hxX0 hQ_lo hQ_hi hU_lo hU_hi hV_lo hV_hi hM_lo hM_hi hRQ hJH_hi
    hUbox hVbox hKset hUV_in hα_eq
  obtain ⟨hx_main, hx_64, hx_log⟩ := hX₀_raw x ((le_max_right _ _).trans ((le_max_right 16 _).trans hxX0))
  have hx16 : (16 : ℝ) ≤ x := (le_max_left 16 _).trans hxX0
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  -- Basic parameter inequalities:
  have hQ_pos : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hQ_lo
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hU_lo
  have hQ1 : 1 ≤ Q := (Real.one_le_rpow hx1 (by linarith)).trans hQ_lo
  have hU1 : 1 ≤ U := (Real.one_le_rpow hx1 (by positivity)).trans hU_lo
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
  have hV1 : 1 ≤ V := (Real.one_le_rpow hx1 (by norm_num)).trans hV_lo_x
  have hV_pos : 0 < V := by linarith
  have hK_pos : 0 < K := mul_pos hU_pos hV_pos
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
          rw [Real.rpow_add hxpos]; field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
          rw [← Real.rpow_add hxpos]; congr 1; ring
  have hK_le_x : K ≤ x := by
    calc K ≤ Q * x ^ (3 * κ) := hK_hi_Q
      _ ≤ x ^ ((5 : ℝ) / 8 - ε) * x ^ (3 * κ) := by gcongr
      _ = x ^ ((5 : ℝ) / 8 - ε + 3 * κ) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith)
      _ = x := Real.rpow_one x
  have hQK : Q ≤ 2 * K := by
    have h1 : Q ≤ Q * x ^ κ := le_mul_of_one_le_right hQ_pos.le (Real.one_le_rpow hx1 hκ_pos.le)
    linarith
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (x / K) * x ^ (-2 * w) := by
      have hK_hi : K ≤ x ^ ((5 : ℝ) / 8) := by
        calc K ≤ x ^ ((5 : ℝ) / 8 - ε + 3 * κ) := by
              calc K ≤ Q * x ^ (3 * κ) := hK_hi_Q
                _ ≤ x ^ ((5 : ℝ) / 8 - ε) * x ^ (3 * κ) := by gcongr
                _ = x ^ ((5 : ℝ) / 8 - ε + 3 * κ) := (Real.rpow_add hxpos _ _).symm
          _ ≤ x ^ ((5 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith)
      calc (1 : ℝ) ≤ x ^ ((3 : ℝ) / 8 - 2 * w) := Real.one_le_rpow hx1 (by dsimp only [w]; linarith)
        _ = (x / x ^ ((5 : ℝ) / 8)) * x ^ (-2 * w) := by
            have h1 : x ^ ((3 : ℝ) / 8 - 2 * w) = x ^ ((1 : ℝ) - 5 / 8) * x ^ (-2 * w) := by
              rw [← Real.rpow_add hxpos]; congr 1; ring
            rw [h1, Real.rpow_sub hxpos, Real.rpow_one]
        _ ≤ (x / K) * x ^ (-2 * w) := by gcongr
    exact h1.trans hM_lo
  have hM_pos : 0 < M := by linarith
  have hWp1 : 1 ≤ W_pow := by
    dsimp only [W_pow]
    exact Nat.le_floor (by exact_mod_cast Real.one_le_rpow hx1 (by positivity))
  have hWp_le : (W_pow : ℝ) ≤ x ^ (2 * w) := Nat.floor_le (by positivity)
  have hKQ_hi : K / Q ≤ x ^ (3 * κ) := (div_le_iff₀ hQ_pos).mpr (by linarith [hK_hi_Q])
  have hQM_le : max 1 (Q / M) ≤ V * x ^ (-ε + 3 * κ + 2 * w) := by
    have h1V : 1 ≤ V * x ^ (-ε + 3 * κ + 2 * w) := by
      calc (1 : ℝ) ≤ x ^ ((1 : ℝ) / 10 + (-ε + 3 * κ + 2 * w)) :=
            Real.one_le_rpow hx1 (by dsimp only [κ, w]; linarith)
        _ = x ^ ((1 : ℝ) / 10) * x ^ (-ε + 3 * κ + 2 * w) := Real.rpow_add hxpos _ _
        _ ≤ V * x ^ (-ε + 3 * κ + 2 * w) := by gcongr
    refine max_le h1V ?_
    have hM_lo' : x ^ (1 - 2 * w) / K ≤ M := by
      refine (le_of_eq ?_).trans hM_lo
      rw [Real.rpow_sub hxpos, Real.rpow_one, show (-2 : ℝ) * w = -(2 * w) by ring, Real.rpow_neg hxpos.le]; ring
    calc Q / M ≤ Q / (x ^ (1 - 2 * w) / K) := div_le_div_of_nonneg_left hQ_pos.le (by positivity) hM_lo'
      _ = Q * K / x ^ (1 - 2 * w) := by field_simp [hK_pos.ne', (Real.rpow_pos_of_pos hxpos _).ne']
      _ ≤ Q * (Q * x ^ (3 * κ)) / x ^ (1 - 2 * w) := by gcongr
      _ = (Q / x ^ ((3 : ℝ) / 8)) * (Q / x ^ ((5 : ℝ) / 8)) * x ^ (3 * κ + 2 * w) := by
          have h1 : x ^ ((3 : ℝ) / 8) * x ^ ((5 : ℝ) / 8) = x := by
            rw [← Real.rpow_add hxpos, show (3 : ℝ) / 8 + 5 / 8 = 1 by norm_num, Real.rpow_one]
          rw [div_mul_div_comm, h1, Real.rpow_sub hxpos, Real.rpow_one, Real.rpow_add hxpos]
          field_simp [(Real.rpow_pos_of_pos hxpos _).ne', hxpos.ne']
      _ ≤ V * (x ^ ((5 : ℝ) / 8 - ε) / x ^ ((5 : ℝ) / 8)) * x ^ (3 * κ + 2 * w) := by gcongr
      _ = V * x ^ (-ε + 3 * κ + 2 * w) := by
          rw [← Real.rpow_sub hxpos, show (5 : ℝ) / 8 - ε - 5 / 8 = -ε by ring,
            mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
  -- Apply `stage1S1OffSmoothRecip_le_of_squared_bound` with uniform `E_sq := C_sq * (K^3 / U) * x^(-ε / 2)`:
  obtain ⟨E_sq_val, hEsq_eq⟩ : ∃ c : ℝ, c = C_sq * (K ^ 3 / U) * x ^ (-ε / 2) := ⟨_, rfl⟩
  have hEsq_nn : 0 ≤ E_sq_val := by rw [hEsq_eq]; positivity
  refine (h2A hQ1 hM1 hU1 hV1 hQK hRQ ha hWp1 hUbox hVbox hKset hUV_in hα_eq
    (fun _ _ _ _ _ _ _ _ _ _ => E_sq_val) (fun _ _ _ _ _ _ _ _ _ _ => hEsq_nn) ?_).trans ?_
  swap
  · -- Evaluate the outer 10-fold sum from `h2A`:
    have hrt_bd : ∀ g_u g_k : ℕ, 1 ≤ g_u → 1 ≤ g_k →
        Real.sqrt ((U / (g_u : ℝ)) * (K / (g_k : ℝ))) * Real.sqrt E_sq_val ≤
        Real.sqrt C_sq * K ^ 2 * x ^ (-ε / 4) := fun g_u g_k hgu hgk => by
      have hgu1 : (1 : ℝ) ≤ (g_u : ℝ) := by exact_mod_cast hgu
      have hgk1 : (1 : ℝ) ≤ (g_k : ℝ) := by exact_mod_cast hgk
      have hUK : (U / (g_u : ℝ)) * (K / (g_k : ℝ)) ≤ U * K :=
        mul_le_mul (div_le_self hU_pos.le hgu1) (div_le_self hK_pos.le hgk1) (by positivity) hU_pos.le
      calc Real.sqrt ((U / (g_u : ℝ)) * (K / (g_k : ℝ))) * Real.sqrt E_sq_val
          ≤ Real.sqrt (U * K) * Real.sqrt E_sq_val := by gcongr
        _ = Real.sqrt (U * K * E_sq_val) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (C_sq * (K ^ 2) ^ 2 * (x ^ (-ε / 4)) ^ 2) := by
            apply congrArg Real.sqrt
            rw [hEsq_eq, ← Real.rpow_natCast (x ^ (-ε / 4)) 2, ← Real.rpow_mul hxpos.le,
              show (-ε / 4) * ((2 : ℕ) : ℝ) = -ε / 2 by push_cast; ring]
            exact (fun u k c t (hu : u ≠ 0) => by field_simp [hu]) U K C_sq (x ^ (-ε / 2)) hU_pos.ne'
        _ = Real.sqrt C_sq * K ^ 2 * x ^ (-ε / 4) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (sq_nonneg K), Real.sqrt_sq (by positivity)]
    have hJH1 : ((J_H + 1 : ℕ) : ℝ) ≤ x ^ κ := by
      have h2J : (2 : ℝ) ^ J_H ≤ 16 * x ^ (2 : ℝ) := by
        refine hJH_hi.trans ?_
        have hVx : V ≤ x := hV_hi_x.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith)).trans_eq (Real.rpow_one x))
        have h1 : max 1 (Q / M) * x ^ (2 * κ) ≤ V * x ^ (-ε + 5 * κ + 2 * w) := by
          calc max 1 (Q / M) * x ^ (2 * κ) ≤ (V * x ^ (-ε + 3 * κ + 2 * w)) * x ^ (2 * κ) := by gcongr
            _ = V * x ^ (-ε + 5 * κ + 2 * w) := by rw [mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
        have h2 : x ^ (-ε + 5 * κ + 2 * w) ≤ 1 := by
          rw [← Real.rpow_zero x]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith)
        have hx2 : x ≤ x ^ (2 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one x]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        calc 4 * max 1 (Q / M) * x ^ (2 * κ) = 4 * (max 1 (Q / M) * x ^ (2 * κ)) := by ring
          _ ≤ 4 * (V * 1) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hV_pos.le)) (by norm_num)
          _ ≤ 16 * x ^ (2 : ℝ) := by linarith only [hVx, hx2, hxpos]
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hJ_le : (J_H : ℝ) ≤ 2 * Real.log (16 * x ^ (2 : ℝ)) := by
        have hlog := Real.log_le_log (by positivity) h2J
        rw [Real.log_pow] at hlog
        nlinarith only [hlog, hlog2, show (0 : ℝ) ≤ (J_H : ℝ) from Nat.cast_nonneg J_H]
      have h1 : ((J_H + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (16 * x ^ (2 : ℝ))) := by push_cast; linarith only [hJ_le]
      exact h1.trans hx_log
    have hcard_bd :
        (∑ d_a ∈ a.natAbs.divisors, ∑ _s_r ∈ ({(1 : ℤ), -1} : Finset ℤ),
         ∑ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊, ∑ g_k ∈ r_nat.divisors, ∑ g_u ∈ g_k.divisors,
         ∑ _g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow),
         ∑ _v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a)),
         ∑ _b_k ∈ ({(0 : ℕ), 1} : Finset ℕ), ∑ _s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
         ∑ _j_B ∈ Finset.range (J_H + 1),
           Real.sqrt ((U / (g_u : ℝ)) * (K / (g_k : ℝ))) * Real.sqrt E_sq_val) ≤
        (8 * (a.natAbs : ℝ) * 2 * 8 * 8 * 8 * (8 * (a.natAbs : ℝ)) * (8 * (a.natAbs : ℝ)) * 2 * 2) *
          x ^ (16 * κ + 2 * w) * (Real.sqrt C_sq * K ^ 2 * x ^ (-ε / 4)) := by
      obtain ⟨B_item, hBitem_eq⟩ : ∃ b : ℝ, b = Real.sqrt C_sq * K ^ 2 * x ^ (-ε / 4) := ⟨_, rfl⟩
      have hB_nn : 0 ≤ B_item := by rw [hBitem_eq]; positivity
      have hcard2Z : (({(1 : ℤ), -1} : Finset ℤ).card : ℝ) = 2 := by norm_num
      have hcard2N : (({(0 : ℕ), 1} : Finset ℕ).card : ℝ) = 2 := by norm_num
      have hfl_r : (⌊8 * K / Q⌋₊ : ℝ) ≤ 8 * x ^ (3 * κ) :=
        (Nat.floor_le (by positivity)).trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hKQ_hi (by norm_num))
      have hstep :
          (∑ d_a ∈ a.natAbs.divisors, ∑ _s_r ∈ ({(1 : ℤ), -1} : Finset ℤ),
           ∑ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊, ∑ g_k ∈ r_nat.divisors, ∑ g_u ∈ g_k.divisors,
           ∑ _g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow),
           ∑ _v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a)),
           ∑ _b_k ∈ ({(0 : ℕ), 1} : Finset ℕ), ∑ _s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
           ∑ _j_B ∈ Finset.range (J_H + 1),
             Real.sqrt ((U / (g_u : ℝ)) * (K / (g_k : ℝ))) * Real.sqrt E_sq_val) ≤
          ∑ d_a ∈ a.natAbs.divisors, ∑ _s_r ∈ ({(1 : ℤ), -1} : Finset ℤ),
           ∑ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊, ∑ g_k ∈ r_nat.divisors, ∑ g_u ∈ g_k.divisors,
           ∑ _g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow),
           ∑ _v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a)),
           ∑ _b_k ∈ ({(0 : ℕ), 1} : Finset ℕ), ∑ _s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
           ∑ _j_B ∈ Finset.range (J_H + 1), B_item :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun g_k hgk => Finset.sum_le_sum fun g_u hgu =>
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                (hrt_bd g_u g_k (Nat.pos_of_mem_divisors hgu) (Nat.pos_of_mem_divisors hgk)).trans_eq hBitem_eq.symm
      refine hstep.trans ?_
      have hinner : ∀ d_a ∈ a.natAbs.divisors, ∀ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊,
          (∑ g_k ∈ r_nat.divisors, ∑ _g_u ∈ g_k.divisors,
           ∑ _g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow),
           ∑ _v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a)),
           ∑ _b_k ∈ ({(0 : ℕ), 1} : Finset ℕ), ∑ _s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
           ∑ _j_B ∈ Finset.range (J_H + 1), B_item) ≤
          (8 * 8 * (8 * (a.natAbs : ℝ)) * (8 * (a.natAbs : ℝ)) * 2 * 2) *
            x ^ (13 * κ + 2 * w) * B_item := fun d_a hd_a r_nat hr_nat => by
        have hd_le : (d_a : ℝ) ≤ (a.natAbs : ℝ) := by
          exact_mod_cast Nat.le_of_dvd ha_pos (Nat.dvd_of_mem_divisors hd_a)
        have hr_le : (r_nat : ℝ) ≤ 8 * x ^ (3 * κ) :=
          (show (r_nat : ℝ) ≤ (⌊8 * K / Q⌋₊ : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hr_nat).2).trans hfl_r
        have hda_card : (r_nat.divisors.card : ℝ) ≤ 8 * x ^ (3 * κ) :=
          (show (r_nat.divisors.card : ℝ) ≤ (r_nat : ℝ) by
            exact_mod_cast (Finset.card_le_card (show r_nat.divisors ⊆ Finset.Icc 1 r_nat from fun d hd =>
              Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Finset.mem_Icc.mp hr_nat).1 (Nat.dvd_of_mem_divisors hd)⟩)).trans_eq (by simp)).trans hr_le
        have hgk_each : ∀ g_k ∈ r_nat.divisors, (g_k.divisors.card : ℝ) ≤ 8 * x ^ (3 * κ) := fun g_k hgk => by
          have hgk_le : (g_k : ℝ) ≤ (r_nat : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (Finset.mem_Icc.mp hr_nat).1 (Nat.dvd_of_mem_divisors hgk)
          have hc : (g_k.divisors.card : ℝ) ≤ (g_k : ℝ) := by
            exact_mod_cast (Finset.card_le_card (show g_k.divisors ⊆ Finset.Icc 1 g_k from fun d hd =>
              Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Nat.pos_of_mem_divisors hgk) (Nat.dvd_of_mem_divisors hd)⟩)).trans_eq (by simp)
          exact hc.trans (hgk_le.trans hr_le)
        have hv0_le : ((((Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a))).card : ℕ) : ℝ) ≤
            8 * (a.natAbs : ℝ) * x ^ (3 * κ) := by
          have h1 : (((Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a))).card : ℝ) ≤
              ((r_nat * d_a : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
          refine h1.trans ?_
          rw [Nat.cast_mul]
          calc (r_nat : ℝ) * (d_a : ℝ) ≤ (8 * x ^ (3 * κ)) * (a.natAbs : ℝ) := by gcongr
            _ = 8 * (a.natAbs : ℝ) * x ^ (3 * κ) := by ring
        have hgkv_le : (((Finset.Icc 1 (r_nat * d_a * W_pow)).card : ℕ) : ℝ) ≤
            8 * (a.natAbs : ℝ) * x ^ (3 * κ + 2 * w) := by
          rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_mul]
          calc (r_nat : ℝ) * (d_a : ℝ) * (W_pow : ℝ)
              ≤ (8 * x ^ (3 * κ)) * (a.natAbs : ℝ) * x ^ (2 * w) := by gcongr
            _ = 8 * (a.natAbs : ℝ) * (x ^ (3 * κ) * x ^ (2 * w)) := by ring
            _ = 8 * (a.natAbs : ℝ) * x ^ (3 * κ + 2 * w) := by rw [← Real.rpow_add hxpos]
        simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, hcard2Z, hcard2N]
        have hsum_gk : (∑ g_k ∈ r_nat.divisors, (g_k.divisors.card : ℝ)) ≤ (8 * x ^ (3 * κ)) * (8 * x ^ (3 * κ)) := by
          calc (∑ g_k ∈ r_nat.divisors, (g_k.divisors.card : ℝ))
              ≤ ∑ _g_k ∈ r_nat.divisors, (8 * x ^ (3 * κ)) := Finset.sum_le_sum hgk_each
            _ = (r_nat.divisors.card : ℝ) * (8 * x ^ (3 * κ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (8 * x ^ (3 * κ)) * (8 * x ^ (3 * κ)) := by gcongr
        rw [← Finset.sum_mul]
        calc (∑ g_k ∈ r_nat.divisors, (g_k.divisors.card : ℝ)) *
              (((Finset.Icc 1 (r_nat * d_a * W_pow)).card : ℝ) *
                ((((Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a))).card : ℝ) *
                  (2 * (2 * (((J_H + 1 : ℕ) : ℝ) * B_item)))))
            ≤ ((8 * x ^ (3 * κ)) * (8 * x ^ (3 * κ))) *
              ((8 * (a.natAbs : ℝ) * x ^ (3 * κ + 2 * w)) *
                ((8 * (a.natAbs : ℝ) * x ^ (3 * κ)) *
                  (2 * (2 * (x ^ κ * B_item))))) := by gcongr
          _ = (8 * 8 * (8 * (a.natAbs : ℝ)) * (8 * (a.natAbs : ℝ)) * 2 * 2) *
                (x ^ (3 * κ) * x ^ (3 * κ) * x ^ (3 * κ + 2 * w) * x ^ (3 * κ) * x ^ κ) * B_item := by ring
          _ = (8 * 8 * (8 * (a.natAbs : ℝ)) * (8 * (a.natAbs : ℝ)) * 2 * 2) *
                x ^ (13 * κ + 2 * w) * B_item := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
              congr 3; ring
      have hda_card_le : (a.natAbs.divisors.card : ℝ) ≤ 8 * (a.natAbs : ℝ) := by
        have h1 : (a.natAbs.divisors.card : ℝ) ≤ (a.natAbs : ℝ) := by
          exact_mod_cast (Finset.card_le_card (show a.natAbs.divisors ⊆ Finset.Icc 1 a.natAbs from fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd ha_pos (Nat.dvd_of_mem_divisors hd)⟩)).trans_eq (by simp)
        linarith
      refine (Finset.sum_le_sum fun d_a hd_a => Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum fun r_nat hr_nat => hinner d_a hd_a r_nat hr_nat).trans ?_
      simp_rw [Finset.sum_const, nsmul_eq_mul, hcard2Z, Nat.card_Icc, Nat.add_sub_cancel]
      calc (a.natAbs.divisors.card : ℝ) * (2 * ((⌊8 * K / Q⌋₊ : ℝ) *
            ((8 * 8 * (8 * (a.natAbs : ℝ)) * (8 * (a.natAbs : ℝ)) * 2 * 2) * x ^ (13 * κ + 2 * w) * B_item)))
          ≤ (8 * (a.natAbs : ℝ)) * (2 * ((8 * x ^ (3 * κ)) *
            ((8 * 8 * (8 * (a.natAbs : ℝ)) * (8 * (a.natAbs : ℝ)) * 2 * 2) * x ^ (13 * κ + 2 * w) * B_item))) := by gcongr
        _ = (8 * (a.natAbs : ℝ) * 2 * 8 * 8 * 8 * (8 * (a.natAbs : ℝ)) * (8 * (a.natAbs : ℝ)) * 2 * 2) *
              (x ^ (3 * κ) * x ^ (13 * κ + 2 * w)) * B_item := by ring
        _ = _ := by rw [← Real.rpow_add hxpos, hBitem_eq]; congr 3; ring
    have h1KQ2 : (1 + K / Q) ^ 2 ≤ 4 * x ^ (6 * κ) := by
      have h1 : 1 + K / Q ≤ 2 * x ^ (3 * κ) := by
        have : 1 ≤ x ^ (3 * κ) := Real.one_le_rpow hx1 (by positivity)
        linarith [hKQ_hi]
      calc (1 + K / Q) ^ 2 ≤ (2 * x ^ (3 * κ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 * (x ^ (3 * κ)) ^ (2 : ℕ) := by ring
        _ = 4 * x ^ (6 * κ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; congr 2; push_cast; ring
    have hexp_fin : x ^ (6 * κ) * x ^ (16 * κ + 2 * w) * x ^ (-ε / 4) ≤ x ^ (-ε / 5) := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith)
    calc C_2A * (M / Q) * (1 + K / Q) ^ 2 * _
        ≤ C_2A * (M / Q) * (4 * x ^ (6 * κ)) *
            ((8 * (a.natAbs : ℝ) * 2 * 8 * 8 * 8 * (8 * (a.natAbs : ℝ)) * (8 * (a.natAbs : ℝ)) * 2 * 2) *
              x ^ (16 * κ + 2 * w) * (Real.sqrt C_sq * K ^ 2 * x ^ (-ε / 4))) := by gcongr
      _ = C_fin * (M / Q) * K ^ 2 * (x ^ (6 * κ) * x ^ (16 * κ + 2 * w) * x ^ (-ε / 4)) := by
          rw [hCfin_eq]
          exact (fun c2 mq x6 f x16 rt k2 xm : ℝ => by ring)
            C_2A (M / Q) (x ^ (6 * κ))
            (8 * (a.natAbs : ℝ) * 2 * 8 * 8 * 8 * (8 * (a.natAbs : ℝ)) * (8 * (a.natAbs : ℝ)) * 2 * 2)
            (x ^ (16 * κ + 2 * w)) (Real.sqrt C_sq) (K ^ 2) (x ^ (-ε / 4))
      _ ≤ C_fin * (M / Q) * K ^ 2 * x ^ (-ε / 5) := by gcongr
  -- Now prove the per-tuple `stage2SquaredSum` bound!
  intro d_a hd_a s_r hs_r r_nat hr_nat r_eff g_k hgk g_u hgu g_v r' g_kv hgkv v_0 hv0 b_k hbk s_h hsh j_B hjB
    U_eff K_j B V₁set hcond ξ c_V hcV
  rcases hcond with ⟨hgk_odd, hgkv_odd, _, _, _, _, _, _⟩
  have hd_a_pos : 1 ≤ d_a := Nat.pos_of_mem_divisors hd_a
  have hr_nat1 : 1 ≤ r_nat := (Finset.mem_Icc.mp hr_nat).1
  have hr_nat_hi : r_nat ≤ ⌊8 * K / Q⌋₊ := (Finset.mem_Icc.mp hr_nat).2
  have hgk_pos : 1 ≤ g_k := Nat.pos_of_mem_divisors hgk
  have hgu_pos : 1 ≤ g_u := Nat.pos_of_mem_divisors hgu
  have hgv_mul : g_u * g_v = g_k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hgu)
  have hgv_pos : 1 ≤ g_v := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hgv_mul; omega)
  have hr_eff_pos : 1 ≤ r_eff := Nat.mul_pos hr_nat1 hd_a_pos
  have hgk_dvd_reff : g_k ∣ r_eff := dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hgk) d_a
  have hgr_mul : g_k * r' = r_eff := Nat.mul_div_cancel' hgk_dvd_reff
  have hr'_pos : 1 ≤ r' := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hgr_mul; omega)
  have hgkv1 : 1 ≤ g_kv := (Finset.mem_Icc.mp hgkv).1
  have hgkv_hi : g_kv ≤ r_eff * W_pow := (Finset.mem_Icc.mp hgkv).2
  have hv0_cop : v_0.Coprime r_eff := (Finset.mem_filter.mp hv0).2
  have hsr_cases : s_r = 1 ∨ s_r = -1 := by simpa using hs_r
  have hsh_cases : s_h = 1 ∨ s_h = -1 := by simpa using hsh
  have hbk_cases : b_k = 0 ∨ b_k = 1 := by simpa using hbk
  have hda_dvd_a : (d_a : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hd_a)
  set a' : ℤ := a / (d_a : ℤ)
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
  set V_eff : ℝ := V / ((g_v * g_kv : ℕ) : ℝ)
  have hV₁_all := stage2V1Set_props (r_eff := r_eff) (v_0 := v_0) hgv_pos hgkv1 hV_pos
    (fun v hv => ⟨(hVbox v hv).1, (hVbox v hv).2.1, (hVbox v hv).2.2.1⟩)
  -- Check `1 ≤ U_eff`, `1 ≤ V_eff`, `1 ≤ B ≤ 4 * V * x^(-ε + 5κ + 2w)`, `0 < K_j ≤ 2 * K`:
  have hr_nat_le : (r_nat : ℝ) ≤ 8 * x ^ (3 * κ) :=
    (show (r_nat : ℝ) ≤ (⌊8 * K / Q⌋₊ : ℝ) by exact_mod_cast hr_nat_hi).trans
      ((Nat.floor_le (by positivity)).trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hKQ_hi (by norm_num)))
  have hda_le : (d_a : ℝ) ≤ (a.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd ha_pos (Nat.dvd_of_mem_divisors hd_a)
  have hreff_le : (r_eff : ℝ) ≤ 8 * (a.natAbs : ℝ) * x ^ (3 * κ) := by
    dsimp only [r_eff]; rw [Nat.cast_mul]
    calc (r_nat : ℝ) * (d_a : ℝ) ≤ (8 * x ^ (3 * κ)) * (a.natAbs : ℝ) := by gcongr
      _ = 8 * (a.natAbs : ℝ) * x ^ (3 * κ) := by ring
  have hgk_le : (g_k : ℝ) ≤ 8 * x ^ (3 * κ) :=
    (show (g_k : ℝ) ≤ (r_nat : ℝ) by exact_mod_cast Nat.le_of_dvd hr_nat1 (Nat.dvd_of_mem_divisors hgk)).trans hr_nat_le
  have hgu_le : (g_u : ℝ) ≤ 8 * x ^ (3 * κ) :=
    (show (g_u : ℝ) ≤ (g_k : ℝ) by exact_mod_cast Nat.le_of_dvd hgk_pos (Nat.dvd_of_mem_divisors hgu)).trans hgk_le
  have hgv_le : (g_v : ℝ) ≤ 8 * x ^ (3 * κ) :=
    (show (g_v : ℝ) ≤ (g_k : ℝ) by exact_mod_cast Nat.div_le_self g_k g_u).trans hgk_le
  have hgkv_le : (g_kv : ℝ) ≤ 8 * (a.natAbs : ℝ) * x ^ (3 * κ + 2 * w) := by
    calc (g_kv : ℝ) ≤ ((r_eff * W_pow : ℕ) : ℝ) := by exact_mod_cast hgkv_hi
      _ = (r_eff : ℝ) * (W_pow : ℝ) := Nat.cast_mul _ _
      _ ≤ (8 * (a.natAbs : ℝ) * x ^ (3 * κ)) * x ^ (2 * w) := by gcongr
      _ = 8 * (a.natAbs : ℝ) * x ^ (3 * κ + 2 * w) := by rw [mul_assoc, ← Real.rpow_add hxpos]
  have hgvkv_le : ((g_v * g_kv : ℕ) : ℝ) ≤ 64 * (a.natAbs : ℝ) * x ^ (6 * κ + 2 * w) := by
    rw [Nat.cast_mul]
    calc (g_v : ℝ) * (g_kv : ℝ) ≤ (8 * x ^ (3 * κ)) * (8 * (a.natAbs : ℝ) * x ^ (3 * κ + 2 * w)) := by gcongr
      _ = 64 * (a.natAbs : ℝ) * (x ^ (3 * κ) * x ^ (3 * κ + 2 * w)) := by ring
      _ = 64 * (a.natAbs : ℝ) * x ^ (6 * κ + 2 * w) := by rw [← Real.rpow_add hxpos]; congr 2; ring
  have hUeff_ge1 : 1 ≤ U_eff := by
    dsimp only [U_eff]; rw [one_le_div (Nat.cast_pos.mpr hgu_pos)]
    have h1 : 8 * x ^ (3 * κ) ≤ 64 * (a.natAbs : ℝ) * x ^ (6 * κ + 2 * w) := by
      have h2 : x ^ (3 * κ) ≤ x ^ (6 * κ + 2 * w) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith)
      nlinarith only [h2, ha_ge1, show 0 ≤ x ^ (3 * κ) by positivity]
    have h2 : x ^ ((1 : ℝ) / 10) ≤ x ^ ((3 : ℝ) / 8 + κ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith only [hε])
    exact hgu_le.trans (h1.trans (hx_64.trans (h2.trans hU_lo)))
  have hVeff_ge1 : 1 ≤ V_eff := by
    dsimp only [V_eff]; rw [one_le_div (Nat.cast_pos.mpr (Nat.mul_pos hgv_pos hgkv1))]
    exact hgvkv_le.trans (hx_64.trans hV_lo_x)
  have hUeff_le : U_eff ≤ U := div_le_self hU_pos.le (by exact_mod_cast hgu_pos)
  have hVeff_le : V_eff ≤ V := div_le_self hV_pos.le (by exact_mod_cast Nat.mul_pos hgv_pos hgkv1)
  have hKj_pos : 0 < K_j := by dsimp only [K_j]; positivity
  have hKj_le : K_j ≤ 2 * K := by
    dsimp only [K_j]
    have h1 : K / (g_k : ℝ) ≤ K := div_le_self hK_pos.le (by exact_mod_cast hgk_pos)
    have h2 : (2 : ℝ) ^ b_k ≤ 2 := by rcases hbk_cases with rfl | rfl <;> norm_num
    exact (mul_le_mul h1 h2 (by positivity) hK_pos.le).trans_eq (mul_comm K 2)
  have hKjr'_le : K_j / (r' : ℝ) ≤ 2 * K := (div_le_self hKj_pos.le (by exact_mod_cast hr'_pos)).trans hKj_le
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hB_hi : B ≤ 4 * max 1 (Q / M) * x ^ (2 * κ) :=
    (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjB))).trans hJH_hi
  have hB_le_V : B ≤ 4 * V * x ^ (-ε + 5 * κ + 2 * w) := by
    refine hB_hi.trans ?_
    calc 4 * max 1 (Q / M) * x ^ (2 * κ)
        ≤ 4 * (V * x ^ (-ε + 3 * κ + 2 * w)) * x ^ (2 * κ) := by gcongr
      _ = 4 * V * (x ^ (-ε + 3 * κ + 2 * w) * x ^ (2 * κ)) := by ring
      _ = 4 * V * x ^ (-ε + 5 * κ + 2 * w) := by rw [← Real.rpow_add hxpos]; congr 2; ring
  have hB_le_4V : B ≤ 4 * V := by
    refine hB_le_V.trans ?_
    have h1 : x ^ (-ε + 5 * κ + 2 * w) ≤ 1 := by
      rw [← Real.rpow_zero x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith only [hε])
    nlinarith only [h1, hV_pos]
  -- Split `stage2SquaredSum` into `Diag2 + Off2Zero + Off2Main + Off2Tail`:
  set J_M : ℕ := Nat.clog 2 ⌈x ^ ((1 : ℝ) / 2)⌉₊
  have hsplit : (stage2SquaredSum s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V : ℂ) =
      stage2Diag2 s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V +
      stage2Off2Zero r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V +
      stage2Off2Main J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff_pos a' s_h B ξ U_eff K_j V₁set c_V +
      stage2Off2Tail J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff_pos a' s_h B ξ U_eff K_j V₁set c_V := by
    rw [stage2SquaredSum_eq_diag_add_off,
      stage2Off2_eq_zero_add_main_add_tail J_M hsr_cases hr_eff_pos hgk_pos hgr_mul hgkv1 hv0_cop hKj_pos
        (fun v hv => let h := hV₁_all v hv; ⟨by exact_mod_cast (by linarith [h.2.2.2.1] : (1 : ℝ) ≤ (v : ℝ)), h.2.1, h.2.2.1⟩)]
    ring
  have hsq_le_sum : stage2SquaredSum s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V ≤
      ‖stage2Diag2 s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V‖ +
      ‖stage2Off2Zero r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V‖ +
      ‖stage2Off2Main J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff_pos a' s_h B ξ U_eff K_j V₁set c_V‖ +
      ‖stage2Off2Tail J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff_pos a' s_h B ξ U_eff K_j V₁set c_V‖ := by
    have hre : stage2SquaredSum s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V =
        ((stage2SquaredSum s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V : ℂ)).re := by simp
    rw [hre]
    refine (Complex.re_le_norm _).trans ?_
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have hξ1 : 1 ≤ (1 + |ξ|) ^ 8 := one_le_pow₀ (by linarith [abs_nonneg ξ])
  have hK3U : K ^ 3 / U = U ^ 2 * V ^ 3 := by dsimp only [K]; field_simp [hU_pos.ne']
  -- 1. `stage2Diag2_bound`:
  have hDiag : ‖stage2Diag2 s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V‖ ≤
      16128 * (K ^ 3 / U) * x ^ (-ε / 2) := by
    refine (stage2Diag2_bound hr'_pos (by linarith) hKj_pos (by linarith) hB1
      (fun v hv => ⟨(hV₁_all v hv).2.2.2.1, (hV₁_all v hv).2.2.2.2⟩) hcV).trans ?_
    have hlogB : 1 + Real.log (2 * B) ≤ x ^ κ := by
      have h2B : 2 * B ≤ 16 * x ^ (2 : ℝ) := by
        have hVx : V ≤ x := hV_hi_x.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith only [hε, hε1])).trans_eq (Real.rpow_one x))
        have hx2 : x ≤ x ^ (2 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one x]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        linarith only [hB_le_4V, hVx, hx2, hxpos]
      have h1 : 1 + Real.log (2 * B) ≤ 1 + Real.log (16 * x ^ (2 : ℝ)) := by gcongr
      have hnn : 0 ≤ 1 + Real.log (16 * x ^ (2 : ℝ)) := by
        have h16x : (1 : ℝ) ≤ 16 * x ^ (2 : ℝ) := by linarith only [Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 2)]
        linarith only [Real.log_nonneg h16x]
      linarith only [h1, hnn, hx_log]
    have hexp_d : x ^ (-ε + 5 * κ + 2 * w) * x ^ κ ≤ x ^ (-ε / 2) := by
      rw [← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith)
    calc 144 * (U_eff + 1) * (3 * K_j / (r' : ℝ) + 1) * (V_eff + 1) * B * (1 + Real.log (2 * B))
        ≤ 144 * (2 * U) * (7 * K) * (2 * V) * (4 * V * x ^ (-ε + 5 * κ + 2 * w)) * x ^ κ := by
          have h3K : 3 * K_j / (r' : ℝ) + 1 ≤ 7 * K := by
            have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hU1 hV1
            rw [mul_div_assoc]; linarith [hKjr'_le]
          have hlogB_nn : 0 ≤ 1 + Real.log (2 * B) := add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hB1]))
          gcongr <;> linarith only [hUeff_le, hU1, hVeff_le, hV1, h3K, hB_le_V, hlogB, hlogB_nn]
      _ = 16128 * (U ^ 2 * V ^ 3) * (x ^ (-ε + 5 * κ + 2 * w) * x ^ κ) := by dsimp only [K]; ring
      _ ≤ 16128 * (K ^ 3 / U) * x ^ (-ε / 2) := by rw [hK3U]; gcongr
  -- 2. `stage2Off2Zero_bound`:
  have hZero : ‖stage2Off2Zero r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V‖ ≤
      (128 * C_z * (a.natAbs : ℝ) ^ 2) * (K ^ 3 / U) * x ^ (-ε / 2) := by
    refine (hzero hsh_cases hr'_pos hgk_pos hgkv1 ha'_ne hUeff_ge1 hVeff_ge1 hB1 hKj_pos
      (fun v hv => ⟨(hV₁_all v hv).2.2.2.1, (hV₁_all v hv).2.2.2.2⟩) hcV).trans ?_
    have hUVB_δ : ((a'.natAbs : ℝ) * U_eff * V_eff * B) ^ δ ≤ 4 * (a.natAbs : ℝ) * x ^ (2 * δ) := by
      have hVx : V ≤ x := hV_hi_x.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith)).trans_eq (Real.rpow_one x))
      have h1 : (a'.natAbs : ℝ) * U_eff * V_eff * B ≤ 4 * (a.natAbs : ℝ) * x ^ (2 : ℝ) := by
        calc (a'.natAbs : ℝ) * U_eff * V_eff * B
            ≤ (a.natAbs : ℝ) * U * V * (4 * V) := by gcongr
          _ = 4 * (a.natAbs : ℝ) * (K * V) := by dsimp only [K]; ring
          _ ≤ 4 * (a.natAbs : ℝ) * (x * x) := by gcongr
          _ = 4 * (a.natAbs : ℝ) * x ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
      calc ((a'.natAbs : ℝ) * U_eff * V_eff * B) ^ δ
          ≤ (4 * (a.natAbs : ℝ) * x ^ (2 : ℝ)) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ_pos.le
        _ = (4 * (a.natAbs : ℝ)) ^ δ * (x ^ (2 : ℝ)) ^ δ := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (4 * (a.natAbs : ℝ)) ^ (1 : ℝ) * x ^ (2 * δ) := by
            rw [← Real.rpow_mul hxpos.le]; gcongr
            linarith only [ha_ge1]
        _ = 4 * (a.natAbs : ℝ) * x ^ (2 * δ) := by rw [Real.rpow_one]
    have hB2 : B ^ 2 ≤ 16 * V ^ 2 * x ^ (-2 * ε + 10 * κ + 4 * w) := by
      refine (pow_le_pow_left₀ (by positivity) hB_le_V 2).trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (-ε + 5 * κ + 2 * w)) 2, ← Real.rpow_mul hxpos.le]
      have : (-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ) = -2 * ε + 10 * κ + 4 * w := by push_cast; ring
      rw [this]; ring
    have hexp_z : x ^ (-2 * ε + 10 * κ + 4 * w) * x ^ (2 * δ) ≤ x ^ (-ε / 2) := by
      rw [← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w, δ]; linarith)
    calc C_z * (K_j / (r' : ℝ)) * (a'.natAbs : ℝ) * B ^ 2 * ((a'.natAbs : ℝ) * U_eff * V_eff * B) ^ δ
        ≤ C_z * (2 * K) * (a.natAbs : ℝ) * (16 * V ^ 2 * x ^ (-2 * ε + 10 * κ + 4 * w)) *
            (4 * (a.natAbs : ℝ) * x ^ (2 * δ)) := by gcongr
      _ = (128 * C_z * (a.natAbs : ℝ) ^ 2) * (U * V ^ 3) * (x ^ (-2 * ε + 10 * κ + 4 * w) * x ^ (2 * δ)) := by
          dsimp only [K]; ring
      _ ≤ (128 * C_z * (a.natAbs : ℝ) ^ 2) * (U ^ 2 * V ^ 3) * x ^ (-ε / 2) := by
          have hU2 : U ≤ U ^ 2 := le_self_pow₀ hU1 (by decide)
          gcongr
      _ = (128 * C_z * (a.natAbs : ℝ) ^ 2) * (K ^ 3 / U) * x ^ (-ε / 2) := by rw [hK3U]
  -- 3. `stage2_off2Main_power_bound`:
  have hMain : ‖stage2Off2Main J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff_pos a' s_h B ξ U_eff K_j V₁set c_V‖ ≤
      C_main * (1 + |ξ|) ^ 8 * (K ^ 3 / U) * x ^ (-ε / 2) :=
    hmain hx_main hQ_lo hQ_hi hU_lo hU_hi hV_lo hV_hi hM_lo hM_hi hB1 hB_hi
      hd_a hsr_cases hsh_cases hr_nat1 hr_nat_hi hgk hgu hgkv1 hgkv_hi hv0_cop hr_eff_pos
      hbk_cases hgk_odd hgkv_odd
      (fun v hv => let h := hV₁_all v hv; ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩) hcV
  -- 4. `stage2Off2Tail_bound` (`N = 20`):
  have hTail : ‖stage2Off2Tail J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff_pos a' s_h B ξ U_eff K_j V₁set c_V‖ ≤
      (C_tail * 1024 * (a.natAbs : ℝ) * (96 * (a.natAbs : ℝ)) ^ 19) * (K ^ 3 / U) * x ^ (-ε / 2) := by
    refine (htail hv0_cop hr_eff_pos hsr_cases hr'_pos hgk_pos hgkv1 hUeff_ge1 hVeff_ge1 hB1 hKj_pos
      (fun v hv => ⟨(hV₁_all v hv).2.2.2.1, (hV₁_all v hv).2.2.2.2⟩) hcV).trans ?_
    have h2JM : x ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ J_M := by
      have h1 : ⌈x ^ ((1 : ℝ) / 2)⌉₊ ≤ 2 ^ J_M := Nat.le_pow_clog (by decide) _
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hratio : 12 * ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / (K_j * (2 : ℝ) ^ J_M) ≤
        96 * (a.natAbs : ℝ) * x ^ (-(1 : ℝ) / 4) := by
      have hKj_ge : U * V / (g_k : ℝ) ≤ K_j := by
        dsimp only [K_j, K]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      have hcore : ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / K_j ≤ (r_eff : ℝ) * V := by
        have h1 : ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / (U * V / (g_k : ℝ)) =
            (r_eff : ℝ) * V / ((g_v * g_kv : ℕ) : ℝ) := by
          dsimp only [U_eff, V_eff]
          have hgrR : (g_k : ℝ) * (r' : ℝ) = (r_eff : ℝ) := by exact_mod_cast hgr_mul
          have hgvR : (g_u : ℝ) * (g_v : ℝ) = (g_k : ℝ) := by exact_mod_cast hgv_mul
          push_cast
          rw [← hgrR, ← hgvR]
          field_simp [(Nat.cast_pos.mpr hgu_pos).ne', (Nat.cast_pos.mpr hgv_pos).ne',
            (Nat.cast_pos.mpr hgkv1).ne', hU_pos.ne', hV_pos.ne']
        have h2 : ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / K_j ≤
            ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / (U * V / (g_k : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hKj_ge
        refine h2.trans ?_
        rw [h1]
        exact div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hgv_pos hgkv1)
      rw [show 12 * ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / (K_j * (2 : ℝ) ^ J_M) =
          12 * (((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / K_j / (2 : ℝ) ^ J_M) by ring]
      calc 12 * (((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / K_j / (2 : ℝ) ^ J_M)
          ≤ 12 * ((r_eff : ℝ) * V / x ^ ((1 : ℝ) / 2)) := by gcongr
        _ ≤ 12 * ((8 * (a.natAbs : ℝ) * x ^ (3 * κ)) * x ^ ((1 : ℝ) / 4 - ε + κ) / x ^ ((1 : ℝ) / 2)) := by gcongr
        _ = 96 * (a.natAbs : ℝ) * (x ^ (3 * κ) * x ^ ((1 : ℝ) / 4 - ε + κ) / x ^ ((1 : ℝ) / 2)) := by ring
        _ = 96 * (a.natAbs : ℝ) * x ^ (-(1 : ℝ) / 4 - ε + 4 * κ) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_sub hxpos]; congr 2; ring
        _ ≤ 96 * (a.natAbs : ℝ) * x ^ (-(1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε, show κ = ε / 1000 from rfl])) (by positivity)
    have hU_half : U ≤ x ^ ((1 : ℝ) / 2) :=
      hU_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε, hε1, show κ = ε / 1000 from rfl]))
    have hV_qtr : V ≤ x ^ ((1 : ℝ) / 4) :=
      hV_hi_x.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε, hε1, show κ = ε / 1000 from rfl]))
    have hpref : ((g_k * g_kv : ℕ) : ℝ) * U_eff ^ 2 * V_eff ^ 4 * B ^ 2 ≤
        1024 * (a.natAbs : ℝ) * x ^ ((5 : ℝ) / 2 + 6 * κ + 2 * w) := by
      have hgkgkv : ((g_k * g_kv : ℕ) : ℝ) ≤ 64 * (a.natAbs : ℝ) * x ^ (6 * κ + 2 * w) := by
        rw [Nat.cast_mul]
        calc (g_k : ℝ) * (g_kv : ℝ) ≤ (8 * x ^ (3 * κ)) * (8 * (a.natAbs : ℝ) * x ^ (3 * κ + 2 * w)) := by gcongr
          _ = 64 * (a.natAbs : ℝ) * (x ^ (3 * κ) * x ^ (3 * κ + 2 * w)) := by ring
          _ = 64 * (a.natAbs : ℝ) * x ^ (6 * κ + 2 * w) := by rw [← Real.rpow_add hxpos]; congr 2; ring
      have hU2 : U_eff ^ 2 ≤ x ^ (1 : ℝ) := by
        calc U_eff ^ 2 ≤ (x ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) (hUeff_le.trans hU_half) 2
          _ = x ^ (1 : ℝ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; norm_num
      have hV4 : V_eff ^ 4 ≤ x ^ (1 : ℝ) := by
        calc V_eff ^ 4 ≤ (x ^ ((1 : ℝ) / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) (hVeff_le.trans hV_qtr) 4
          _ = x ^ (1 : ℝ) := by rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; norm_num
      have hB2 : B ^ 2 ≤ 16 * x ^ ((1 : ℝ) / 2) := by
        calc B ^ 2 ≤ (4 * x ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) (hB_le_4V.trans (by gcongr)) 2
          _ = 16 * (x ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by ring
          _ = 16 * x ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; congr 2; push_cast; norm_num
      calc ((g_k * g_kv : ℕ) : ℝ) * U_eff ^ 2 * V_eff ^ 4 * B ^ 2
          ≤ (64 * (a.natAbs : ℝ) * x ^ (6 * κ + 2 * w)) * x ^ (1 : ℝ) * x ^ (1 : ℝ) * (16 * x ^ ((1 : ℝ) / 2)) := by gcongr
        _ = 1024 * (a.natAbs : ℝ) * (x ^ (6 * κ + 2 * w) * x ^ (1 : ℝ) * x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2)) := by ring
        _ = 1024 * (a.natAbs : ℝ) * x ^ ((5 : ℝ) / 2 + 6 * κ + 2 * w) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
    have hK3U_ge1 : 1 ≤ K ^ 3 / U := by
      rw [hK3U]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU1) (one_le_pow₀ hV1)
    have hexp_t : x ^ ((5 : ℝ) / 2 + 6 * κ + 2 * w) * (x ^ (-(1 : ℝ) / 4)) ^ (19 : ℕ) ≤ x ^ (-ε / 2) := by
      rw [← Real.rpow_natCast _ 19, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; dsimp only [κ, w]; linarith)
    calc C_tail * ((g_k * g_kv : ℕ) : ℝ) * U_eff ^ 2 * V_eff ^ 4 * B ^ 2 *
          (12 * ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / (K_j * (2 : ℝ) ^ J_M)) ^ (20 - 1)
        ≤ C_tail * (1024 * (a.natAbs : ℝ) * x ^ ((5 : ℝ) / 2 + 6 * κ + 2 * w)) *
            (96 * (a.natAbs : ℝ) * x ^ (-(1 : ℝ) / 4)) ^ 19 := by
          have h1 : C_tail * ((g_k * g_kv : ℕ) : ℝ) * U_eff ^ 2 * V_eff ^ 4 * B ^ 2 =
              C_tail * (((g_k * g_kv : ℕ) : ℝ) * U_eff ^ 2 * V_eff ^ 4 * B ^ 2) := by ring
          rw [h1]; exact mul_le_mul (mul_le_mul_of_nonneg_left hpref hCtail.le)
            (pow_le_pow_left₀ (by positivity) hratio 19) (by positivity) (by positivity)
      _ = (C_tail * 1024 * (a.natAbs : ℝ) * (96 * (a.natAbs : ℝ)) ^ 19) * 1 *
            (x ^ ((5 : ℝ) / 2 + 6 * κ + 2 * w) * (x ^ (-(1 : ℝ) / 4)) ^ (19 : ℕ)) := by
          rw [mul_pow]
          exact (fun ct a1 p19 xa xb : ℝ => by ring)
            C_tail (a.natAbs : ℝ) ((96 * (a.natAbs : ℝ)) ^ 19)
            (x ^ ((5 : ℝ) / 2 + 6 * κ + 2 * w)) ((x ^ (-(1 : ℝ) / 4)) ^ (19 : ℕ))
      _ ≤ (C_tail * 1024 * (a.natAbs : ℝ) * (96 * (a.natAbs : ℝ)) ^ 19) * (K ^ 3 / U) * x ^ (-ε / 2) := by gcongr
  -- Combine all 4 bounds:
  refine hsq_le_sum.trans ?_
  calc _ ≤ 16128 * (K ^ 3 / U) * x ^ (-ε / 2) +
          (128 * C_z * (a.natAbs : ℝ) ^ 2) * (K ^ 3 / U) * x ^ (-ε / 2) +
          C_main * (1 + |ξ|) ^ 8 * (K ^ 3 / U) * x ^ (-ε / 2) +
          (C_tail * 1024 * (a.natAbs : ℝ) * (96 * (a.natAbs : ℝ)) ^ 19) * (K ^ 3 / U) * x ^ (-ε / 2) := by
        exact add_le_add (add_le_add (add_le_add hDiag hZero) hMain) hTail
    _ ≤ 16128 * (1 + |ξ|) ^ 8 * (K ^ 3 / U) * x ^ (-ε / 2) +
          (128 * C_z * (a.natAbs : ℝ) ^ 2) * (1 + |ξ|) ^ 8 * (K ^ 3 / U) * x ^ (-ε / 2) +
          C_main * (1 + |ξ|) ^ 8 * (K ^ 3 / U) * x ^ (-ε / 2) +
          (C_tail * 1024 * (a.natAbs : ℝ) * (96 * (a.natAbs : ℝ)) ^ 19) * (1 + |ξ|) ^ 8 * (K ^ 3 / U) * x ^ (-ε / 2) := by
        have h1 : ∀ A : ℝ, 0 ≤ A → A * (K ^ 3 / U) * x ^ (-ε / 2) ≤ A * (1 + |ξ|) ^ 8 * (K ^ 3 / U) * x ^ (-ε / 2) :=
          fun A hA => by
            have : A * 1 * (K ^ 3 / U) * x ^ (-ε / 2) ≤ A * (1 + |ξ|) ^ 8 * (K ^ 3 / U) * x ^ (-ε / 2) := by gcongr
            linarith
        exact add_le_add (add_le_add (add_le_add (h1 _ (by norm_num)) (h1 _ (by positivity))) le_rfl) (h1 _ (by positivity))
    _ = (1 + |ξ|) ^ 8 * E_sq_val := by
        rw [hEsq_eq, hCsq_eq]
        exact (fun c1 c2 c3 c4 x8 k t : ℝ => by ring)
          16128 (128 * C_z * (a.natAbs : ℝ) ^ 2) C_main
          (C_tail * 1024 * (a.natAbs : ℝ) * (96 * (a.natAbs : ℝ)) ^ 19)
          ((1 + |ξ|) ^ 8) (K ^ 3 / U) (x ^ (-ε / 2))

end MaynardPascadi.Part2Stage2Assemble
end
