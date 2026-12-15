import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiMoebiusStep

namespace Bfi47

open Finset Filter ArithmeticFunction OAI.LargePrimeGaps
open scoped BigOperators Classical

noncomputable section

/-- Unconditional Siegel–Walfisz for `μ` twisted by any nonprincipal character `χ ≠ 1`. -/
theorem uncond_sw_moebius_nonprincipal (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q),
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B → χ ≠ 1 →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖ ≤
        C * x / (Real.log x) ^ A := by
  let δ : ℝ := 1 / (32 * (A + 2))
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ16 : δ ≤ 1 / 16 := by dsimp only [δ]; rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  let E : ℝ := 2 * A + 2
  have hE2 : 2 ≤ E := by dsimp only [E]; linarith
  obtain ⟨C_sw, hCsw, hSW⟩ := uncond_sw_vonMangoldt_char E (4 * B + 4) (by linarith) (by linarith)
  obtain ⟨L₀, hL₀16, hIter⟩ := contraction_iter_params hA
  have hev : ∀ᶠ y : ℝ in atTop,
      (16 : ℝ) ≤ y ∧ 4 ≤ y ^ δ ∧ 8 ≤ Real.log y ∧
      y ^ (-δ) ≤ (Real.log y) ^ (-(E - 1)) ∧
      2 ≤ y ^ (δ / 2) ∧
      (4 * Real.log y) ^ (2 * B) ≤ ((δ / 2) * Real.log y) ^ (4 * B + 4) := by
    have hlog_bd : ∀ᶠ y : ℝ in atTop, (Real.log y) ^ (E - 1) ≤ y ^ δ :=
      eventually_log_rpow_le_rpow (E - 1) hδ0
    have hlog_dom : ∀ᶠ y : ℝ in atTop,
        (4 : ℝ) ^ (2 * B) * (2 / δ) ^ (4 * B + 4) ≤ (Real.log y) ^ (2 * B + 4) := by
      have ht : Tendsto (fun y : ℝ => (Real.log y) ^ (2 * B + 4)) atTop atTop :=
        (tendsto_rpow_atTop (by positivity : 0 < 2 * B + 4)).comp Real.tendsto_log_atTop
      exact ht.eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop (16 : ℝ),
      (tendsto_rpow_atTop hδ0).eventually_ge_atTop 4,
      Real.tendsto_log_atTop.eventually_ge_atTop 8,
      hlog_bd,
      (tendsto_rpow_atTop (show 0 < δ / 2 by positivity)).eventually_ge_atTop 2,
      hlog_dom] with y hy16 hyd hyl hbd hyd2 hdom
    refine ⟨hy16, hyd, hyl, ?_, hyd2, ?_⟩
    · have hyl_pos : 0 < Real.log y := by linarith
      have hy_pos : 0 < y := by linarith
      rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hyl_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hyl_pos _) hbd
    · have hyl_pos : 0 < Real.log y := by linarith
      rw [Real.mul_rpow (by norm_num) hyl_pos.le, Real.mul_rpow (by positivity) hyl_pos.le]
      have hmul : (Real.log y) ^ (4 * B + 4) = (Real.log y) ^ (2 * B) * (Real.log y) ^ (2 * B + 4) := by
        rw [← Real.rpow_add hyl_pos]; congr 1; ring
      rw [hmul]
      have h1 : (4 : ℝ) ^ (2 * B) ≤ (δ / 2) ^ (4 * B + 4) * (Real.log y) ^ (2 * B + 4) := by
        have hinv : ((δ / 2) ^ (4 * B + 4))⁻¹ = (2 / δ) ^ (4 * B + 4) := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        rw [← div_le_iff₀' (Real.rpow_pos_of_pos (by positivity) _), div_eq_mul_inv, hinv]
        exact hdom
      nlinarith [Real.rpow_pos_of_pos hyl_pos (2 * B)]
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hev
  let N₀ : ℕ := max 16 ⌈Y₀⌉₊
  have hN₀_ge16 : 16 ≤ N₀ := le_max_left _ _
  let L_req : ℝ := max L₀ (4 * (Real.log (max (N₀ : ℝ) 2) + 4) ^ 2)
  let T : ℝ := max (Real.exp L_req) (Real.exp 4)
  let C_big : ℝ := 1 + 2 * (4 * C_sw * (2 / δ) ^ E + 1) * (4 : ℝ) ^ (E - 1)
  let C_sm : ℝ := (Real.log T) ^ A
  have hT_ge_e4 : Real.exp 4 ≤ T := le_max_right _ _
  have hlogT_pos : 0 < Real.log T := by
    have h4 : (4 : ℝ) ≤ Real.log T := by
      rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hT_ge_e4
    linarith
  have hCsm_nn : 0 ≤ C_sm := Real.rpow_nonneg hlogT_pos.le A
  refine ⟨C_big + C_sm + 1, by positivity, ?_⟩
  intro x q χ hx2 hq hqB hχ
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hbig : T ≤ x
  · set N : ℕ := ⌊x⌋₊
    have hx_ge_e4 : Real.exp 4 ≤ x := (le_max_right _ _).trans hbig
    have hlogx_ge_Lreq : L_req ≤ Real.log x := by
      rw [← Real.log_exp L_req]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hbig)
    have hlogx_L0 : L₀ ≤ Real.log x := (le_max_left _ _).trans hlogx_ge_Lreq
    have hlogx_ge16 : 16 ≤ Real.log x := hL₀16.trans hlogx_L0
    have hx4 : (4 : ℝ) ≤ x := by
      have := Real.add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num); linarith
    have hN_ge_half : x / 2 ≤ (N : ℝ) := by
      have := Nat.lt_floor_add_one x; linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
    have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
    obtain ⟨hk_half, hk_shrink⟩ := hIter x hlogx_L0
    set k : ℕ := ⌈(A + 1) * Real.log (Real.log x) / Real.log 2⌉₊
    have hlogN_sub : Real.log x - 1 ≤ Real.log (N : ℝ) := by
      have hl : Real.log (x / 2) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN_ge_half
      rw [Real.log_div hxpos.ne' (by norm_num)] at hl
      linarith [Real.log_two_lt_d9]
    have hlogN_ge_half_x : (1 / 2 : ℝ) * Real.log x ≤ Real.log (N : ℝ) := by linarith
    have hlog_yk : (1 / 2 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2) ≤ ((1 - 2 * δ) ^ k) * Real.log (N : ℝ) := by
      have h12d_nn : 0 ≤ (1 - 2 * δ) ^ k := pow_nonneg (by dsimp only [δ]; linarith) k
      calc (1 / 2 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2)
          ≤ (1 / 2 : ℝ) * (((1 - 2 * δ) ^ k) * Real.log x) := by gcongr
        _ = ((1 - 2 * δ) ^ k) * ((1 / 2 : ℝ) * Real.log x) := by ring
        _ ≤ ((1 - 2 * δ) ^ k) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left hlogN_ge_half_x h12d_nn
    let L_cut : ℝ := (1 / 2 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2)
    have hLcut_ge : Real.log (max (N₀ : ℝ) 2) + 4 ≤ L_cut := by
      have hsq : 4 * (Real.log (max (N₀ : ℝ) 2) + 4) ^ 2 ≤ Real.log x :=
        (le_max_right _ _).trans hlogx_ge_Lreq
      have hnn : 0 ≤ Real.log (max (N₀ : ℝ) 2) + 4 := by
        have : 0 ≤ Real.log (max (N₀ : ℝ) 2) := Real.log_nonneg (by linarith [le_max_right (N₀ : ℝ) 2])
        linarith
      have hr : (Real.log (max (N₀ : ℝ) 2) + 4) * 2 ≤ (Real.log x) ^ ((1 : ℝ) / 2) := by
        have h1 : ((Real.log (max (N₀ : ℝ) 2) + 4) * 2) ^ 2 ≤ ((Real.log x) ^ ((1 : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast ((Real.log x) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hlogx_pos.le]
          norm_num; linarith
        nlinarith [h1, Real.rpow_nonneg hlogx_pos.le ((1 : ℝ) / 2), hnn]
      dsimp only [L_cut]; linarith
    let M₀ : ℕ := ⌊Real.exp L_cut⌋₊
    have hM₀_ge_N0 : N₀ ≤ M₀ := by
      have h1 : (N₀ : ℝ) + 1 ≤ Real.exp L_cut := by
        have h2 : (max (N₀ : ℝ) 2) * Real.exp 4 ≤ Real.exp L_cut := by
          rw [← Real.exp_log (show (0 : ℝ) < max (N₀ : ℝ) 2 by positivity), ← Real.exp_add]
          exact Real.exp_le_exp.mpr hLcut_ge
        have he4 : (4 : ℝ) ≤ Real.exp 4 := by
          have := Real.add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num); linarith
        have hmax1 : (N₀ : ℝ) ≤ max (N₀ : ℝ) 2 := le_max_left _ _
        have hmax2 : (2 : ℝ) ≤ max (N₀ : ℝ) 2 := le_max_right _ _
        nlinarith
      have hfl := Nat.lt_floor_add_one (Real.exp L_cut)
      have : (N₀ : ℝ) ≤ (M₀ : ℝ) := by linarith
      exact_mod_cast this
    have hM₀_le_yk : (M₀ : ℝ) ≤ (N : ℝ) ^ ((1 - 2 * δ) ^ k) := by
      have h1 : (M₀ : ℝ) ≤ Real.exp L_cut := Nat.floor_le (Real.exp_pos _).le
      have h2 : Real.exp L_cut ≤ (N : ℝ) ^ ((1 - 2 * δ) ^ k) := by
        rw [Real.rpow_def_of_pos hN_pos, mul_comm]
        exact Real.exp_le_exp.mpr hlog_yk
      exact h1.trans h2
    have hlogM₀_ge : (1 / 4 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2) ≤ Real.log (M₀ : ℝ) := by
      have hL4 : 4 ≤ L_cut := by
        have : 0 ≤ Real.log (max (N₀ : ℝ) 2) := Real.log_nonneg (by linarith [le_max_right (N₀ : ℝ) 2])
        linarith
      have hexp4 : (4 : ℝ) ≤ Real.exp L_cut := by
        have := Real.add_one_lt_exp (show L_cut ≠ 0 by linarith); linarith
      have hhalf : Real.exp L_cut / 2 ≤ (M₀ : ℝ) := by
        have := Nat.lt_floor_add_one (Real.exp L_cut); linarith
      have hl : L_cut - 1 ≤ Real.log (M₀ : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hhalf
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
        linarith [Real.log_two_lt_d9]
      dsimp only [L_cut] at hL4 hl ⊢
      linarith
    -- Apply discrete_contraction with E_step = (4 * C_sw * (2 / δ)^E + 1) / (log M₀)^(E - 1)
    let F : ℕ → ℝ := fun m =>
      if m = 0 then (0 : ℝ) else
        ‖∑ n ∈ Finset.Icc 1 m, χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖ / (m : ℝ)
    let E_step : ℝ := (4 * C_sw * (2 / δ) ^ E + 1) / (Real.log (M₀ : ℝ)) ^ (E - 1)
    have hlogM₀_pos : 0 < Real.log (M₀ : ℝ) := by
      have : 0 < (1 / 4 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2) := by positivity
      linarith
    have hF0 : ∀ m, 0 ≤ F m := fun m => by dsimp only [F]; split_ifs <;> positivity
    have hF1 : ∀ m, F m ≤ 1 := fun m => by
      dsimp only [F]; split_ifs with hm
      · norm_num
      · have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
        rw [div_le_one hmpos]
        calc ‖∑ n ∈ Finset.Icc 1 m, χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖
            ≤ ∑ n ∈ Finset.Icc 1 m, ‖χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 m, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
              rw [norm_mul, Complex.norm_intCast]
              exact mul_le_one₀ (χ.norm_le_one _) (abs_nonneg _)
                (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n))
          _ = (m : ℝ) := by simp [Nat.card_Icc]
    have hcontr := discrete_contraction hF0 hF1 hδ0 (by linarith) (by positivity : 0 ≤ E_step)
      (by omega : 2 ≤ M₀) (fun m hm => by
        have hmY : Y₀ ≤ (m : ℝ) := by
          have h1 : ⌈Y₀⌉₊ ≤ N₀ := le_max_right _ _
          have h2 : (⌈Y₀⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (h1.trans (hM₀_ge_N0.trans hm))
          exact (Nat.le_ceil Y₀).trans h2
        obtain ⟨hm16, hmd, hmlog, hmpow, hmd2, hmqdom⟩ := hY₀ (m : ℝ) hmY
        have hstep := moebius_nonprincipal_step hq hχ hδ0 hδ16 hCsw hE2
          (by omega : 16 ≤ m) hmd hmlog hmpow (fun z hzlo hzhi => by
            have hz2 : 2 ≤ z := hmd2.trans hzlo
            have hlogz : (δ / 2) * Real.log (m : ℝ) ≤ Real.log z := by
              calc (δ / 2) * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ (δ / 2)) :=
                    (Real.log_rpow (by linarith) _).symm
                _ ≤ Real.log z := Real.log_le_log (by positivity) hzlo
            have hlogm_ge : (1 / 4 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2) ≤ Real.log (m : ℝ) :=
              hlogM₀_ge.trans (Real.log_le_log (by exact_mod_cast (show 0 < M₀ by omega))
                (by exact_mod_cast hm))
            have hq_le_4m : (q : ℝ) ≤ (4 * Real.log (m : ℝ)) ^ (2 * B) := by
              have hx_le_4m : Real.log x ≤ (4 * Real.log (m : ℝ)) ^ 2 := by
                have h1 : (Real.log x) ^ ((1 : ℝ) / 2) ≤ 4 * Real.log (m : ℝ) := by linarith
                have h2 := pow_le_pow_left₀ (by positivity) h1 2
                rw [← Real.rpow_natCast ((Real.log x) ^ ((1 : ℝ) / 2)) 2,
                  ← Real.rpow_mul hlogx_pos.le] at h2
                norm_num at h2; exact h2
              calc (q : ℝ) ≤ (Real.log x) ^ B := hqB
                _ ≤ ((4 * Real.log (m : ℝ)) ^ 2) ^ B :=
                    Real.rpow_le_rpow hlogx_pos.le hx_le_4m hB.le
                _ = (4 * Real.log (m : ℝ)) ^ (2 * B) := by
                    rw [← Real.rpow_natCast (4 * Real.log (m : ℝ)) 2,
                      ← Real.rpow_mul (by linarith)]
                    norm_num
            have hq_le_z : (q : ℝ) ≤ (Real.log z) ^ (4 * B + 4) :=
              hq_le_4m.trans (hmqdom.trans (Real.rpow_le_rpow (by positivity) hlogz (by linarith)))
            exact hSW z q χ hz2 hq hq_le_z)
        refine ⟨min (m / ⌊(m : ℝ) ^ δ⌋₊) ⌊(m : ℝ) ^ (1 - δ)⌋₊, hstep.1, hstep.2.1, hstep.2.2.1, fun _ => ?_⟩
        refine hstep.2.2.2.trans (add_le_add le_rfl ?_)
        dsimp only [E_step]
        have hlog_mono : Real.log (M₀ : ℝ) ≤ Real.log (m : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < M₀ by omega)) (by exact_mod_cast hm)
        exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogM₀_pos _)
          (Real.rpow_le_rpow hlogM₀_pos.le hlog_mono (by linarith))) k N hM₀_le_yk hN1
    have hEstep_le : E_step ≤ (4 * C_sw * (2 / δ) ^ E + 1) * (4 : ℝ) ^ (E - 1) * (Real.log x) ^ (-A) := by
      dsimp only [E_step]
      have hpow_lo : ((1 / 4 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2)) ^ (E - 1) ≤
          (Real.log (M₀ : ℝ)) ^ (E - 1) :=
        Real.rpow_le_rpow (by positivity) hlogM₀_ge (by linarith)
      have hpow_eq : ((1 / 4 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2)) ^ (E - 1) =
          ((4 : ℝ) ^ (E - 1))⁻¹ * (Real.log x) ^ (A + 1 / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlogx_pos.le,
          one_div, Real.inv_rpow (by norm_num)]
        congr 2; dsimp only [E]; ring
      have hhalf_ge : (Real.log x) ^ A ≤ (Real.log x) ^ (A + 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc (4 * C_sw * (2 / δ) ^ E + 1) / (Real.log (M₀ : ℝ)) ^ (E - 1)
          ≤ (4 * C_sw * (2 / δ) ^ E + 1) /
              (((4 : ℝ) ^ (E - 1))⁻¹ * (Real.log x) ^ A) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact (mul_le_mul_of_nonneg_left hhalf_ge (by positivity)).trans (hpow_eq ▸ hpow_lo)
        _ = (4 * C_sw * (2 / δ) ^ E + 1) * (4 : ℝ) ^ (E - 1) * (Real.log x) ^ (-A) := by
            rw [Real.rpow_neg hlogx_pos.le, div_mul_eq_div_div, div_inv_eq_mul, div_eq_mul_inv]
    have hFN_eq : F N = ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖ / (N : ℝ) := by
      dsimp only [F]; rw [if_neg (by omega)]
    rw [hFN_eq, div_le_iff₀ hN_pos] at hcontr
    have hCbig_le : C_big ≤ C_big + C_sm + 1 := by linarith
    calc ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖
        ≤ ((1 / 2 : ℝ) ^ k + 2 * E_step) * (N : ℝ) := hcontr
      _ ≤ ((Real.log x) ^ (-A) + 2 * ((4 * C_sw * (2 / δ) ^ E + 1) * (4 : ℝ) ^ (E - 1) * (Real.log x) ^ (-A))) * x :=
          mul_le_mul (add_le_add hk_half (mul_le_mul_of_nonneg_left hEstep_le (by norm_num)))
            hN_le_x hN_pos.le (by positivity)
      _ = C_big * x / (Real.log x) ^ A := by
          dsimp only [C_big]; rw [Real.rpow_neg hlogx_pos.le, div_eq_mul_inv]; ring
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ A := by gcongr
  · push Not at hbig
    have hlogx_le : (Real.log x) ^ A ≤ (Real.log T) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hxpos hbig.le) hA.le
    have htriv : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖ ≤ x := by
      calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
            rw [norm_mul, Complex.norm_intCast]
            exact mul_le_one₀ (χ.norm_le_one _) (abs_nonneg _)
              (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n))
        _ = (⌊x⌋₊ : ℝ) := by simp [Nat.card_Icc]
        _ ≤ x := Nat.floor_le hxpos.le
    have hCsm_le : C_sm ≤ C_big + C_sm + 1 := by
      have : 0 ≤ C_big := by dsimp only [C_big]; positivity
      linarith
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖
        ≤ x := htriv
      _ = (Real.log x) ^ A * x / (Real.log x) ^ A := by
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hlogx_pos A)]
      _ ≤ (Real.log T) ^ A * x / (Real.log x) ^ A := by gcongr
      _ = C_sm * x / (Real.log x) ^ A := rfl
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ A := by gcongr

/-- Unconditional Prime Number Theorem for `μ`: `|∑_{n ≤ x} μ(n)| ≤ C * x / (log x)^A`. -/
theorem uncond_sw_moebius_one (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((moebius n : ℤ) : ℝ)| ≤ C * x / (Real.log x) ^ A := by
  let δ : ℝ := 1 / (32 * (A + 2))
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ24 : δ ≤ 1 / 24 := by dsimp only [δ]; rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  let E : ℝ := 2 * A + 2
  have hE2 : 2 ≤ E := by dsimp only [E]; linarith
  obtain ⟨C_sw, hCsw, hSW⟩ := uncond_sw_vonMangoldt_char E 1 (by linarith) one_pos
  obtain ⟨L₀, hL₀16, hIter⟩ := contraction_iter_params hA
  have hev : ∀ᶠ y : ℝ in atTop,
      (16 : ℝ) ≤ y ∧ 4 ≤ y ^ δ ∧ 16 ≤ Real.log y ∧
      y ^ (-δ) ≤ (Real.log y) ^ (-(E - 1)) ∧
      Real.exp 1 ≤ y ^ (δ / 2) := by
    filter_upwards [eventually_ge_atTop (16 : ℝ),
      (tendsto_rpow_atTop hδ0).eventually_ge_atTop 4,
      Real.tendsto_log_atTop.eventually_ge_atTop 16,
      eventually_log_rpow_le_rpow (E - 1) hδ0,
      (tendsto_rpow_atTop (show 0 < δ / 2 by positivity)).eventually_ge_atTop (Real.exp 1)]
      with y hy16 hyd hyl hbd hyde
    refine ⟨hy16, hyd, hyl, ?_, hyde⟩
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) hbd
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hev
  let N₀ : ℕ := max 16 ⌈Y₀⌉₊
  let L_req : ℝ := max L₀ (4 * (Real.log (max (N₀ : ℝ) 2) + 4) ^ 2)
  let T : ℝ := max (Real.exp L_req) (Real.exp 4)
  let C_big : ℝ := 1 + 2 * (4 * C_sw * (2 / δ) ^ E + 2) * (4 : ℝ) ^ (E - 1)
  let C_sm : ℝ := (Real.log T) ^ A
  have hT_ge_e4 : Real.exp 4 ≤ T := le_max_right _ _
  have hlogT_pos : 0 < Real.log T := by
    have h4 : (4 : ℝ) ≤ Real.log T := by
      rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hT_ge_e4
    linarith
  have hCsm_nn : 0 ≤ C_sm := Real.rpow_nonneg hlogT_pos.le A
  refine ⟨C_big + C_sm + 1, by positivity, ?_⟩
  intro x hx2
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hbig : T ≤ x
  · set N : ℕ := ⌊x⌋₊
    have hx_ge_e4 : Real.exp 4 ≤ x := (le_max_right _ _).trans hbig
    have hlogx_ge_Lreq : L_req ≤ Real.log x := by
      rw [← Real.log_exp L_req]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hbig)
    have hlogx_L0 : L₀ ≤ Real.log x := (le_max_left _ _).trans hlogx_ge_Lreq
    have hlogx_ge16 : 16 ≤ Real.log x := hL₀16.trans hlogx_L0
    have hx4 : (4 : ℝ) ≤ x := by
      have := Real.add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num); linarith
    have hN_ge_half : x / 2 ≤ (N : ℝ) := by have := Nat.lt_floor_add_one x; linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
    have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
    obtain ⟨hk_half, hk_shrink⟩ := hIter x hlogx_L0
    set k : ℕ := ⌈(A + 1) * Real.log (Real.log x) / Real.log 2⌉₊
    have hlogN_ge_half_x : (1 / 2 : ℝ) * Real.log x ≤ Real.log (N : ℝ) := by
      have hl : Real.log (x / 2) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN_ge_half
      rw [Real.log_div hxpos.ne' (by norm_num)] at hl
      linarith [Real.log_two_lt_d9]
    have hlog_yk : (1 / 2 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2) ≤ ((1 - 2 * δ) ^ k) * Real.log (N : ℝ) := by
      have h12d_nn : 0 ≤ (1 - 2 * δ) ^ k := pow_nonneg (by dsimp only [δ]; linarith) k
      calc (1 / 2 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2)
          ≤ (1 / 2 : ℝ) * (((1 - 2 * δ) ^ k) * Real.log x) := by gcongr
        _ = ((1 - 2 * δ) ^ k) * ((1 / 2 : ℝ) * Real.log x) := by ring
        _ ≤ ((1 - 2 * δ) ^ k) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left hlogN_ge_half_x h12d_nn
    let L_cut : ℝ := (1 / 2 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2)
    have hLcut_ge : Real.log (max (N₀ : ℝ) 2) + 4 ≤ L_cut := by
      have hsq : 4 * (Real.log (max (N₀ : ℝ) 2) + 4) ^ 2 ≤ Real.log x :=
        (le_max_right _ _).trans hlogx_ge_Lreq
      have hnn : 0 ≤ Real.log (max (N₀ : ℝ) 2) + 4 := by
        have : 0 ≤ Real.log (max (N₀ : ℝ) 2) := Real.log_nonneg (by linarith [le_max_right (N₀ : ℝ) 2])
        linarith
      have hr : (Real.log (max (N₀ : ℝ) 2) + 4) * 2 ≤ (Real.log x) ^ ((1 : ℝ) / 2) := by
        have h1 : ((Real.log (max (N₀ : ℝ) 2) + 4) * 2) ^ 2 ≤ ((Real.log x) ^ ((1 : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast ((Real.log x) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hlogx_pos.le]
          norm_num; linarith
        nlinarith [h1, Real.rpow_nonneg hlogx_pos.le ((1 : ℝ) / 2), hnn]
      dsimp only [L_cut]; linarith
    let M₀ : ℕ := ⌊Real.exp L_cut⌋₊
    have hM₀_ge_N0 : N₀ ≤ M₀ := by
      have h1 : (N₀ : ℝ) + 1 ≤ Real.exp L_cut := by
        have h2 : (max (N₀ : ℝ) 2) * Real.exp 4 ≤ Real.exp L_cut := by
          rw [← Real.exp_log (show (0 : ℝ) < max (N₀ : ℝ) 2 by positivity), ← Real.exp_add]
          exact Real.exp_le_exp.mpr hLcut_ge
        have he4 : (4 : ℝ) ≤ Real.exp 4 := by
          have := Real.add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num); linarith
        nlinarith [le_max_left (N₀ : ℝ) 2, le_max_right (N₀ : ℝ) 2]
      have hfl := Nat.lt_floor_add_one (Real.exp L_cut)
      exact_mod_cast (show (N₀ : ℝ) ≤ (M₀ : ℝ) by linarith)
    have hM₀_le_yk : (M₀ : ℝ) ≤ (N : ℝ) ^ ((1 - 2 * δ) ^ k) := by
      calc (M₀ : ℝ) ≤ Real.exp L_cut := Nat.floor_le (Real.exp_pos _).le
        _ ≤ (N : ℝ) ^ ((1 - 2 * δ) ^ k) := by
            rw [Real.rpow_def_of_pos hN_pos, mul_comm]; exact Real.exp_le_exp.mpr hlog_yk
    have hlogM₀_ge : (1 / 4 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2) ≤ Real.log (M₀ : ℝ) := by
      have hL4 : 4 ≤ L_cut := by
        have : 0 ≤ Real.log (max (N₀ : ℝ) 2) := Real.log_nonneg (by linarith [le_max_right (N₀ : ℝ) 2])
        linarith
      have hexp4 : (4 : ℝ) ≤ Real.exp L_cut := by
        have := Real.add_one_lt_exp (show L_cut ≠ 0 by linarith); linarith
      have hhalf : Real.exp L_cut / 2 ≤ (M₀ : ℝ) := by
        have := Nat.lt_floor_add_one (Real.exp L_cut); linarith
      have hl : L_cut - 1 ≤ Real.log (M₀ : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hhalf
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
        linarith [Real.log_two_lt_d9]
      dsimp only [L_cut] at hL4 hl ⊢; linarith
    have hlogM₀_pos : 0 < Real.log (M₀ : ℝ) := by
      have : 0 < (1 / 4 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2) := by positivity
      linarith
    let F : ℕ → ℝ := fun m =>
      if m = 0 then (0 : ℝ) else |∑ n ∈ Finset.Icc 1 m, ((moebius n : ℤ) : ℝ)| / (m : ℝ)
    let E_step : ℝ := (4 * C_sw * (2 / δ) ^ E + 2) / (Real.log (M₀ : ℝ)) ^ (E - 1)
    have hF0 : ∀ m, 0 ≤ F m := fun m => by dsimp only [F]; split_ifs <;> positivity
    have hF1 : ∀ m, F m ≤ 1 := fun m => by
      dsimp only [F]; split_ifs with hm
      · norm_num
      · have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
        rw [div_le_one hmpos]
        calc |∑ n ∈ Finset.Icc 1 m, ((moebius n : ℤ) : ℝ)|
            ≤ ∑ n ∈ Finset.Icc 1 m, |((moebius n : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 m, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
          _ = (m : ℝ) := by simp [Nat.card_Icc]
    have hcontr := discrete_contraction hF0 hF1 hδ0 (by linarith) (by positivity : 0 ≤ E_step)
      (by have : 16 ≤ N₀ := le_max_left _ _; omega : 2 ≤ M₀) (fun m hm => by
        have hmY : Y₀ ≤ (m : ℝ) := by
          have h1 : ⌈Y₀⌉₊ ≤ N₀ := le_max_right _ _
          have h2 : (⌈Y₀⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (h1.trans (hM₀_ge_N0.trans hm))
          exact (Nat.le_ceil Y₀).trans h2
        obtain ⟨hm16, hmd, hmlog, hmpow, hmde⟩ := hY₀ (m : ℝ) hmY
        have hstep := moebius_one_step hδ0 hδ24 hCsw hE2 (by
          have : 16 ≤ N₀ := le_max_left _ _; omega : 16 ≤ m) hmd hmlog hmpow (fun z hzlo _ => by
          have hze : Real.exp 1 ≤ z := hmde.trans hzlo
          have hz2 : 2 ≤ z := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
          have hlogz1 : 1 ≤ Real.log z := by
            rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hze
          have h1 := hSW z 1 (1 : DirichletCharacter ℂ 1) hz2 le_rfl (by
            rw [Nat.cast_one, Real.rpow_one]; exact hlogz1)
          have heq : primeCharacterError z (1 : DirichletCharacter ℂ 1) =
              (((∑ k ∈ Finset.Icc 1 ⌊z⌋₊, Λ k) - z : ℝ) : ℂ) := by
            unfold primeCharacterError primeCharacterPrefix
            rw [if_pos rfl, Icc_one_eq_Ioc_zero]
            simp only [Complex.ofReal_sub, Complex.ofReal_sum]
            congr 1
            refine Finset.sum_congr rfl fun n _ => ?_
            have hu : IsUnit ((n : ZMod 1)) := by
              have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
              rw [this]; exact isUnit_one
            rw [MulChar.one_apply hu, one_mul]
          rw [heq, Complex.norm_real, Real.norm_eq_abs] at h1
          exact h1)
        refine ⟨min (m / ⌊(m : ℝ) ^ δ⌋₊) ⌊(m : ℝ) ^ (1 - δ)⌋₊, hstep.1, hstep.2.1, hstep.2.2.1, fun _ => ?_⟩
        refine hstep.2.2.2.trans (add_le_add le_rfl ?_)
        dsimp only [E_step]
        have hlog_mono : Real.log (M₀ : ℝ) ≤ Real.log (m : ℝ) :=
          Real.log_le_log (by have : 16 ≤ N₀ := le_max_left _ _; exact_mod_cast (show 0 < M₀ by omega))
            (by exact_mod_cast hm)
        exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogM₀_pos _)
          (Real.rpow_le_rpow hlogM₀_pos.le hlog_mono (by linarith))) k N hM₀_le_yk hN1
    have hEstep_le : E_step ≤ (4 * C_sw * (2 / δ) ^ E + 2) * (4 : ℝ) ^ (E - 1) * (Real.log x) ^ (-A) := by
      dsimp only [E_step]
      have hpow_lo : ((1 / 4 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2)) ^ (E - 1) ≤
          (Real.log (M₀ : ℝ)) ^ (E - 1) :=
        Real.rpow_le_rpow (by positivity) hlogM₀_ge (by linarith)
      have hpow_eq : ((1 / 4 : ℝ) * (Real.log x) ^ ((1 : ℝ) / 2)) ^ (E - 1) =
          ((4 : ℝ) ^ (E - 1))⁻¹ * (Real.log x) ^ (A + 1 / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlogx_pos.le,
          one_div, Real.inv_rpow (by norm_num)]
        congr 2; dsimp only [E]; ring
      have hhalf_ge : (Real.log x) ^ A ≤ (Real.log x) ^ (A + 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc (4 * C_sw * (2 / δ) ^ E + 2) / (Real.log (M₀ : ℝ)) ^ (E - 1)
          ≤ (4 * C_sw * (2 / δ) ^ E + 2) / (((4 : ℝ) ^ (E - 1))⁻¹ * (Real.log x) ^ A) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact (mul_le_mul_of_nonneg_left hhalf_ge (by positivity)).trans (hpow_eq ▸ hpow_lo)
        _ = (4 * C_sw * (2 / δ) ^ E + 2) * (4 : ℝ) ^ (E - 1) * (Real.log x) ^ (-A) := by
            rw [Real.rpow_neg hlogx_pos.le, div_mul_eq_div_div, div_inv_eq_mul, div_eq_mul_inv]
    have hFN_eq : F N = |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ)| / (N : ℝ) := by
      dsimp only [F]; rw [if_neg (by omega)]
    rw [hFN_eq, div_le_iff₀ hN_pos] at hcontr
    have hCbig_le : C_big ≤ C_big + C_sm + 1 := by linarith
    calc |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ)|
        ≤ ((1 / 2 : ℝ) ^ k + 2 * E_step) * (N : ℝ) := hcontr
      _ ≤ ((Real.log x) ^ (-A) + 2 * ((4 * C_sw * (2 / δ) ^ E + 2) * (4 : ℝ) ^ (E - 1) * (Real.log x) ^ (-A))) * x :=
          mul_le_mul (add_le_add hk_half (mul_le_mul_of_nonneg_left hEstep_le (by norm_num)))
            hN_le_x hN_pos.le (by positivity)
      _ = C_big * x / (Real.log x) ^ A := by
          dsimp only [C_big]; rw [Real.rpow_neg hlogx_pos.le, div_eq_mul_inv]; ring
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ A := by gcongr
  · push Not at hbig
    have hlogx_le : (Real.log x) ^ A ≤ (Real.log T) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hxpos hbig.le) hA.le
    have htriv : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((moebius n : ℤ) : ℝ)| ≤ x := by
      calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((moebius n : ℤ) : ℝ)|
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |((moebius n : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        _ = (⌊x⌋₊ : ℝ) := by simp [Nat.card_Icc]
        _ ≤ x := Nat.floor_le hxpos.le
    have hCsm_le : C_sm ≤ C_big + C_sm + 1 := by
      have : 0 ≤ C_big := by dsimp only [C_big]; positivity
      linarith
    calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((moebius n : ℤ) : ℝ)|
        ≤ x := htriv
      _ = (Real.log x) ^ A * x / (Real.log x) ^ A := by
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hlogx_pos A)]
      _ ≤ (Real.log T) ^ A * x / (Real.log x) ^ A := by gcongr
      _ = C_sm * x / (Real.log x) ^ A := rfl
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ A := by gcongr

/-- Exact `q`-smooth divisor factorization of `μ(n) * 1_{(n, q) = 1}`:
for every `n ≥ 1`, `∑_{d | n, ∀ p | d, p.Prime → p | q} μ(n / d) = if Nat.Coprime n q then μ n else 0`. -/
private theorem sum_qSmooth_moebius_eq {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors.filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q),
        ((moebius (n / d) : ℤ) : ℝ)) =
      if Nat.Coprime n q then ((moebius n : ℤ) : ℝ) else 0 := by
  by_cases hcop : Nat.Coprime n q
  · rw [if_pos hcop]
    have hfilt : n.divisors.filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hdn, _⟩, hsm⟩
        by_contra hd1
        have hd0 : d ≠ 0 := fun h0 => by subst h0; simp at hdn; omega
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
        have hpq : p ∣ q := hsm p hp hpd
        have hpn : p ∣ n := hpd.trans hdn
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn hpq)
      · rintro rfl
        exact ⟨⟨one_dvd n, by omega⟩, fun p hp hp1 => absurd hp1 hp.not_dvd_one⟩
    rw [hfilt, Finset.sum_singleton, Nat.div_one]
  · rw [if_neg hcop]
    have hne1 : Nat.gcd n q ≠ 1 := hcop
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpn : p ∣ n := hpg.trans (Nat.gcd_dvd_left n q)
    have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_right n q)
    -- Every nonzero term has `n / d` squarefree, so `v_p(n / d) ∈ {0, 1}`, i.e. `p ∣ d` or `p ∣ (n / d)`!
    -- Even cleaner: partition the filtered set by pairing `d` with `d * p` (when `p ∣ (n / d)` and `p^2 ∤ (n / d)`).
    let S := n.divisors.filter (fun d => ∀ r : ℕ, r.Prime → r ∣ d → r ∣ q)
    let k : ℕ := n.factorization p
    have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpn
    -- Partition S into S0 = {d ∈ S | v_p(d) = k}, S1 = {d ∈ S | v_p(d) = k - 1}, Srest = {d ∈ S | v_p(d) < k - 1}
    let S0 := S.filter (fun d => d.factorization p = k)
    let S1 := S.filter (fun d => d.factorization p = k - 1)
    let Srest := S.filter (fun d => d.factorization p + 1 < k)
    have hpart : S = S0 ∪ S1 ∪ Srest := by
      ext d
      simp only [S0, S1, Srest, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        have hdn : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        have hle : d.factorization p ≤ k :=
          (Nat.factorization_le_iff_dvd (by
            have := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1; omega) (by omega)).mpr hdn p
        by_cases h0 : d.factorization p = k
        · exact Or.inl (Or.inl ⟨hd, h0⟩)
        · by_cases h1 : d.factorization p = k - 1
          · exact Or.inl (Or.inr ⟨hd, h1⟩)
          · exact Or.inr ⟨hd, by omega⟩
      · rintro ((⟨hd, _⟩ | ⟨hd, _⟩) | ⟨hd, _⟩) <;> exact hd
    have hdisj01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro d h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hdisj01r : Disjoint (S0 ∪ S1) Srest := by
      rw [Finset.disjoint_left]; intro d h01 hr
      have hrv := (Finset.mem_filter.mp hr).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    have hrest_zero : ∑ d ∈ Srest, ((moebius (n / d) : ℤ) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdS := (Finset.mem_filter.mp hd).1
      have hdv := (Finset.mem_filter.mp hd).2
      have hdn : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hdS).1).1
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hdS).1).ne'
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_ne_zero hd0)).ne'
      have hvq : (n / d).factorization p = k - d.factorization p := by
        have hm := Nat.factorization_mul hd0 hq0
        rw [Nat.mul_div_cancel' hdn] at hm
        have hfp := congrArg (fun f => f p) hm
        simp only [Finsupp.add_apply] at hfp
        omega
      have hp2 : p * p ∣ n / d := by
        have h1 : p ^ 2 ∣ n / d := (hp.pow_dvd_iff_le_factorization hq0).mpr (by omega)
        simpa [sq] using h1
      have hnsq : ¬Squarefree (n / d) := fun hsq => hp.not_isUnit (hsq p hp2)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      simp
    have hpair : ∑ d ∈ S0, ((moebius (n / d) : ℤ) : ℝ) = -(∑ d ∈ S1, ((moebius (n / d) : ℤ) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun d _ => d / p) ?_ ?_ ?_ ?_
      · intro d hd
        have hdS := (Finset.mem_filter.mp hd).1
        have hdv := (Finset.mem_filter.mp hd).2
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hdS).1).ne'
        have hdn : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hdS).1).1
        have hsm := (Finset.mem_filter.mp hdS).2
        have hpd : p ∣ d := (hp.dvd_iff_one_le_factorization hd0).mpr (by omega)
        have hdp0 : d / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd) hp.pos).ne'
        have hdpn : d / p ∣ n := (Nat.div_dvd_of_dvd hpd).trans hdn
        have hvp : (d / p).factorization p = k - 1 := by
          have hm := Nat.factorization_mul hp.ne_zero hdp0
          rw [Nat.mul_div_cancel' hpd] at hm
          have hfp := congrArg (fun f => f p) hm
          simp only [Finsupp.add_apply, hp.factorization_self] at hfp
          omega
        simp only [S1, S, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨⟨hdpn, by omega⟩, fun r hr hrd => hsm r hr (hrd.trans (Nat.div_dvd_of_dvd hpd))⟩, hvp⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        have hd10 : d₁ ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).1).ne'
        have hd20 : d₂ ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).1).ne'
        have hp1 : p ∣ d₁ := (hp.dvd_iff_one_le_factorization hd10).mpr (by have := (Finset.mem_filter.mp hd₁).2; omega)
        have hp2 : p ∣ d₂ := (hp.dvd_iff_one_le_factorization hd20).mpr (by have := (Finset.mem_filter.mp hd₂).2; omega)
        calc d₁ = p * (d₁ / p) := (Nat.mul_div_cancel' hp1).symm
          _ = p * (d₂ / p) := by rw [heq]
          _ = d₂ := Nat.mul_div_cancel' hp2
      · intro e he
        have heS := (Finset.mem_filter.mp he).1
        have hev := (Finset.mem_filter.mp he).2
        have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp heS).1).ne'
        have hen : e ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp heS).1).1
        have hsm := (Finset.mem_filter.mp heS).2
        have hpen : p * e ∣ n := by
          rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hp.ne_zero he0) (by omega)]
          intro r
          rw [Nat.factorization_mul hp.ne_zero he0, Finsupp.add_apply]
          by_cases hrp : r = p
          · subst hrp; rw [hp.factorization_self]; omega
          · rw [hp.factorization, Finsupp.single_eq_of_ne hrp]
            have hle := (Nat.factorization_le_iff_dvd he0 (by omega)).mpr hen r
            omega
        refine ⟨p * e, ?_, Nat.mul_div_cancel_left e hp.pos⟩
        simp only [S0, S, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨hpen, by omega⟩, fun r hr hrpe => ?_⟩, ?_⟩
        · rcases hr.dvd_mul.mp hrpe with hrp | hre
          · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp ▸ hpq
          · exact hsm r hr hre
        · rw [Nat.factorization_mul hp.ne_zero he0, Finsupp.add_apply, hp.factorization_self]; omega
      · intro d hd
        have hdS := (Finset.mem_filter.mp hd).1
        have hdv := (Finset.mem_filter.mp hd).2
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hdS).1).ne'
        have hdn : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hdS).1).1
        have hpd : p ∣ d := (hp.dvd_iff_one_le_factorization hd0).mpr (by omega)
        have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_ne_zero hd0)).ne'
        have hq_eq : n / (d / p) = p * (n / d) := by
          have hdp0 : 0 < d / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd) hp.pos
          have hmul : (d / p) * (p * (n / d)) = n := by
            calc (d / p) * (p * (n / d)) = (p * (d / p)) * (n / d) := by ring
              _ = d * (n / d) := by rw [Nat.mul_div_cancel' hpd]
              _ = n := Nat.mul_div_cancel' hdn
          exact Nat.div_eq_of_eq_mul_left hdp0 (by rw [mul_comm]; exact hmul.symm)
        have hp_not_dvd : ¬(p ∣ n / d) := by
          intro hpdq
          have hm := Nat.factorization_mul hd0 hq0
          rw [Nat.mul_div_cancel' hdn] at hm
          have hfp := congrArg (fun f => f p) hm
          simp only [Finsupp.add_apply] at hfp
          have hpos : 1 ≤ (n / d).factorization p := (hp.dvd_iff_one_le_factorization hq0).mp hpdq
          omega
        have hcop_pq : Nat.Coprime p (n / d) := hp.coprime_iff_not_dvd.mpr hp_not_dvd
        rw [hq_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pq,
          ArithmeticFunction.moebius_apply_prime hp]
        push_cast; ring
    change ∑ d ∈ S, ((moebius (n / d) : ℤ) : ℝ) = 0
    rw [hpart, Finset.sum_union hdisj01r, Finset.sum_union hdisj01, hpair, hrest_zero]
    ring

/-- Auxiliary: bound on the `q`-smooth reciprocal series `∑_{d ≤ N, rad(d) | q} d^{-α} ≤ ∏_{p | q} (1 - p^{-α})^{-1}`. -/
private theorem sum_qSmooth_rpow_le {q N : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα : 1 / 2 ≤ α) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q),
        ((d : ℝ) ^ (-α)) ≤ ((q : ℝ) ^ 2) := by
  -- Every such d factors uniquely as ∏_{p ∈ q.primeFactors} p^{e_p} with e_p ≤ N;
  -- so the sum is bounded by ∏_{p ∈ q.primeFactors} ∑_{e ≤ N} p^{-α e} ≤ ∏_{p | q} 1 / (1 - p^{-1/2}) ≤ ∏_{p | q} 4 ≤ q^2!
  let P := q.primeFactors
  have h1 : ∀ p ∈ P, (1 : ℝ) - (p : ℝ) ^ (-α) ≥ 1 / 4 := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hle : (p : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (p : ℝ) ^ (-α) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))
    have hsqrt2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
      have hsq : ((4 / 3 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ ((1 / 2 : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 / 2 : ℝ))) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
    linarith
  let F : Finset (P → Fin (N + 1)) := Finset.univ
  have hmap : (Finset.Icc 1 N).filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q) ⊆
      F.image (fun e => ∏ p : P, (p : ℕ) ^ (e p : ℕ)) := by
    intro d hd
    obtain ⟨hI, hsm⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hI).1
    have hdN : d ≤ N := (Finset.mem_Icc.mp hI).2
    have he_lt : ∀ p : P, d.factorization (p : ℕ) < N + 1 := by
      intro p
      have hpr : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
      have hpow : (p : ℕ) ^ d.factorization (p : ℕ) ≤ d :=
        Nat.le_of_dvd hd1 (Nat.ordProj_dvd d (p : ℕ))
      have hlt : d.factorization (p : ℕ) < (p : ℕ) ^ d.factorization (p : ℕ) :=
        Nat.lt_pow_self hpr.one_lt
      omega
    refine Finset.mem_image.mpr ⟨fun p => ⟨d.factorization (p : ℕ), he_lt p⟩, Finset.mem_univ _, ?_⟩
    have hsub : d.primeFactors ⊆ P := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        hsm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), by omega⟩
    have hprod_eq : ∏ p : P, (p : ℕ) ^ d.factorization (p : ℕ) =
        ∏ p ∈ P, p ^ d.factorization p := Finset.prod_coe_sort P (fun p => p ^ d.factorization p)
    rw [hprod_eq]
    have hprod2 : ∏ p ∈ P, p ^ d.factorization p = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      refine (Finset.prod_subset hsub fun p _ hpnot => ?_).symm
      have : d.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
        simpa [Nat.support_factorization] using hpnot)
      simp [this]
    rw [hprod2, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  have hsum_le :
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q), (d : ℝ) ^ (-α) ≤
      ∏ p : P, ∑ e : Fin (N + 1), ((p : ℕ) : ℝ) ^ (-α * (e : ℕ)) := by
    calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q), (d : ℝ) ^ (-α)
        ≤ ∑ d ∈ F.image (fun e => ∏ p : P, (p : ℕ) ^ (e p : ℕ)), (d : ℝ) ^ (-α) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
      _ ≤ ∑ e ∈ F, (((∏ p : P, (p : ℕ) ^ (e p : ℕ)) : ℕ) : ℝ) ^ (-α) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∑ e ∈ F, ∏ p : P, ((p : ℕ) : ℝ) ^ (-α * (e p : ℕ)) := by
          have hrpow_prod : ∀ (s : Finset P) (g : P → ℝ) (y : ℝ),
              (∀ i ∈ s, 0 ≤ g i) → (∏ i ∈ s, g i) ^ y = ∏ i ∈ s, (g i) ^ y := by
            intro s g y hg
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.prod_cons,
                Real.mul_rpow (hg a (Finset.mem_cons_self _ _))
                  (Finset.prod_nonneg fun i hi => hg i (Finset.mem_cons_of_mem hi)),
                ih (fun i hi => hg i (Finset.mem_cons_of_mem hi))]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Nat.cast_prod, hrpow_prod Finset.univ (fun p : P => (((p : ℕ) ^ (e p : ℕ) : ℕ) : ℝ)) (-α)
            (fun p _ => by positivity)]
          refine Finset.prod_congr rfl fun p _ => ?_
          have hp0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm]
      _ = ∏ p : P, ∑ e : Fin (N + 1), ((p : ℕ) : ℝ) ^ (-α * (e : ℕ)) :=
          (Fintype.prod_sum (fun (p : P) (e : Fin (N + 1)) => ((p : ℕ) : ℝ) ^ (-α * (e : ℕ)))).symm
  have hgeom : ∀ p : P, ∑ e : Fin (N + 1), ((p : ℕ) : ℝ) ^ (-α * (e : ℕ)) ≤ 4 := by
    intro p
    have hpr : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hpr.pos
    let r : ℝ := ((p : ℕ) : ℝ) ^ (-α)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 3 / 4 := by linarith [h1 p.1 p.2]
    have hsum_eq : ∑ e : Fin (N + 1), ((p : ℕ) : ℝ) ^ (-α * (e : ℕ)) = ∑ e ∈ Finset.range (N + 1), r ^ e := by
      rw [Fin.sum_univ_eq_sum_range (fun e => ((p : ℕ) : ℝ) ^ (-α * (e : ℕ)))]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [r]
      rw [← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-α)) e, ← Real.rpow_mul hp_pos.le]
    rw [hsum_eq, geom_sum_eq (by linarith : r ≠ 1)]
    have hnum : 0 ≤ 1 - r ^ (N + 1) := by
      have : r ^ (N + 1) ≤ 1 := pow_le_one₀ hr0 (by linarith)
      linarith
    have hden : (1 / 4 : ℝ) ≤ 1 - r := by linarith
    rw [show (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) by
      field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring]
    calc (1 - r ^ (N + 1)) / (1 - r)
        ≤ 1 / (1 / 4 : ℝ) := div_le_div₀ zero_le_one (by linarith [pow_nonneg hr0 (N + 1)]) (by norm_num) hden
      _ = 4 := by norm_num
  have hprod_le : ∏ p : P, (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h4 : ∏ p : P, (4 : ℝ) ≤ ∏ p : P, ((p : ℕ) : ℝ) ^ 2 := by
      gcongr with p _
      have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors p.2).two_le
      nlinarith
    have hrad : (∏ p ∈ P, p) ≤ q :=
      Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    have hradR : (∏ p : P, ((p : ℕ) : ℝ)) ≤ (q : ℝ) := by
      rw [Finset.prod_coe_sort P (fun p => (p : ℝ)), ← Nat.cast_prod]
      exact_mod_cast hrad
    calc ∏ p : P, (4 : ℝ) ≤ ∏ p : P, ((p : ℕ) : ℝ) ^ 2 := h4
      _ = (∏ p : P, ((p : ℕ) : ℝ)) ^ 2 := Finset.prod_pow Finset.univ 2 (fun p : P => ((p : ℕ) : ℝ))
      _ ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hradR 2
  have hstep_p : ∏ p : P, ∑ e : Fin (N + 1), ((p : ℕ) : ℝ) ^ (-α * (e : ℕ)) ≤ ∏ _p : P, (4 : ℝ) := by
    gcongr with p _
    exact hgeom p
  exact hsum_le.trans (hstep_p.trans hprod_le)

/-- Unconditional Siegel–Walfisz for `μ` twisted by the principal character `χ = 1` mod `q`. -/
theorem uncond_sw_moebius_principal (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ),
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), ((moebius n : ℤ) : ℝ)| ≤
        C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, hC₁, hM1⟩ := uncond_sw_moebius_one (A + 2 * B) (by positivity)
  have hev : ∀ᶠ x : ℝ in atTop,
      (16 : ℝ) ≤ x ∧ (Real.log x) ^ (A + 2 * B) ≤ x ^ ((1 : ℝ) / 4) := by
    filter_upwards [eventually_ge_atTop (16 : ℝ),
      eventually_log_rpow_le_rpow (A + 2 * B) (by norm_num : (0 : ℝ) < 1 / 4)] with x h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  let T : ℝ := max X₁ 16
  let C_big : ℝ := C₁ * (2 : ℝ) ^ (A + 2 * B) + 1
  let C_sm : ℝ := (Real.log T) ^ A
  have hT_ge16 : (16 : ℝ) ≤ T := le_max_right _ _
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hCsm_nn : 0 ≤ C_sm := Real.rpow_nonneg hlogT_pos.le A
  refine ⟨C_big + C_sm + 1, by positivity, ?_⟩
  intro x q hx2 hq hqB
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hbig : T ≤ x
  · obtain ⟨hx16, hlogpow⟩ := hX₁ x ((le_max_left _ _).trans hbig)
    set N : ℕ := ⌊x⌋₊
    let Sm : Finset ℕ := (Finset.Icc 1 N).filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q)
    have hfact : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q), ((moebius n : ℤ) : ℝ) =
        ∑ d ∈ Sm, ∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ) := by
      rw [Finset.sum_filter]
      have hrew : ∀ n ∈ Finset.Icc 1 N,
          (if Nat.Coprime n q then ((moebius n : ℤ) : ℝ) else 0) =
          ∑ d ∈ n.divisors.filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q),
            ((moebius (n / d) : ℤ) : ℝ) := fun n hn =>
        (sum_qSmooth_moebius_eq hq (Finset.mem_Icc.mp hn).1).symm
      rw [Finset.sum_congr rfl hrew]
      -- Swap order of summation via (d, m) with d * m = n
      trans ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Sm, if d ∣ n then ((moebius (n / d) : ℤ) : ℝ) else 0
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext d; simp only [Sm, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨fun ⟨⟨hdn, _⟩, hsm⟩ => ⟨⟨⟨Nat.pos_of_dvd_of_pos hdn hn1,
              (Nat.le_of_dvd hn1 hdn).trans hnN⟩, hsm⟩, hdn⟩,
            fun ⟨⟨_, hsm⟩, hdn⟩ => ⟨⟨hdn, by omega⟩, hsm⟩⟩) (fun _ _ => rfl)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
        · intro n hn
          obtain ⟨hI, hdn⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hI).1 hdn) hd1,
            Nat.div_le_div_right (Finset.mem_Icc.mp hI).2⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          have hd1' := (Finset.mem_filter.mp hn₁).2
          have hd2' := (Finset.mem_filter.mp hn₂).2
          calc n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' hd1').symm
            _ = d * (n₂ / d) := by rw [heq]
            _ = n₂ := Nat.mul_div_cancel' hd2'
        · intro m hm
          obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
          refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.mul_pos hd1 hm1, by have := (Nat.le_div_iff_mul_le hd1).mp hmN; linarith⟩, ⟨m, rfl⟩⟩,
            Nat.mul_div_cancel_left m hd1⟩
        · intro _ _; rfl
    rw [hfact]
    -- Split Sm into d ≤ √x vs d > √x
    rw [← Finset.sum_filter_add_sum_filter_not Sm (fun d : ℕ => (d : ℝ) ≤ x ^ ((1 : ℝ) / 2))]
    have hpart_small : |∑ d ∈ Sm.filter (fun d : ℕ => (d : ℝ) ≤ x ^ ((1 : ℝ) / 2)),
        ∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)| ≤
        C₁ * (2 : ℝ) ^ (A + 2 * B) * x / (Real.log x) ^ A := by
      have hpt : ∀ d ∈ Sm.filter (fun d : ℕ => (d : ℝ) ≤ x ^ ((1 : ℝ) / 2)),
          |∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)| ≤
          C₁ * (2 : ℝ) ^ (A + 2 * B) * x / (Real.log x) ^ (A + 2 * B) * ((d : ℝ) ^ (-(1 : ℝ))) := by
        intro d hd
        obtain ⟨hdSm, hdle⟩ := Finset.mem_filter.mp hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdSm).1).1
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hxd_ge : x ^ ((1 : ℝ) / 2) ≤ x / (d : ℝ) := by
          rw [le_div_iff₀ hdpos]
          calc x ^ ((1 : ℝ) / 2) * (d : ℝ)
              ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hdle (by positivity)
            _ = x := by rw [← Real.rpow_add hxpos]; norm_num
        have hxd2 : 2 ≤ x / (d : ℝ) := by
          have h4 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
            have hsq : (4 : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 2)) ^ 2 := by
              rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hxpos.le]
              norm_num; linarith
            exact (le_abs_self _).trans (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
          linarith
        have hfl_eq : ⌊x / (d : ℝ)⌋₊ = N / d := by
          rw [Nat.floor_eq_iff (by positivity)]
          constructor
          · rw [le_div_iff₀ hdpos]
            calc ((N / d : ℕ) : ℝ) * (d : ℝ) = (((N / d) * d : ℕ) : ℝ) := by push_cast; rfl
              _ ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N d
              _ ≤ x := Nat.floor_le hxpos.le
          · rw [div_lt_iff₀ hdpos]
            have h1 : N < (N / d + 1) * d := by
              have hmod := Nat.div_add_mod N d
              have hlt := Nat.mod_lt N hd1
              nlinarith
            have h2 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
            have h3 : (N : ℝ) + 1 ≤ ((N / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by
              have : N + 1 ≤ (N / d) * d + d := by nlinarith
              exact_mod_cast this
            linarith
        have hm1 := hM1 (x / (d : ℝ)) hxd2
        rw [hfl_eq] at hm1
        have hlog_lb : Real.log x / 2 ≤ Real.log (x / (d : ℝ)) := by
          calc Real.log x / 2 = ((1 : ℝ) / 2) * Real.log x := by ring
            _ = Real.log (x ^ ((1 : ℝ) / 2)) := (Real.log_rpow hxpos _).symm
            _ ≤ Real.log (x / (d : ℝ)) := Real.log_le_log (by positivity) hxd_ge
        have hpow_lb : (Real.log x / 2) ^ (A + 2 * B) ≤ (Real.log (x / (d : ℝ))) ^ (A + 2 * B) :=
          Real.rpow_le_rpow (by positivity) hlog_lb (by positivity)
        calc |∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)|
            ≤ C₁ * (x / (d : ℝ)) / (Real.log (x / (d : ℝ))) ^ (A + 2 * B) := hm1
          _ ≤ C₁ * (x / (d : ℝ)) / (Real.log x / 2) ^ (A + 2 * B) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_lb
          _ = C₁ * (2 : ℝ) ^ (A + 2 * B) * x / (Real.log x) ^ (A + 2 * B) * ((d : ℝ) ^ (-(1 : ℝ))) := by
              rw [Real.div_rpow hlogx_pos.le (by norm_num), Real.rpow_neg hdpos.le, Real.rpow_one]
              field_simp [hdpos.ne', ne_of_gt (Real.rpow_pos_of_pos hlogx_pos _)]
      have hq2 : (q : ℝ) ^ 2 ≤ (Real.log x) ^ (2 * B) := by
        calc (q : ℝ) ^ 2 ≤ ((Real.log x) ^ B) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hqB 2
          _ = (Real.log x) ^ (2 * B) := by
              rw [← Real.rpow_natCast ((Real.log x) ^ B) 2, ← Real.rpow_mul hlogx_pos.le]
              congr 1; push_cast; ring
      have hpow_split : (Real.log x) ^ (A + 2 * B) = (Real.log x) ^ A * (Real.log x) ^ (2 * B) :=
        Real.rpow_add hlogx_pos A (2 * B)
      calc |∑ d ∈ Sm.filter (fun d : ℕ => (d : ℝ) ≤ x ^ ((1 : ℝ) / 2)),
              ∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)|
          ≤ ∑ d ∈ Sm.filter (fun d : ℕ => (d : ℝ) ≤ x ^ ((1 : ℝ) / 2)),
              C₁ * (2 : ℝ) ^ (A + 2 * B) * x / (Real.log x) ^ (A + 2 * B) * ((d : ℝ) ^ (-(1 : ℝ))) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
        _ = C₁ * (2 : ℝ) ^ (A + 2 * B) * x / (Real.log x) ^ (A + 2 * B) *
              ∑ d ∈ Sm.filter (fun d : ℕ => (d : ℝ) ≤ x ^ ((1 : ℝ) / 2)), ((d : ℝ) ^ (-(1 : ℝ))) := by
            rw [← Finset.mul_sum]
        _ ≤ C₁ * (2 : ℝ) ^ (A + 2 * B) * x / (Real.log x) ^ (A + 2 * B) *
              ∑ d ∈ Sm, ((d : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)) (by positivity)
        _ ≤ C₁ * (2 : ℝ) ^ (A + 2 * B) * x / (Real.log x) ^ (A + 2 * B) * (q : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_qSmooth_rpow_le hq (by norm_num)) (by positivity)
        _ ≤ C₁ * (2 : ℝ) ^ (A + 2 * B) * x / (Real.log x) ^ (A + 2 * B) * (Real.log x) ^ (2 * B) :=
            mul_le_mul_of_nonneg_left hq2 (by positivity)
        _ = C₁ * (2 : ℝ) ^ (A + 2 * B) * x / (Real.log x) ^ A := by
            rw [hpow_split]; field_simp [ne_of_gt (Real.rpow_pos_of_pos hlogx_pos _)]
    have hpart_large : |∑ d ∈ Sm.filter (fun d : ℕ => ¬((d : ℝ) ≤ x ^ ((1 : ℝ) / 2))),
        ∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)| ≤ x / (Real.log x) ^ A := by
      have hpt : ∀ d ∈ Sm.filter (fun d : ℕ => ¬((d : ℝ) ≤ x ^ ((1 : ℝ) / 2))),
          |∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)| ≤
          x ^ ((3 : ℝ) / 4) * ((d : ℝ) ^ (-(1 / 2 : ℝ))) := by
        intro d hd
        obtain ⟨hdSm, hdgt⟩ := Finset.mem_filter.mp hd
        push Not at hdgt
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdSm).1).1
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have htriv : |∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)| ≤ x / (d : ℝ) := by
          calc |∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)|
              ≤ ∑ m ∈ Finset.Icc 1 (N / d), |((moebius m : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _m ∈ Finset.Icc 1 (N / d), (1 : ℝ) := Finset.sum_le_sum fun m _ => by
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
            _ = ((N / d : ℕ) : ℝ) := by simp [Nat.card_Icc]
            _ ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
            _ ≤ x / (d : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) hdpos.le
        have hd_half : x ^ ((1 : ℝ) / 4) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) := by
          calc x ^ ((1 : ℝ) / 4) = (x ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) := by
                rw [← Real.rpow_mul hxpos.le]; norm_num
            _ ≤ (d : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hdgt.le (by norm_num)
        refine htriv.trans ?_
        have hsplit_d : (d : ℝ) = (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hdpos]; norm_num
        have hsplit_x : x = x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hxpos]; norm_num
        rw [Real.rpow_neg hdpos.le, ← div_eq_mul_inv, div_le_div_iff₀ hdpos (by positivity)]
        calc x * (d : ℝ) ^ ((1 : ℝ) / 2)
            = x ^ ((3 : ℝ) / 4) * (x ^ ((1 : ℝ) / 4) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by
              conv_lhs => rw [hsplit_x]
              ring
          _ ≤ x ^ ((3 : ℝ) / 4) * ((d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_half (by positivity)) (by positivity)
          _ = x ^ ((3 : ℝ) / 4) * (d : ℝ) := by rw [← hsplit_d]
      have hq2 : (q : ℝ) ^ 2 ≤ (Real.log x) ^ (2 * B) := by
        calc (q : ℝ) ^ 2 ≤ ((Real.log x) ^ B) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hqB 2
          _ = (Real.log x) ^ (2 * B) := by
              rw [← Real.rpow_natCast ((Real.log x) ^ B) 2, ← Real.rpow_mul hlogx_pos.le]
              congr 1; push_cast; ring
      calc |∑ d ∈ Sm.filter (fun d : ℕ => ¬((d : ℝ) ≤ x ^ ((1 : ℝ) / 2))),
              ∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)|
          ≤ ∑ d ∈ Sm.filter (fun d : ℕ => ¬((d : ℝ) ≤ x ^ ((1 : ℝ) / 2))),
              x ^ ((3 : ℝ) / 4) * ((d : ℝ) ^ (-(1 / 2 : ℝ))) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
        _ = x ^ ((3 : ℝ) / 4) *
              ∑ d ∈ Sm.filter (fun d : ℕ => ¬((d : ℝ) ≤ x ^ ((1 : ℝ) / 2))), ((d : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [← Finset.mul_sum]
        _ ≤ x ^ ((3 : ℝ) / 4) * ∑ d ∈ Sm, ((d : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)) (by positivity)
        _ ≤ x ^ ((3 : ℝ) / 4) * (q : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_qSmooth_rpow_le hq le_rfl) (by positivity)
        _ ≤ x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (2 * B) :=
            mul_le_mul_of_nonneg_left hq2 (by positivity)
        _ ≤ x / (Real.log x) ^ A := by
            rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
            calc x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (2 * B) * (Real.log x) ^ A
                = x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 2 * B) := by
                  rw [mul_assoc, ← Real.rpow_add hlogx_pos]; congr 2; ring
              _ ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_left hlogpow (by positivity)
              _ = x := by rw [← Real.rpow_add hxpos]; norm_num
    have hCbig_le : C_big ≤ C_big + C_sm + 1 := by linarith
    calc |(∑ d ∈ Sm.filter (fun d : ℕ => (d : ℝ) ≤ x ^ ((1 : ℝ) / 2)),
              ∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)) +
          (∑ d ∈ Sm.filter (fun d : ℕ => ¬((d : ℝ) ≤ x ^ ((1 : ℝ) / 2))),
              ∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ))|
        ≤ |∑ d ∈ Sm.filter (fun d : ℕ => (d : ℝ) ≤ x ^ ((1 : ℝ) / 2)),
              ∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)| +
          |∑ d ∈ Sm.filter (fun d : ℕ => ¬((d : ℝ) ≤ x ^ ((1 : ℝ) / 2))),
              ∑ m ∈ Finset.Icc 1 (N / d), ((moebius m : ℤ) : ℝ)| := abs_add_le _ _
      _ ≤ C₁ * (2 : ℝ) ^ (A + 2 * B) * x / (Real.log x) ^ A + x / (Real.log x) ^ A := add_le_add hpart_small hpart_large
      _ = C_big * x / (Real.log x) ^ A := by dsimp only [C_big]; ring
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ A := by gcongr
  · push Not at hbig
    have hlogx_le : (Real.log x) ^ A ≤ (Real.log T) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hxpos hbig.le) hA.le
    have htriv : |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), ((moebius n : ℤ) : ℝ)| ≤ x := by
      calc |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), ((moebius n : ℤ) : ℝ)|
          ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), |((moebius n : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => abs_nonneg _)).trans (Finset.sum_le_sum fun n _ => by
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n))
        _ = (⌊x⌋₊ : ℝ) := by simp [Nat.card_Icc]
        _ ≤ x := Nat.floor_le hxpos.le
    have hCsm_le : C_sm ≤ C_big + C_sm + 1 := by
      have : 0 ≤ C_big := by dsimp only [C_big]; positivity
      linarith
    calc |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), ((moebius n : ℤ) : ℝ)|
        ≤ x := htriv
      _ = (Real.log x) ^ A * x / (Real.log x) ^ A := by
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hlogx_pos A)]
      _ ≤ (Real.log T) ^ A * x / (Real.log x) ^ A := by gcongr
      _ = C_sm * x / (Real.log x) ^ A := rfl
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ A := by gcongr

/-- Combined unconditional Siegel–Walfisz for `μ` twisted by ANY Dirichlet character `χ`
(primitive or imprimitive, principal or nonprincipal) of modulus `1 ≤ q ≤ (log x)^B`. -/
theorem uncond_sw_moebius_char (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q),
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖ ≤
        C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, hC₁, hNP⟩ := uncond_sw_moebius_nonprincipal A B hA hB
  obtain ⟨C₂, hC₂, hP⟩ := uncond_sw_moebius_principal A B hA hB
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro x q χ hx2 hq hqB
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hχ : χ = 1
  · subst hχ
    have heq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) (n : ZMod q) * ((moebius n : ℤ) : ℂ) =
        (((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), ((moebius n : ℤ) : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hcop : Nat.Coprime n q
      · rw [if_pos hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop), one_mul]
        push_cast; rfl
      · rw [ite_eq_right hcop, MulChar.map_nonunit _ (fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu)),
          zero_mul]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact (hP x q hx2 hq hqB).trans (by gcongr; exact le_max_right _ _)
  · exact (hNP x q χ hx2 hq hqB hχ).trans (by gcongr; exact le_max_left _ _)

end
end Bfi47
