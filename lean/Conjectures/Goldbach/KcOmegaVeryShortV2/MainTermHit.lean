import Mathlib
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.AssemblyPrep
import Conjectures.Goldbach.KcOmegaVeryShortV2.TransferSub
import Conjectures.Goldbach.KcOmegaVeryShortV2.MertensGrh
import Conjectures.Goldbach.KcOmegaVeryShortV2.MainTermHitAux

/-!
# Main Term Evaluation for `KcOmegaVeryShortV2`

Proves `main_term_hit_eval`, using helper lemmas from `MainTermHitAux`.
-/

namespace KcOmegaVeryShortV2.MainTermHit

open Finset Real Filter Topology
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MajorArcs
open KcOmegaVeryShortAsymptotic.Assembly
open KcOmegaVeryShortV2.TransferSub KcOmegaVeryShortV2.MertensGrh
open scoped BigOperators Classical

noncomputable section

/-! ### 5. Main-term evaluation for `S_hit` via inclusion-exclusion + Selberg-Delange -/

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4000 in
/-- Evaluates `S_hit(N, j, sqfree)` for `Even N ∈ [X, 2X]` and `Z' ∈ [L^(2B), Y_sm]`. -/
theorem main_term_hit_eval
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hSD : SDProp)
    {j : ℕ} (hj : 2 ≤ j) {B ε : ℝ} (hB : 100 ≤ B) (hε : 0 < ε) :
    ∃ X_main : ℕ, ∀ X : ℕ, X_main ≤ X →
      let L : ℝ := Real.log (X : ℝ)
      let L2 : ℝ := Real.log (Real.log (X : ℝ))
      let Y_sm : ℝ := (X : ℝ) ^ (1 / (200 * L2))
      ∀ N : ℕ, Even N → X ≤ N → N ≤ 2 * X →
      ∀ Z' : ℝ, L ^ (2 * B) ≤ Z' → Z' ≤ Y_sm →
      ∀ sqfree : Bool,
        let S_hit : ℝ := ∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m =>
          ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m) ∧ hasHitPrime (L ^ B) Z' m),
          rfun N m
        let betaZ' : ℝ := betaZDef j L L2 B Z'
        let main_hit : ℝ := betaZ' * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (j - 1) /
          (((Nat.factorial (j - 1)) : ℝ) * Real.log (N : ℝ))
        |S_hit - main_hit| ≤ (ε / 10) * main_hit := by
  obtain ⟨C_4, hC4, hPC⟩ := grh_prime_count_vs_inv_log hGRH
  obtain ⟨C_sd, hCsd, X0_sd, hSD_1⟩ := hSD (1 : ℝ) zero_lt_one
  obtain ⟨X_mert, hMertBds⟩ := bsum_bounds_grh hGRH hj hB hε
  let r' : ℕ := j - 1
  have hr'_pos : 1 ≤ r' := by dsimp [r']; omega
  have hr'_R : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_pos
  let W_j : ℝ := (r' : ℝ) * (2 : ℝ) ^ r'
  have hWj_pos : 0 < W_j := by dsimp [W_j]; positivity
  let δ_main : ℝ := min (1 / 10 : ℝ) (ε / (40 * W_j))
  have hδm_pos : 0 < δ_main := lt_min (by norm_num) (by positivity)
  have hδm_le10 : δ_main ≤ 1 / 10 := min_le_left _ _
  let η : ℝ := min (1 / 40 : ℝ) (δ_main / (40 * ((r' : ℝ) + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le40 : η ≤ 1 / 40 := min_le_left _ _
  -- Properties of pR, R1g, R1f at R = 1
  let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)}
  have hpR_ne : ({p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)}).Nonempty :=
    ⟨2, Nat.prime_two, by norm_num⟩
  have hpR_mem : pR.Prime ∧ (1 : ℝ) < (pR : ℝ) := Nat.sInf_mem hpR_ne
  let R1g : ℝ := ((1 : ℝ) + ((1 : ℝ) + (pR : ℝ)) / 2) / 2
  have h1_lt_R1g : (1 : ℝ) < R1g := by dsimp [R1g]; linarith [hpR_mem.2]
  -- Gamma continuity at 0
  have hGam_cont : ContinuousAt (fun x : ℝ => Real.Gamma (1 + x)) 0 := by
    have hne : ∀ m : ℕ, (1 : ℝ) + 0 ≠ -(m : ℝ) := fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Real.differentiableAt_Gamma hne).continuousAt.comp (continuousAt_const.add continuousAt_id)
  have hGam_nhds : ∀ᶠ x : ℝ in nhds (0 : ℝ), |Real.Gamma (1 + x) - 1| < η := by
    have h1 := hGam_cont.tendsto.eventually (Metric.ball_mem_nhds (Real.Gamma (1 + 0)) hη_pos)
    filter_upwards [h1] with x hx
    simpa [Metric.mem_ball, Real.dist_eq] using hx
  obtain ⟨δ_Γ, hδΓ_pos, hδΓ⟩ := Metric.eventually_nhds_iff.mp hGam_nhds
  -- Asymptotic limits
  have hL_atTop : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have hL2_atTop : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_vs_L2 : ∀ c : ℝ, 0 < c →
      ∀ᶠ x : ℝ in Filter.atTop, 12 * Real.log (Real.log (Real.log x)) + 34 ≤ c * Real.log (Real.log x) := by
    intro c hc
    have h0 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    filter_upwards [(h0.comp hL2_atTop).eventually (Iio_mem_nhds (show 0 < c / 24 by positivity)),
      hL2_atTop.eventually_ge_atTop (max 10 (68 / c))] with x hx hL2
    simp only [Function.comp_apply, Set.mem_Iio, Real.rpow_one] at hx
    have hL2p : 0 < Real.log (Real.log x) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hL2)
    have h1 : 12 * Real.log (Real.log (Real.log x)) < (c / 2) * Real.log (Real.log x) := by
      have := (div_lt_iff₀ hL2p).mp hx; linarith
    have h2 : 34 ≤ (c / 2) * Real.log (Real.log x) := by
      have := (div_le_iff₀ hc).mp (le_trans (le_max_right _ _) hL2); linarith
    linarith
  have hpoly_vs_x : ∀ P : ℝ, ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ P ≤ x ^ (1 / 10 : ℝ) := by
    intro P
    have h0 := (isLittleO_log_rpow_rpow_atTop P (show (0 : ℝ) < 1 / 10 by norm_num)).tendsto_div_nhds_zero
    filter_upwards [h0.eventually (Iio_mem_nhds zero_lt_one), Filter.eventually_ge_atTop (2 : ℝ)] with x hx _
    exact ((div_lt_one (Real.rpow_pos_of_pos (by linarith) _)).mp hx).le
  have hL2_pow_vs_L : ∀ᶠ x : ℝ in Filter.atTop, (Real.log (Real.log x) + 1) ^ j ≤ Real.log x := by
    have h0 := (isLittleO_log_rpow_rpow_atTop (j : ℝ) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    filter_upwards [(h0.comp hL_atTop).eventually (Iio_mem_nhds (show 0 < 1 / (2 : ℝ) ^ j by positivity)),
      hL_atTop.eventually_ge_atTop (10 : ℝ), hL2_atTop.eventually_ge_atTop (2 : ℝ)] with x hx hL10 hL2
    simp only [Function.comp_apply, Real.rpow_one, Real.rpow_two] at hx
    have hLp : 0 < Real.log x := by linarith
    have h1 : (Real.log (Real.log x) + 1) ^ j ≤ (2 * Real.log (Real.log x)) ^ j :=
      pow_le_pow_left₀ (by linarith) (by linarith) j
    have h2 : (2 * Real.log (Real.log x)) ^ j = (2 : ℝ) ^ j * (Real.log (Real.log x)) ^ (j : ℝ) := by
      rw [mul_pow, Real.rpow_natCast]
    have h3 : (Real.log (Real.log x)) ^ (j : ℝ) < (1 / (2 : ℝ) ^ j) * Real.log x := (div_lt_iff₀ hLp).mp hx
    have h4 : (2 : ℝ) ^ j * (Real.log (Real.log x)) ^ (j : ℝ) < Real.log x := by
      have := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < (2 : ℝ) ^ j by positivity)
      have hrew : (2 : ℝ) ^ j * ((1 / (2 : ℝ) ^ j) * Real.log x) = Real.log x := by field_simp [(show (2 : ℝ) ^ j ≠ 0 by positivity)]
      linarith
    linarith
  let c_small : ℝ := min (1 / 10 : ℝ) (η / (200 * ((r' : ℝ) + 1)))
  have hc_small_pos : 0 < c_small := lt_min (by norm_num) (by positivity)
  let M_L2 : ℝ := max (1000 * (j : ℝ)) (max (4 * (r' : ℝ) / δ_Γ)
    (max (200 * ((r' : ℝ) + 1) / η) (max (100 * (4 * C_sd + 100) * ((r' : ℝ) + 1) / δ_main)
      (1000 * (j : ℝ) * ((r' : ℝ) + 1) / η))))
  let M_L : ℝ := max (100000000 : ℝ) (max ((1000 * (C_4 + C_sd + 100) / δ_main) ^ 2)
    (max (1000 * ((j : ℝ) + 1) / ε) (1000 * (j : ℝ) / η)))
  have hEv : ∀ᶠ x : ℝ in Filter.atTop,
      (1000000 : ℝ) ≤ x ∧
      (max X0_sd 100000) ^ (2 : ℝ) ≤ x ∧
      M_L ≤ Real.log x ∧
      M_L2 ≤ Real.log (Real.log x) ∧
      (12 * Real.log (Real.log (Real.log x)) + 34 ≤ c_small * Real.log (Real.log x)) ∧
      ((Real.log x) ^ (20 : ℝ) ≤ x ^ (1 / 10 : ℝ)) ∧
      ((Real.log (Real.log x) + 1) ^ j ≤ Real.log x) := by
    filter_upwards [Filter.eventually_ge_atTop (1000000 : ℝ),
      Filter.eventually_ge_atTop ((max X0_sd 100000) ^ (2 : ℝ)),
      hL_atTop.eventually_ge_atTop M_L,
      hL2_atTop.eventually_ge_atTop M_L2,
      hL3_vs_L2 c_small hc_small_pos,
      hpoly_vs_x 20,
      hL2_pow_vs_L] with x h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨X_thr, hX_thr⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨max X_mert (max 1000000 (⌈X_thr⌉₊ + 1)), ?_⟩
  intro X hX L L2 Y_sm N hEvN hXN hN2X Z' hZ'_lo hZ'_hi sqfree S_hit betaZ' main_hit
  have hX_ge_thr : X_thr ≤ (X : ℝ) := (Nat.le_ceil X_thr).trans (by exact_mod_cast (show ⌈X_thr⌉₊ ≤ X by omega))
  obtain ⟨hX1e6, hXsd2, hL_ML, hL2_ML2, hsN_csmall, hL20_x10, hL2j_L⟩ := hX_thr (X : ℝ) hX_ge_thr
  obtain ⟨hLB_1e4, hL2B_Y, hY_exp, hZ_bds_all, _⟩ := hMertBds X (le_trans (le_max_left _ _) hX)
  have hZ'_exp : Z' ≤ Real.exp (L / L2) := hZ'_hi.trans hY_exp
  obtain ⟨hbsum_lo, hbsum_hi, hbsum_le_beta, hbeta_lo, hbeta_hi⟩ := hZ_bds_all Z' hZ'_lo hZ'_exp
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL_ge : (100000000 : ℝ) ≤ L := le_trans (le_max_left _ _) hL_ML
  have hLpos : 0 < L := by linarith
  have hL2_ge : (1000 * (j : ℝ)) ≤ L2 := le_trans (le_max_left _ _) hL2_ML2
  have hj2R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hL2_ge1000 : (1000 : ℝ) ≤ L2 := by nlinarith
  have hL2pos : 0 < L2 := by linarith
  have hL2_le_sqL : L2 ≤ Real.sqrt L := by
    have h1 : (L2 + 1) ^ 2 ≤ (L2 + 1) ^ j := pow_le_pow_right₀ (by linarith) hj
    have h2 : L2 ^ 2 ≤ L := by nlinarith [hL2j_L]
    exact Real.le_sqrt_of_sq_le h2
  have hC4_δ_sqL : 1000 * (C_4 + C_sd + 100) / δ_main ≤ Real.sqrt L :=
    Real.le_sqrt_of_sq_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ML)
  have hC4_δ_L : 1000 * (C_4 + C_sd + 100) / δ_main ≤ L :=
    hC4_δ_sqL.trans (by rw [Real.sqrt_le_left hLpos.le]; nlinarith)
  have h1000j_ε : 1000 * ((j : ℝ) + 1) / ε ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ML
  have hlogN_ge : L ≤ Real.log (N : ℝ) := Real.log_le_log hXpos (by exact_mod_cast hXN)
  have hlogN_le_L1 : Real.log (N : ℝ) ≤ L + 1 := by
    have h1 := Real.log_le_log hNpos (show (N : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast hN2X)
    rw [Real.log_mul (by norm_num) hXpos.ne'] at h1
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hL2N_ge : L2 ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log hLpos hlogN_ge
  have hL2N_le : Real.log (Real.log (N : ℝ)) ≤ L2 + 1 / L := by
    have h1 := Real.log_le_log hlogN_pos hlogN_le_L1
    have h2 : Real.log (L + 1) = L2 + Real.log (1 + 1 / L) := by
      rw [show L + 1 = L * (1 + 1 / L) by field_simp [hLpos.ne'], Real.log_mul hLpos.ne' (by positivity)]
    have h3 : Real.log (1 + 1 / L) ≤ 1 / L := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / L by positivity)]
    linarith
  have hL2N_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  -- Lower bound on main_hit: main_hit ≥ X / L^3
  have hmain_ge : (X : ℝ) / L ^ (3 : ℝ) ≤ main_hit := by
    dsimp [main_hit, betaZ']
    have hfact_le : ((Nat.factorial r' : ℕ) : ℝ) ≤ L := by
      have hfj : Nat.factorial r' ≤ j ^ j :=
        (Nat.factorial_le (show r' ≤ j by omega)).trans (Nat.factorial_le_pow j)
      have hfjR : ((Nat.factorial r' : ℕ) : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast hfj
      exact hfjR.trans ((pow_le_pow_left₀ (Nat.cast_nonneg j) (by linarith : (j : ℝ) ≤ L2 + 1) j).trans hL2j_L)
    have hpow_ge : L2 ≤ (Real.log (Real.log (N : ℝ))) ^ r' := by
      have h1 : Real.log (Real.log (N : ℝ)) ≤ (Real.log (Real.log (N : ℝ))) ^ r' := by
        simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log (Real.log (N : ℝ))) hr'_pos
      linarith
    have hnum : (X : ℝ) / 4 ≤ betaZDef j L L2 B Z' * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r' := by
      have hXN_R : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
      have hbeta_nn : 0 ≤ betaZDef j L L2 B Z' := by linarith [show 0 < 1 / (4 * L2) by positivity]
      have h1 : (1 / (4 * L2)) * (X : ℝ) * L2 ≤ betaZDef j L L2 B Z' * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r' :=
        mul_le_mul (mul_le_mul hbeta_lo hXN_R hXpos.le hbeta_nn) hpow_ge hL2pos.le (mul_nonneg hbeta_nn hNpos.le)
      have hrew : (1 / (4 * L2)) * (X : ℝ) * L2 = (X : ℝ) / 4 := by field_simp [hL2pos.ne']
      linarith
    have hden : ((Nat.factorial r' : ℕ) : ℝ) * Real.log (N : ℝ) ≤ (1 / 4 : ℝ) * L ^ (3 : ℝ) := by
      have h1 : ((Nat.factorial r' : ℕ) : ℝ) * Real.log (N : ℝ) ≤ L * (2 * L) :=
        mul_le_mul hfact_le (by linarith) hlogN_pos.le hLpos.le
      have h2 : L * (2 * L) ≤ (1 / 4 : ℝ) * L ^ (3 : ℝ) := by
        rw [show L ^ (3 : ℝ) = L ^ 3 by exact_mod_cast Real.rpow_natCast L 3]
        nlinarith [hL_ge, sq_nonneg L]
      linarith
    have hnum_nn : 0 ≤ betaZDef j L L2 B Z' * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r' := by
      linarith [hnum, show (0 : ℝ) ≤ (X : ℝ) / 4 by positivity]
    calc (X : ℝ) / L ^ (3 : ℝ) = ((X : ℝ) / 4) / ((1 / 4 : ℝ) * L ^ (3 : ℝ)) := by ring
      _ ≤ (betaZDef j L L2 B Z' * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r') /
            (((Nat.factorial r' : ℕ) : ℝ) * Real.log (N : ℝ)) :=
          div_le_div₀ hnum_nn hnum (by positivity) hden
  have hmain_pos : 0 < main_hit := lt_of_lt_of_le (by positivity) hmain_ge
  have hX_L10_le_main : (X : ℝ) / L ^ (10 : ℝ) ≤ (ε / (1000 * ((j : ℝ) + 1))) * main_hit := by
    have h1 : 1000 * ((j : ℝ) + 1) / ε ≤ L ^ (7 : ℝ) := by
      have hL7 : L ≤ L ^ (7 : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 : ℝ) ≤ 7)
      linarith
    have h2 : (X : ℝ) / L ^ (10 : ℝ) = ((X : ℝ) / L ^ (3 : ℝ)) / L ^ (7 : ℝ) := by
      rw [div_div, ← Real.rpow_add hLpos]; norm_num
    rw [h2]
    calc ((X : ℝ) / L ^ (3 : ℝ)) / L ^ (7 : ℝ) ≤ main_hit / L ^ (7 : ℝ) :=
          div_le_div_of_nonneg_right hmain_ge (by positivity)
      _ ≤ main_hit / (1000 * ((j : ℝ) + 1) / ε) := div_le_div_of_nonneg_left hmain_pos.le (by positivity) h1
      _ = (ε / (1000 * ((j : ℝ) + 1))) * main_hit := by
          field_simp [hε.ne', (show (j : ℝ) + 1 ≠ 0 by positivity)]
  -- Define P_raw and P = {r ∈ P_raw : ¬ (r ∣ N)}
  let P_raw : Finset ℕ := (Finset.range (Nat.floor Z' + 1)).filter (fun r => Nat.Prime r ∧ L ^ B < (r : ℝ) ∧ (r : ℝ) ≤ Z')
  let P : Finset ℕ := P_raw.filter (fun r => ¬ (r ∣ N))
  have hP_prime : ∀ r ∈ P, r.Prime := fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.1
  have hP_LB : ∀ r ∈ P, L ^ B < (r : ℝ) := fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2.1
  have hP_Z' : ∀ r ∈ P, (r : ℝ) ≤ Z' := fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2.2
  have hP_ndvd : ∀ r ∈ P, ¬ (r ∣ N) := fun r hr => (Finset.mem_filter.mp hr).2
  have hP_gt2 : ∀ r ∈ P, 2 < r := fun r hr => by
    have : (2 : ℝ) < (r : ℝ) := by linarith [hP_LB r hr]
    exact_mod_cast this
  have hLB_ge_L100 : L ^ (100 : ℝ) ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) hB
  have hLB_ge4 : (4 : ℝ) ≤ L ^ B := by
    have h1 : L ≤ L ^ (100 : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 : ℝ) ≤ 100)
    linarith
  -- Bound rfun N m ≤ L^5 for all 1 ≤ m ≤ 2*X
  have hrfun_le_L5 : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * X → rfun N m ≤ L ^ (5 : ℝ) := by
    intro m hm1 hm2X
    have h1 := Sstar_mul_rfun_le (N := N) (e := m) (by omega) hm1
    have hr_le : rfun N m ≤ Sstar N * rfun N m := le_mul_of_one_le_left (rfun_nonneg N m) (Sstar_ge_one N)
    have hNm : ((N * m : ℕ) + 2 : ℝ) ≤ (X : ℝ) ^ 3 := by
      have hprod : N * m ≤ 2 * X * (2 * X) := Nat.mul_le_mul hN2X hm2X
      have hR : ((N * m : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ 2 := by
        have : ((N * m : ℕ) : ℝ) ≤ ((2 * X * (2 * X) : ℕ) : ℝ) := by exact_mod_cast hprod
        rw [Nat.cast_mul]; push_cast at this
        linarith only [this, show (2 : ℝ) * (X : ℝ) * (2 * (X : ℝ)) = 4 * (X : ℝ) ^ 2 by ring]
      nlinarith [hX1e6]
    have hlog : Real.log ((N * m : ℕ) + 2 : ℝ) ≤ 3 * L := by
      have h := Real.log_le_log (by positivity) hNm
      rw [Real.log_pow] at h; simpa [L] using h
    have h4 : 1800 * (Real.log ((N * m : ℕ) + 2 : ℝ)) ^ 4 ≤ L ^ (5 : ℝ) := by
      have ha := pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (N * m)])) hlog 4
      rw [show L ^ (5 : ℝ) = L ^ 5 by exact_mod_cast Real.rpow_natCast L 5]
      have h145800 : (145800 : ℝ) ≤ L := by linarith
      nlinarith [show (0 : ℝ) ≤ L ^ 4 by positivity, show 1800 * (3 * L) ^ 4 = L ^ 4 * 145800 by ring]
    exact hr_le.trans (h1.trans h4)
  -- Compare bsum_P = ∑_{r ∈ P} rfun N r / r with bsumDef L B Z'
  let a_wt : ℕ → ℝ := fun r => rfun N r / (r : ℝ)
  let bsum_P : ℝ := ∑ r ∈ P, a_wt r
  have hbsumP_vs_bsum : |bsum_P - bsumDef L B Z'| ≤ 1 / L ^ (50 : ℝ) := by
    have hbsum_eq : bsumDef L B Z' = ∑ r ∈ P_raw, 1 / (r : ℝ) := by
      unfold bsumDef; rw [← Finset.sum_filter]
    have hsplit : ∑ r ∈ P_raw, 1 / (r : ℝ) =
        (∑ r ∈ P, 1 / (r : ℝ)) + ∑ r ∈ P_raw.filter (fun r => r ∣ N), 1 / (r : ℝ) := by
      dsimp [P]
      have h := (Finset.sum_filter_add_sum_filter_not P_raw (fun r => r ∣ N) (fun r => 1 / (r : ℝ))).symm
      linarith
    have hdiff_eq : bsum_P - bsumDef L B Z' =
        (∑ r ∈ P, (rfun N r / (r : ℝ) - 1 / (r : ℝ))) -
        (∑ r ∈ P_raw.filter (fun r => r ∣ N), 1 / (r : ℝ)) := by
      rw [hbsum_eq, hsplit]; dsimp [bsum_P, a_wt]; rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
    rw [hdiff_eq]
    have hpart1 : |∑ r ∈ P, (rfun N r / (r : ℝ) - 1 / (r : ℝ))| ≤ 4 / L ^ B := by
      have hterm : ∀ r ∈ P, 0 ≤ rfun N r / (r : ℝ) - 1 / (r : ℝ) ∧
          rfun N r / (r : ℝ) - 1 / (r : ℝ) ≤ 2 / (r : ℝ) ^ 2 := by
        intro r hr
        rw [rfun_prime_eq hEvN (hP_prime r hr) (hP_gt2 r hr) (hP_ndvd r hr)]
        have hr4 : (4 : ℝ) ≤ (r : ℝ) := by linarith [hP_LB r hr]
        have heq : ((r : ℝ) - 1) / ((r : ℝ) - 2) / (r : ℝ) - 1 / (r : ℝ) = 1 / ((r : ℝ) * ((r : ℝ) - 2)) := by
          field_simp [(show (r : ℝ) ≠ 0 by linarith), (show (r : ℝ) - 2 ≠ 0 by linarith)]; ring
        rw [heq]
        refine ⟨div_nonneg zero_le_one (by nlinarith), ?_⟩
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
      rw [abs_of_nonneg (Finset.sum_nonneg fun r hr => (hterm r hr).1)]
      have h1 : ∑ r ∈ P, (rfun N r / (r : ℝ) - 1 / (r : ℝ)) ≤ 2 * ∑ r ∈ P, 1 / (r : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have := (hterm r hr).2; linarith [show 2 * (1 / (r : ℝ) ^ 2) = 2 / (r : ℝ) ^ 2 by ring]
      have hfl2 : 2 ≤ Nat.floor (L ^ B) := Nat.le_floor (by push_cast; linarith)
      have htail := sum_inv_sq_tail_le hfl2 P (fun r hr => (Nat.floor_lt (by positivity)).mpr (hP_LB r hr))
      have hinv_fl : 1 / (Nat.floor (L ^ B) : ℝ) ≤ 2 / L ^ B := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [Nat.lt_floor_add_one (L ^ B)]
      linarith [show 2 * (2 / L ^ B) = 4 / L ^ B by ring]
    have hpart2 : |∑ r ∈ P_raw.filter (fun r => r ∣ N), 1 / (r : ℝ)| ≤ 4 * L / L ^ B := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
      have hsub : P_raw.filter (fun r => r ∣ N) ⊆ N.primeFactors := by
        intro r hr; rw [Finset.mem_filter] at hr
        exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hr.1).2.1, hr.2, by omega⟩
      have hcard : ((P_raw.filter (fun r => r ∣ N)).card : ℝ) ≤ 4 * L := by
        have h1 : ((P_raw.filter (fun r => r ∣ N)).card : ℝ) ≤ (N.primeFactors.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        linarith [omega_le_two_log (show 2 ≤ N by omega)]
      calc ∑ r ∈ P_raw.filter (fun r => r ∣ N), 1 / (r : ℝ)
          ≤ ∑ _r ∈ P_raw.filter (fun r => r ∣ N), 1 / L ^ B :=
            Finset.sum_le_sum fun r hr =>
              one_div_le_one_div_of_le (by positivity) (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2.1.le
        _ = ((P_raw.filter (fun r => r ∣ N)).card : ℝ) * (1 / L ^ B) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * L) * (1 / L ^ B) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 4 * L / L ^ B := by ring
    have htri := abs_sub (∑ r ∈ P, (rfun N r / (r : ℝ) - 1 / (r : ℝ)))
      (∑ r ∈ P_raw.filter (fun r => r ∣ N), 1 / (r : ℝ))
    have hcomb : (4 + 4 * L) / L ^ B ≤ 1 / L ^ (50 : ℝ) := by
      refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLpos 100) hLB_ge_L100).trans ?_
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul]
      have h1 : (4 + 4 * L) * L ^ (50 : ℝ) ≤ L ^ (52 : ℝ) := by
        rw [show (52 : ℝ) = (50 : ℝ) + 2 by norm_num, Real.rpow_add hLpos,
            show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2]
        have h5 : 4 + 4 * L ≤ L ^ 2 := by nlinarith [hL_ge]
        calc (4 + 4 * L) * L ^ (50 : ℝ) = L ^ (50 : ℝ) * (4 + 4 * L) := by ring
          _ ≤ L ^ (50 : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    linarith [show 4 / L ^ B + 4 * L / L ^ B = (4 + 4 * L) / L ^ B by ring]
  have hbsumP_nn : 0 ≤ bsum_P := Finset.sum_nonneg fun r _ => div_nonneg (rfun_nonneg N r) (Nat.cast_nonneg r)
  have hbsumP_le : bsum_P ≤ L2 + 1 := by
    have h1 := (abs_le.mp hbsumP_vs_bsum).2
    have hinv : 1 / L ^ (50 : ℝ) ≤ 1 := div_le_one_of_le₀ (by
      have : L ≤ L ^ (50 : ℝ) := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 : ℝ) ≤ 50)
      linarith) (by positivity)
    linarith
  -- Step B1: Replace S_hit by S_ok (dropping m divisible by r^2 for some r ∈ P)
  let M_all : Finset ℕ := (Finset.Icc 1 (N - 1)).filter (fun m =>
    ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m))
  let M_all_nsq : Finset ℕ := M_all.filter (fun m => ∀ r ∈ P, ¬ (r ^ 2 ∣ m))
  let S_ok : ℝ := ∑ m ∈ M_all_nsq.filter (fun m => ∃ r ∈ P, r ∣ m), rfun N m
  have hStepB1 : |S_hit - S_ok| ≤ (X : ℝ) / L ^ (50 : ℝ) := by
    have hShit_eq : S_hit = ∑ m ∈ M_all.filter (fun m => ∃ r ∈ P, r ∣ m), rfun N m := by
      dsimp [S_hit, M_all]
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hcond : ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m)
      · rw [if_pos hcond]
        by_cases hcop : Nat.Coprime m N
        · have hiff : hasHitPrime (L ^ B) Z' m ↔ ∃ r ∈ P, r ∣ m := by
            constructor
            · rintro ⟨r, hr_mem, hrp, hrLB, hrZ, hrdvd⟩
              refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr_mem, hrp, hrLB, hrZ⟩, fun hrN => ?_⟩, hrdvd⟩
              have h1 : r ∣ Nat.gcd m N := Nat.dvd_gcd hrdvd hrN
              rw [hcop.gcd_eq_one] at h1; exact hrp.not_dvd_one h1
            · rintro ⟨r, hrP, hrdvd⟩
              have hr1 := Finset.mem_filter.mp (Finset.mem_filter.mp hrP).1
              exact ⟨r, hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2, hrdvd⟩
          by_cases hhit : ∃ r ∈ P, r ∣ m
          · rw [if_pos ⟨hcond.1, hcond.2, hiff.mpr hhit⟩, if_pos hhit]
          · rw [if_neg (fun h => hhit (hiff.mp h.2.2)), if_neg hhit]
        · have hr0 : rfun N m = 0 := by unfold rfun; exact ite_eq_right_iff.mpr fun h => (hcop h.1).elim
          rw [hr0, ite_self, ite_self]
      · rw [if_neg hcond, if_neg (fun h => hcond ⟨h.1, h.2.1⟩)]
    have hsub : M_all_nsq.filter (fun m => ∃ r ∈ P, r ∣ m) ⊆ M_all.filter (fun m => ∃ r ∈ P, r ∣ m) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    rw [hShit_eq]; dsimp [S_ok]
    rw [← Finset.sum_sdiff hsub, show _ + _ - _ = ∑ m ∈ (M_all.filter (fun m => ∃ r ∈ P, r ∣ m)) \
        (M_all_nsq.filter (fun m => ∃ r ∈ P, r ∣ m)), rfun N m by ring,
        abs_of_nonneg (Finset.sum_nonneg fun m _ => rfun_nonneg N m)]
    have hsdiff_sub : (M_all.filter (fun m => ∃ r ∈ P, r ∣ m)) \ (M_all_nsq.filter (fun m => ∃ r ∈ P, r ∣ m)) ⊆
        P.biUnion (fun r => (Finset.Icc 1 N).filter (fun m => r ^ 2 ∣ m)) := by
      intro m hm
      have hsd := Finset.mem_sdiff.mp hm
      have hm1 := Finset.mem_filter.mp hsd.1
      have hnot_nsq : ¬ (∀ r ∈ P, ¬ (r ^ 2 ∣ m)) := fun h =>
        hsd.2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm1.1, h⟩, hm1.2⟩)
      push Not at hnot_nsq
      rcases hnot_nsq with ⟨r, hrP, hrdvd⟩
      have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm1.1).1
      exact Finset.mem_biUnion.mpr ⟨r, hrP, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmI.1, by omega⟩, hrdvd⟩⟩
    have hcard_sq : (((M_all.filter (fun m => ∃ r ∈ P, r ∣ m)) \
        (M_all_nsq.filter (fun m => ∃ r ∈ P, r ∣ m))).card : ℝ) ≤ 4 * (N : ℝ) / L ^ B := by
      have h1 : ((M_all.filter (fun m => ∃ r ∈ P, r ∣ m)) \ (M_all_nsq.filter (fun m => ∃ r ∈ P, r ∣ m))).card ≤
          ∑ r ∈ P, ((Finset.Icc 1 N).filter (fun m => r ^ 2 ∣ m)).card :=
        (Finset.card_le_card hsdiff_sub).trans Finset.card_biUnion_le
      have h2 : ∑ r ∈ P, (((Finset.Icc 1 N).filter (fun m => r ^ 2 ∣ m)).card : ℝ) ≤
          (N : ℝ) * ∑ r ∈ P, 1 / (r : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (hP_prime r hr).pos
        have hr1 : 1 ≤ r ^ 2 := by have := (hP_prime r hr).pos; nlinarith
        have hR : (((Finset.Icc 1 N).filter (fun m => r ^ 2 ∣ m)).card : ℝ) ≤ ((N / r ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast card_multiples_Icc_le N (r ^ 2) hr1
        have hdiv : ((N / r ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) * (1 / (r : ℝ) ^ 2) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self N (r ^ 2)
        exact hR.trans hdiv
      have hfl2 : 2 ≤ Nat.floor (L ^ B) := Nat.le_floor (by push_cast; linarith)
      have htail := sum_inv_sq_tail_le hfl2 P (fun r hr => (Nat.floor_lt (by positivity)).mpr (hP_LB r hr))
      have hinv_fl : 1 / (Nat.floor (L ^ B) : ℝ) ≤ 2 / L ^ B := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [Nat.lt_floor_add_one (L ^ B)]
      have hcast : (((M_all.filter (fun m => ∃ r ∈ P, r ∣ m)) \
          (M_all_nsq.filter (fun m => ∃ r ∈ P, r ∣ m))).card : ℝ) ≤
          ∑ r ∈ P, (((Finset.Icc 1 N).filter (fun m => r ^ 2 ∣ m)).card : ℝ) := by exact_mod_cast h1
      calc _ ≤ (N : ℝ) * (2 / L ^ B) := hcast.trans (h2.trans (mul_le_mul_of_nonneg_left (htail.trans hinv_fl) hNpos.le))
        _ ≤ 4 * (N : ℝ) / L ^ B := by
            have : (0 : ℝ) ≤ (N : ℝ) / L ^ B := by positivity
            linarith [show (N : ℝ) * (2 / L ^ B) = 2 * ((N : ℝ) / L ^ B) by ring,
                      show 4 * (N : ℝ) / L ^ B = 4 * ((N : ℝ) / L ^ B) by ring]
    calc _ ≤ ∑ _m ∈ (M_all.filter (fun m => ∃ r ∈ P, r ∣ m)) \ (M_all_nsq.filter (fun m => ∃ r ∈ P, r ∣ m)), L ^ (5 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1).1
          exact hrfun_le_L5 m hmI.1 (by omega)
      _ = (((M_all.filter (fun m => ∃ r ∈ P, r ∣ m)) \ (M_all_nsq.filter (fun m => ∃ r ∈ P, r ∣ m))).card : ℝ) * L ^ (5 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (N : ℝ) / L ^ B) * L ^ (5 : ℝ) := mul_le_mul_of_nonneg_right hcard_sq (by positivity)
      _ ≤ (8 * (X : ℝ) / L ^ (100 : ℝ)) * L ^ (5 : ℝ) := by
          have hN2XR : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN2X
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLpos 100) hLB_ge_L100)
      _ ≤ (X : ℝ) / L ^ (50 : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _)]
          have h1 : 8 * L ^ (5 : ℝ) * L ^ (50 : ℝ) ≤ L ^ (100 : ℝ) := by
            have h2 : 8 * L ^ (5 : ℝ) * L ^ (50 : ℝ) ≤ L ^ (56 : ℝ) := by
              rw [show (56 : ℝ) = (5 : ℝ) + (50 : ℝ) + 1 by norm_num, Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_one]
              have h8L : (8 : ℝ) ≤ L := by linarith
              calc 8 * L ^ (5 : ℝ) * L ^ (50 : ℝ) = (L ^ (5 : ℝ) * L ^ (50 : ℝ)) * 8 := by ring
                _ ≤ (L ^ (5 : ℝ) * L ^ (50 : ℝ)) * L := mul_le_mul_of_nonneg_left h8L (by positivity)
            exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
          calc 8 * (X : ℝ) * L ^ (5 : ℝ) * L ^ (50 : ℝ) = (X : ℝ) * (8 * L ^ (5 : ℝ) * L ^ (50 : ℝ)) := by ring
            _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h1 hXpos.le
  -- Step B2: Exact inclusion-exclusion on S_ok
  have hStepB2 : S_ok = ∑ t ∈ Finset.Icc 1 j, (-1 : ℝ) ^ (t - 1) *
      ∑ T ∈ P.powersetCard t, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m := by
    dsimp [S_ok]
    rw [Finset.sum_filter]
    have hpt : ∀ m ∈ M_all_nsq,
        (if ∃ r ∈ P, r ∣ m then rfun N m else 0) =
        ∑ t ∈ Finset.Icc 1 j, (-1 : ℝ) ^ (t - 1) *
          ∑ T ∈ P.powersetCard t, if (∏ r ∈ T, r) ∣ m then rfun N m else 0 := by
      intro m hm
      have hm_all := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_all.1).1
      have hcard_le : (P.filter (fun r => r ∣ m)).card ≤ j := by
        have hsub : P.filter (fun r => r ∣ m) ⊆ m.primeFactors := by
          intro r hr; rw [Finset.mem_filter] at hr
          exact Nat.mem_primeFactors.mpr ⟨hP_prime r hr.1, hr.2, by omega⟩
        exact (Finset.card_le_card hsub).trans ((primeFactors_card_le_cardFactors hm1).trans (le_of_eq hm_all.2.1))
      have hie := incl_excl_hit hP_prime hcard_le
      have h1 : (if ∃ r ∈ P, r ∣ m then rfun N m else 0) =
          (if ∃ r ∈ P, r ∣ m then (1 : ℝ) else 0) * rfun N m := by split_ifs <;> ring
      rw [h1, hie, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => (Finset.sum_filter _ _).symm
  let Ksum : ℕ → ℕ → ℝ := fun t d =>
    ∑ k ∈ (Finset.Icc 1 ((N - 1) / d)).filter (fun k =>
      ArithmeticFunction.cardFactors k = j - t ∧ (sqfree = true → Squarefree k)), rfun N k
  -- Step B3: Factor out d = ∏ T from inner sum over M_all_nsq
  have hStepB3_T : ∀ t ∈ Finset.Icc 1 j, ∀ T ∈ P.powersetCard t,
      let d := ∏ r ∈ T, r
      |(∑ m ∈ M_all_nsq.filter (fun m => d ∣ m), rfun N m) - rfun N d * Ksum t d| ≤
        (rfun N d / (d : ℝ)) * (4 * ((t : ℝ) + 2) * (N : ℝ) * L ^ (5 : ℝ) / L ^ B) := by
    intro t ht T hT d
    have hTsub : T ⊆ P := (Finset.mem_powersetCard.mp hT).1
    have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
    obtain ⟨hd1, hdsf, hdΩ, hdcopN, _⟩ := prod_primes_props hEvN
      (fun r hr => hP_prime r (hTsub hr)) (fun r hr => hP_gt2 r (hTsub hr)) (fun r hr => hP_ndvd r (hTsub hr))
    let Kset := (Finset.Icc 1 ((N - 1) / d)).filter (fun k =>
      ArithmeticFunction.cardFactors k = j - t ∧ (sqfree = true → Squarefree k))
    let Kgood := Kset.filter (fun k => Nat.Coprime d k ∧ ∀ r ∈ P, ¬ (r ^ 2 ∣ k))
    have hbij : ∑ m ∈ M_all_nsq.filter (fun m => d ∣ m), rfun N m =
        ∑ k ∈ Kgood, rfun N d * rfun N k := by
      symm
      refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
      · intro k hk
        dsimp [Kgood, Kset] at hk
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hk
        rcases hk with ⟨⟨⟨hk1, hkdiv⟩, hkΩ, hksf⟩, hcop_dk, hk_nsq⟩
        have hmul_le : d * k ≤ N - 1 := by
          have := (Nat.le_div_iff_mul_le (by omega)).mp hkdiv; linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), hmul_le⟩, ?_, ?_⟩, ?_⟩, dvd_mul_right d k⟩
        · rw [ArithmeticFunction.cardFactors_mul (by omega) (by omega), hdΩ, hTcard, hkΩ]
          have := Finset.mem_Icc.mp ht; omega
        · intro hsf; exact (Nat.squarefree_mul hcop_dk).mpr ⟨hdsf, hksf hsf⟩
        · intro r hrP hr2dvd
          have hrp := hP_prime r hrP
          by_cases hrT : r ∈ T
          · have hrdvd : r ∣ d := Finset.dvd_prod_of_mem _ hrT
            have hndvd_dr : ¬ (r ∣ d / r) := fun hd' => by
              have hsq : r * r ∣ d := by
                have := mul_dvd_mul_left r hd'; rwa [Nat.mul_div_cancel' hrdvd] at this
              exact hrp.ne_one (Nat.isUnit_iff.mp (hdsf r hsq))
            have hmul_eq : r * ((d / r) * k) = d * k := by rw [← mul_assoc, Nat.mul_div_cancel' hrdvd]
            rw [sq, ← hmul_eq] at hr2dvd
            have h1 : r ∣ (d / r) * k := (mul_dvd_mul_iff_left hrp.ne_zero).mp hr2dvd
            rcases hrp.dvd_mul.mp h1 with h2 | h2
            · exact hndvd_dr h2
            · have hgcd : r ∣ Nat.gcd d k := Nat.dvd_gcd hrdvd h2
              rw [hcop_dk.gcd_eq_one] at hgcd; exact hrp.not_dvd_one hgcd
          · have hcop_rd : Nat.Coprime r d := hrp.coprime_iff_not_dvd.mpr fun hd => by
              obtain ⟨x, hxT, hrx⟩ := prime_dvd_finset_prod hrp hd
              exact hrT ((Nat.prime_dvd_prime_iff_eq hrp (hP_prime x (hTsub hxT))).mp hrx ▸ hxT)
            exact hk_nsq r hrP ((hcop_rd.pow_left 2).dvd_of_dvd_mul_left hr2dvd)
      · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) heq
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hm
        rcases hm with ⟨⟨⟨⟨hm1, hmN⟩, hmΩ, hmsf⟩, hm_nsq⟩, hdm⟩
        let k := m / d
        have hdk : d * k = m := Nat.mul_div_cancel' hdm
        have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) (by omega)
        have hk_le : k ≤ (N - 1) / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        have hkΩ : ArithmeticFunction.cardFactors k = j - t := by
          have := ArithmeticFunction.cardFactors_mul (by omega : d ≠ 0) (by omega : k ≠ 0)
          rw [hdk, hmΩ, hdΩ, hTcard] at this; omega
        have hcop_dk : Nat.Coprime d k := by
          refine Nat.coprime_of_dvd fun p hp hpd hpk => ?_
          obtain ⟨r, hrT, hpr⟩ := prime_dvd_finset_prod hp hpd
          have hpeq := (Nat.prime_dvd_prime_iff_eq hp (hP_prime r (hTsub hrT))).mp hpr
          subst hpeq
          exact hm_nsq p (hTsub hrT) (by rw [sq, ← hdk]; exact mul_dvd_mul hpd hpk)
        have hksf : sqfree = true → Squarefree k := fun hsf =>
          ((Nat.squarefree_mul hcop_dk).mp (hdk.symm ▸ hmsf hsf)).2
        have hk_nsq : ∀ r ∈ P, ¬ (r ^ 2 ∣ k) := fun r hrP hr2 =>
          hm_nsq r hrP (hr2.trans (hdk ▸ dvd_mul_left k d))
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, hkΩ, hksf⟩,
          hcop_dk, hk_nsq⟩, hdk⟩
      · intro k hk
        have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
        exact (rfun_mul_of_coprime hEvN hd1 hkI.1 (Finset.mem_filter.mp hk).2.1 hdcopN).symm
    rw [hbij]; dsimp [Ksum]; rw [Finset.mul_sum]
    have hsub : Kgood ⊆ Kset := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hsub, show (∑ k ∈ Kgood, rfun N d * rfun N k) -
        ((∑ k ∈ Kset \ Kgood, rfun N d * rfun N k) + ∑ k ∈ Kgood, rfun N d * rfun N k) =
        -(∑ k ∈ Kset \ Kgood, rfun N d * rfun N k) by ring, abs_neg,
        abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (rfun_nonneg N d) (rfun_nonneg N k))]
    have hsdiff_sub : Kset \ Kgood ⊆
        (T.biUnion (fun r => (Finset.Icc 1 ((N - 1) / d)).filter (fun k => r ∣ k))) ∪
        (P.biUnion (fun r => (Finset.Icc 1 ((N - 1) / d)).filter (fun k => r ^ 2 ∣ k))) := by
      intro k hk
      rw [Finset.mem_sdiff] at hk
      have hkI := (Finset.mem_filter.mp hk.1).1
      rw [Finset.mem_union]
      by_cases hcop : Nat.Coprime d k
      · right
        have hnot : ¬ (∀ r ∈ P, ¬ (r ^ 2 ∣ k)) := fun h => hk.2 (Finset.mem_filter.mpr ⟨hk.1, hcop, h⟩)
        push Not at hnot
        rcases hnot with ⟨r, hrP, hr2⟩
        exact Finset.mem_biUnion.mpr ⟨r, hrP, Finset.mem_filter.mpr ⟨hkI, hr2⟩⟩
      · left
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hcop
        obtain ⟨r, hrT, hpr⟩ := prime_dvd_finset_prod hp (hpg.trans (Nat.gcd_dvd_left d k))
        have hpeq := (Nat.prime_dvd_prime_iff_eq hp (hP_prime r (hTsub hrT))).mp hpr
        subst hpeq
        exact Finset.mem_biUnion.mpr ⟨p, hrT, Finset.mem_filter.mpr ⟨hkI, hpg.trans (Nat.gcd_dvd_right d k)⟩⟩
    have hcard_bad : ((Kset \ Kgood).card : ℝ) ≤ 4 * ((t : ℝ) + 2) * ((N : ℝ) / (d : ℝ)) / L ^ B := by
      have h1 : (Kset \ Kgood).card ≤
          (∑ r ∈ T, ((Finset.Icc 1 ((N - 1) / d)).filter (fun k => r ∣ k)).card) +
          (∑ r ∈ P, ((Finset.Icc 1 ((N - 1) / d)).filter (fun k => r ^ 2 ∣ k)).card) :=
        (Finset.card_le_card hsdiff_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
      have hdiv_le : (((N - 1) / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ))]
        exact_mod_cast (Nat.div_mul_le_self (N - 1) d).trans (Nat.sub_le N 1)
      have hsum1 : ∑ r ∈ T, (((Finset.Icc 1 ((N - 1) / d)).filter (fun k => r ∣ k)).card : ℝ) ≤
          (t : ℝ) * ((N : ℝ) / (d : ℝ)) / L ^ B := by
        calc _ ≤ ∑ r ∈ T, (((N - 1) / d : ℕ) : ℝ) / (r : ℝ) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr1 : 1 ≤ r := (hP_prime r (hTsub hr)).pos
              have hR : ((((Finset.Icc 1 ((N - 1) / d)).filter (fun k => r ∣ k)).card : ℕ) : ℝ) ≤
                  ((((N - 1) / d) / r : ℕ) : ℝ) := by exact_mod_cast card_multiples_Icc_le _ r hr1
              have hdv : ((((N - 1) / d) / r : ℕ) : ℝ) ≤ (((N - 1) / d : ℕ) : ℝ) / (r : ℝ) := by
                rw [le_div_iff₀ (by exact_mod_cast hr1)]; exact_mod_cast Nat.div_mul_le_self _ r
              exact hR.trans hdv
          _ ≤ ∑ _r ∈ T, ((N : ℝ) / (d : ℝ)) / L ^ B :=
              Finset.sum_le_sum fun r hr => div_le_div₀ (by positivity) hdiv_le (by positivity) (hP_LB r (hTsub hr)).le
          _ = (t : ℝ) * ((N : ℝ) / (d : ℝ)) / L ^ B := by rw [Finset.sum_const, hTcard, nsmul_eq_mul]; ring
      have hsum2 : ∑ r ∈ P, (((Finset.Icc 1 ((N - 1) / d)).filter (fun k => r ^ 2 ∣ k)).card : ℝ) ≤
          2 * ((N : ℝ) / (d : ℝ)) / L ^ B := by
        have hfl2 : 2 ≤ Nat.floor (L ^ B) := Nat.le_floor (by push_cast; linarith)
        have htail := sum_inv_sq_tail_le hfl2 P (fun r hr => (Nat.floor_lt (by positivity)).mpr (hP_LB r hr))
        have hinv_fl : 1 / (Nat.floor (L ^ B) : ℝ) ≤ 2 / L ^ B := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [Nat.lt_floor_add_one (L ^ B)]
        calc _ ≤ ∑ r ∈ P, ((N : ℝ) / (d : ℝ)) * (1 / (r : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (hP_prime r hr).pos
              have hr1 : 1 ≤ r ^ 2 := by have := (hP_prime r hr).pos; nlinarith
              have hR : (((Finset.Icc 1 ((N - 1) / d)).filter (fun k => r ^ 2 ∣ k)).card : ℝ) ≤
                  ((((N - 1) / d) / r ^ 2 : ℕ) : ℝ) := by exact_mod_cast card_multiples_Icc_le ((N - 1) / d) (r ^ 2) hr1
              have hdv : ((((N - 1) / d) / r ^ 2 : ℕ) : ℝ) ≤ (((N - 1) / d : ℕ) : ℝ) / (r : ℝ) ^ 2 := by
                rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self _ (r ^ 2)
              exact (hR.trans hdv).trans (by rw [mul_one_div]; exact div_le_div_of_nonneg_right hdiv_le (by positivity))
          _ = ((N : ℝ) / (d : ℝ)) * ∑ r ∈ P, 1 / (r : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ ((N : ℝ) / (d : ℝ)) * (2 / L ^ B) := mul_le_mul_of_nonneg_left (htail.trans hinv_fl) (by positivity)
          _ = 2 * ((N : ℝ) / (d : ℝ)) / L ^ B := by ring
      have hcast : ((Kset \ Kgood).card : ℝ) ≤
          (∑ r ∈ T, (((Finset.Icc 1 ((N - 1) / d)).filter (fun k => r ∣ k)).card : ℝ)) +
          (∑ r ∈ P, (((Finset.Icc 1 ((N - 1) / d)).filter (fun k => r ^ 2 ∣ k)).card : ℝ)) := by exact_mod_cast h1
      have hnn : 0 ≤ ((t : ℝ) + 2) * ((N : ℝ) / (d : ℝ)) / L ^ B := by positivity
      linarith [show (t : ℝ) * ((N : ℝ) / (d : ℝ)) / L ^ B + 2 * ((N : ℝ) / (d : ℝ)) / L ^ B =
          ((t : ℝ) + 2) * ((N : ℝ) / (d : ℝ)) / L ^ B by ring,
                show 4 * ((t : ℝ) + 2) * ((N : ℝ) / (d : ℝ)) / L ^ B =
          4 * (((t : ℝ) + 2) * ((N : ℝ) / (d : ℝ)) / L ^ B) by ring]
    calc ∑ k ∈ Kset \ Kgood, rfun N d * rfun N k
        ≤ ∑ _k ∈ Kset \ Kgood, rfun N d * L ^ (5 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (rfun_nonneg N d)
          have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).1
          exact hrfun_le_L5 k hkI.1 (le_trans (le_trans hkI.2 (Nat.div_le_self _ _)) (by omega))
      _ = ((Kset \ Kgood).card : ℝ) * (rfun N d * L ^ (5 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * ((t : ℝ) + 2) * ((N : ℝ) / (d : ℝ)) / L ^ B) * (rfun N d * L ^ (5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_bad (mul_nonneg (rfun_nonneg N d) (by positivity))
      _ = (rfun N d / (d : ℝ)) * (4 * ((t : ℝ) + 2) * (N : ℝ) * L ^ (5 : ℝ) / L ^ B) := by ring
  -- Helper bounds on d = ∏ T and U_t
  have hd_le_x10 : ∀ t : ℕ, t ≤ j → ∀ T ∈ P.powersetCard t,
      ((∏ r ∈ T, r : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
    intro t ht T hT
    have hTsub := (Finset.mem_powersetCard.mp hT).1
    have hTcard := (Finset.mem_powersetCard.mp hT).2
    have h1 : ((∏ r ∈ T, r : ℕ) : ℝ) ≤ Y_sm ^ t := by
      simpa [hTcard] using prod_le_pow_of_le (by dsimp [Y_sm]; positivity)
        (fun r hr => (hP_Z' r (hTsub hr)).trans hZ'_hi)
    have hY_ge1 : (1 : ℝ) ≤ Y_sm := Real.one_le_rpow (by linarith) (by positivity)
    have h2 : Y_sm ^ t ≤ Y_sm ^ j := pow_le_pow_right₀ hY_ge1 ht
    have h3 : Y_sm ^ j ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
      dsimp [Y_sm]
      rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / (200 * L2))) j, ← Real.rpow_mul hXpos.le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith [hL2_ge]
    exact h1.trans (h2.trans h3)
  have hU_eq : ∀ t : ℕ, ∑ T ∈ P.powersetCard t, rfun N (∏ r ∈ T, r) / ((∏ r ∈ T, r : ℕ) : ℝ) =
      ∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r := by
    intro t
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTsub := (Finset.mem_powersetCard.mp hT).1
    obtain ⟨_, _, _, _, hrf⟩ := prod_primes_props hEvN
      (fun r hr => hP_prime r (hTsub hr)) (fun r hr => hP_gt2 r (hTsub hr)) (fun r hr => hP_ndvd r (hTsub hr))
    rw [hrf, Nat.cast_prod, ← Finset.prod_div_distrib]
  have ha_nn : ∀ r ∈ P, 0 ≤ a_wt r := fun r _ => div_nonneg (rfun_nonneg N r) (Nat.cast_nonneg r)
  have ha_le : ∀ r ∈ P, a_wt r ≤ 2 / L ^ B := fun r hr => by
    dsimp [a_wt]
    rw [rfun_prime_eq hEvN (hP_prime r hr) (hP_gt2 r hr) (hP_ndvd r hr)]
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by linarith [hP_LB r hr]
    have hrat : ((r : ℝ) - 1) / ((r : ℝ) - 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact div_le_div₀ (by norm_num) hrat (by positivity) (hP_LB r hr).le
  have hU_le : ∀ t : ℕ, 1 ≤ t → t ≤ j →
      ∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r ≤ (L2 + 1) ^ j := by
    intro t ht1 htj
    have hes := esymm_vs_pow_div_factorial P a_wt (2 / L ^ B) ha_nn ha_le (by positivity) t ht1
    have h1 : ∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r ≤ bsum_P ^ t / (Nat.factorial t : ℝ) := by linarith [hes.1]
    have h2 : bsum_P ^ t / (Nat.factorial t : ℝ) ≤ bsum_P ^ t :=
      div_le_self (pow_nonneg hbsumP_nn t) (by exact_mod_cast Nat.factorial_pos t)
    exact (h1.trans h2).trans ((pow_le_pow_left₀ hbsumP_nn hbsumP_le t).trans (pow_le_pow_right₀ (by linarith) htj))
  have hU_vs_bsum : ∀ t : ℕ, 1 ≤ t → t ≤ r' →
      |(∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) - (bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)| ≤
        1 / L ^ (40 : ℝ) := by
    intro t ht1 htr'
    have hes := esymm_vs_pow_div_factorial P a_wt (2 / L ^ B) ha_nn ha_le (by positivity) t ht1
    have h1 : |(∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) - bsum_P ^ t / (Nat.factorial t : ℝ)| ≤
        (t : ℝ) * (2 / L ^ B) * (L2 + 1) ^ j := by
      rw [abs_sub_comm, abs_of_nonneg hes.1]
      refine hes.2.trans ?_
      have hpow : bsum_P ^ (t - 1) ≤ (L2 + 1) ^ j :=
        (pow_le_pow_left₀ hbsumP_nn hbsumP_le (t - 1)).trans (pow_le_pow_right₀ (by linarith) (by omega))
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2 : |bsum_P ^ t / (Nat.factorial t : ℝ) - (bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)| ≤
        (t : ℝ) * (L2 + 1) ^ j * (1 / L ^ (50 : ℝ)) := by
      rw [← sub_div, abs_div, abs_of_pos (by exact_mod_cast Nat.factorial_pos t : (0 : ℝ) < (Nat.factorial t : ℝ))]
      have hdiv1 : |bsum_P ^ t - (bsumDef L B Z') ^ t| / (Nat.factorial t : ℝ) ≤ |bsum_P ^ t - (bsumDef L B Z') ^ t| :=
        div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos t)
      have hpow_sub := abs_pow_sub_pow_le (a := bsum_P) (b := bsumDef L B Z') (M := L2 + 1)
        (by rw [abs_of_nonneg hbsumP_nn]; exact hbsumP_le)
        (by rw [abs_of_nonneg (bsumDef_nonneg L B Z')]; linarith) (by linarith) t
      have hpow_le : (L2 + 1) ^ (t - 1) ≤ (L2 + 1) ^ j := pow_le_pow_right₀ (by linarith) (by omega)
      have hstep : (t : ℝ) * (L2 + 1) ^ (t - 1) * |bsum_P - bsumDef L B Z'| ≤
          (t : ℝ) * (L2 + 1) ^ j * (1 / L ^ (50 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg t)) hbsumP_vs_bsum (abs_nonneg _) (by positivity)
      exact hdiv1.trans (hpow_sub.trans hstep)
    have htri := abs_sub_le (∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r)
      (bsum_P ^ t / (Nat.factorial t : ℝ)) ((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ))
    have ht_le_L : (t : ℝ) ≤ L := by
      have ht_le_j : (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show t ≤ j by omega)
      have hsqL_le : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left hLpos.le]; nlinarith only [hL_ge]
      linarith only [ht_le_j, hL2_ge, hL2_le_sqL, hsqL_le, hj2R]
    have hpart1 : (t : ℝ) * (2 / L ^ B) * (L2 + 1) ^ j ≤ 1 / (2 * L ^ (40 : ℝ)) := by
      have hstep : (t : ℝ) * (2 / L ^ B) * (L2 + 1) ^ j ≤ L * (2 / L ^ (100 : ℝ)) * L := by
        have h1' : (t : ℝ) * (2 / L ^ B) ≤ L * (2 / L ^ (100 : ℝ)) :=
          mul_le_mul ht_le_L (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hLpos 100) hLB_ge_L100) (by positivity) hLpos.le
        exact mul_le_mul h1' hL2j_L (by positivity) (by positivity)
      refine hstep.trans ?_
      rw [show L * (2 / L ^ (100 : ℝ)) * L = 2 * L ^ (2 : ℝ) / L ^ (100 : ℝ) by
        rw [show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2]; ring]
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (by positivity)]
      have h3 : 4 * L ^ (2 : ℝ) * L ^ (40 : ℝ) ≤ L ^ (100 : ℝ) := by
        have h4 : 4 * L ^ (2 : ℝ) * L ^ (40 : ℝ) ≤ L ^ (43 : ℝ) := by
          rw [show (43 : ℝ) = (2 : ℝ) + (40 : ℝ) + 1 by norm_num, Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_one]
          have h4L : (4 : ℝ) ≤ L := by linarith
          calc 4 * L ^ (2 : ℝ) * L ^ (40 : ℝ) = (L ^ (2 : ℝ) * L ^ (40 : ℝ)) * 4 := by ring
            _ ≤ (L ^ (2 : ℝ) * L ^ (40 : ℝ)) * L := mul_le_mul_of_nonneg_left h4L (by positivity)
        exact h4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      linarith
    have hpart2 : (t : ℝ) * (L2 + 1) ^ j * (1 / L ^ (50 : ℝ)) ≤ 1 / (2 * L ^ (40 : ℝ)) := by
      have hstep : (t : ℝ) * (L2 + 1) ^ j * (1 / L ^ (50 : ℝ)) ≤ L ^ (2 : ℝ) / L ^ (50 : ℝ) := by
        have h1' : (t : ℝ) * (L2 + 1) ^ j ≤ L * L := mul_le_mul ht_le_L hL2j_L (by positivity) hLpos.le
        have h2' := mul_le_mul_of_nonneg_right h1' (show 0 ≤ 1 / L ^ (50 : ℝ) by positivity)
        rw [show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2]
        linarith [show L * L * (1 / L ^ (50 : ℝ)) = L ^ 2 / L ^ (50 : ℝ) by ring]
      refine hstep.trans ?_
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (by positivity)]
      have h3 : 2 * L ^ (2 : ℝ) * L ^ (40 : ℝ) ≤ L ^ (50 : ℝ) := by
        have h4 : 2 * L ^ (2 : ℝ) * L ^ (40 : ℝ) ≤ L ^ (43 : ℝ) := by
          rw [show (43 : ℝ) = (2 : ℝ) + (40 : ℝ) + 1 by norm_num, Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_one]
          have h2L : (2 : ℝ) ≤ L := by linarith
          calc 2 * L ^ (2 : ℝ) * L ^ (40 : ℝ) = (L ^ (2 : ℝ) * L ^ (40 : ℝ)) * 2 := by ring
            _ ≤ (L ^ (2 : ℝ) * L ^ (40 : ℝ)) * L := mul_le_mul_of_nonneg_left h2L (by positivity)
        exact h4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      linarith
    linarith [show 1 / (2 * L ^ (40 : ℝ)) + 1 / (2 * L ^ (40 : ℝ)) = 1 / L ^ (40 : ℝ) by ring]
  -- Step B4: Evaluate Ksum t d for 1 ≤ t ≤ r'
  have hK_eval : ∀ t ∈ Finset.Icc 1 r', ∀ T ∈ P.powersetCard t,
      let d := ∏ r ∈ T, r
      let target := (N : ℝ) / ((d : ℝ) * Real.log (N : ℝ)) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ)
      |Ksum t d - target| ≤ δ_main * target := by
    intro t ht T hT d target
    have htI := Finset.mem_Icc.mp ht
    have hTsub := (Finset.mem_powersetCard.mp hT).1
    obtain ⟨hd1, _, _, _, _⟩ := prod_primes_props hEvN
      (fun r hr => hP_prime r (hTsub hr)) (fun r hr => hP_gt2 r (hTsub hr)) (fun r hr => hP_ndvd r (hTsub hr))
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hd_le : (d : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := hd_le_x10 t (by omega) T hT
    let X' : ℝ := ((N - 1 : ℕ) : ℝ) / (d : ℝ)
    have hflX' : Nat.floor X' = (N - 1) / d := Nat.floor_div_eq_div (N - 1) d
    have hX'_ge_half : (X : ℝ) ^ (9 / 10 : ℝ) / 2 ≤ X' := by
      dsimp [X']
      have hN1 : (X : ℝ) / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast
        have : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
        linarith
      calc (X : ℝ) ^ (9 / 10 : ℝ) / 2 = ((X : ℝ) / 2) / (X : ℝ) ^ (1 / 10 : ℝ) := by
            have h1 : (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) := by
              rw [← Real.rpow_add hXpos]; norm_num
            rw [eq_div_iff (Real.rpow_pos_of_pos hXpos _).ne']
            linarith [show (X : ℝ) ^ (9 / 10 : ℝ) / 2 * (X : ℝ) ^ (1 / 10 : ℝ) =
              ((X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ)) / 2 by ring]
        _ ≤ ((N - 1 : ℕ) : ℝ) / (d : ℝ) := div_le_div₀ (by positivity) hN1 hd_pos hd_le
    have hX'_ge_x34 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ X' := by
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (3 / 20 : ℝ) := by
        have ha : (2 : ℝ) ^ (20 : ℝ) ≤ (X : ℝ) ^ (3 : ℝ) := by
          have : (2 : ℝ) ^ 20 ≤ (1000000 : ℝ) ^ 3 := by norm_num
          have hb : (1000000 : ℝ) ^ 3 ≤ (X : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hX1e6 3
          simpa [Real.rpow_natCast] using this.trans hb
        have hb := Real.rpow_le_rpow (by positivity) ha (show (0 : ℝ) ≤ 1 / 20 by norm_num)
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hXpos.le] at hb; norm_num at hb ⊢; exact hb
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hXpos (3 / 4)).le
      rw [← Real.rpow_add hXpos] at h3; norm_num at h3
      linarith
    have hX'_ge_sq : Real.sqrt (X : ℝ) ≤ X' := by
      have h1 : Real.sqrt (X : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact h1.trans hX'_ge_x34
    have hN_le_X'2 : (N : ℝ) ≤ X' ^ 2 := by
      have h1 : (X : ℝ) ^ (3 / 2 : ℝ) ≤ X' ^ 2 := by
        have hp := pow_le_pow_left₀ (by positivity) hX'_ge_x34 2
        rw [← Real.rpow_natCast ((X : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hXpos.le] at hp
        norm_num at hp; exact hp
      have h2 : 2 * (X : ℝ) ≤ (X : ℝ) ^ (3 / 2 : ℝ) := by
        have hsq : (2 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.le_sqrt_of_sq_le (by linarith [hX1e6])
        have hmul := mul_le_mul_of_nonneg_right hsq hXpos.le
        have hrew : Real.sqrt (X : ℝ) * (X : ℝ) = (X : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hXpos, Real.rpow_one]
        linarith
      have hN2XR : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN2X
      linarith
    have hX'_ge_sd : max X0_sd 100000 ≤ X' :=
      (Real.le_sqrt_of_sq_le (by simpa [Real.rpow_natCast] using hXsd2)).trans hX'_ge_sq
    have hX'_ge1e5 : (100000 : ℝ) ≤ X' := (le_max_right _ _).trans hX'_ge_sd
    have hX'_pos : 0 < X' := by linarith
    have hX'_le_N : X' ≤ (N : ℝ) := by
      dsimp [X']
      exact (div_le_self (by positivity) (by exact_mod_cast hd1 : (1 : ℝ) ≤ (d : ℝ))).trans
        (by exact_mod_cast Nat.sub_le N 1)
    have hlogd_le : Real.log (d : ℝ) ≤ (j : ℝ) * L / (200 * L2) := by
      have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
      have hd_Y : (d : ℝ) ≤ Y_sm ^ j := by
        have h1 : (d : ℝ) ≤ Y_sm ^ t := by
          dsimp [d]
          simpa [hTcard] using prod_le_pow_of_le (by dsimp [Y_sm]; positivity)
            (fun r hr => (hP_Z' r (hTsub hr)).trans hZ'_hi)
        exact h1.trans (pow_le_pow_right₀ (Real.one_le_rpow (by linarith) (by positivity)) (by omega))
      have h1 := Real.log_le_log hd_pos hd_Y
      rw [Real.log_pow, show Real.log Y_sm = L / (200 * L2) by dsimp [Y_sm, L]; rw [Real.log_rpow hXpos]; ring] at h1
      linarith [show (j : ℝ) * (L / (200 * L2)) = (j : ℝ) * L / (200 * L2) by ring]
    have hlogX'_le : Real.log X' ≤ Real.log (N : ℝ) := Real.log_le_log hX'_pos hX'_le_N
    have hlogX'_ge : (1 - (j : ℝ) / (100 * L2)) * Real.log (N : ℝ) ≤ Real.log X' := by
      have hlogN1 : Real.log (N : ℝ) - 2 / (N : ℝ) ≤ Real.log ((N - 1 : ℕ) : ℝ) := by
        have h1 : Real.log (N : ℝ) - Real.log ((N - 1 : ℕ) : ℝ) = Real.log (1 + 1 / ((N - 1 : ℕ) : ℝ)) := by
          rw [← Real.log_div hNpos.ne' (by exact_mod_cast (show N - 1 ≠ 0 by omega))]
          congr 1; rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast
          field_simp [(show (N : ℝ) - 1 ≠ 0 by linarith)]; ring
        have h2 : Real.log (1 + 1 / ((N - 1 : ℕ) : ℝ)) ≤ 1 / ((N - 1 : ℕ) : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((N - 1 : ℕ) : ℝ) by positivity)]
        have h3 : 1 / ((N - 1 : ℕ) : ℝ) ≤ 2 / (N : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < N - 1 by omega)) hNpos, Nat.cast_sub (by omega : 1 ≤ N)]
          push_cast; linarith [show (1000000 : ℝ) ≤ (N : ℝ) by exact_mod_cast (show 1000000 ≤ N by omega)]
        linarith
      have hlogX'_eq : Real.log X' = Real.log ((N - 1 : ℕ) : ℝ) - Real.log (d : ℝ) :=
        Real.log_div (by exact_mod_cast (show N - 1 ≠ 0 by omega)) hd_pos.ne'
      have h2N : 2 / (N : ℝ) ≤ (j : ℝ) * L / (200 * L2) := by
        have h1 : 2 / (N : ℝ) ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast (show 2 ≤ N by omega)
        have h2 : (1 : ℝ) ≤ (j : ℝ) * L / (200 * L2) := by
          rw [one_le_div (by positivity)]
          have hL2_L1000 : L2 ≤ L / 1000 := by
            have hsq : Real.sqrt L ≤ L / 10000 := by
              have h10k : (10000 : ℝ) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith only [hL_ge])
              nlinarith only [h10k, Real.mul_self_sqrt hLpos.le, Real.sqrt_nonneg L]
            linarith only [hsq, hL2_le_sqL, hLpos]
          nlinarith only [hL2_L1000, hj2R, hLpos]
        linarith only [h1, h2]
      have hcomb : Real.log (d : ℝ) + 2 / (N : ℝ) ≤ (j : ℝ) / (100 * L2) * Real.log (N : ℝ) := by
        have h1 : (j : ℝ) * L / (100 * L2) ≤ (j : ℝ) / (100 * L2) * Real.log (N : ℝ) := by
          rw [show (j : ℝ) * L / (100 * L2) = (j : ℝ) / (100 * L2) * L by ring]
          exact mul_le_mul_of_nonneg_left hlogN_ge (by positivity)
        linarith only [hlogd_le, h2N, h1, show (j : ℝ) * L / (200 * L2) + (j : ℝ) * L / (200 * L2) = (j : ℝ) * L / (100 * L2) by ring]
      linarith only [hlogN1, hlogX'_eq, hcomb]
    have hlogX'_pos : 0 < Real.log X' := by
      have h12 : (j : ℝ) / (100 * L2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith only [hL2_ge, hj2R]
      nlinarith only [h12, hlogX'_ge, hlogN_pos]
    have hj_L2_η : (j : ℝ) / (50 * L2) ≤ η / 10 := by
      have hM : 1000 * (j : ℝ) * ((r' : ℝ) + 1) / η ≤ L2 :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL2_ML2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hdiv := (div_le_iff₀ hη_pos).mp hM
      nlinarith only [hdiv, hr'_R, hj2R, hη_pos]
    have htarget_pos : 0 < target := by dsimp [target]; positivity
    have hη_le_δ : η ≤ δ_main / 40 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_left hδm_pos.le (by norm_num) (by linarith))
    by_cases htr' : t = r'
    · subst htr'
      have hjt1 : j - r' = 1 := by dsimp [r']; omega
      have htarget_eq : target = (N : ℝ) / ((d : ℝ) * Real.log (N : ℝ)) := by
        dsimp [target]; rw [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      rw [htarget_eq]
      have hK_eq : Ksum r' d = ∑ k ∈ (Finset.Icc 1 ((N - 1) / d)).filter (fun k =>
          ArithmeticFunction.cardFactors k = 1 ∧ (sqfree = true → Squarefree k)), rfun N k := by
        dsimp [Ksum]; rw [hjt1]
      rw [hK_eq]
      exact ksum_eval_prime_case hC4 hCsd hδm_pos hδm_le10 hη_pos hη_le_δ hj hPC
        hX1e6 hXpos hEvN hXN hN2X hNpos hd1 hd_pos rfl hL_ge hLpos hL2_ge hL2pos
        hL2_le_sqL hL20_x10 hC4_δ_L hC4_δ_sqL hlogN_ge hlogN_le_L1 hlogN_pos hL2N_le
        hX'_ge_x34 hX'_ge1e5 hlogX'_le hlogX'_ge hj_L2_η
    · have ht_lt : t < j - 1 := by dsimp [r'] at htr' htI; omega
      have hL_j_η : 1000 * (j : ℝ) / η ≤ L :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ML
      have hL2_δΓ : 4 * ((j - 1 : ℕ) : ℝ) / δ_Γ ≤ L2 :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_ML2
      have hL2_η : 200 * (((j - 1 : ℕ) : ℝ) + 1) / η ≤ L2 :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL2_ML2
      have hL2_Csd : 100 * (4 * C_sd + 100) * (((j - 1 : ℕ) : ℝ) + 1) / δ_main ≤ L2 :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL2_ML2
      have hL2_jη : 1000 * (j : ℝ) * (((j - 1 : ℕ) : ℝ) + 1) / η ≤ L2 :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL2_ML2
      have hX'_ge_X0 : X0_sd ≤ X' := (le_max_left _ _).trans hX'_ge_sd
      exact ksum_eval_sd_case hCsd hδm_pos hη_pos hη_le40 hη_le_δ hδΓ_pos hδΓ hj htI.1 ht_lt hSD_1
        hXpos hEvN hXN hN2X hNpos hd1 hd_pos rfl hL_ge hLpos hL2_ge hL2_ge1000 hL2pos
        rfl hc_small_pos hL_j_η hL2_δΓ hL2_η hL2_Csd hL2_jη hsN_csmall hlogN_pos hL2N_ge hL2N_le
        hX'_ge_X0 hX'_ge1e5 hN_le_X'2 hlogX'_le hlogX'_ge hlogX'_pos hj_L2_η
  -- Step B5 & B6: Assemble all t ∈ Icc 1 j (split into t ∈ Icc 1 r' and t = j)
  let main_L2 : ℝ := betaZ' * (N : ℝ) * L2 ^ r' / (((Nat.factorial r' : ℕ) : ℝ) * Real.log (N : ℝ))
  have hbeta_pos : 0 < betaZ' := by dsimp [betaZ']; linarith [show 0 < 1 / (4 * L2) by positivity]
  have hmain_L2_pos : 0 < main_L2 := by dsimp [main_L2]; positivity
  have hmain_L2_le : main_L2 ≤ main_hit := by
    dsimp [main_L2, main_hit]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL2pos.le hL2N_ge r') (mul_nonneg hbeta_pos.le hNpos.le)) (by positivity)
  -- Compare S_ok with main_L2
  have hSok_vs_mainL2 : |S_ok - main_L2| ≤ (ε / 20) * main_hit := by
    rw [hStepB2]
    -- Split Icc 1 j = insert j (Icc 1 r')
    have hIcc_split : Finset.Icc 1 j = insert j (Finset.Icc 1 r') := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert, r']; omega
    have hj_not : j ∉ Finset.Icc 1 r' := by simp only [Finset.mem_Icc, not_and, not_le, r']; omega
    rw [hIcc_split, Finset.sum_insert hj_not]
    -- Bound the t = j term by X / L^10
    have hterm_j : |(-1 : ℝ) ^ (j - 1) * ∑ T ∈ P.powersetCard j,
        ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m| ≤ (X : ℝ) / L ^ (10 : ℝ) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hstep : |∑ T ∈ P.powersetCard j, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m| ≤
          ∑ T ∈ P.powersetCard j, (rfun N (∏ r ∈ T, r) / ((∏ r ∈ T, r : ℕ) : ℝ)) *
            ((X : ℝ) ^ (1 / 10 : ℝ) + 4 * ((j : ℝ) + 2) * (N : ℝ) * L ^ (5 : ℝ) / L ^ B) := by
        calc _ ≤ ∑ T ∈ P.powersetCard j, |∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ T ∈ P.powersetCard j, (rfun N (∏ r ∈ T, r) / ((∏ r ∈ T, r : ℕ) : ℝ)) *
                ((X : ℝ) ^ (1 / 10 : ℝ) + 4 * ((j : ℝ) + 2) * (N : ℝ) * L ^ (5 : ℝ) / L ^ B) := by
              refine Finset.sum_le_sum fun T hT => ?_
              have hTsub := (Finset.mem_powersetCard.mp hT).1
              obtain ⟨hd1, _, _, _, _⟩ := prod_primes_props hEvN
                (fun r hr => hP_prime r (hTsub hr)) (fun r hr => hP_gt2 r (hTsub hr)) (fun r hr => hP_ndvd r (hTsub hr))
              have hB3 := hStepB3_T j (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) T hT
              -- Ksum j d ≤ rfun N 1 = 1
              have hK_le1 : Ksum j (∏ r ∈ T, r) ≤ 1 := by
                dsimp [Ksum]
                have hsub1 : (Finset.Icc 1 ((N - 1) / ∏ r ∈ T, r)).filter (fun k =>
                    ArithmeticFunction.cardFactors k = j - j ∧ (sqfree = true → Squarefree k)) ⊆ {1} := by
                  intro k hk
                  rw [Finset.mem_filter, Finset.mem_Icc, Nat.sub_self] at hk
                  rw [Finset.mem_singleton]
                  by_contra hne1
                  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
                  let q := k / p
                  have hmul : p * q = k := Nat.mul_div_cancel' hpd
                  have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
                  have := ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega : q ≠ 0)
                  rw [hmul, hk.2.1, ArithmeticFunction.cardFactors_apply_prime hp] at this; omega
                calc _ ≤ ∑ k ∈ ({1} : Finset ℕ), rfun N k :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => rfun_nonneg N _)
                  _ = rfun N 1 := Finset.sum_singleton _ _
                  _ = 1 := by
                      unfold rfun rho
                      have hEv1 : Even (N * 1) := hEvN.mul_right 1
                      rw [if_pos ⟨Nat.coprime_one_left N, hEv1⟩]
                      simp only [Nat.primeFactors_one, Finset.filter_empty, Finset.prod_empty]
              have hd_pos : (0 : ℝ) < ((∏ r ∈ T, r : ℕ) : ℝ) := by exact_mod_cast hd1
              have hd_le := hd_le_x10 j le_rfl T hT
              have hrf_le : rfun N (∏ r ∈ T, r) * Ksum j (∏ r ∈ T, r) ≤
                  (rfun N (∏ r ∈ T, r) / ((∏ r ∈ T, r : ℕ) : ℝ)) * (X : ℝ) ^ (1 / 10 : ℝ) := by
                have h1 : rfun N (∏ r ∈ T, r) * Ksum j (∏ r ∈ T, r) ≤ rfun N (∏ r ∈ T, r) :=
                  mul_le_of_le_one_right (rfun_nonneg N _) hK_le1
                have h2 : rfun N (∏ r ∈ T, r) = (rfun N (∏ r ∈ T, r) / ((∏ r ∈ T, r : ℕ) : ℝ)) * ((∏ r ∈ T, r : ℕ) : ℝ) := by
                  field_simp [hd_pos.ne']
                exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left hd_le (div_nonneg (rfun_nonneg N _) hd_pos.le)))
              have htri := abs_sub_le (∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m)
                (rfun N (∏ r ∈ T, r) * Ksum j (∏ r ∈ T, r)) 0
              rw [sub_zero, sub_zero, abs_of_nonneg (mul_nonneg (rfun_nonneg N _)
                (Finset.sum_nonneg fun _ _ => rfun_nonneg N _))] at htri
              linarith
      refine hstep.trans ?_
      rw [← Finset.sum_mul, hU_eq j]
      have hU_bd := hU_le j (by omega) le_rfl
      have hterm1 : (X : ℝ) ^ (1 / 10 : ℝ) ≤ (X : ℝ) / (4 * L ^ (11 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h4L : 4 * L ^ (11 : ℝ) ≤ L ^ (20 : ℝ) := by
          have h1 : 4 * L ^ (11 : ℝ) ≤ L ^ (12 : ℝ) := by
            rw [show (12 : ℝ) = (11 : ℝ) + 1 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
            have h4 : (4 : ℝ) ≤ L := by linarith
            calc 4 * L ^ (11 : ℝ) = L ^ (11 : ℝ) * 4 := by ring
              _ ≤ L ^ (11 : ℝ) * L := mul_le_mul_of_nonneg_left h4 (by positivity)
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        have hmul := mul_le_mul_of_nonneg_left (h4L.trans hL20_x10) (Real.rpow_pos_of_pos hXpos (1 / 10)).le
        rw [← Real.rpow_add hXpos, show (1 / 10 : ℝ) + (1 / 10 : ℝ) = (1 / 5 : ℝ) by norm_num] at hmul
        have h15 : (X : ℝ) ^ (1 / 5 : ℝ) ≤ (X : ℝ) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (X : ℝ)) (by norm_num : (1 / 5 : ℝ) ≤ 1)
        exact hmul.trans h15
      have hterm2 : 4 * ((j : ℝ) + 2) * (N : ℝ) * L ^ (5 : ℝ) / L ^ B ≤ (X : ℝ) / (4 * L ^ (11 : ℝ)) := by
        have hj2_L : (j : ℝ) + 2 ≤ L := by
          have h1 : (j : ℝ) ≤ L2 / 1000 := by linarith [hL2_ge]
          have h2 : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left hLpos.le]; nlinarith only [hL_ge]
          linarith [hL2_le_sqL]
        have hN2XR : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN2X
        have hnum : 4 * ((j : ℝ) + 2) * (N : ℝ) * L ^ (5 : ℝ) ≤ 8 * (X : ℝ) * L ^ (6 : ℝ) := by
          have h1 : 4 * ((j : ℝ) + 2) * (N : ℝ) ≤ 8 * (X : ℝ) * L := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left hj2_L (by norm_num : (0 : ℝ) ≤ 4)) hN2XR hNpos.le (by positivity)
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hLpos 5).le
          rw [show (6 : ℝ) = 1 + 5 by norm_num, Real.rpow_add hLpos, Real.rpow_one]; linarith
        refine (div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hLpos 100) hLB_ge_L100).trans ?_
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (by positivity)]
        have h1 : 32 * L ^ (6 : ℝ) * L ^ (11 : ℝ) ≤ L ^ (100 : ℝ) := by
          have h2 : 32 * L ^ (6 : ℝ) * L ^ (11 : ℝ) ≤ L ^ (18 : ℝ) := by
            rw [show (18 : ℝ) = (6 : ℝ) + (11 : ℝ) + 1 by norm_num, Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_one]
            have h32 : (32 : ℝ) ≤ L := by linarith
            calc 32 * L ^ (6 : ℝ) * L ^ (11 : ℝ) = (L ^ (6 : ℝ) * L ^ (11 : ℝ)) * 32 := by ring
              _ ≤ (L ^ (6 : ℝ) * L ^ (11 : ℝ)) * L := mul_le_mul_of_nonneg_left h32 (by positivity)
          exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc 8 * (X : ℝ) * L ^ (6 : ℝ) * (4 * L ^ (11 : ℝ)) = (X : ℝ) * (32 * L ^ (6 : ℝ) * L ^ (11 : ℝ)) := by ring
          _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h1 hXpos.le
      calc (∑ T ∈ P.powersetCard j, ∏ r ∈ T, a_wt r) * ((X : ℝ) ^ (1 / 10 : ℝ) + 4 * ((j : ℝ) + 2) * (N : ℝ) * L ^ (5 : ℝ) / L ^ B)
          ≤ L * ((X : ℝ) / (2 * L ^ (11 : ℝ))) :=
            mul_le_mul (hU_bd.trans hL2j_L) (by linarith [show (X : ℝ) / (4 * L ^ (11 : ℝ)) + (X : ℝ) / (4 * L ^ (11 : ℝ)) = (X : ℝ) / (2 * L ^ (11 : ℝ)) by ring])
              (by positivity) hLpos.le
        _ ≤ (X : ℝ) / L ^ (10 : ℝ) := by
            have h11 : L ^ (11 : ℝ) = L * L ^ (10 : ℝ) := by
              rw [show (11 : ℝ) = 1 + (10 : ℝ) by norm_num, Real.rpow_add hLpos, Real.rpow_one]
            rw [h11, show L * ((X : ℝ) / (2 * (L * L ^ (10 : ℝ)))) = ((X : ℝ) / L ^ (10 : ℝ)) / 2 by
              field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos 10).ne']]
            linarith [show 0 ≤ (X : ℝ) / L ^ (10 : ℝ) by positivity]
    -- Rewrite main_L2 as the exact binomial sum over t ∈ Icc 1 r'
    have hmain_L2_sum : main_L2 = ∑ t ∈ Finset.Icc 1 r', (-1 : ℝ) ^ (t - 1) *
        (((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) *
          ((N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ))) := by
      dsimp [main_L2, betaZ', betaZDef]
      have hM0_eq : (1 - (1 - bsumDef L B Z' / L2) ^ r') * (N : ℝ) * L2 ^ r' /
            (((Nat.factorial r' : ℕ) : ℝ) * Real.log (N : ℝ)) =
          ((N : ℝ) * L2 ^ r' / (((Nat.factorial r' : ℕ) : ℝ) * Real.log (N : ℝ))) *
            (1 - (1 - bsumDef L B Z' / L2) ^ r') := by ring
      rw [hM0_eq, ← binomial_beta_identity r' (bsumDef L B Z' / L2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htle : t ≤ r' := (Finset.mem_Icc.mp ht).2
      have hch := Nat.choose_mul_factorial_mul_factorial htle
      have hchR : (Nat.choose r' t : ℝ) * (Nat.factorial t : ℝ) * (Nat.factorial (r' - t) : ℝ) =
          (Nat.factorial r' : ℝ) := by exact_mod_cast hch
      have hpow_split : L2 ^ r' = L2 ^ t * L2 ^ (r' - t) := by
        rw [← pow_add, Nat.add_sub_of_le htle]
      rw [div_pow]
      have hft_ne : (Nat.factorial t : ℝ) ≠ 0 := by positivity
      have hfrt_ne : (Nat.factorial (r' - t) : ℝ) ≠ 0 := by positivity
      have hfr_ne : (Nat.factorial r' : ℝ) ≠ 0 := by positivity
      have hL2t_ne : L2 ^ t ≠ 0 := by positivity
      calc (N : ℝ) * L2 ^ r' / (((Nat.factorial r' : ℕ) : ℝ) * Real.log (N : ℝ)) *
            ((-1 : ℝ) ^ (t - 1) * (Nat.choose r' t : ℝ) * ((bsumDef L B Z') ^ t / L2 ^ t))
          = (-1 : ℝ) ^ (t - 1) * (((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) *
              ((N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ))) *
              (((Nat.choose r' t : ℝ) * (Nat.factorial t : ℝ) * (Nat.factorial (r' - t) : ℝ)) /
                (Nat.factorial r' : ℝ)) * (L2 ^ r' / (L2 ^ t * L2 ^ (r' - t))) := by
            field_simp [hft_ne, hfrt_ne, hfr_ne, hL2t_ne, hlogN_pos.ne', (show L2 ^ (r' - t) ≠ 0 by positivity)]
        _ = (-1 : ℝ) ^ (t - 1) * (((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) *
              ((N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ))) := by
            rw [hchR, div_self hfr_ne, hpow_split, div_self (by positivity), mul_one, mul_one]
    -- Bound term-by-term difference for each t ∈ Icc 1 r'
    have hdiff_t : ∀ t ∈ Finset.Icc 1 r',
        |(∑ T ∈ P.powersetCard t, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m) -
          ((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) *
            ((N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ))| ≤
        δ_main * ((2 : ℝ) ^ r' * main_L2) + 3 * ((X : ℝ) / L ^ (10 : ℝ)) := by
      intro t ht
      have htI := Finset.mem_Icc.mp ht
      let A_t : ℝ := (N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ)
      have hAt_pos : 0 < A_t := by dsimp [A_t]; positivity
      -- Piece 1: replace inner M_all_nsq sum by rfun N d * Ksum t d
      have hP1 : |(∑ T ∈ P.powersetCard t, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m) -
            ∑ T ∈ P.powersetCard t, rfun N (∏ r ∈ T, r) * Ksum t (∏ r ∈ T, r)| ≤
          (X : ℝ) / L ^ (10 : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ T ∈ P.powersetCard t, ((∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m) -
                rfun N (∏ r ∈ T, r) * Ksum t (∏ r ∈ T, r))|
            ≤ ∑ T ∈ P.powersetCard t, |(∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m) -
                rfun N (∏ r ∈ T, r) * Ksum t (∏ r ∈ T, r)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ T ∈ P.powersetCard t, (rfun N (∏ r ∈ T, r) / ((∏ r ∈ T, r : ℕ) : ℝ)) *
                (4 * ((t : ℝ) + 2) * (N : ℝ) * L ^ (5 : ℝ) / L ^ B) :=
              Finset.sum_le_sum fun T hT => hStepB3_T t (Finset.mem_Icc.mpr ⟨htI.1, by omega⟩) T hT
          _ = (∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) * (4 * ((t : ℝ) + 2) * (N : ℝ) * L ^ (5 : ℝ) / L ^ B) := by
              rw [← Finset.sum_mul, hU_eq t]
          _ ≤ L * ((X : ℝ) / L ^ (11 : ℝ)) := by
              have hU_bd := (hU_le t htI.1 (by omega)).trans hL2j_L
              have ht2_L : (t : ℝ) + 2 ≤ L := by
                have h1 : (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show t ≤ j by omega)
                have h2 : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left hLpos.le]; nlinarith only [hL_ge]
                linarith [hL2_ge, hL2_le_sqL]
              have hN2XR : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN2X
              have hnum : 4 * ((t : ℝ) + 2) * (N : ℝ) * L ^ (5 : ℝ) ≤ 8 * (X : ℝ) * L ^ (6 : ℝ) := by
                have h1 : 4 * ((t : ℝ) + 2) * (N : ℝ) ≤ 8 * (X : ℝ) * L := by
                  have := mul_le_mul (mul_le_mul_of_nonneg_left ht2_L (by norm_num : (0 : ℝ) ≤ 4)) hN2XR hNpos.le (by positivity)
                  linarith
                have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hLpos 5).le
                rw [show (6 : ℝ) = 1 + 5 by norm_num, Real.rpow_add hLpos, Real.rpow_one]; linarith
              have hdiv_le : 4 * ((t : ℝ) + 2) * (N : ℝ) * L ^ (5 : ℝ) / L ^ B ≤ (X : ℝ) / L ^ (11 : ℝ) := by
                refine (div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hLpos 100) hLB_ge_L100).trans ?_
                rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _)]
                have h1 : 8 * L ^ (6 : ℝ) * L ^ (11 : ℝ) ≤ L ^ (100 : ℝ) := by
                  have h2 : 8 * L ^ (6 : ℝ) * L ^ (11 : ℝ) ≤ L ^ (18 : ℝ) := by
                    rw [show (18 : ℝ) = (6 : ℝ) + (11 : ℝ) + 1 by norm_num, Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_one]
                    have h8 : (8 : ℝ) ≤ L := by linarith
                    calc 8 * L ^ (6 : ℝ) * L ^ (11 : ℝ) = (L ^ (6 : ℝ) * L ^ (11 : ℝ)) * 8 := by ring
                      _ ≤ (L ^ (6 : ℝ) * L ^ (11 : ℝ)) * L := mul_le_mul_of_nonneg_left h8 (by positivity)
                  exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
                calc 8 * (X : ℝ) * L ^ (6 : ℝ) * L ^ (11 : ℝ) = (X : ℝ) * (8 * L ^ (6 : ℝ) * L ^ (11 : ℝ)) := by ring
                  _ ≤ (X : ℝ) * L ^ (100 : ℝ) := mul_le_mul_of_nonneg_left h1 hXpos.le
              exact mul_le_mul hU_bd hdiv_le (by positivity) hLpos.le
          _ = (X : ℝ) / L ^ (10 : ℝ) := by
              rw [show (11 : ℝ) = 1 + (10 : ℝ) by norm_num, Real.rpow_add hLpos, Real.rpow_one]
              field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos 10).ne']
      -- Piece 2: replace Ksum t d by A_t / d via hK_eval
      have hP2 : |(∑ T ∈ P.powersetCard t, rfun N (∏ r ∈ T, r) * Ksum t (∏ r ∈ T, r)) -
            (∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) * A_t| ≤
          δ_main * ((∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) * A_t) := by
        have hrew : (∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) * A_t =
            ∑ T ∈ P.powersetCard t, rfun N (∏ r ∈ T, r) *
              ((N : ℝ) / (((∏ r ∈ T, r : ℕ) : ℝ) * Real.log (N : ℝ)) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ)) := by
          rw [← hU_eq t, Finset.sum_mul]
          refine Finset.sum_congr rfl fun T _ => by dsimp [A_t]; ring
        conv_lhs => rw [hrew]
        rw [← Finset.sum_sub_distrib]
        calc |∑ T ∈ P.powersetCard t, (rfun N (∏ r ∈ T, r) * Ksum t (∏ r ∈ T, r) -
                rfun N (∏ r ∈ T, r) * ((N : ℝ) / (((∏ r ∈ T, r : ℕ) : ℝ) * Real.log (N : ℝ)) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ)))|
            ≤ ∑ T ∈ P.powersetCard t, |rfun N (∏ r ∈ T, r) * Ksum t (∏ r ∈ T, r) -
                rfun N (∏ r ∈ T, r) * ((N : ℝ) / (((∏ r ∈ T, r : ℕ) : ℝ) * Real.log (N : ℝ)) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ T ∈ P.powersetCard t, δ_main * (rfun N (∏ r ∈ T, r) *
                ((N : ℝ) / (((∏ r ∈ T, r : ℕ) : ℝ) * Real.log (N : ℝ)) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ))) := by
              refine Finset.sum_le_sum fun T hT => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (rfun_nonneg N _)]
              have hKe := hK_eval t ht T hT
              have h1 := mul_le_mul_of_nonneg_left hKe (rfun_nonneg N (∏ r ∈ T, r))
              linarith
          _ = δ_main * ((∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) * A_t) := by
              rw [← Finset.mul_sum, ← hrew]
      -- Piece 3: replace U_t by bsum^t / t!
      have hAt_le : A_t ≤ 2 * (X : ℝ) := by
        dsimp [A_t]
        have hN2XR : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN2X
        have hL2_le_L : L2 ^ (r' - t) ≤ Real.log (N : ℝ) := by
          have h1 : L2 ^ (r' - t) ≤ (L2 + 1) ^ j :=
            (pow_le_pow_left₀ hL2pos.le (by linarith) (r' - t)).trans (pow_le_pow_right₀ (by linarith) (by omega))
          linarith [hL2j_L, hlogN_ge]
        have h1 : (N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) ≤ (N : ℝ) := by
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ hlogN_pos).mpr (mul_le_mul_of_nonneg_left hL2_le_L hNpos.le)
        have h2 : (N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ) ≤ (N : ℝ) :=
          (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (r' - t))).trans h1
        linarith
      have hP3 : |((∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) - (bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) * A_t| ≤
          (X : ℝ) / L ^ (10 : ℝ) := by
        rw [abs_mul, abs_of_pos hAt_pos]
        have h1 := mul_le_mul (hU_vs_bsum t htI.1 htI.2) hAt_le hAt_pos.le (by positivity)
        refine h1.trans ?_
        rw [one_div_mul_eq_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _)]
        have h2 : 2 * L ^ (10 : ℝ) ≤ L ^ (40 : ℝ) := by
          have h3 : 2 * L ^ (10 : ℝ) ≤ L ^ (11 : ℝ) := by
            rw [show (11 : ℝ) = (10 : ℝ) + 1 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
            have h2L : (2 : ℝ) ≤ L := by linarith
            calc 2 * L ^ (10 : ℝ) = L ^ (10 : ℝ) * 2 := by ring
              _ ≤ L ^ (10 : ℝ) * L := mul_le_mul_of_nonneg_left h2L (by positivity)
          exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc 2 * (X : ℝ) * L ^ (10 : ℝ) = (X : ℝ) * (2 * L ^ (10 : ℝ)) := by ring
          _ ≤ (X : ℝ) * L ^ (40 : ℝ) := mul_le_mul_of_nonneg_left h2 hXpos.le
      -- Bound ((bsumDef)^t / t!) * A_t ≤ 2^r' * main_L2
      have hterm_le_2r : ((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) * A_t ≤ (2 : ℝ) ^ r' * main_L2 := by
        have hch := Nat.choose_mul_factorial_mul_factorial htI.2
        have hchR : (Nat.choose r' t : ℝ) * (Nat.factorial t : ℝ) * (Nat.factorial (r' - t) : ℝ) =
            (Nat.factorial r' : ℝ) := by exact_mod_cast hch
        have hpow_split : L2 ^ r' = L2 ^ t * L2 ^ (r' - t) := by rw [← pow_add, Nat.add_sub_of_le htI.2]
        have heq : ((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) * A_t =
            ((Nat.choose r' t : ℝ) * (bsumDef L B Z' / L2) ^ t) *
              ((N : ℝ) * L2 ^ r' / (((Nat.factorial r' : ℕ) : ℝ) * Real.log (N : ℝ))) := by
          dsimp [A_t]; rw [div_pow]
          have hfr_ne : (Nat.factorial r' : ℝ) ≠ 0 := by positivity
          calc ((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) * ((N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ))
              = ((Nat.choose r' t : ℝ) * ((bsumDef L B Z') ^ t / L2 ^ t)) *
                  ((N : ℝ) * L2 ^ r' / (((Nat.factorial r' : ℕ) : ℝ) * Real.log (N : ℝ))) *
                  ((Nat.factorial r' : ℝ) / ((Nat.choose r' t : ℝ) * (Nat.factorial t : ℝ) * (Nat.factorial (r' - t) : ℝ))) *
                  ((L2 ^ t * L2 ^ (r' - t)) / L2 ^ r') := by
                have hch_ne : (Nat.choose r' t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos htI.2).ne'
                field_simp [hch_ne, hfr_ne, hlogN_pos.ne', (show (Nat.factorial t : ℝ) ≠ 0 by positivity),
                  (show (Nat.factorial (r' - t) : ℝ) ≠ 0 by positivity), (show L2 ^ t ≠ 0 by positivity),
                  (show L2 ^ (r' - t) ≠ 0 by positivity), (show L2 ^ r' ≠ 0 by positivity)]
            _ = _ := by rw [hchR, div_self hfr_ne, hpow_split, div_self (by positivity), mul_one, mul_one]
        rw [heq]
        have hch_le : (Nat.choose r' t : ℝ) ≤ (2 : ℝ) ^ r' := by
          have : Nat.choose r' t ≤ 2 ^ r' := by
            have := Nat.sum_range_choose r'
            have hmem : t ∈ Finset.range (r' + 1) := Finset.mem_range.mpr (by omega)
            have hle := Finset.single_le_sum (f := fun k => Nat.choose r' k) (fun _ _ => Nat.zero_le _) hmem
            omega
          exact_mod_cast this
        have hpow_le_x : (bsumDef L B Z' / L2) ^ t ≤ bsumDef L B Z' / L2 := by
          have hx0 : 0 ≤ bsumDef L B Z' / L2 := div_nonneg (bsumDef_nonneg L B Z') hL2pos.le
          have hx1 : bsumDef L B Z' / L2 ≤ 1 := (div_le_one hL2pos).mpr hbsum_hi
          calc (bsumDef L B Z' / L2) ^ t ≤ (bsumDef L B Z' / L2) ^ 1 := pow_le_pow_of_le_one hx0 hx1 htI.1
            _ = bsumDef L B Z' / L2 := pow_one _
        have hpow_le_beta : (bsumDef L B Z' / L2) ^ t ≤ betaZ' := hpow_le_x.trans hbsum_le_beta
        have h1 : (Nat.choose r' t : ℝ) * (bsumDef L B Z' / L2) ^ t ≤ (2 : ℝ) ^ r' * betaZ' :=
          mul_le_mul hch_le hpow_le_beta (pow_nonneg (div_nonneg (bsumDef_nonneg L B Z') hL2pos.le) t) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (N : ℝ) * L2 ^ r' / (((Nat.factorial r' : ℕ) : ℝ) * Real.log (N : ℝ)) by positivity)
        exact h2.trans (le_of_eq (by dsimp [main_L2]; ring))
      have hUAt_le : (∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) * A_t ≤
          (2 : ℝ) ^ r' * main_L2 + (X : ℝ) / L ^ (10 : ℝ) := by
        have h1 : (∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) * A_t -
            ((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) * A_t ≤ (X : ℝ) / L ^ (10 : ℝ) := by
          rw [← sub_mul]; exact (abs_le.mp hP3).2
        linarith
      have hP2_bd : |(∑ T ∈ P.powersetCard t, rfun N (∏ r ∈ T, r) * Ksum t (∏ r ∈ T, r)) -
            (∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) * A_t| ≤
          δ_main * ((2 : ℝ) ^ r' * main_L2) + (X : ℝ) / L ^ (10 : ℝ) := by
        have h1 := hP2.trans (mul_le_mul_of_nonneg_left hUAt_le hδm_pos.le)
        have h2 : δ_main * ((X : ℝ) / L ^ (10 : ℝ)) ≤ (X : ℝ) / L ^ (10 : ℝ) :=
          mul_le_of_le_one_left (by positivity) (by linarith)
        linarith
      have htri1 := abs_sub_le (∑ T ∈ P.powersetCard t, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m)
        (∑ T ∈ P.powersetCard t, rfun N (∏ r ∈ T, r) * Ksum t (∏ r ∈ T, r))
        (((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) * A_t)
      have htri2 := abs_sub_le (∑ T ∈ P.powersetCard t, rfun N (∏ r ∈ T, r) * Ksum t (∏ r ∈ T, r))
        ((∑ T ∈ P.powersetCard t, ∏ r ∈ T, a_wt r) * A_t)
        (((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) * A_t)
      rw [← sub_mul] at htri2
      linarith
    -- Sum hdiff_t over t ∈ Icc 1 r' and add hterm_j
    rw [hmain_L2_sum]
    have hsum_diff : |(∑ t ∈ Finset.Icc 1 r', (-1 : ℝ) ^ (t - 1) *
          ∑ T ∈ P.powersetCard t, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m) -
        ∑ t ∈ Finset.Icc 1 r', (-1 : ℝ) ^ (t - 1) *
          (((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) *
            ((N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ)))| ≤
        (r' : ℝ) * (δ_main * ((2 : ℝ) ^ r' * main_L2) + 3 * ((X : ℝ) / L ^ (10 : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ t ∈ Finset.Icc 1 r', _|
          ≤ ∑ t ∈ Finset.Icc 1 r', |(-1 : ℝ) ^ (t - 1) *
              ((∑ T ∈ P.powersetCard t, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m) -
                ((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) *
                  ((N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ)))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => by congr 1; ring))
        _ ≤ ∑ _t ∈ Finset.Icc 1 r', (δ_main * ((2 : ℝ) ^ r' * main_L2) + 3 * ((X : ℝ) / L ^ (10 : ℝ))) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hdiff_t t ht
        _ = (r' : ℝ) * (δ_main * ((2 : ℝ) ^ r' * main_L2) + 3 * ((X : ℝ) / L ^ (10 : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hδ_term : (r' : ℝ) * (δ_main * ((2 : ℝ) ^ r' * main_L2)) ≤ (ε / 40) * main_hit := by
      have h1 : δ_main ≤ ε / (40 * W_j) := min_le_right _ _
      have hrew : (r' : ℝ) * (δ_main * ((2 : ℝ) ^ r' * main_L2)) = (W_j * δ_main) * main_L2 := by dsimp [W_j]; ring
      rw [hrew]
      have h2 : W_j * δ_main ≤ ε / 40 := by
        have := mul_le_mul_of_nonneg_left h1 hWj_pos.le
        have hr : W_j * (ε / (40 * W_j)) = ε / 40 := by field_simp [hWj_pos.ne']
        linarith
      exact (mul_le_mul h2 hmain_L2_le hmain_L2_pos.le (by positivity))
    have hadd_term : (1 + 3 * (r' : ℝ)) * ((X : ℝ) / L ^ (10 : ℝ)) ≤ (ε / 40) * main_hit := by
      have h1 : 1 + 3 * (r' : ℝ) ≤ 3 * ((j : ℝ) + 1) := by
        have : (r' : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show r' ≤ j by omega)
        linarith
      have h2 := mul_le_mul h1 hX_L10_le_main (by positivity) (by positivity)
      have h3 : 3 * ((j : ℝ) + 1) * (ε / (1000 * ((j : ℝ) + 1)) * main_hit) = (3 * ε / 1000) * main_hit := by
        field_simp [(show (j : ℝ) + 1 ≠ 0 by positivity)]
      rw [h3] at h2
      nlinarith only [h2, hε, hmain_pos]
    have htri := abs_add_le
      ((-1 : ℝ) ^ (j - 1) * ∑ T ∈ P.powersetCard j, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m)
      ((∑ t ∈ Finset.Icc 1 r', (-1 : ℝ) ^ (t - 1) *
          ∑ T ∈ P.powersetCard t, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m) -
        ∑ t ∈ Finset.Icc 1 r', (-1 : ℝ) ^ (t - 1) *
          (((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) *
            ((N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ))))
    have hrew : ((-1 : ℝ) ^ (j - 1) * ∑ T ∈ P.powersetCard j, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m) +
          (∑ t ∈ Finset.Icc 1 r', (-1 : ℝ) ^ (t - 1) *
            ∑ T ∈ P.powersetCard t, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m) -
          ∑ t ∈ Finset.Icc 1 r', (-1 : ℝ) ^ (t - 1) *
            (((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) *
              ((N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ))) =
        ((-1 : ℝ) ^ (j - 1) * ∑ T ∈ P.powersetCard j, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m) +
          ((∑ t ∈ Finset.Icc 1 r', (-1 : ℝ) ^ (t - 1) *
            ∑ T ∈ P.powersetCard t, ∑ m ∈ M_all_nsq.filter (fun m => (∏ r ∈ T, r) ∣ m), rfun N m) -
          ∑ t ∈ Finset.Icc 1 r', (-1 : ℝ) ^ (t - 1) *
            (((bsumDef L B Z') ^ t / (Nat.factorial t : ℝ)) *
              ((N : ℝ) / Real.log (N : ℝ) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ)))) := by ring
    rw [hrew]
    linarith [show (r' : ℝ) * (δ_main * ((2 : ℝ) ^ r' * main_L2) + 3 * ((X : ℝ) / L ^ (10 : ℝ))) =
      (r' : ℝ) * (δ_main * ((2 : ℝ) ^ r' * main_L2)) + 3 * (r' : ℝ) * ((X : ℝ) / L ^ (10 : ℝ)) by ring,
      show (X : ℝ) / L ^ (10 : ℝ) + 3 * (r' : ℝ) * ((X : ℝ) / L ^ (10 : ℝ)) =
      (1 + 3 * (r' : ℝ)) * ((X : ℝ) / L ^ (10 : ℝ)) by ring]
  -- Compare main_L2 with main_hit (replacing L2^r' by (log log N)^r')
  have hmainL2_vs_hit : |main_L2 - main_hit| ≤ (ε / 40) * main_hit := by
    have hfac : main_L2 - main_hit = main_hit * ((L2 / Real.log (Real.log (N : ℝ))) ^ r' - 1) := by
      dsimp [main_L2, main_hit, r']; rw [div_pow]
      field_simp [hlogN_pos.ne', hL2N_pos.ne', (show (Nat.factorial (j - 1) : ℝ) ≠ 0 by positivity)]
    rw [hfac, abs_mul, abs_of_pos hmain_pos]
    have hpow_le1 : (L2 / Real.log (Real.log (N : ℝ))) ^ r' ≤ 1 :=
      pow_le_one₀ (div_nonneg hL2pos.le hL2N_pos.le) ((div_le_one hL2N_pos).mpr hL2N_ge)
    have hpow_ge : 1 - ε / 40 ≤ (L2 / Real.log (Real.log (N : ℝ))) ^ r' := by
      have ht_le : (Real.log (Real.log (N : ℝ)) - L2) / Real.log (Real.log (N : ℝ)) ≤ 1 / L := by
        have h1 : Real.log (Real.log (N : ℝ)) - L2 ≤ 1 / L := by linarith
        exact (div_le_div_of_nonneg_right h1 hL2N_pos.le).trans (div_le_self (by positivity) (by linarith))
      have hrew : L2 / Real.log (Real.log (N : ℝ)) = 1 - (Real.log (Real.log (N : ℝ)) - L2) / Real.log (Real.log (N : ℝ)) := by
        field_simp [hL2N_pos.ne']; ring
      rw [hrew]
      have hbern := one_sub_pow_ge (t := (Real.log (Real.log (N : ℝ)) - L2) / Real.log (Real.log (N : ℝ)))
        (div_nonneg (by linarith) hL2N_pos.le) (ht_le.trans (by rw [div_le_one hLpos]; linarith)) r'
      have hrL : (r' : ℝ) * (1 / L) ≤ ε / 40 := by
        have h1 : (r' : ℝ) ≤ (j : ℝ) + 1 := by
          have hrj : (r' : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show r' ≤ j by omega)
          linarith only [hrj]
        have h2 : 1 / L ≤ ε / (1000 * ((j : ℝ) + 1)) := by
          rw [div_le_div_iff₀ hLpos (by positivity), one_mul]
          linarith only [(div_le_iff₀ hε).mp h1000j_ε]
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h4 : ((j : ℝ) + 1) * (ε / (1000 * ((j : ℝ) + 1))) = ε / 1000 := by
          field_simp [(show (j : ℝ) + 1 ≠ 0 by positivity)]
        linarith [hε]
      have hstep := mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg r')
      linarith
    have habs : |(L2 / Real.log (Real.log (N : ℝ))) ^ r' - 1| ≤ ε / 40 := by
      rw [abs_le]; constructor <;> linarith
    calc main_hit * _ ≤ main_hit * (ε / 40) := mul_le_mul_of_nonneg_left habs hmain_pos.le
      _ = (ε / 40) * main_hit := by ring
  -- Combine Step B1, hSok_vs_mainL2, and hmainL2_vs_hit
  have hB1_small : (X : ℝ) / L ^ (50 : ℝ) ≤ (ε / 40) * main_hit := by
    have h1 : (X : ℝ) / L ^ (50 : ℝ) ≤ (X : ℝ) / L ^ (10 : ℝ) :=
      div_le_div_of_nonneg_left hXpos.le (Real.rpow_pos_of_pos hLpos 10)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have h2 : ε / (1000 * ((j : ℝ) + 1)) ≤ ε / 40 :=
      div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    exact (h1.trans hX_L10_le_main).trans (mul_le_mul_of_nonneg_right h2 hmain_pos.le)
  have htri1 := abs_sub_le S_hit S_ok main_hit
  have htri2 := abs_sub_le S_ok main_L2 main_hit
  linarith

end
end KcOmegaVeryShortV2.MainTermHit
