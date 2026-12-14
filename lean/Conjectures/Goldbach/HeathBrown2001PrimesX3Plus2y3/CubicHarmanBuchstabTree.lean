import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicHarmanBuchstabTreeCore

/-!
# Recursive Harman-Buchstab Tree Reduction and Master Type II Closure for Heath-Brown (2001)

Combines the tree combinatorics, leaf classification, and harmonic density envelope from
`CubicHarmanBuchstabTreeCore` with `CubicIdealComparisonBridgeMultiBrunCor` to prove:
1. `buchstab_tree_typeI_and_thin_strip_reduction`: unconditional evaluation of all Type I internal
   nodes and thin boundary strips across the Buchstab tree, reducing the full prime-sum comparison
   difference to balanced Type II Band A sums and the depth-2 Type II Band B sum.
2. `ideal_comparison_diff_of_typeII_buchstab` and `final_closure_of_typeII_buchstab`: master
   Type II comparison cancellation interface yielding `HeathBrown2001FrozenStatement`.
3. `mem_typeII_regime_of_bandB_topSlice`, `typeII_buchstab_of_topSlice`,
   `ideal_comparison_diff_of_typeII_topSlice`, and `final_closure_of_typeII_topSlice`: unconditional
   low-slice truncation reducing Band B top-slice cofactors to the balanced Type II regime.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-- Elementary super-exponential decay helper: for any `k >= 1`,
    `(k : ℝ)^49 * (1 / (2 * (k : ℝ)))^(240 * k) <= 1 / (k : ℝ)`. -/
private lemma pow_49_mul_inv_two_mul_pow_le {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (49 : ℕ) * (1 / (2 * (k : ℝ))) ^ (240 * k) ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsplit_exp : 240 * k = 50 + (240 * k - 50) := by omega
  have h1 : (1 / (2 * (k : ℝ))) ^ (240 * k) ≤ (1 / (k : ℝ)) ^ (50 : ℕ) := by
    have hle_k : 1 / (2 * (k : ℝ)) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hk_pos (by linarith)
    have hle1 : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk_ge1
    calc (1 / (2 * (k : ℝ))) ^ (240 * k)
        ≤ (1 / (k : ℝ)) ^ (240 * k) := pow_le_pow_left₀ (by positivity) hle_k (240 * k)
      _ ≤ (1 / (k : ℝ)) ^ (50 : ℕ) := pow_le_pow_of_le_one (by positivity) hle1 (by omega)
  calc (k : ℝ) ^ (49 : ℕ) * (1 / (2 * (k : ℝ))) ^ (240 * k)
      ≤ (k : ℝ) ^ (49 : ℕ) * (1 / (k : ℝ)) ^ (50 : ℕ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / (k : ℝ) := by
        rw [one_div_pow]
        field_simp [hk_pos.ne']

private lemma eventually_rpow_le_div_log (C : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      C * (N : ℝ) ^ (2 - η) ≤ ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlim := tendsto_log_add_one_pow_div_rpow_zero hη 1
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim) (ε / M) (div_pos hε hM_pos)
  refine ⟨max N₁ 16, le_max_right _ _, fun N hN => ?_⟩
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlt := hN₁ N hN_ge1
  rw [Real.dist_eq, sub_zero, pow_one, abs_of_nonneg (by positivity)] at hlt
  have h1 : Real.log (N : ℝ) / (N : ℝ) ^ η ≤ ε / M :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hNpos.le η)) hlt.le
  have h2 : M * (Real.log (N : ℝ) / (N : ℝ) ^ η) ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_left h1 hM_pos.le
    rwa [mul_div_cancel₀ _ hM_pos.ne'] at hmul
  have hpow : (N : ℝ) ^ (2 - η) = (N : ℝ) ^ (2 : ℕ) / (N : ℝ) ^ η := by
    rw [Real.rpow_sub hNpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc C * (N : ℝ) ^ (2 - η)
      ≤ M * (N : ℝ) ^ (2 - η) := mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
    _ = (M * (Real.log (N : ℝ) / (N : ℝ) ^ η)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) := by
        rw [hpow]; field_simp [hNpos.ne', hlog_pos.ne']
    _ ≤ ε * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring

private lemma eventually_div_log_sq_le_div_log (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      C * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) ≤ ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
  set M : ℝ := max (C / ε) 1
  set N₀ : ℕ := max 16 (⌈Real.exp M⌉₊ + 1)
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  have hN_exp : Real.exp M ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp M)
    have h2 : ⌈Real.exp M⌉₊ ≤ N := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN)
    exact le_trans h1 (by exact_mod_cast h2)
  have hlog_ge : M ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos M) hN_exp
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hlog_ge
  have hC_le : C ≤ ε * Real.log (N : ℝ) := by
    have h1 : C / ε ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlog_ge
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at h2
  have hmul := mul_le_mul_of_nonneg_right hC_le
    (show 0 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 by positivity)
  have hrhs : (ε * Real.log (N : ℝ)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) =
      ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    field_simp [hlog_pos.ne']
  linarith

set_option maxHeartbeats 2000000 in
/-- **Unconditional Buchstab Tree Reduction via `MultiBrunCor`**:
    For every target sieve tolerance `ε_sieve > 0`, chooses a fixed bottom sifting exponent
    `α in (0, 1 / 12000]`, boundary threshold `τ₀ in (0, 1 / 60]` with `8 * τ₀ <= α`, and
    sifting prime threshold `Y_sieve >= 24` such that for all `τ in (0, τ₀]`, all `Y >= Y_sieve`,
    and all sufficiently large `N >= N_sieve`, the full prime-sum comparison difference
    `|∑_{p <= 3*N^3} idealDiffWeight N Y p|` is bounded by `3 * ε_sieve * N^2 / log N` plus
    ONLY the balanced Type II Band A sums (`1 <= r <= floor(2 / (3 * α)) + 2`) and the
    depth-2 complementary Type II Band B sum! -/
theorem buchstab_tree_typeI_and_thin_strip_reduction {ε_sieve : ℝ} (hε : 0 < ε_sieve) :
    ∃ (α τ₀ : ℝ) (Y_sieve : ℕ),
      0 < α ∧ α ≤ 1 / 12000 ∧
      0 < τ₀ ∧ τ₀ ≤ 1 / 60 ∧ 8 * τ₀ ≤ α ∧
      24 ≤ Y_sieve ∧
      ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∀ {Y : ℕ}, Y_sieve ≤ Y →
      ∃ N_sieve : ℕ, 16 ≤ N_sieve ∧
        ∀ N : ℕ, N_sieve ≤ N →
          let X : ℕ := 3 * N ^ 3
          let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
          let z₀ : ℕ := ⌊X_R ^ α⌋₊
          let z_top : ℕ := buchstabZTop N
          let R : ℕ := ⌊2 / (3 * α)⌋₊ + 2
          |∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, idealDiffWeight N Y p| ≤
            3 * ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
            (∑ r ∈ Finset.Icc 1 R,
              |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
                harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac|) +
            |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
              harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac| := by
  obtain ⟨C_eu, C_tail, hCeu_pos, hCtail_pos, hFL⟩ := exists_multi_brun_fundamental_lemma
  obtain ⟨C_strip, hCstrip_pos, hStrip⟩ := exists_multi_brun_thin_strip_upper_ab
  have hcld_pos : 0 < coprimeLatticeDensity 1 := coprimeLatticeDensity_one_pos
  -- Step 1: Choose `k >= 1` and `α = 1 / (24000 * k)` so the super-exponential Brun tail <= ε_sieve / 4.
  set C_bt : ℝ := 2 * coprimeLatticeDensity 1 * C_eu * C_tail * Real.exp 48 * (24000 : ℝ) ^ (49 : ℕ)
  have hCbt_pos : 0 < C_bt := by positivity
  set k : ℕ := ⌈C_bt / (ε_sieve / 4)⌉₊ + 1
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  set α : ℝ := 1 / (24000 * (k : ℝ))
  have hα0 : 0 < α := by positivity
  have hα_le : α ≤ 1 / 12000 := by
    dsimp only [α]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hα1 : α ≤ 1 := le_trans hα_le (by norm_num)
  set R : ℕ := ⌊2 / (3 * α)⌋₊ + 2
  have hR1 : 1 ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  -- Step 2: Choose `τ₀` so the Thin-Strip leading `τ`-term <= ε_sieve / 3.
  set C_st_coeff : ℝ := (C_strip / α) * (4 * (R : ℝ) * Real.exp 48 * (2 / α) ^ (48 : ℕ) * (192 / α))
  have hCst_pos : 0 < C_st_coeff := by positivity
  set τ₀ : ℝ := min (min (1 / 60) (α / 8)) ((ε_sieve / 3) / C_st_coeff)
  have hτ₀_pos : 0 < τ₀ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hτ₀_60 : τ₀ ≤ 1 / 60 := le_trans (le_min_iff.mp (min_le_left _ _)).1 le_rfl
  have h8τ₀ : 8 * τ₀ ≤ α := by
    have h1 : τ₀ ≤ α / 8 := (le_min_iff.mp (min_le_left _ _)).2
    linarith
  -- Step 3: Choose `Y_sieve >= 24` so the Type I `(24 / Y)` term <= ε_sieve / 4.
  set C_Y_num : ℝ := 24 * coprimeLatticeDensity 1 * (C_eu / α) * Real.exp 48 * (1 / α) ^ (48 : ℕ)
  set Y_sieve : ℕ := max 24 (⌈C_Y_num / (ε_sieve / 4)⌉₊ + 1)
  refine ⟨α, τ₀, Y_sieve, hα0, hα_le, hτ₀_pos, hτ₀_60, h8τ₀, le_max_left _ _, ?_⟩
  intro τ hτ0 hτ_le Y hY_ge
  have hY24 : 24 ≤ Y := le_trans (le_max_left _ _) hY_ge
  have hτ_60 : τ ≤ 1 / 60 := le_trans hτ_le hτ₀_60
  obtain ⟨C_rem1, θ1, N_fl, hCrem1, hθ1, hNfl16, hFL_bd⟩ := hFL hY24 hα0 hα_le
  obtain ⟨C_rem2, θ2, N_st, hCrem2, hθ2, hNst16, hSt_bd⟩ := hStrip hY24 hα0 hα_le
  -- Asymptotic thresholds for all subleading `o(N^2 / log N)` terms.
  obtain ⟨N_p1, _, hNp1⟩ := eventually_rpow_le_div_log 4 (η := (2 : ℝ) / 3) (ε := ε_sieve / 2)
    (by norm_num) (by positivity)
  obtain ⟨N_p2, _, hNp2⟩ := eventually_rpow_le_div_log (3 * idealMainTermConst Y)
    (η := 1) (ε := ε_sieve / 2) (by norm_num) (by positivity)
  set C_t1_sub : ℝ := coprimeLatticeDensity 1 * (C_eu / α) * (R : ℝ) * Real.exp 48 * (1 / α) ^ (48 : ℕ)
  obtain ⟨N_fl_sub, _, hNfl_sub⟩ := eventually_rpow_le_div_log C_t1_sub
    (η := 2 * α) (ε := ε_sieve / 4) (by positivity) (by positivity)
  obtain ⟨N_fl_rem, _, hNfl_rem⟩ := eventually_rpow_le_div_log C_rem1
    (η := θ1) (ε := ε_sieve / 4) hθ1 (by positivity)
  set C_st_log : ℝ := (C_strip / α) * (4 * (R : ℝ) * Real.exp 48 * (2 / α) ^ (48 : ℕ) * (24 / α))
  obtain ⟨N_st_log, _, hNst_log⟩ := eventually_div_log_sq_le_div_log C_st_log
    (ε := ε_sieve / 3) (by positivity)
  obtain ⟨N_st_rem, _, hNst_rem⟩ := eventually_rpow_le_div_log C_rem2
    (η := θ2) (ε := ε_sieve / 3) hθ2 (by positivity)
  -- Threshold ensuring `(N : ℝ)^(2*α) <= z₀`, `Y + 5 <= z₀`, `3 <= N^(1/20)`, `1 < X_R^(1/3 - τ)`.
  set N_geom : ℕ := max (max (⌈Real.exp (4 / α)⌉₊ + 1) (⌈((Y + 6 : ℕ) : ℝ) ^ (1 / (2 * α))⌉₊ + 1))
    (max (⌈(3 : ℝ) ^ (20 : ℝ)⌉₊ + 1) 16)
  set N_sieve : ℕ := max (max (max N_fl N_st) (max N_p1 N_p2))
    (max (max N_fl_sub N_fl_rem) (max (max N_st_log N_st_rem) N_geom))
  have hNsieve_geom : N_geom ≤ N_sieve :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hNsieve16 : 16 ≤ N_sieve :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNsieve_geom
  refine ⟨N_sieve, hNsieve16, fun N hN => ?_⟩
  intro X X_R z₀ z_top R_let
  have hN_geom : N_geom ≤ N := le_trans hNsieve_geom hN
  have hN16 : 16 ≤ N := le_trans hNsieve16 hN
  have hN3 : 3 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hX_R_ge1 : 1 ≤ X_R := by
    dsimp only [X_R]
    exact_mod_cast (show 1 ≤ 3 * N ^ 3 by have := Nat.one_le_pow 3 N (by omega); omega)
  have hX_R_pos : 0 < X_R := lt_of_lt_of_le zero_lt_one hX_R_ge1
  have hX_R_le_N4 : X_R ≤ (N : ℝ) ^ (4 : ℝ) := by
    dsimp only [X_R]; push_cast
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    nlinarith [pow_nonneg hNpos.le 3]
  -- Establish `(N : ℝ)^(2 * α) <= z₀`, `Y + 5 <= z₀`, and `α * log N <= log (z₀ - 1)`.
  have hN_exp4 : Real.exp (4 / α) ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp (4 / α))
    have h2 : ⌈Real.exp (4 / α)⌉₊ ≤ N := le_trans (Nat.le_succ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN_geom))
    exact le_trans h1 (by exact_mod_cast h2)
  have hN_α_ge : Real.exp 4 ≤ (N : ℝ) ^ α := by
    calc Real.exp 4 = (Real.exp (4 / α)) ^ α := by
          rw [← Real.exp_mul]; congr 1; field_simp [hα0.ne']
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (Real.exp_pos _).le hN_exp4 hα0.le
  have hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ) := by
    have hfl : X_R ^ α - 1 ≤ (z₀ : ℝ) := by linarith [Nat.lt_floor_add_one (X_R ^ α)]
    have hN3_le : (N : ℝ) ^ (3 * α) ≤ X_R ^ α := by
      have h1 : (N : ℝ) ^ (3 : ℝ) ≤ X_R := by
        dsimp only [X_R]
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast (show N ^ 3 ≤ 3 * N ^ 3 by omega)
      calc (N : ℝ) ^ (3 * α) = ((N : ℝ) ^ (3 : ℝ)) ^ α := by rw [← Real.rpow_mul hNpos.le]
        _ ≤ X_R ^ α := Real.rpow_le_rpow (by positivity) h1 hα0.le
    have hprod : (N : ℝ) ^ (2 * α) * (N : ℝ) ^ α = (N : ℝ) ^ (3 * α) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have he4_ge2 : (2 : ℝ) ≤ Real.exp 4 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact le_trans this (Real.exp_le_exp.mpr (by norm_num))
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * α) := Real.one_le_rpow hNge1 (by positivity)
    nlinarith
  have hz₀_e : Real.exp 1 ≤ (z₀ : ℝ) := by
    have h1 : Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
    have h2 : (N : ℝ) ^ α ≤ (N : ℝ) ^ (2 * α) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
    linarith
  have hYz₀ : Y + 6 ≤ z₀ := by
    have h1 : ((Y + 6 : ℕ) : ℝ) ^ (1 / (2 * α)) ≤ (N : ℝ) := by
      have hc := Nat.le_ceil (((Y + 6 : ℕ) : ℝ) ^ (1 / (2 * α)))
      have h2 : ⌈((Y + 6 : ℕ) : ℝ) ^ (1 / (2 * α))⌉₊ ≤ N := le_trans (Nat.le_succ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN_geom))
      exact le_trans hc (by exact_mod_cast h2)
    have h2 : ((Y + 6 : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 * α) := by
      calc ((Y + 6 : ℕ) : ℝ) = (((Y + 6 : ℕ) : ℝ) ^ (1 / (2 * α))) ^ (2 * α) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
        _ ≤ (N : ℝ) ^ (2 * α) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    exact_mod_cast le_trans h2 hz₀_lo
  have hz₀5 : 5 ≤ z₀ := by omega
  have hz₀2 : 2 ≤ z₀ := by omega
  have hlog_z0m1_ge : α * Real.log (N : ℝ) ≤ Real.log ((z₀ - 1 : ℕ) : ℝ) := by
    have hsq : (z₀ : ℝ) ≤ ((z₀ - 1 : ℕ) : ℝ) ^ 2 := by
      have hnat : z₀ ≤ (z₀ - 1) ^ 2 := by nlinarith [show z₀ - 1 + 1 = z₀ by omega]
      exact_mod_cast hnat
    have h1 : Real.log (z₀ : ℝ) ≤ 2 * Real.log ((z₀ - 1 : ℕ) : ℝ) := by
      have h := Real.log_le_log (by exact_mod_cast (show 0 < z₀ by omega)) hsq
      rwa [Real.log_pow, show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
    have h2 : 2 * α * Real.log (N : ℝ) ≤ Real.log (z₀ : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hz₀_lo
      rwa [Real.log_rpow hNpos] at h
    linarith
  have hlog_z0m1_pos : 0 < Real.log ((z₀ - 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (mul_pos hα0 hlogN_pos) hlog_z0m1_ge
  -- Verify tree geometry: `z₀ <= z_top`, `1 < D_cut`, `D_cut <= z₀ ^ R`, and `z_top - 1 <= X_R^(1/2 + τ)`.
  set D_cut : ℝ := X_R ^ ((1 : ℝ) / 3 - τ)
  have hD_cut_gt1 : 1 < D_cut := Real.one_lt_rpow (by
    dsimp only [X_R]
    exact_mod_cast (show 1 < 3 * N ^ 3 by have := Nat.one_le_pow 3 N (by omega); omega)) (by linarith)
  have hz_le_ztop : z₀ ≤ z_top := by
    have h1 : (z₀ : ℝ) ≤ X_R ^ ((1 : ℝ) / 2) :=
      le_trans (Nat.floor_le (by positivity))
        (Real.rpow_le_rpow_of_exponent_le hX_R_ge1 (by linarith))
    have h2 : X_R ^ ((1 : ℝ) / 2) < (z_top : ℝ) := by
      have hsq : X_R < (z_top : ℝ) ^ 2 := by
        dsimp only [X_R, z_top]; exact_mod_cast lt_sq_buchstabZTop N
      have hxr : (X_R ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = X_R := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_R_pos.le]; norm_num
      nlinarith [Real.rpow_nonneg hX_R_pos.le ((1 : ℝ) / 2), Nat.cast_nonneg (α := ℝ) z_top]
    exact_mod_cast (lt_of_le_of_lt h1 h2).le
  have hD_cut_le_2N : D_cut ≤ 2 * (N : ℝ) := by
    calc D_cut ≤ X_R ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hX_R_ge1 (by linarith)
      _ ≤ ((2 * (N : ℝ)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
          refine Real.rpow_le_rpow hX_R_pos.le ?_ (by norm_num)
          dsimp only [X_R]; push_cast; nlinarith [pow_nonneg hNpos.le 3]
      _ = 2 * (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hD_cut_le_pow : D_cut ≤ (z₀ : ℝ) ^ R := by
    have h2N_le : 2 * (N : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 3) := by
      have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
        calc (2 : ℝ) = ((8 : ℝ)) ^ ((1 : ℝ) / 3) := by
              have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
              rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (show 8 ≤ N by omega)) (by norm_num)
      calc 2 * (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h2_le hNpos.le
        _ = (N : ℝ) ^ ((4 : ℝ) / 3) := by rw [← Real.rpow_add hNpos]; norm_num
    have hR_gt : 2 / (3 * α) ≤ (R : ℝ) := by
      have hfl := Nat.lt_floor_add_one (2 / (3 * α))
      dsimp only [R]; push_cast; linarith
    have hexp_ge : (4 : ℝ) / 3 ≤ 2 * α * (R : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hR_gt (show 0 ≤ 2 * α by positivity)
      have heq : 2 * α * (2 / (3 * α)) = 4 / 3 := by field_simp [hα0.ne']; ring
      linarith
    calc D_cut ≤ 2 * (N : ℝ) := hD_cut_le_2N
      _ ≤ (N : ℝ) ^ ((4 : ℝ) / 3) := h2N_le
      _ ≤ (N : ℝ) ^ (2 * α * (R : ℝ)) := Real.rpow_le_rpow_of_exponent_le hNge1 hexp_ge
      _ = ((N : ℝ) ^ (2 * α)) ^ R := by rw [Real.rpow_mul hNpos.le, Real.rpow_natCast]
      _ ≤ (z₀ : ℝ) ^ R := pow_le_pow_left₀ (by positivity) hz₀_lo R
  have hztop_m1_le : ((z_top - 1 : ℕ) : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 + τ) := by
    have h1 : z_top - 1 = Nat.sqrt (3 * N ^ 3) := by dsimp only [z_top]; unfold buchstabZTop; omega
    rw [h1]
    have hsq : (Nat.sqrt (3 * N ^ 3) : ℝ) ^ 2 ≤ (X_R ^ ((1 : ℝ) / 2)) ^ 2 := by
      have ha : (Nat.sqrt (3 * N ^ 3) : ℝ) ^ 2 ≤ X_R := by
        have hnat : Nat.sqrt (3 * N ^ 3) ^ 2 ≤ 3 * N ^ 3 := by
          simpa [sq] using Nat.sqrt_le (3 * N ^ 3)
        dsimp only [X_R]; exact_mod_cast hnat
      have hb : (X_R ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = X_R := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_R_pos.le]; norm_num
      linarith
    have hle_half : (Nat.sqrt (3 * N ^ 3) : ℝ) ≤ X_R ^ ((1 : ℝ) / 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (3 * N ^ 3)),
        Real.rpow_nonneg hX_R_pos.le ((1 : ℝ) / 2)]
    exact le_trans hle_half (Real.rpow_le_rpow_of_exponent_le hX_R_ge1 (by linarith))
  -- Apply the exact depth-`R` Buchstab tree identity with vanishing depth-`R` remainder.
  have htree := harmanSiftSum_eq_buchstab_tree (X := X) (idealDiffWeight N Y)
    hz₀2 hz_le_ztop hD_cut_gt1 hR1
  rw [buchstabActiveSet_eq_empty_of_pow_ge hD_cut_le_pow, Finset.sum_empty,
    mul_zero, add_zero] at htree
  -- Bound the Type I active sum via `hFL_bd` on `D_typeI`.
  set D_typeI := (Finset.range R).biUnion (buchstabActiveSet z₀ z_top D_cut)
  have hdisj_act : Set.PairwiseDisjoint (↑(Finset.range R) : Set ℕ)
      (buchstabActiveSet z₀ z_top D_cut) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro d hd₁ hd₂
    have hc₁ := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hd₁).1).2.2.2.1
    have hc₂ := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hd₂).1).2.2.2.1
    exact hne (hc₁.symm.trans hc₂)
  have hD_typeI_spec : ∀ d ∈ D_typeI,
      1 ≤ d ∧ d ≤ 2 * N ∧ Squarefree d ∧ Nat.Coprime d (primorial Y) ∧
      (∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d) ∧
      d.primeFactors.card ≤ R ∧ ∀ p ∈ d.primeFactors, z₀ ≤ p := by
    intro d hd
    obtain ⟨r, hr_mem, hdr⟩ := Finset.mem_biUnion.mp hd
    have ⟨hdP, hlt_cut⟩ := Finset.mem_filter.mp hdr
    have ⟨hd1, _, hsqf, hcard, hpf⟩ := mem_primeProdSet_iff.mp hdP
    have hd_le_2N : d ≤ 2 * N := by
      have hR_le : (d : ℝ) ≤ 2 * (N : ℝ) := le_trans hlt_cut.le hD_cut_le_2N
      exact_mod_cast hR_le
    have hcopY : Nat.Coprime d (primorial Y) := by
      rw [← Nat.prod_primeFactors_of_squarefree hsqf]
      refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_ge : z₀ ≤ p := (hpf p hp).1
      rw [Nat.Prime.coprime_iff_not_dvd hp_pr]
      intro hdvd
      obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod hp_pr hdvd
      have hq_pr := (Finset.mem_filter.mp hq_mem).2
      have hq_le : q ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
      have heq := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hpq
      omega
    have hno_sift : ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d := by
      intro p hp hpd
      have ⟨hpIco, hp_pr⟩ := Finset.mem_filter.mp hp
      have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hpd, by omega⟩
      have hp_ge := (hpf p hp_mem).1
      have hp_lt := (Finset.mem_Ico.mp hpIco).2
      omega
    exact ⟨hd1, hd_le_2N, hsqf, hcopY, hno_sift,
      by rw [hcard]; exact (Finset.mem_range.mp hr_mem).le, fun p hp => (hpf p hp).1⟩
  have hW6_typeI : ∑ d ∈ D_typeI, buchstabW6 d ≤ Real.exp 48 * (1 / α) ^ (48 : ℕ) := by
    refine sum_buchstabW6_le_exp_mul_div_pow (M := 2 * N) hα0 hα1 le_rfl (by omega) hz₀2 hz₀_lo hz₀_e ?_
      (fun d hd => ?_)
    · rw [show 2 * (1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast (show 2 * N ≤ N ^ 2 by
        have h2N : 2 ≤ N := by omega
        calc 2 * N ≤ N * N := Nat.mul_le_mul_right N h2N
          _ = N ^ 2 := (sq N).symm)
    · have ⟨h1, h2, h3, _, _, _, h7⟩ := hD_typeI_spec d hd
      exact ⟨h1, h2, h3, h7⟩
  have hTypeI_bound :
      |∑ r ∈ Finset.range R, (-1 : ℝ) ^ r *
        ∑ d ∈ buchstabActiveSet z₀ z_top D_cut r,
          harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) z₀| ≤
      ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have htri_sum :
        |∑ r ∈ Finset.range R, (-1 : ℝ) ^ r *
          ∑ d ∈ buchstabActiveSet z₀ z_top D_cut r,
            harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) z₀| ≤
        ∑ d ∈ D_typeI,
          |harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) z₀| := by
      rw [Finset.sum_biUnion hdisj_act]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => ?_)
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact Finset.abs_sum_le_sum_abs _ _
    have hfl_app := hFL_bd N (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))) D_typeI
      (fun d hd => by
        have ⟨h1, h2, h3, h4, h5, _, _⟩ := hD_typeI_spec d hd
        exact ⟨h1, h2, h3, h4, h5⟩)
    have hCeu_div : C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ) ≤ (C_eu / α) / Real.log (N : ℝ) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hCeu_pos.le (mul_pos hα0 hlogN_pos) hlog_z0m1_ge
    -- Bound the 3 density terms inside `hfl_app`.
    have hid_le : ∑ d ∈ D_typeI, idealTypeIDensityMul d ≤ Real.exp 48 * (1 / α) ^ (48 : ℕ) :=
      le_trans (Finset.sum_le_sum fun d hd => idealTypeIDensityMul_le_buchstabW6 fun p hp =>
        le_trans hz₀5 ((hD_typeI_spec d hd).2.2.2.2.2.2 p hp)) hW6_typeI
    have hboth_le : ∑ d ∈ D_typeI, (typeIDensity d + idealTypeIDensityMul d) ≤
        2 * (Real.exp 48 * (1 / α) ^ (48 : ℕ)) := by
      calc ∑ d ∈ D_typeI, (typeIDensity d + idealTypeIDensityMul d)
          ≤ ∑ d ∈ D_typeI, (buchstabW6 d + buchstabW6 d) :=
            Finset.sum_le_sum fun d hd => add_le_add
              (typeIDensity_le_buchstabW6 (hD_typeI_spec d hd).2.2.1)
              (idealTypeIDensityMul_le_buchstabW6 fun p hp =>
                le_trans hz₀5 ((hD_typeI_spec d hd).2.2.2.2.2.2 p hp))
        _ = 2 * ∑ d ∈ D_typeI, buchstabW6 d := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        _ ≤ 2 * (Real.exp 48 * (1 / α) ^ (48 : ℕ)) :=
            mul_le_mul_of_nonneg_left hW6_typeI (by norm_num)
    have hinvp_le : ∑ d ∈ D_typeI, (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) * buchstabW6 d ≤
        ((R : ℝ) / (N : ℝ) ^ (2 * α)) * (Real.exp 48 * (1 / α) ^ (48 : ℕ)) := by
      have hpt : ∀ d ∈ D_typeI, (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
          (R : ℝ) / (N : ℝ) ^ (2 * α) := by
        intro d hd
        have ⟨_, _, _, _, _, hcard_le, hpf⟩ := hD_typeI_spec d hd
        calc ∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ d.primeFactors, (1 : ℝ) / (N : ℝ) ^ (2 * α) :=
              Finset.sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity)
                (le_trans hz₀_lo (by exact_mod_cast hpf p hp))
          _ = (d.primeFactors.card : ℝ) / (N : ℝ) ^ (2 * α) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ (R : ℝ) / (N : ℝ) ^ (2 * α) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      calc ∑ d ∈ D_typeI, (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) * buchstabW6 d
          ≤ ∑ d ∈ D_typeI, ((R : ℝ) / (N : ℝ) ^ (2 * α)) * buchstabW6 d :=
            Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hpt d hd) (buchstabW6_nonneg d)
        _ = ((R : ℝ) / (N : ℝ) ^ (2 * α)) * ∑ d ∈ D_typeI, buchstabW6 d := (Finset.mul_sum _ _ _).symm
        _ ≤ ((R : ℝ) / (N : ℝ) ^ (2 * α)) * (Real.exp 48 * (1 / α) ^ (48 : ℕ)) :=
            mul_le_mul_of_nonneg_left hW6_typeI (by positivity)
    set Fac : ℝ := coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * ((C_eu / α) / Real.log (N : ℝ))
    have hFac_ge : coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) ≤ Fac :=
      mul_le_mul_of_nonneg_left hCeu_div (by positivity)
    have hinner_nn : 0 ≤ (∑ d ∈ D_typeI, (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) * buchstabW6 d) +
        (24 / (Y : ℝ)) * (∑ d ∈ D_typeI, idealTypeIDensityMul d) +
        (C_tail * (12000 * α) ^ (⌊1 / (100 * α)⌋₊)) *
          (∑ d ∈ D_typeI, (typeIDensity d + idealTypeIDensityMul d)) := by
      have h1 : 0 ≤ ∑ d ∈ D_typeI, (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) * buchstabW6 d :=
        Finset.sum_nonneg fun d _ => mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (buchstabW6_nonneg d)
      have h2 : 0 ≤ ∑ d ∈ D_typeI, idealTypeIDensityMul d :=
        Finset.sum_nonneg fun d _ => Finset.prod_nonneg fun p hp =>
          idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
      have h3 : 0 ≤ ∑ d ∈ D_typeI, (typeIDensity d + idealTypeIDensityMul d) :=
        Finset.sum_nonneg fun d _ => add_nonneg (typeIDensity_nonneg d)
          (Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
      positivity
    -- Bound each of the 4 pieces by `(ε_sieve / 4) * N^2 / log N`.
    have hpiece1 : Fac * (((R : ℝ) / (N : ℝ) ^ (2 * α)) * (Real.exp 48 * (1 / α) ^ (48 : ℕ))) ≤
        (ε_sieve / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos 1) (le_trans (by linarith [Real.exp_one_lt_d9])
          (show (16 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN16))
        rwa [Real.log_exp] at h
      have hpow_eq : (N : ℝ) ^ 2 / (N : ℝ) ^ (2 * α) = (N : ℝ) ^ (2 - 2 * α) := by
        rw [Real.rpow_sub hNpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hle_sub : Fac * (((R : ℝ) / (N : ℝ) ^ (2 * α)) * (Real.exp 48 * (1 / α) ^ (48 : ℕ))) ≤
          C_t1_sub * (N : ℝ) ^ (2 - 2 * α) := by
        have hrew : Fac * (((R : ℝ) / (N : ℝ) ^ (2 * α)) * (Real.exp 48 * (1 / α) ^ (48 : ℕ))) =
            (C_t1_sub * ((N : ℝ) ^ 2 / (N : ℝ) ^ (2 * α))) / Real.log (N : ℝ) := by
          dsimp only [Fac, C_t1_sub]; field_simp [hlogN_pos.ne']
        rw [hrew, hpow_eq]
        exact div_le_self (by positivity) hlog_ge1
      exact le_trans hle_sub (hNfl_sub N (le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hN)))
    have hpiece2 : Fac * ((24 / (Y : ℝ)) * (Real.exp 48 * (1 / α) ^ (48 : ℕ))) ≤
        (ε_sieve / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      have hY_gt : C_Y_num / (ε_sieve / 4) ≤ (Y : ℝ) := by
        have h1 := Nat.le_ceil (C_Y_num / (ε_sieve / 4))
        have h2 : ⌈C_Y_num / (ε_sieve / 4)⌉₊ ≤ Y :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hY_ge)
        exact le_trans h1 (by exact_mod_cast h2)
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      have hcoeff : C_Y_num / (Y : ℝ) ≤ ε_sieve / 4 := by
        rw [div_le_iff₀ hY_pos]
        have hmul := mul_le_mul_of_nonneg_left hY_gt (show 0 ≤ ε_sieve / 4 by positivity)
        rwa [mul_div_cancel₀ _ (by positivity)] at hmul
      have hrew : Fac * ((24 / (Y : ℝ)) * (Real.exp 48 * (1 / α) ^ (48 : ℕ))) =
          (C_Y_num / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) := by
        dsimp only [Fac, C_Y_num]; field_simp [hY_pos.ne', hlogN_pos.ne']
      rw [hrew, show (ε_sieve / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
        (ε_sieve / 4) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hpiece3 : Fac * ((C_tail * (12000 * α) ^ (⌊1 / (100 * α)⌋₊)) *
        (2 * (Real.exp 48 * (1 / α) ^ (48 : ℕ)))) ≤
        (ε_sieve / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      have hfl_eq : ⌊1 / (100 * α)⌋₊ = 240 * k := by
        have heq : 1 / (100 * α) = ((240 * k : ℕ) : ℝ) := by
          dsimp only [α]; push_cast; field_simp [hk_pos.ne']; ring
        rw [heq, Nat.floor_natCast]
      have h12000 : 12000 * α = 1 / (2 * (k : ℝ)) := by
        dsimp only [α]; field_simp [hk_pos.ne']; ring
      have h1divα : 1 / α = 24000 * (k : ℝ) := by
        dsimp only [α]; field_simp [hk_pos.ne']
      have hk_gt : C_bt / (ε_sieve / 4) ≤ (k : ℝ) := by
        have h1 := Nat.le_ceil (C_bt / (ε_sieve / 4))
        have h2 : ⌈C_bt / (ε_sieve / 4)⌉₊ ≤ k := Nat.le_succ _
        exact le_trans h1 (by exact_mod_cast h2)
      have hbt_k : C_bt * (1 / (k : ℝ)) ≤ ε_sieve / 4 := by
        rw [mul_one_div, div_le_iff₀ hk_pos]
        have hmul := mul_le_mul_of_nonneg_left hk_gt (show 0 ≤ ε_sieve / 4 by positivity)
        rwa [mul_div_cancel₀ _ (by positivity)] at hmul
      have hcoeff : coprimeLatticeDensity 1 * (C_eu / α) * C_tail *
          (12000 * α) ^ (⌊1 / (100 * α)⌋₊) * (2 * (Real.exp 48 * (1 / α) ^ (48 : ℕ))) ≤
          ε_sieve / 4 := by
        rw [hfl_eq, h12000, show C_eu / α = C_eu * (1 / α) by ring, h1divα]
        calc coprimeLatticeDensity 1 * (C_eu * (24000 * (k : ℝ))) * C_tail *
              (1 / (2 * (k : ℝ))) ^ (240 * k) * (2 * (Real.exp 48 * (24000 * (k : ℝ)) ^ (48 : ℕ)))
            = C_bt * ((k : ℝ) ^ (49 : ℕ) * (1 / (2 * (k : ℝ))) ^ (240 * k)) := by
              dsimp only [C_bt]; ring
          _ ≤ C_bt * (1 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (pow_49_mul_inv_two_mul_pow_le hk1) hCbt_pos.le
          _ ≤ ε_sieve / 4 := hbt_k
      have hrew : Fac * ((C_tail * (12000 * α) ^ (⌊1 / (100 * α)⌋₊)) *
          (2 * (Real.exp 48 * (1 / α) ^ (48 : ℕ)))) =
          (coprimeLatticeDensity 1 * (C_eu / α) * C_tail *
            (12000 * α) ^ (⌊1 / (100 * α)⌋₊) * (2 * (Real.exp 48 * (1 / α) ^ (48 : ℕ)))) *
            (((N : ℝ) ^ 2) / Real.log (N : ℝ)) := by
        dsimp only [Fac]; ring
      rw [hrew, show (ε_sieve / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
        (ε_sieve / 4) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hpiece4 : C_rem1 * (N : ℝ) ^ (2 - θ1) ≤
        (ε_sieve / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) :=
      hNfl_rem N (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hN))
    have hsum_buch : ∑ d ∈ D_typeI, (∑ p ∈ d.primeFactors, 1 / (p : ℝ)) *
        ∏ p ∈ d.primeFactors, (6 / (p : ℝ)) =
        ∑ d ∈ D_typeI, (∑ p ∈ d.primeFactors, 1 / (p : ℝ)) * buchstabW6 d := rfl
    rw [hsum_buch] at hfl_app
    have hFac_nn : 0 ≤ Fac := by dsimp only [Fac]; positivity
    have hmon := le_trans (mul_le_mul_of_nonneg_right hFac_ge hinner_nn)
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hinvp_le
        (mul_le_mul_of_nonneg_left hid_le (by positivity)))
        (mul_le_mul_of_nonneg_left hboth_le (by positivity))) hFac_nn)
    rw [mul_add, mul_add] at hmon
    have h4eq : (ε_sieve / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
        (ε_sieve / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
        (ε_sieve / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
        (ε_sieve / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
        ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
    dsimp only [X, X_R, z₀] at htri_sum hmon hFac_ge hfl_app ⊢
    linarith
  -- Step 4: Bound Thin Strip 1 + Thin Strip 2 across `1 <= r <= R` via `hSt_bd` on `D_strip`.
  set D_strip := (Finset.Icc 1 R).biUnion
    (fun r => buchstabThinStrip1 z₀ z_top τ X_R r ∪ buchstabThinStrip2 z₀ z_top τ X_R r)
  have hN_3pow20 : (3 : ℝ) ^ (20 : ℝ) ≤ (N : ℝ) := by
    have hc := Nat.le_ceil ((3 : ℝ) ^ (20 : ℝ))
    have h2 : ⌈(3 : ℝ) ^ (20 : ℝ)⌉₊ ≤ N := le_trans (Nat.le_succ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_geom))
    exact le_trans hc (by exact_mod_cast h2)
  have hX_half_tau_le : X_R ^ ((1 : ℝ) / 2 + τ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) := by
    have h3_le : (3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
      have h := Real.rpow_le_rpow (by positivity) hN_3pow20 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 20)
      rwa [← Real.rpow_mul (by norm_num), show (20 : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num,
        Real.rpow_one] at h
    calc X_R ^ ((1 : ℝ) / 2 + τ)
        ≤ X_R ^ ((31 : ℝ) / 60) := Real.rpow_le_rpow_of_exponent_le hX_R_ge1 (by linarith)
      _ = (3 : ℝ) ^ ((31 : ℝ) / 60) * ((N : ℝ) ^ (3 : ℕ)) ^ ((31 : ℝ) / 60) := by
          dsimp only [X_R]; push_cast
          exact Real.mul_rpow (by norm_num) (pow_nonneg hNpos.le 3)
      _ ≤ (3 : ℝ) * (N : ℝ) ^ ((31 : ℝ) / 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
          norm_num
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (3 : ℝ) ^ ((31 : ℝ) / 60) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((31 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_right h3_le (by positivity)
      _ = (N : ℝ) ^ ((8 : ℝ) / 5) := by rw [← Real.rpow_add hNpos]; congr 1; norm_num
  have hD_strip_spec : ∀ d ∈ D_strip,
      1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree d ∧
      Nat.Coprime d (primorial Y) ∧
      (∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d) ∧
      z₀ ≤ d.minFac ∧ ∀ p ∈ d.primeFactors, 5 ≤ p := by
    intro d hd
    obtain ⟨r, hrIcc, hdr⟩ := Finset.mem_biUnion.mp hd
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrIcc).1
    have hd_leaf : d ∈ buchstabLeafSet z₀ z_top D_cut r ∧ (d : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 + τ) := by
      rcases Finset.mem_union.mp hdr with h1 | h2
      · have ⟨hL, hlt⟩ := Finset.mem_filter.mp h1
        exact ⟨hL, le_trans hlt.le (Real.rpow_le_rpow_of_exponent_le hX_R_ge1 (by linarith))⟩
      · have ⟨hL, _, hle⟩ := Finset.mem_filter.mp h2
        exact ⟨hL, hle⟩
    have hdP := (Finset.mem_filter.mp hd_leaf.1).1
    have ⟨hd1, _, hsqf, _, hpf⟩ := mem_primeProdSet_iff.mp hdP
    have ⟨_, _, hmf_ge, _⟩ := minFac_mem_of_mem_primeProdSet hr1 hdP
    have hcopY : Nat.Coprime d (primorial Y) := by
      rw [← Nat.prod_primeFactors_of_squarefree hsqf]
      refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_ge : z₀ ≤ p := (hpf p hp).1
      rw [Nat.Prime.coprime_iff_not_dvd hp_pr]
      intro hdvd
      obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod hp_pr hdvd
      have hq_pr := (Finset.mem_filter.mp hq_mem).2
      have hq_le : q ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
      have heq := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hpq
      omega
    have hno_sift : ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d := by
      intro p hp hpd
      have ⟨hpIco, hp_pr⟩ := Finset.mem_filter.mp hp
      have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hpd, by omega⟩
      have hp_ge := (hpf p hp_mem).1
      have hp_lt := (Finset.mem_Ico.mp hpIco).2
      omega
    exact ⟨hd1, le_trans hd_leaf.2 hX_half_tau_le, hsqf, hcopY, hno_sift, hmf_ge,
      fun p hp => le_trans hz₀5 (hpf p hp).1⟩
  have hdisj_strip_r : Set.PairwiseDisjoint (↑(Finset.Icc 1 R) : Set ℕ)
      (fun r => buchstabThinStrip1 z₀ z_top τ X_R r ∪ buchstabThinStrip2 z₀ z_top τ X_R r) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro d hd₁ hd₂
    have hcard_of : ∀ {s : ℕ},
        d ∈ buchstabThinStrip1 z₀ z_top τ X_R s ∪ buchstabThinStrip2 z₀ z_top τ X_R s →
        d.primeFactors.card = s := by
      intro s hs
      rcases Finset.mem_union.mp hs with h1 | h2
      · exact (mem_primeProdSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2.2.2.1
      · exact (mem_primeProdSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2.2.2.1
    exact hne ((hcard_of hd₁).symm.trans (hcard_of hd₂))
  have hdisj_12 : ∀ r : ℕ,
      Disjoint (buchstabThinStrip1 z₀ z_top τ X_R r) (buchstabThinStrip2 z₀ z_top τ X_R r) := by
    intro r
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    have hlt := (Finset.mem_filter.mp hd₁).2
    have hgt := (Finset.mem_filter.mp hd₂).2.1
    have hle := Real.rpow_le_rpow_of_exponent_le hX_R_ge1
      (show (1 : ℝ) / 3 + τ ≤ (1 : ℝ) / 2 - τ by linarith)
    linarith
  have hStrip_bound :
      ∑ r ∈ Finset.Icc 1 R,
        ((∑ d ∈ buchstabThinStrip1 z₀ z_top τ X_R r,
            |harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac|) +
         (∑ d ∈ buchstabThinStrip2 z₀ z_top τ X_R r,
            |harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac|)) ≤
      ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    -- Clean pointwise monotonicity `|S(a - b, d.minFac)| <= S(a, z₀) + S(b, z₀)` before `sum_biUnion`.
    have hpt_ab : ∀ d ∈ D_strip,
        |harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac| ≤
          harmanSiftSum (X / d) (fun m => aIdealWeight N Y (d * m)) z₀ +
          harmanSiftSum (X / d) (fun m => bIdealWeight N Y (d * m)) z₀ := by
      intro d hd
      have hmf_ge : z₀ ≤ d.minFac := (hD_strip_spec d hd).2.2.2.2.2.1
      have hdiff_eq : harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac =
          harmanSiftSum (X / d) (fun m => aIdealWeight N Y (d * m)) d.minFac -
          harmanSiftSum (X / d) (fun m => bIdealWeight N Y (d * m)) d.minFac := by
        unfold harmanSiftSum idealDiffWeight; rw [Finset.sum_sub_distrib]
      rw [hdiff_eq]
      have ha_nn : 0 ≤ harmanSiftSum (X / d) (fun m => aIdealWeight N Y (d * m)) d.minFac :=
        Finset.sum_nonneg fun m _ => aIdealWeight_nonneg N Y (d * m)
      have hb_nn : 0 ≤ harmanSiftSum (X / d) (fun m => bIdealWeight N Y (d * m)) d.minFac :=
        Finset.sum_nonneg fun m _ => bIdealWeight_nonneg N Y (d * m)
      have habs := abs_sub (harmanSiftSum (X / d) (fun m => aIdealWeight N Y (d * m)) d.minFac)
        (harmanSiftSum (X / d) (fun m => bIdealWeight N Y (d * m)) d.minFac)
      rw [abs_of_nonneg ha_nn, abs_of_nonneg hb_nn] at habs
      have ha_le : harmanSiftSum (X / d) (fun m => aIdealWeight N Y (d * m)) d.minFac ≤
          harmanSiftSum (X / d) (fun m => aIdealWeight N Y (d * m)) z₀ :=
        harmanSiftSum_anti (fun m _ => aIdealWeight_nonneg N Y (d * m)) hmf_ge
      have hb_le : harmanSiftSum (X / d) (fun m => bIdealWeight N Y (d * m)) d.minFac ≤
          harmanSiftSum (X / d) (fun m => bIdealWeight N Y (d * m)) z₀ :=
        harmanSiftSum_anti (fun m _ => bIdealWeight_nonneg N Y (d * m)) hmf_ge
      linarith
    have hsum_eq :
        ∑ r ∈ Finset.Icc 1 R,
          ((∑ d ∈ buchstabThinStrip1 z₀ z_top τ X_R r,
              |harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac|) +
           (∑ d ∈ buchstabThinStrip2 z₀ z_top τ X_R r,
              |harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac|)) =
        ∑ d ∈ D_strip,
          |harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac| := by
      rw [Finset.sum_biUnion hdisj_strip_r]
      refine Finset.sum_congr rfl fun r _ => (Finset.sum_union (hdisj_12 r)).symm
    rw [hsum_eq]
    have hst_app := hSt_bd N (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))) D_strip
      (fun d hd => by
        have ⟨h1, h2, h3, h4, h5, _, _⟩ := hD_strip_spec d hd
        exact ⟨h1, h2, h3, h4, h5⟩)
    -- Bound `∑ d ∈ D_strip, (typeIDensity d + idealTypeIDensityMul d)` via `sum_buchstabW6_band_le`.
    set K_band : ℝ := X_R ^ (2 * τ)
    have hK_ge1 : 1 ≤ K_band := Real.one_le_rpow hX_R_ge1 (by positivity)
    have hlogK_le : Real.log K_band ≤ 8 * τ * Real.log (N : ℝ) := by
      rw [Real.log_rpow hX_R_pos]
      have hlogX_le : Real.log X_R ≤ 4 * Real.log (N : ℝ) := by
        have h := Real.log_le_log hX_R_pos hX_R_le_N4
        rwa [Real.log_rpow hNpos] at h
      nlinarith
    have hPhi_N4 : ((z_top - 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := by
      have hz_le := buchstabZTop_le_two_mul_sq (show 1 ≤ N by omega)
      have h1 : ((z_top - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
        exact_mod_cast (show z_top - 1 ≤ 2 * N ^ 2 by omega)
      have h2 : 2 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hnat : 2 * N ^ 2 ≤ N ^ 4 := by
          have hN2 : 2 ≤ N ^ 2 := by
            have h2N : 2 ≤ N := by omega
            calc 2 ≤ N := h2N
              _ ≤ N * N := Nat.le_mul_self N
              _ = N ^ 2 := (sq N).symm
          calc 2 * N ^ 2 ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul_right _ hN2
            _ = N ^ 4 := by ring
        exact_mod_cast hnat
      exact le_trans h1 h2
    have hband_r : ∀ r ∈ Finset.Icc 1 R,
        ∑ d ∈ buchstabThinStrip1 z₀ z_top τ X_R r ∪ buchstabThinStrip2 z₀ z_top τ X_R r,
          buchstabW6 d ≤
        2 * (Real.exp 48 * (2 / α) ^ (48 : ℕ) *
          (24 * (8 * τ * Real.log (N : ℝ) + 1) / (α * Real.log (N : ℝ)))) := by
      intro r hrIcc
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrIcc).1
      rw [Finset.sum_union (hdisj_12 r)]
      have hsub1 : buchstabThinStrip1 z₀ z_top τ X_R r ⊆
          (primeProdSet r z₀ (z_top - 1)).filter
            (fun d : ℕ => X_R ^ ((1 : ℝ) / 3 - τ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X_R ^ ((1 : ℝ) / 3 + τ)) := by
        intro d hd
        have ⟨hL, hlt⟩ := Finset.mem_filter.mp hd
        have ⟨hdP, _, hge⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_filter.mpr ⟨hdP, hge, hlt.le⟩
      have hsub2 : buchstabThinStrip2 z₀ z_top τ X_R r ⊆
          (primeProdSet r z₀ (z_top - 1)).filter
            (fun d : ℕ => X_R ^ ((1 : ℝ) / 2 - τ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 + τ)) := by
        intro d hd
        have ⟨hL, hgt, hle⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1, hgt.le, hle⟩
      have hb1 := le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun d _ _ => buchstabW6_nonneg d)
        (sum_buchstabW6_band_le hr1 hα0 hα1 (by omega) hz₀2 hz₀_lo hz₀_e hPhi_N4
          (Real.rpow_pos_of_pos hX_R_pos _) hK_ge1
          (by dsimp only [K_band]; rw [← Real.rpow_add hX_R_pos]; ring_nf; exact le_rfl))
      have hb2 := le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun d _ _ => buchstabW6_nonneg d)
        (sum_buchstabW6_band_le hr1 hα0 hα1 (by omega) hz₀2 hz₀_lo hz₀_e hPhi_N4
          (Real.rpow_pos_of_pos hX_R_pos _) hK_ge1
          (by dsimp only [K_band]; rw [← Real.rpow_add hX_R_pos]; ring_nf; exact le_rfl))
      have hmono_log : Real.exp 48 * (2 / α) ^ (48 : ℕ) *
            (24 * (Real.log K_band + 1) / (α * Real.log (N : ℝ))) ≤
          Real.exp 48 * (2 / α) ^ (48 : ℕ) *
            (24 * (8 * τ * Real.log (N : ℝ) + 1) / (α * Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      linarith
    have hdens_strip : ∑ d ∈ D_strip, (typeIDensity d + idealTypeIDensityMul d) ≤
        4 * (R : ℝ) * Real.exp 48 * (2 / α) ^ (48 : ℕ) *
          (24 * (8 * τ * Real.log (N : ℝ) + 1) / (α * Real.log (N : ℝ))) := by
      calc ∑ d ∈ D_strip, (typeIDensity d + idealTypeIDensityMul d)
          ≤ ∑ d ∈ D_strip, 2 * buchstabW6 d :=
            Finset.sum_le_sum fun d hd => by
              have h1 := typeIDensity_le_buchstabW6 (hD_strip_spec d hd).2.2.1
              have h2 := idealTypeIDensityMul_le_buchstabW6 (hD_strip_spec d hd).2.2.2.2.2.2
              linarith
        _ = 2 * ∑ r ∈ Finset.Icc 1 R,
              ∑ d ∈ buchstabThinStrip1 z₀ z_top τ X_R r ∪ buchstabThinStrip2 z₀ z_top τ X_R r,
                buchstabW6 d := by
            rw [Finset.sum_biUnion hdisj_strip_r, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ _r ∈ Finset.Icc 1 R,
              (2 * (Real.exp 48 * (2 / α) ^ (48 : ℕ) *
                (24 * (8 * τ * Real.log (N : ℝ) + 1) / (α * Real.log (N : ℝ))))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hband_r) (by norm_num)
        _ = 4 * (R : ℝ) * Real.exp 48 * (2 / α) ^ (48 : ℕ) *
              (24 * (8 * τ * Real.log (N : ℝ) + 1) / (α * Real.log (N : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    have hst_tau : C_st_coeff * τ ≤ ε_sieve / 3 := by
      have h1 : τ ≤ (ε_sieve / 3) / C_st_coeff := le_trans hτ_le (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 hCst_pos.le
      rwa [mul_div_cancel₀ _ hCst_pos.ne'] at h2
    have hst_p1 : (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
        (4 * (R : ℝ) * Real.exp 48 * (2 / α) ^ (48 : ℕ) *
          (24 * (8 * τ * Real.log (N : ℝ) + 1) / (α * Real.log (N : ℝ)))) ≤
        (ε_sieve / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
        (ε_sieve / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      have hsplit : (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
          (4 * (R : ℝ) * Real.exp 48 * (2 / α) ^ (48 : ℕ) *
            (24 * (8 * τ * Real.log (N : ℝ) + 1) / (α * Real.log (N : ℝ)))) =
          (C_st_coeff * τ) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
          C_st_log * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
        dsimp only [C_st_coeff, C_st_log]
        field_simp [hα0.ne', hlogN_pos.ne']; ring
      rw [hsplit]
      have ha : (C_st_coeff * τ) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) ≤
          (ε_sieve / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
        rw [show (ε_sieve / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
          (ε_sieve / 3) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hst_tau (by positivity)
      have hb := hNst_log N (le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans (le_max_right _ _) |>.trans hN))
      linarith
    have hst_p2 : C_rem2 * (N : ℝ) ^ (2 - θ2) ≤
        (ε_sieve / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) :=
      hNst_rem N (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans (le_max_right _ _) |>.trans hN))
    have hsum_pt := Finset.sum_le_sum hpt_ab
    have hmon := mul_le_mul_of_nonneg_left hdens_strip
      (show 0 ≤ (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) by positivity)
    have h3eq : (ε_sieve / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
        (ε_sieve / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
        (ε_sieve / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
        ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
    dsimp only [X, X_R, z₀] at hsum_pt hst_app ⊢
    linarith
  -- Step 5: Combine prime extraction (`<= ε_sieve`), `htree`, `hTypeI_bound` (`<= ε_sieve`),
  -- `hStrip_bound` (`<= ε_sieve`), and the fact that Type II Band B vanishes for all `r != 2`!
  have hprime_ext : |(∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, idealDiffWeight N Y p) -
      harmanSiftSum X (idealDiffWeight N Y) z_top| ≤
      ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have hext := abs_sum_primes_sub_harmanSiftSum_buchstabZTop_le (Y := Y) hN3
    have hp1 : 4 * (N : ℝ) ^ ((4 : ℝ) / 3) ≤
        (ε_sieve / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      have h := hNp1 N (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hN))
      simpa [show (2 : ℝ) - 2 / 3 = (4 : ℝ) / 3 by norm_num] using h
    have hp2 : 3 * idealMainTermConst Y * (N : ℝ) ≤
        (ε_sieve / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      have h := hNp2 N (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hN))
      simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using h
    have h2eq : (ε_sieve / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
        (ε_sieve / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
        ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
    dsimp only [X, z_top]
    linarith
  have hleaf_tot :
      |∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ r *
        ∑ d ∈ buchstabLeafSet z₀ z_top D_cut r,
          harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac| ≤
      (∑ r ∈ Finset.Icc 1 R,
        ((∑ d ∈ buchstabThinStrip1 z₀ z_top τ X_R r,
            |harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac|) +
         (∑ d ∈ buchstabThinStrip2 z₀ z_top τ X_R r,
            |harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac|))) +
      (∑ r ∈ Finset.Icc 1 R,
        |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
          harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac|) +
      |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
        harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac| := by
    set g : ℕ → ℝ := fun d =>
      harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac
    have hr_bd : ∀ r ∈ Finset.Icc 1 R,
        |(-1 : ℝ) ^ r * ∑ d ∈ buchstabLeafSet z₀ z_top D_cut r, g d| ≤
        ((∑ d ∈ buchstabThinStrip1 z₀ z_top τ X_R r, |g d|) +
         (∑ d ∈ buchstabThinStrip2 z₀ z_top τ X_R r, |g d|)) +
        |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r, g d| +
        |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R r, g d| := by
      intro r _
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h4 := abs_sum_buchstabLeafSet_le_four_parts (z₀ := z₀) (z_top := z_top) (r := r)
        hτ0 (by linarith : τ < 1 / 12) hX_R_ge1 g
      linarith
    have hsum_B : ∑ r ∈ Finset.Icc 1 R, |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R r, g d| =
        |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2, g d| := by
      have h2_mem : 2 ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨by norm_num, by dsimp only [R]; omega⟩
      rw [← Finset.add_sum_erase _ _ h2_mem]
      suffices hzero : ∑ r ∈ (Finset.Icc 1 R).erase 2,
          |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R r, g d| = 0 by
        linarith
      refine Finset.sum_eq_zero fun r hr => ?_
      have hne2 : r ≠ 2 := (Finset.mem_erase.mp hr).1
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_erase.mp hr).2).1
      by_cases hr_eq1 : r = 1
      · subst hr_eq1
        rw [buchstabTypeIIBandB_one_eq_empty hztop_m1_le, Finset.sum_empty, abs_zero]
      · have hr3 : 3 ≤ r := by omega
        rw [buchstabTypeIIBandB_eq_empty_of_three_le hr3 hτ0 (by linarith) hX_R_ge1,
          Finset.sum_empty, abs_zero]
    calc |∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ r * ∑ d ∈ buchstabLeafSet z₀ z_top D_cut r, g d|
        ≤ ∑ r ∈ Finset.Icc 1 R, |(-1 : ℝ) ^ r * ∑ d ∈ buchstabLeafSet z₀ z_top D_cut r, g d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.Icc 1 R,
            (((∑ d ∈ buchstabThinStrip1 z₀ z_top τ X_R r, |g d|) +
              (∑ d ∈ buchstabThinStrip2 z₀ z_top τ X_R r, |g d|)) +
             |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r, g d| +
             |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R r, g d|) :=
          Finset.sum_le_sum hr_bd
      _ = (∑ r ∈ Finset.Icc 1 R,
            ((∑ d ∈ buchstabThinStrip1 z₀ z_top τ X_R r, |g d|) +
             (∑ d ∈ buchstabThinStrip2 z₀ z_top τ X_R r, |g d|))) +
          (∑ r ∈ Finset.Icc 1 R, |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r, g d|) +
          (∑ r ∈ Finset.Icc 1 R, |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R r, g d|) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = _ := by rw [hsum_B]
  -- Final triangle inequality!
  calc |∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, idealDiffWeight N Y p|
      = |(∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, idealDiffWeight N Y p -
          harmanSiftSum X (idealDiffWeight N Y) z_top) +
          harmanSiftSum X (idealDiffWeight N Y) z_top| := by congr 1; ring
    _ ≤ |∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, idealDiffWeight N Y p -
          harmanSiftSum X (idealDiffWeight N Y) z_top| +
        |harmanSiftSum X (idealDiffWeight N Y) z_top| := abs_add_le _ _
    _ ≤ ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
        (|∑ r ∈ Finset.range R, (-1 : ℝ) ^ r *
            ∑ d ∈ buchstabActiveSet z₀ z_top D_cut r,
              harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) z₀| +
         |∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ r *
            ∑ d ∈ buchstabLeafSet z₀ z_top D_cut r,
              harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac|) := by
        refine add_le_add hprime_ext ?_
        rw [htree]
        exact abs_add_le _ _
    _ ≤ _ := by
        have h3mul : ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
            ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
            ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
            3 * ε_sieve * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
        dsimp only [R_let, R] at hleaf_tot hStrip_bound hTypeI_bound ⊢
        linarith

/-! ## Section 5: Master Type II Comparison Cancellation Interface & Final Closure -/

/-- **Explicit Type II Buchstab-Tree Comparison Cancellation Hypothesis**:
    For any fixed bottom sifting exponent `α in (0, 1 / 12000]` and boundary strip parameter
    `τ in (0, 1 / 60]` with `8 * τ <= α` (ensuring `(3*N^3)^(2*τ) <= z₀`), any target accuracy
    `ε > 0`, and any `Y₁ >= 24`, there exist `Y >= Y₁` and `N₀ >= 16` such that for all `N >= N₀`,
    both the balanced Type II Band A sums (`X^(1/3 + τ) <= d <= X^(1/2 - τ)`, depths
    `1 <= r <= floor(2 / (3 * α)) + 2`) and the depth-2 complementary Type II Band B sum
    (`X^(1/2 + τ) < d < X^(2/3 - 2*τ)`) cancel to within `ε * N^2 / log N`. -/
def TypeIIBuchstabCancellationHyp : Prop :=
  ∀ {α τ : ℝ}, 0 < α → α ≤ 1 / 12000 → 0 < τ → τ ≤ 1 / 60 → 8 * τ ≤ α →
  ∀ {ε : ℝ}, 0 < ε → ∀ (Y₁ : ℕ), 24 ≤ Y₁ →
  ∃ Y : ℕ, Y₁ ≤ Y ∧
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
      let z₀ : ℕ := ⌊X_R ^ α⌋₊
      let z_top : ℕ := buchstabZTop N
      (∀ r ∈ Finset.Icc 1 (⌊2 / (3 * α)⌋₊ + 2),
        |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
          harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac| ≤
          ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) ∧
      |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
        harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac| ≤
        ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ)

/-- **Master Premise Bridge (`ideal_comparison_diff_of_typeII_buchstab`)**:
    Combines the recursive Harman-Buchstab tree decomposition (`buchstab_tree_typeI_and_thin_strip_reduction`),
    `CubicIdealComparisonBridgeMultiBrunCor`, and `CubicIdealComparisonBridgeTypeI.ideal_comparison_diff_of_prime_diff`
    with `TypeIIBuchstabCancellationHyp` to produce the **exact** premise `hdiff` required by
    `CubicFinalClosureBridge.final_closure_of_ideal_comparison_diff`. -/
theorem ideal_comparison_diff_of_typeII_buchstab
    (hTypeII : TypeIIBuchstabCancellationHyp) :
    ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |primePairCount N -
          idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)| ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
  apply ideal_comparison_diff_of_prime_diff
  intro δ hδ Y₀
  obtain ⟨α, τ₀, Y_sieve, hα0, hα_le, hτ₀0, hτ₀_60, h8τ₀, hYs24, htree_red⟩ :=
    buchstab_tree_typeI_and_thin_strip_reduction (ε_sieve := δ / 6) (by positivity)
  set R : ℕ := ⌊2 / (3 * α)⌋₊ + 2
  set ε_t2 : ℝ := (δ / 2) / ((R : ℝ) + 1)
  have hε_t2_pos : 0 < ε_t2 := by positivity
  set Y₁ : ℕ := max Y_sieve Y₀
  have hY₁_24 : 24 ≤ Y₁ := le_trans hYs24 (le_max_left _ _)
  obtain ⟨Y, hY_ge, N_t2, hNt2_16, hT2_bd⟩ :=
    hTypeII hα0 hα_le hτ₀0 hτ₀_60 h8τ₀ hε_t2_pos Y₁ hY₁_24
  have hY_sieve : Y_sieve ≤ Y := le_trans (le_max_left _ _) hY_ge
  have hY_Y₀ : Y₀ ≤ Y := le_trans (le_max_right _ _) hY_ge
  obtain ⟨N_sieve, hNs_16, hNs_bd⟩ := htree_red hτ₀0 le_rfl hY_sieve
  refine ⟨Y, hY_Y₀, max N_sieve N_t2, by omega, fun N hN => ?_⟩
  have h1 := hNs_bd N (le_trans (le_max_left _ _) hN)
  have ⟨hA, hB⟩ := hT2_bd N (le_trans (le_max_right _ _) hN)
  have hA_sum :
      ∑ r ∈ Finset.Icc 1 R,
        |∑ d ∈ buchstabTypeIIBandA ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ (buchstabZTop N) τ₀
            ((3 * N ^ 3 : ℕ) : ℝ) r,
          harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac| ≤
      (R : ℝ) * (ε_t2 * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) := by
    calc ∑ r ∈ Finset.Icc 1 R, _
        ≤ ∑ _r ∈ Finset.Icc 1 R, (ε_t2 * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) :=
          Finset.sum_le_sum hA
      _ = (R : ℝ) * (ε_t2 * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hN16 : 16 ≤ N := le_trans hNs_16 (le_trans (le_max_left _ _) hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hR1_ne : (R : ℝ) + 1 ≠ 0 := by positivity
  have hcomb_t2 : (R : ℝ) * (ε_t2 * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
      (ε_t2 * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) =
      (δ / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    dsimp only [ε_t2]
    field_simp [hR1_ne, hlogN_pos.ne']
  have hhalf : 3 * (δ / 6) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (δ / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
      δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
  linarith

/-- **Final Master Closure (`final_closure_of_typeII_buchstab`)**:
    Produces the exact frozen statement `HeathBrown2001FrozenStatement` (Part 1 + Part 2)
    directly from `TypeIIBuchstabCancellationHyp` via
    `CubicFinalClosureBridge.final_closure_of_ideal_comparison_diff`. -/
theorem final_closure_of_typeII_buchstab
    (hTypeII : TypeIIBuchstabCancellationHyp) :
    HeathBrown2001FrozenStatement :=
  final_closure_of_ideal_comparison_diff (ideal_comparison_diff_of_typeII_buchstab hTypeII)

/-- Top-slice sifting sum restricting `n = d * m` to `(V_lo, X]`, matching the short-interval
    constancy domain `v in [X / (log X)^4, X]` of `CubicRoughMainHConstancy`. -/
def harmanSiftSumTop (X : ℕ) (V_lo : ℝ) (w : ℕ → ℝ) (d z : ℕ) : ℝ :=
  ∑ m ∈ (harmanSiftSet (X / d) z).filter (fun m => V_lo < ((d * m : ℕ) : ℝ)), w (d * m)

/-- Cofactor balanced-regime lemma for Type II Band B (`r = 2`):
    for every `d in buchstabTypeIIBandB z₀ z_top τ X_R 2` and every cofactor `m` in the top slice
    `X_R / (log X_R)^4 < d * m <= 3 * N^3` (once `(log X_R)^4 <= X_R^τ`), the cofactor `m`
    automatically lies in the exact balanced Heath-Brown Type II regime
    `X_R^(1/3 + τ) <= (m : ℝ) <= X_R^(1/2 - τ)`! -/
theorem mem_typeII_regime_of_bandB_topSlice {N z₀ z_top d m : ℕ} {τ : ℝ}
    (hτ0 : 0 < τ) (hN1 : 1 ≤ N)
    (hlog_le : (Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ (4 : ℕ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ τ)
    (hd : d ∈ buchstabTypeIIBandB z₀ z_top τ ((3 * N ^ 3 : ℕ) : ℝ) 2)
    (hm : m ∈ (harmanSiftSet (3 * N ^ 3 / d) d.minFac).filter
      (fun m => ((3 * N ^ 3 : ℕ) : ℝ) / (Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ (4 : ℕ) <
        ((d * m : ℕ) : ℝ))) :
    ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + τ) ≤ (m : ℝ) ∧
    (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - τ) := by
  have _ := hτ0
  set X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
  have hX1 : 1 ≤ X_R := by
    dsimp only [X_R]
    exact_mod_cast (show 1 ≤ 3 * N ^ 3 by have := Nat.one_le_pow 3 N (by omega); omega)
  have hXpos : 0 < X_R := lt_of_lt_of_le zero_lt_one hX1
  have ⟨hd_lo, hd_hi⟩ := buchstabTypeIIBandB_two_lt_two_thirds hX1 hd
  have ⟨hm_sift, hm_top⟩ := Finset.mem_filter.mp hm
  have hm_le_div : m ≤ 3 * N ^ 3 / d := (mem_harmanSiftSet_iff.mp hm_sift).2.1
  have hd_pos_R : 0 < (d : ℝ) := lt_trans (Real.rpow_pos_of_pos hXpos _) hd_lo
  have hd_pos : 0 < d := by exact_mod_cast hd_pos_R
  have hdm_le : (d : ℝ) * (m : ℝ) ≤ X_R := by
    have hnat : d * m ≤ 3 * N ^ 3 := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hm_le_div
    dsimp only [X_R]; exact_mod_cast hnat
  have hdm_gt : X_R / (Real.log X_R) ^ (4 : ℕ) < (d : ℝ) * (m : ℝ) := by
    push_cast at hm_top; exact hm_top
  constructor
  · have hlog_pos : 0 < (Real.log X_R) ^ (4 : ℕ) := by
      have hX3 : (3 : ℝ) ≤ X_R := by
        dsimp only [X_R]
        exact_mod_cast (show 3 ≤ 3 * N ^ 3 by have := Nat.one_le_pow 3 N (by omega); omega)
      exact pow_pos (Real.log_pos (by linarith)) 4
    have hmul_lt : X_R ^ ((1 : ℝ) / 3 + τ) * (d : ℝ) < (d : ℝ) * (m : ℝ) := by
      calc X_R ^ ((1 : ℝ) / 3 + τ) * (d : ℝ)
          < X_R ^ ((1 : ℝ) / 3 + τ) * X_R ^ ((2 : ℝ) / 3 - 2 * τ) :=
            mul_lt_mul_of_pos_left hd_hi (Real.rpow_pos_of_pos hXpos _)
        _ = X_R ^ (1 - τ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
        _ = X_R / X_R ^ τ := by rw [Real.rpow_sub hXpos, Real.rpow_one]
        _ ≤ X_R / (Real.log X_R) ^ (4 : ℕ) :=
            div_le_div_of_nonneg_left hXpos.le hlog_pos hlog_le
        _ < (d : ℝ) * (m : ℝ) := hdm_gt
    nlinarith
  · have hmul_le : (d : ℝ) * (m : ℝ) ≤ (d : ℝ) * X_R ^ ((1 : ℝ) / 2 - τ) := by
      calc (d : ℝ) * (m : ℝ) ≤ X_R := hdm_le
        _ = X_R ^ ((1 : ℝ) / 2 + τ) * X_R ^ ((1 : ℝ) / 2 - τ) := by
            rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (d : ℝ) * X_R ^ ((1 : ℝ) / 2 - τ) :=
            mul_le_mul_of_nonneg_right hd_lo.le (Real.rpow_nonneg hXpos.le _)
    nlinarith

/-- Top-slice variant of `TypeIIBuchstabCancellationHyp`, restricting every Type II Band A and
    Band B sifting sum to `n = d * m > 3 * N^3 / (log (3 * N^3))^4`. -/
def TypeIITopSliceCancellationHyp : Prop :=
  ∀ {α τ : ℝ}, 0 < α → α ≤ 1 / 12000 → 0 < τ → τ ≤ 1 / 60 → 8 * τ ≤ α →
  ∀ {ε : ℝ}, 0 < ε → ∀ (Y₁ : ℕ), 24 ≤ Y₁ →
  ∃ Y : ℕ, Y₁ ≤ Y ∧
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let X : ℕ := 3 * N ^ 3
      let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
      let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
      let z₀ : ℕ := ⌊X_R ^ α⌋₊
      let z_top : ℕ := buchstabZTop N
      (∀ r ∈ Finset.Icc 1 (⌊2 / (3 * α)⌋₊ + 2),
        |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
          harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| ≤
          ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) ∧
      |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
        harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| ≤
        ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ)

/-- Unconditional reduction from `TypeIIBuchstabCancellationHyp` to `TypeIITopSliceCancellationHyp`:
    truncating `n = d * m <= X / (log X)^4` contributes `O_{α, Y}(N^2 / (log N)^(8/3)) = o(N^2 / log N)`. -/
theorem typeII_buchstab_of_topSlice (hTop : TypeIITopSliceCancellationHyp) :
    TypeIIBuchstabCancellationHyp := by
  intro α τ hα0 hα_le hτ0 hτ_60 h8τ ε hε Y₁ hY₁
  obtain ⟨Y, hYY₁, N₁, hN₁16, hTop_bd⟩ := hTop hα0 hα_le hτ0 hτ_60 h8τ (ε := ε / 2) (by positivity) Y₁ hY₁
  obtain ⟨C_web, hCweb_pos, hweb⟩ := weber_ideal_count
  -- Multiplicity of `d in primeProdSet r z₀ (z_top - 1)` dividing `n <= 3 * N^3 <= N^4` is `<= 2^(⌊2/α⌋₊)`.
  set M_mult : ℕ := 2 ^ (⌊2 / α⌋₊)
  set C_low : ℝ := (M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))
  obtain ⟨N₂, _, hN₂_bd⟩ := eventually_div_log_sq_le_div_log C_low (ε := ε / 2) (by positivity)
  set N₃ : ℕ := max (max N₁ N₂) (max (⌈Real.exp (4 / α)⌉₊ + 1) 16)
  refine ⟨Y, hYY₁, N₃, le_trans (le_max_right _ _) (le_max_right _ _), fun N hN => ?_⟩
  intro X_R z₀ z_top
  set X : ℕ := 3 * N ^ 3
  set V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
  have hN16 : 16 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_trans (by linarith [Real.exp_one_lt_d9])
      (show (16 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN16))
    rwa [Real.log_exp] at h
  have hX_R_pos : 0 < X_R := by dsimp only [X_R]; positivity
  have hlogX_ge : Real.log (N : ℝ) ≤ Real.log X_R := by
    refine Real.log_le_log hNpos ?_
    dsimp only [X_R]
    exact_mod_cast (show N ≤ 3 * N ^ 3 by
      have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N (by omega)
      have h2 : N ≤ N ^ 3 := by
        calc N = N * 1 := (Nat.mul_one N).symm
          _ ≤ N * N ^ 2 := Nat.mul_le_mul_left N h1
          _ = N ^ 3 := by ring
      omega)
  have hlogX_ge1 : 1 ≤ Real.log X_R := le_trans hlogN_ge1 hlogX_ge
  have hN_exp4 : Real.exp (4 / α) ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp (4 / α))
    have h2 : ⌈Real.exp (4 / α)⌉₊ ≤ N := le_trans (Nat.le_succ _)
      (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hN)
    exact le_trans h1 (by exact_mod_cast h2)
  have hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ) := by
    have hN_α_ge : Real.exp 4 ≤ (N : ℝ) ^ α := by
      calc Real.exp 4 = (Real.exp (4 / α)) ^ α := by
            rw [← Real.exp_mul]; congr 1; field_simp [hα0.ne']
        _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (Real.exp_pos _).le hN_exp4 hα0.le
    have hfl : X_R ^ α - 1 ≤ (z₀ : ℝ) := by linarith [Nat.lt_floor_add_one (X_R ^ α)]
    have hN3_le : (N : ℝ) ^ (3 * α) ≤ X_R ^ α := by
      have h1 : (N : ℝ) ^ (3 : ℝ) ≤ X_R := by
        dsimp only [X_R]
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast (show N ^ 3 ≤ 3 * N ^ 3 by omega)
      calc (N : ℝ) ^ (3 * α) = ((N : ℝ) ^ (3 : ℝ)) ^ α := by rw [← Real.rpow_mul hNpos.le]
        _ ≤ X_R ^ α := Real.rpow_le_rpow (by positivity) h1 hα0.le
    have hprod : (N : ℝ) ^ (2 * α) * (N : ℝ) ^ α = (N : ℝ) ^ (3 * α) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have he4_ge2 : (2 : ℝ) ≤ Real.exp 4 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact le_trans this (Real.exp_le_exp.mpr (by norm_num))
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * α) := Real.one_le_rpow hNge1 (by positivity)
    nlinarith
  -- Uniform low-slice bound for ANY `Dsub ⊆ primeProdSet r z₀ (z_top - 1)`!
  have hlow_bound : ∀ (r : ℕ) (Dsub : Finset ℕ),
      Dsub ⊆ primeProdSet r z₀ (z_top - 1) →
      |∑ d ∈ Dsub, (harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac -
        harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)| ≤
      (ε / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    intro r Dsub hDsub
    set M_v : ℕ := ⌊V_lo⌋₊
    have hV_nn : 0 ≤ V_lo := by dsimp only [V_lo]; positivity
    -- Bound fiber cardinality `# {d ∈ Dsub : d | n} <= M_mult` for every `n in [1, X]`.
    have hmult : ∀ n ∈ Finset.Icc 1 X, ((Dsub.filter (fun d => d ∣ n)).card : ℝ) ≤ (M_mult : ℝ) := by
      intro n hn
      have ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
      set Sn := n.primeFactors.filter (fun p => z₀ ≤ p)
      have hSn_card : Sn.card ≤ ⌊2 / α⌋₊ := by
        have hSn_pr : ∀ p ∈ Sn, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hprod_dvd : (∏ p ∈ Sn, p) ∣ n := by
          refine Finset.prod_primes_dvd n (fun p hp => (hSn_pr p hp).prime) fun p hp =>
            Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hz_pow : z₀ ^ Sn.card ≤ n := by
          calc z₀ ^ Sn.card = ∏ _p ∈ Sn, z₀ := (Finset.prod_const z₀).symm
            _ ≤ ∏ p ∈ Sn, p := Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp hp).2
            _ ≤ n := Nat.le_of_dvd hn1 hprod_dvd
        have hn_le_N4 : (n : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := by
          calc (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
            _ ≤ (N : ℝ) ^ (4 : ℝ) := by
                dsimp only [X]; push_cast
                rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
                nlinarith [pow_nonneg hNpos.le 3]
        have hrpow_le : (N : ℝ) ^ (2 * α * (Sn.card : ℝ)) ≤ (N : ℝ) ^ (4 : ℝ) := by
          calc (N : ℝ) ^ (2 * α * (Sn.card : ℝ))
              = ((N : ℝ) ^ (2 * α)) ^ Sn.card := by rw [Real.rpow_mul hNpos.le, Real.rpow_natCast]
            _ ≤ (z₀ : ℝ) ^ Sn.card := pow_le_pow_left₀ (by positivity) hz₀_lo Sn.card
            _ ≤ (n : ℝ) := by exact_mod_cast hz_pow
            _ ≤ (N : ℝ) ^ (4 : ℝ) := hn_le_N4
        have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
        have hexp_le : 2 * α * (Sn.card : ℝ) ≤ 4 :=
          (Real.rpow_le_rpow_left_iff hN_gt1).mp hrpow_le
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hα0]
        linarith
      have hinj_pf : ∀ d₁ ∈ Dsub.filter (fun d => d ∣ n), ∀ d₂ ∈ Dsub.filter (fun d => d ∣ n),
          d₁.primeFactors = d₂.primeFactors → d₁ = d₂ := by
        intro d₁ hd₁ d₂ hd₂ heq
        have hs₁ := (mem_primeProdSet_iff.mp (hDsub (Finset.mem_filter.mp hd₁).1)).2.2.1
        have hs₂ := (mem_primeProdSet_iff.mp (hDsub (Finset.mem_filter.mp hd₂).1)).2.2.1
        rw [← Nat.prod_primeFactors_of_squarefree hs₁,
          ← Nat.prod_primeFactors_of_squarefree hs₂, heq]
      have himg_sub : (Dsub.filter (fun d => d ∣ n)).image (fun d => d.primeFactors) ⊆ Sn.powerset := by
        intro T hT
        obtain ⟨d, hd_f, rfl⟩ := Finset.mem_image.mp hT
        have ⟨hdD, hdn⟩ := Finset.mem_filter.mp hd_f
        have ⟨_, _, _, _, hpf⟩ := mem_primeProdSet_iff.mp (hDsub hdD)
        refine Finset.mem_powerset.mpr fun p hp => Finset.mem_filter.mpr ⟨?_, (hpf p hp).1⟩
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdn, by omega⟩
      have hcard_nat : (Dsub.filter (fun d => d ∣ n)).card ≤ M_mult := by
        calc (Dsub.filter (fun d => d ∣ n)).card
            = ((Dsub.filter (fun d => d ∣ n)).image (fun d => d.primeFactors)).card :=
              (Finset.card_image_of_injOn hinj_pf).symm
          _ ≤ Sn.powerset.card := Finset.card_le_card himg_sub
          _ = 2 ^ Sn.card := Finset.card_powerset Sn
          _ ≤ 2 ^ (⌊2 / α⌋₊) := Nat.pow_le_pow_right (by norm_num) hSn_card
      exact_mod_cast hcard_nat
    -- Bound the sum of `|idealDiffWeight|` over the low slice by `(M_mult : ℝ) * ∑_{n=1}^{M_v} (a + b)`.
    have hsum_low :
        |∑ d ∈ Dsub, (harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac -
          harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)| ≤
        (M_mult : ℝ) * ∑ n ∈ Finset.Icc 1 M_v, (aIdealWeight N Y n + bIdealWeight N Y n) := by
      have hdiff_d : ∀ d ∈ Dsub,
          |harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac -
            harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| ≤
          ∑ n ∈ (Finset.Icc 1 M_v).filter (fun n => d ∣ n),
            (aIdealWeight N Y n + bIdealWeight N Y n) := by
        intro d hd
        have hd1 : 1 ≤ d := (mem_primeProdSet_iff.mp (hDsub hd)).1
        unfold harmanSiftSum harmanSiftSumTop
        rw [← Finset.sum_filter_add_sum_filter_not (harmanSiftSet (X / d) d.minFac)
          (fun m : ℕ => V_lo < ((d * m : ℕ) : ℝ))]
        rw [add_sub_cancel_left]
        set Low_m := (harmanSiftSet (X / d) d.minFac).filter
          (fun m : ℕ => ¬ V_lo < ((d * m : ℕ) : ℝ))
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have hpt_w : ∀ m ∈ Low_m, |idealDiffWeight N Y (d * m)| ≤
            aIdealWeight N Y (d * m) + bIdealWeight N Y (d * m) := by
          intro m _
          unfold idealDiffWeight
          have h := abs_sub (aIdealWeight N Y (d * m)) (bIdealWeight N Y (d * m))
          rwa [abs_of_nonneg (aIdealWeight_nonneg N Y (d * m)),
            abs_of_nonneg (bIdealWeight_nonneg N Y (d * m))] at h
        refine le_trans (Finset.sum_le_sum hpt_w) ?_
        have hinj_dm : ∀ m₁ ∈ Low_m, ∀ m₂ ∈ Low_m, d * m₁ = d * m₂ → m₁ = m₂ :=
          fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hd1 heq
        have himg_dm : Low_m.image (fun m => d * m) ⊆ (Finset.Icc 1 M_v).filter (fun n => d ∣ n) := by
          intro n hn
          obtain ⟨m, hmL, rfl⟩ := Finset.mem_image.mp hn
          have ⟨hmS, hnot_gt⟩ := Finset.mem_filter.mp hmL
          have hm1 : 1 ≤ m := (mem_harmanSiftSet_iff.mp hmS).1
          push Not at hnot_gt
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.mul_pos hd1 hm1, (Nat.le_floor_iff hV_nn).mpr hnot_gt⟩, dvd_mul_right d m⟩
        rw [← Finset.sum_image (f := fun n => aIdealWeight N Y n + bIdealWeight N Y n) hinj_dm]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg_dm fun n _ _ => add_nonneg
          (aIdealWeight_nonneg N Y n) (bIdealWeight_nonneg N Y n)
      have hMv_le_X : M_v ≤ X := by
        have hle : V_lo ≤ (X : ℝ) := div_le_self (Nat.cast_nonneg X) (one_le_pow₀ hlogX_ge1)
        exact_mod_cast le_trans (Nat.floor_le hV_nn) hle
      calc |∑ d ∈ Dsub, _|
          ≤ ∑ d ∈ Dsub, |harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac -
              harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Dsub, ∑ n ∈ (Finset.Icc 1 M_v).filter (fun n => d ∣ n),
              (aIdealWeight N Y n + bIdealWeight N Y n) := Finset.sum_le_sum hdiff_d
        _ = ∑ n ∈ Finset.Icc 1 M_v, ((Dsub.filter (fun d => d ∣ n)).card : ℝ) *
              (aIdealWeight N Y n + bIdealWeight N Y n) := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Icc 1 M_v, (M_mult : ℝ) * (aIdealWeight N Y n + bIdealWeight N Y n) :=
            Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
              (hmult n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
                le_trans (Finset.mem_Icc.mp hn).2 hMv_le_X⟩))
              (add_nonneg (aIdealWeight_nonneg N Y n) (bIdealWeight_nonneg N Y n))
        _ = (M_mult : ℝ) * ∑ n ∈ Finset.Icc 1 M_v, (aIdealWeight N Y n + bIdealWeight N Y n) :=
            (Finset.mul_sum _ _ _).symm
    -- Bound `∑_{n=1}^{M_v} a <= 4 * N^2 / (log N)^2` and `∑_{n=1}^{M_v} b <= idealMainTermConst Y * (gamma0 + C_web) * N^2 / (log N)^2`.
    have hMTC_nn : 0 ≤ idealMainTermConst Y := by
      have h1 := idealCompScale_mul_three_cube (show 1 ≤ 1 by omega) Y
      have h2 := idealCompScale_nonneg 1 Y
      norm_num at h1
      nlinarith
    have hab_Mv : ∑ n ∈ Finset.Icc 1 M_v, (aIdealWeight N Y n + bIdealWeight N Y n) ≤
        (4 + idealMainTermConst Y * (gamma0 + C_web)) *
          ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
      by_cases hMv1 : 1 ≤ M_v
      · rw [Finset.sum_add_distrib]
        have ha_bd : ∑ n ∈ Finset.Icc 1 M_v, aIdealWeight N Y n ≤
            4 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
          have hMv_R : (M_v : ℝ) ≤ V_lo := Nat.floor_le hV_nn
          have hlog3 : (Real.log (N : ℝ)) ^ (3 : ℕ) ≤ (Real.log X_R) ^ (4 : ℕ) := by
            calc (Real.log (N : ℝ)) ^ (3 : ℕ) ≤ (Real.log X_R) ^ (3 : ℕ) :=
                  pow_le_pow_left₀ hlogN_pos.le hlogX_ge 3
              _ ≤ (Real.log X_R) ^ (4 : ℕ) := pow_le_pow_right₀ hlogX_ge1 (by norm_num)
          have hV_le : V_lo ≤ (3 * (N : ℝ) ^ 3) / (Real.log (N : ℝ)) ^ (3 : ℕ) := by
            have hXR_eq : X_R = 3 * (N : ℝ) ^ 3 := by dsimp only [X_R]; push_cast; rfl
            calc V_lo = X_R / (Real.log X_R) ^ (4 : ℕ) := rfl
              _ ≤ X_R / (Real.log (N : ℝ)) ^ (3 : ℕ) :=
                  div_le_div_of_nonneg_left hX_R_pos.le (pow_pos hlogN_pos 3) hlog3
              _ = (3 * (N : ℝ) ^ 3) / (Real.log (N : ℝ)) ^ (3 : ℕ) := by rw [hXR_eq]
          calc ∑ n ∈ Finset.Icc 1 M_v, aIdealWeight N Y n
              ≤ (M_v : ℝ) ^ ((2 : ℝ) / 3) := sum_aIdealWeight_le_rpow_two_thirds N Y hMv1
            _ ≤ ((3 * (N : ℝ) ^ 3) / (Real.log (N : ℝ)) ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) (le_trans hMv_R hV_le) (by norm_num)
            _ = (3 : ℝ) ^ ((2 : ℝ) / 3) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
                rw [Real.div_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by norm_num) (pow_nonneg hNpos.le 3),
                  ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hNpos.le,
                  ← Real.rpow_natCast (Real.log (N : ℝ)) 3, ← Real.rpow_mul hlogN_pos.le]
                norm_num
                ring
            _ ≤ 4 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ ≤ 4 := by norm_num
        have hb_bd : ∑ n ∈ Finset.Icc 1 M_v, bIdealWeight N Y n ≤
            (idealMainTermConst Y * (gamma0 + C_web)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
          rw [sum_bIdealWeight_eq_card_filter]
          have hsub_fd : (siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
              (fun z => z.norm.natAbs ∈ Finset.Icc 1 M_v) ⊆ fundDomainFinset V_lo := by
            intro z hz
            have ⟨hs, hIcc⟩ := Finset.mem_filter.mp hz
            have hdom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hs).1).1
            have hpos := norm_pos_of_inFundDomain hdom
            have hnat : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg hpos.le
            have hle : (z.norm : ℝ) ≤ V_lo := by
              calc (z.norm : ℝ) = (z.norm.natAbs : ℝ) := by rw [← Int.cast_natCast, hnat]
                _ ≤ (M_v : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hIcc).2
                _ ≤ V_lo := Nat.floor_le hV_nn
            exact mem_fundDomainFinset.mpr ⟨hdom, hle⟩
          have hV1 : 1 ≤ V_lo := le_trans (by exact_mod_cast hMv1) (Nat.floor_le hV_nn)
          have hweb_V := (abs_sub_le_iff.mp (hweb V_lo hV1)).1
          have hV_rpow : V_lo ^ ((2 : ℝ) / 3) ≤ V_lo := by
            calc V_lo ^ ((2 : ℝ) / 3) ≤ V_lo ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
              _ = V_lo := Real.rpow_one V_lo
          have hic_le : (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
              (fun z => z.norm.natAbs ∈ Finset.Icc 1 M_v)).card : ℝ) ≤ (gamma0 + C_web) * V_lo := by
            have hc : (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
                (fun z => z.norm.natAbs ∈ Finset.Icc 1 M_v)).card : ℝ) ≤ (idealCount V_lo : ℝ) := by
              unfold idealCount; exact_mod_cast Finset.card_le_card hsub_fd
            nlinarith
          have hlog2 : (Real.log (N : ℝ)) ^ (2 : ℕ) ≤ (Real.log X_R) ^ (4 : ℕ) := by
            calc (Real.log (N : ℝ)) ^ (2 : ℕ) ≤ (Real.log X_R) ^ (2 : ℕ) :=
                  pow_le_pow_left₀ hlogN_pos.le hlogX_ge 2
              _ ≤ (Real.log X_R) ^ (4 : ℕ) := pow_le_pow_right₀ hlogX_ge1 (by norm_num)
          have hscale_V : idealCompScale N Y * V_lo ≤
              idealMainTermConst Y * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
            have hmul := idealCompScale_mul_three_cube (show 1 ≤ N by omega) Y
            have heq : idealCompScale N Y * X_R = idealMainTermConst Y * (N : ℝ) ^ 2 := by
              dsimp only [X_R]; push_cast; exact hmul
            calc idealCompScale N Y * V_lo
                = (idealCompScale N Y * X_R) / (Real.log X_R) ^ (4 : ℕ) := by
                  dsimp only [V_lo]; ring
              _ = (idealMainTermConst Y * (N : ℝ) ^ 2) / (Real.log X_R) ^ (4 : ℕ) := by rw [heq]
              _ ≤ (idealMainTermConst Y * (N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ (2 : ℕ) :=
                  div_le_div_of_nonneg_left
                    (mul_nonneg hMTC_nn (sq_nonneg _))
                    (pow_pos hlogN_pos 2) hlog2
              _ = idealMainTermConst Y * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by ring
          calc idealCompScale N Y * (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
                (fun z => z.norm.natAbs ∈ Finset.Icc 1 M_v)).card : ℝ)
              ≤ idealCompScale N Y * ((gamma0 + C_web) * V_lo) :=
                mul_le_mul_of_nonneg_left hic_le (idealCompScale_nonneg N Y)
            _ = (gamma0 + C_web) * (idealCompScale N Y * V_lo) := by ring
            _ ≤ (gamma0 + C_web) * (idealMainTermConst Y * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2)) :=
                mul_le_mul_of_nonneg_left hscale_V (add_pos gamma0_pos hCweb_pos).le
            _ = (idealMainTermConst Y * (gamma0 + C_web)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by ring
        linarith
      · have hemp : Finset.Icc 1 M_v = ∅ := by ext n; simp; omega
        rw [hemp, Finset.sum_empty]
        have := gamma0_pos
        positivity
    have hlow_N := hN₂_bd N (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
    have hmul_low : (M_mult : ℝ) * ∑ n ∈ Finset.Icc 1 M_v, (aIdealWeight N Y n + bIdealWeight N Y n) ≤
        C_low * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
      dsimp only [C_low]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hab_Mv (Nat.cast_nonneg M_mult)
    linarith
  have ⟨hTopA, hTopB⟩ := hTop_bd N (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  constructor
  · intro r hrIcc
    have hsubA : buchstabTypeIIBandA z₀ z_top τ X_R r ⊆ primeProdSet r z₀ (z_top - 1) :=
      fun d hd => (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    have hlowA := hlow_bound r (buchstabTypeIIBandA z₀ z_top τ X_R r) hsubA
    have htopA := hTopA r hrIcc
    have hsp : (∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
        harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac) =
        (∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
          (harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac -
            harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)) +
        (∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
          harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    have ht := abs_add_le
      (∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
        (harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac -
          harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac))
      (∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
        harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)
    calc |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
            harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac|
        ≤ |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
            (harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac -
              harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)| +
          |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
            harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| := by rw [hsp]; exact ht
      _ ≤ (ε / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
          (ε / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := add_le_add hlowA htopA
      _ = ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
  · have hsubB : buchstabTypeIIBandB z₀ z_top τ X_R 2 ⊆ primeProdSet 2 z₀ (z_top - 1) :=
      fun d hd => (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    have hlowB := hlow_bound 2 (buchstabTypeIIBandB z₀ z_top τ X_R 2) hsubB
    have hsp : (∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
        harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac) =
        (∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
          (harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac -
            harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)) +
        (∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
          harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    have ht := abs_add_le
      (∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
        (harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac -
          harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac))
      (∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
        harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)
    calc |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
            harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac|
        ≤ |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
            (harmanSiftSum (X / d) (fun m => idealDiffWeight N Y (d * m)) d.minFac -
              harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)| +
          |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
            harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| := by rw [hsp]; exact ht
      _ ≤ (ε / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
          (ε / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := add_le_add hlowB hTopB
      _ = ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring

/-- Premise bridge from `TypeIITopSliceCancellationHyp` to the exact hypothesis of
    `CubicFinalClosureBridge.final_closure_of_ideal_comparison_diff`. -/
theorem ideal_comparison_diff_of_typeII_topSlice
    (hTop : TypeIITopSliceCancellationHyp) :
    ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |primePairCount N -
          idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)| ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) :=
  ideal_comparison_diff_of_typeII_buchstab (typeII_buchstab_of_topSlice hTop)

/-- Final closure from `TypeIITopSliceCancellationHyp` directly to `HeathBrown2001FrozenStatement`. -/
theorem final_closure_of_typeII_topSlice
    (hTop : TypeIITopSliceCancellationHyp) :
    HeathBrown2001FrozenStatement :=
  final_closure_of_typeII_buchstab (typeII_buchstab_of_topSlice hTop)

end

end HeathBrown2001
