import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIBuchstabBridgeCore
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIBuchstabBridgeBandA
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIBuchstabBridgeBandB

/-!
# Buchstab-to-Dyadic Type II Bridge (`typeII_topSlice_of_dyadic`)

Proves `typeII_topSlice_of_dyadic : TypeIIDyadicConvDiffHyp → TypeIITopSliceCancellationHyp`,
assembling:
1. `bandA_one_topSlice_bound` (from `CubicTypeIIBuchstabBridgeBandB`),
2. `bandA_ge_two_topSlice_bound` (from `CubicTypeIIBuchstabBridgeBandA`),
3. `bandB_two_topSlice_bound` (proved here via role swap, edge `m`-strip excision,
   prime/semiprime cofactor splitting, power-interval decoupling, and exact `primeProdSet 2`
   inclusion-exclusion into `hDyadic`).
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

set_option maxHeartbeats 2000000 in
/-- **Band B Depth `r = 2` Cancellation**: swaps `(d, m)` to `(m, d)`, excises non-squarefree pairs,
    edge `m`-strips, `q₁`-collisions, cutpoint strips, and `p₂`-collisions, and evaluates both
    prime (`B1`) and semiprime (`B2`) cofactor cores via `hDyadic` (`r = 2`). -/
private theorem bandB_two_topSlice_bound
    (hDyadic : TypeIIDyadicConvDiffHyp)
    {α τ ε : ℝ} (hα0 : 0 < α) (hα_le : α ≤ 1 / 12000)
    (hτ0 : 0 < τ) (hτ_60 : τ ≤ 1 / 60) (h8τ : 8 * τ ≤ α) (hε : 0 < ε) :
    ∃ Y_min : ℕ, 24 ≤ Y_min ∧
      ∀ {Y : ℕ}, Y_min ≤ Y →
        ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          let X : ℕ := 3 * N ^ 3
          let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
          let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
          let z₀ : ℕ := ⌊X_R ^ α⌋₊
          let z_top : ℕ := buchstabZTop N
          |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2,
            harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| ≤
            ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
  obtain ⟨Y_dyad, C_Y, hYd24, hCY_pos, hDyad2⟩ := hDyadic (τ := τ) hτ0 (by linarith) (r := 2) (by norm_num)
  obtain ⟨C_strip, hCstrip_pos, hStrip⟩ := exists_multi_brun_thin_strip_upper_ab
  obtain ⟨C_sq, hCsq_pos, hSqB⟩ := card_fundDomainFinset_sq_prime_dvd_le
  obtain ⟨C_web, hCweb_pos, hWeb⟩ := weber_ideal_count
  set M_mult : ℕ := 2 ^ ⌊2 / α⌋₊
  set C_W : ℝ := Real.exp 48 * (2 / α) ^ (48 : ℕ)
  set C_P : ℝ := 48 * Real.log (2 / α) + 48
  set C_A0 : ℝ := 3 * C_W
  have hCW_pos : 0 < C_W := by positivity
  have hCP_pos : 0 < C_P := by have := Real.log_nonneg ((one_le_div hα0).mpr (by linarith : α ≤ 2)); dsimp only [C_P]; linarith
  have hCA0_pos : 0 < C_A0 := by positivity
  set C_coll : ℝ := (1 + (M_mult : ℝ)) * (2 * C_strip / α) * C_P * (48 * 24)
  have hCcoll_pos : 0 < C_coll := by positivity
  set δ : ℝ := min (min (τ / 8) (α / 64)) ((ε / 8) / C_coll)
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_τ8 : δ ≤ τ / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_α64 : δ ≤ α / 64 := le_trans (min_le_left _ _) (min_le_right _ _)
  set J_B : ℕ := ⌈((1 : ℝ) / 4 - τ / 2 - ((1 : ℝ) / 6 + 2 * τ)) / δ⌉₊ + 1
  have hJB1 : 1 ≤ J_B := by omega
  have hJB_pos : (0 : ℝ) < (J_B : ℝ) := by exact_mod_cast hJB1
  set C_Y_tot : ℝ := 8 * C_Y * (1 + 2 * (J_B : ℝ) * C_A0)
  have hCYtot_pos : 0 < C_Y_tot := by positivity
  set Y_min : ℕ := max Y_dyad (⌈C_Y_tot / (ε / 8)⌉₊ + 1)
  refine ⟨Y_min, le_trans hYd24 (le_max_left _ _), fun {Y} hY_ge => ?_⟩
  have hYd_le : Y_dyad ≤ Y := le_trans (le_max_left _ _) hY_ge
  have hY24 : 24 ≤ Y := le_trans hYd24 hYd_le
  obtain ⟨C_N, N_dyad, hCN_pos, _, hDyad_N⟩ := hDyad2 hYd_le
  obtain ⟨C_rem, θ, N_st, hCrem_pos, hθ_pos, _, hSt_N⟩ := hStrip hY24 hα0 hα_le
  obtain ⟨N_geom, _, hGeom⟩ := exists_bridge_geom hα0 hα_le hτ0 hτ_60 hδ0 (by linarith) hY24
  set C_edge : ℝ := 2 * ((2 * C_strip / α) * C_W * (24 * 12 / α))
  set C_cn : ℝ := 8 * C_N * (2 + 2 * (J_B : ℝ) * (C_A0 + 1))
  set C_cut : ℝ := (2 * C_strip / α) * (2 * (J_B : ℝ) * C_W * (24 * (Real.log 2 + 1) / α)) +
    (1 + (M_mult : ℝ)) * (2 * C_strip / α) * C_P * (24 / α)
  set C_nsq1 : ℝ := (2 + 2 * (J_B : ℝ)) * ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq)))
  set C_nsq2 : ℝ := (2 + 2 * (J_B : ℝ)) * ((M_mult : ℝ) * 150)
  set C_low : ℝ := (1 + 2 * (J_B : ℝ)) * ((M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web)))
  obtain ⟨N_ll, _, hNll⟩ := bridge_eventually_log_add_one_sq_div_log_sq_le (C_edge + C_cn) (ε := ε / 4) (by positivity)
  obtain ⟨N_log2, _, hNlog2⟩ := bridge_eventually_div_log_rpow_le C_cut (p := 2) (ε := ε / 8) (by norm_num) (by positivity)
  obtain ⟨N_rem, _, hNrem⟩ := bridge_eventually_rpow_le_div_log ((4 + (M_mult : ℝ)) * C_rem) (η := θ) (ε := ε / 8) hθ_pos (by positivity)
  obtain ⟨N_nsq1, _, hNnsq1⟩ := bridge_eventually_rpow_le_div_log C_nsq1 (η := 2 * α) (ε := ε / 12) (by positivity) (by positivity)
  obtain ⟨N_nsq2, _, hNnsq2⟩ := bridge_eventually_rpow_le_div_log C_nsq2 (η := (1 : ℝ) / 2) (ε := ε / 12) (by norm_num) (by positivity)
  obtain ⟨N_low, _, hNlow⟩ := bridge_eventually_div_log_rpow_le C_low (p := (8 : ℝ) / 3) (ε := ε / 12) (by norm_num) (by positivity)
  set N₀ : ℕ := max (max (max N_dyad N_st) (max N_geom N_ll)) (max (max N_log2 N_rem) (max (max N_nsq1 N_nsq2) (max N_low 16)))
  refine ⟨N₀, le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))), fun N hN => ?_⟩
  intro X X_R V_lo z₀ z_top
  have hN_L := le_trans (le_max_left _ _) hN
  have hN_R := le_trans (le_max_right _ _) hN
  have hG := hGeom N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_L))
  have hst := hSt_N N (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN_L))
  have hN_dy : N_dyad ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN_L)
  have hN16 : 16 ≤ N := hG.hN16
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hXpos : 0 < X_R := by linarith [hG.hX1]
  have hz2 : 2 ≤ z₀ := by have := hG.hYz₀; dsimp only [z₀, X_R]; omega
  set a_B : ℕ := ⌊X_R ^ ((1 : ℝ) / 6 + 2 * τ)⌋₊ + 1
  set c_B : ℕ := ⌈X_R ^ ((1 : ℝ) / 3 - τ)⌉₊ - 1
  have hz₀_lt_aB : z₀ < a_B := Nat.lt_succ_of_le (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)))
  have ha_ge : X_R ^ (2 * τ) ≤ (a_B : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hG.hX1 (show 2 * τ ≤ (1 : ℝ) / 6 + 2 * τ by linarith)
    have h2 : X_R ^ ((1 : ℝ) / 6 + 2 * τ) < (a_B : ℝ) := by dsimp only [a_B]; push_cast; exact Nat.lt_floor_add_one _
    linarith
  have hc_le_X : (c_B : ℝ) ≤ X_R := by
    have hc1 : 1 ≤ ⌈X_R ^ ((1 : ℝ) / 3 - τ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      have h1 := Real.one_le_rpow hG.hX1 (show (0 : ℝ) ≤ (1 : ℝ) / 3 - τ by linarith)
      have h2 := Nat.le_ceil (X_R ^ ((1 : ℝ) / 3 - τ)); intro h0; rw [h0] at h2; norm_num at h2; linarith)
    have hlt : (c_B : ℝ) < X_R ^ ((1 : ℝ) / 3 - τ) := Nat.lt_ceil.mp (by dsimp only [c_B]; omega)
    exact le_trans hlt.le (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (Real.rpow_one X_R).le)
  set A_B : ℝ := X_R ^ ((1 : ℝ) / 3 + τ)
  set B_B : ℝ := X_R ^ ((1 : ℝ) / 2 - τ) / (2 * (Real.log X_R) ^ (4 : ℕ))
  have hlogX_ge1 : 1 ≤ Real.log X_R := by
    have := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ 1 by linarith)) (Real.rpow_one X_R).le
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [hG.hXτ2_ge8, Real.exp_one_lt_d9] : Real.exp 1 ≤ X_R)
    rwa [Real.log_exp] at h
  have hA1 : 1 ≤ A_B := Real.one_le_rpow hG.hX1 (by positivity)
  have hApos : 0 < A_B := by linarith
  have hAB : A_B ≤ B_B := by
    dsimp only [A_B, B_B]; rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos (by linarith) 4))]
    have h1 := mul_le_mul_of_nonneg_left (show 2 * (Real.log X_R) ^ (4 : ℕ) ≤ X_R ^ (τ / 2) by linarith [hG.hlog4_le, pow_nonneg (by linarith : 0 ≤ Real.log X_R) 4]) hApos.le
    have h2 : X_R ^ ((1 : ℝ) / 3 + τ) * X_R ^ (τ / 2) ≤ X_R ^ ((1 : ℝ) / 2 - τ) := by rw [← Real.rpow_add hXpos]; exact Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)
    linarith
  have hBB_leB : B_B ≤ X_R ^ ((1 : ℝ) / 2 - τ) := div_le_self (by positivity) (by nlinarith [one_le_pow₀ hlogX_ge1 (n := 4)])
  have hBB_leX : B_B ≤ X_R := le_trans hBB_leB (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (Real.rpow_one X_R).le)
  set T_B : ℕ := ⌊Real.log (B_B / A_B) / Real.log 2⌋₊
  have ⟨hAT_le, hB_lt, hT_slices⟩ := dyadic_slice_count_props hApos hAB
  have hT_le_L : (T_B : ℝ) ≤ 8 * Real.log (N : ℝ) := dyadic_slice_count_le_log hN16 hA1 hAB hBB_leX
  set BB2 := buchstabTypeIIBandB z₀ z_top τ X_R 2
  set M_top_d : ℕ → Finset ℕ := fun d => (harmanSiftSet (X / d) d.minFac).filter (fun m => V_lo < ((d * m : ℕ) : ℝ))
  -- 1. Excise non-squarefree `d * m` on `BB2`.
  have hsplit_nsq : ∑ d ∈ BB2, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac =
      (∑ d ∈ BB2, ∑ m ∈ (M_top_d d).filter (fun m => Squarefree (d * m)), idealDiffWeight N Y (d * m)) +
      (∑ d ∈ BB2, ∑ m ∈ (M_top_d d).filter (fun m => ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by unfold harmanSiftSumTop; exact (Finset.sum_filter_add_sum_filter_not (M_top_d d) (fun m => Squarefree (d * m)) _).symm
  have hnsq_BB2_bd : |∑ d ∈ BB2, ∑ m ∈ (M_top_d d).filter (fun m => ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)| ≤
      ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) +
      ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by
    have hsubX : BB2 ⊆ primeProdSet 2 z₀ X := fun d hd => by
      have ⟨hd1, hdle, hsq, hcard, hpf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
      have hzt_X : z_top - 1 ≤ X := by rw [show z_top - 1 = Nat.sqrt (3 * N ^ 3) by dsimp only [z_top]; unfold buchstabZTop; omega]; exact Nat.sqrt_le_self _
      exact mem_primeProdSet_iff.mpr ⟨hd1, le_trans hdle (Nat.pow_le_pow_left hzt_X 2), hsq, hcard, fun p hp => ⟨(hpf p hp).1, le_trans (hpf p hp).2 hzt_X⟩⟩
    exact abs_sum_nonSquarefree_of_subset_primeProdSet hα0 hN16 hCsq_pos hSqB hG.hz₀_lo (by have := hG.hYz₀; omega) hG.hz₀m1_lo hsubX fun d hd m hm => by
      have ⟨hm_top, hnsq⟩ := Finset.mem_filter.mp hm
      have ⟨hm1, hm_div, hm_rough⟩ := mem_harmanSiftSet_iff.mp (Finset.mem_filter.mp hm_top).1
      have hdP := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
      have ⟨hd1, _, _, _, hd_pf⟩ := mem_primeProdSet_iff.mp hdP
      have hdmf_ge := (minFac_mem_of_mem_primeProdSet (by norm_num) hdP).2.2.1
      refine ⟨hm1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hm_div,
        (not_squarefree_iff_exists_sq_prime_gt (Nat.mul_pos hd1 hm1) hz2 fun q hq hqdm => ?_).mp hnsq⟩
      rcases hq.dvd_mul.mp hqdm with hqd | hqm
      · exact (hd_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)).1
      · by_contra hlt; push Not at hlt; exact hm_rough q hq (lt_of_lt_of_le hlt hdmf_ge) hqm
  -- 2. Swap to `M1` (primes) + `M2` (semiprimes) and split each into core `(A_B, A_B * 2^T_B]` + edge.
  set M1 := (primeProdSet 1 a_B (z_top - 1)).filter (fun m : ℕ => A_B ≤ (m : ℝ) ∧ (m : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 - τ))
  set M2 := (primeProdSet 2 a_B (z_top - 1)).filter (fun m : ℕ => A_B ≤ (m : ℝ) ∧ (m : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 - τ))
  let F_B : ℕ → ℝ := fun m => ∑ d ∈ BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac), idealDiffWeight N Y (d * m)
  have hswap := bandB_swap_eq hα_le hτ0 hτ_60 hG
  set M1_core := M1.filter (fun m : ℕ => A_B < (m : ℝ) ∧ (m : ℝ) ≤ A_B * (2 : ℝ) ^ T_B)
  set M1_edge := M1.filter (fun m : ℕ => ¬ (A_B < (m : ℝ) ∧ (m : ℝ) ≤ A_B * (2 : ℝ) ^ T_B))
  set M2_core := M2.filter (fun m : ℕ => A_B < (m : ℝ) ∧ (m : ℝ) ≤ A_B * (2 : ℝ) ^ T_B)
  set M2_edge := M2.filter (fun m : ℕ => ¬ (A_B < (m : ℝ) ∧ (m : ℝ) ≤ A_B * (2 : ℝ) ^ T_B))
  have hedge1_bd := bandB_edge_strip_le (s := 1) le_rfl hα0 hα_le hτ0 hτ_60 hCstrip_pos hG hst
  have hedge2_bd := bandB_edge_strip_le (s := 2) (by norm_num) hα0 hα_le hτ0 hτ_60 hCstrip_pos hG hst
  have hMsubX : ∀ {s : ℕ} {S : Finset ℕ}, S ⊆ primeProdSet s a_B (z_top - 1) → S ⊆ primeProdSet s z₀ X := fun hS m hm => by
    have ⟨hm1, hmle, hsq, hcard, hpf⟩ := mem_primeProdSet_iff.mp (hS hm)
    have hzt_X : z_top - 1 ≤ X := by rw [show z_top - 1 = Nat.sqrt (3 * N ^ 3) by dsimp only [z_top]; unfold buchstabZTop; omega]; exact Nat.sqrt_le_self _
    exact mem_primeProdSet_iff.mpr ⟨hm1, le_trans hmle (Nat.pow_le_pow_left hzt_X _), hsq, hcard, fun p hp => ⟨le_trans hz₀_lt_aB.le (hpf p hp).1, le_trans (hpf p hp).2 hzt_X⟩⟩
  -- 3. Bound `M1_core` via `bandB_B1_slice_eq` + `hDyad_N`.
  have hM1_core_eq : M1_core = (primeProdSet 1 a_B (z_top - 1)).filter (fun m : ℕ => A_B < (m : ℝ) ∧ (m : ℝ) ≤ A_B * (2 : ℝ) ^ T_B) := by
    ext m; simp only [M1_core, M1, Finset.mem_filter]
    exact ⟨fun ⟨⟨hP, _, _⟩, h1, h2⟩ => ⟨hP, h1, h2⟩, fun ⟨hP, h1, h2⟩ => ⟨⟨hP, h1.le, le_trans h2 (le_trans hAT_le hBB_leB)⟩, h1, h2⟩⟩
  have hB1_core_bd : |∑ m ∈ M1_core, F_B m| ≤
      (8 * C_Y / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
      (16 * C_N) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
      ((M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) +
      ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) +
      ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by
    set D_set := primeProdSet 2 a_B c_B
    let dyad1 : ℕ → ℝ := fun t => ∑ d ∈ D_set, ∑ m ∈ (harmanSiftSet (X / d) (zStar (A_B * (2 : ℝ) ^ t))).filter
      (fun m : ℕ => A_B * (2 : ℝ) ^ t < (m : ℝ) ∧ (m : ℝ) ≤ 2 * (A_B * (2 : ℝ) ^ t)),
      idealDiffWeight N Y (d * m) * (if ∃ u ∈ ({1} : Finset ℕ), ∃ p : ℕ, p.Prime ∧ m = u * p then (1 : ℝ) else 0)
    have hrew1 : ∑ m ∈ M1_core, F_B m = (∑ t ∈ Finset.range T_B, dyad1 t) -
        (∑ m ∈ M1_core, ∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)) -
        (∑ m ∈ M1_core, ∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)) := by
      rw [hM1_core_eq, sum_dyadic_partition (S := primeProdSet 1 a_B (z_top - 1)) hApos T_B F_B]
      rw [Finset.sum_congr rfl fun t ht => by
        have ⟨hlo, hhi⟩ := hT_slices t (Finset.mem_range.mp ht); exact bandB_B1_slice_eq hα_le hτ0 hτ_60 hG hlo hhi,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [← sum_dyadic_partition (S := primeProdSet 1 a_B (z_top - 1)) hApos T_B,
        ← sum_dyadic_partition (S := primeProdSet 1 a_B (z_top - 1)) hApos T_B]
    have hdy1 : |∑ t ∈ Finset.range T_B, dyad1 t| ≤
        (8 * C_Y / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
        (16 * C_N) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
      have hper : ∀ t ∈ Finset.range T_B, |dyad1 t| ≤
          C_Y * (1 / (Y : ℝ)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
          2 * C_N * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) := by
        intro t ht; set D := A_B * (2 : ℝ) ^ t
        have ⟨hD_lo, h2D_hi⟩ := hT_slices t (Finset.mem_range.mp ht)
        have hD_hi : D ≤ X_R ^ ((1 : ℝ) / 2 - τ) := by linarith [show 0 < D by positivity]
        have hS1 : ∀ u ∈ ({1} : Finset ℕ), 1 ≤ u ∧ (u : ℝ) ≤ D / D ^ (2 * τ) ∧
            (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ u) ∧ (∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ)) := by
          intro u hu; rw [Finset.mem_singleton] at hu; subst hu
          refine ⟨le_rfl, ?_, fun q hq _ hqd => hq.not_dvd_one hqd, fun q hq hqd => absurd hqd hq.not_dvd_one⟩
          rw [Nat.cast_one, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [le_trans hA1 hD_lo]) _), one_mul]
          exact le_trans (Real.rpow_le_rpow_of_exponent_le (le_trans hA1 hD_lo) (by linarith)) (Real.rpow_one D).le
        have hdy := hDyad_N N hN_dy hD_lo hD_hi ha_ge hc_le_X (by norm_num) {1} hS1
        set S_A0 : ℝ := ∑ α₀ ∈ (fundDomainFinset (D / D ^ (2 * τ))).filter (fun α₀ => α₀.norm.natAbs ∈ ({1} : Finset ℕ)), (1 : ℝ) / (α₀.norm.natAbs : ℝ)
        have hSA0 := S_A0_singleton_one_le_one (D / D ^ (2 * τ))
        have h1 : C_Y * (1 / (Y : ℝ)) * S_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) ≤ C_Y * (1 / (Y : ℝ)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSA0 (show 0 ≤ C_Y * (1 / (Y : ℝ)) by positivity)) (show 0 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 by positivity); linarith
        have h2 : C_N * (S_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) ≤ 2 * C_N * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show S_A0 + 1 ≤ 2 by linarith) hCN_pos.le) (show 0 ≤ (N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3 by positivity); linarith
        exact le_trans hdy (add_le_add h1 h2)
      have hs := le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum hper) (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
      have hm := mul_le_mul_of_nonneg_right hT_le_L (show 0 ≤ C_Y * (1 / (Y : ℝ)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) + 2 * C_N * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) by positivity)
      have heq : (8 * Real.log (N : ℝ)) * (C_Y * (1 / (Y : ℝ)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
            2 * C_N * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3)) =
          (8 * C_Y / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) + (16 * C_N) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
        field_simp [hL_pos.ne']; ring
      linarith
    have hM1_sub : M1_core ⊆ primeProdSet 1 z₀ X := hMsubX fun m hm => (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hlow1 : |∑ m ∈ M1_core, ∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)| ≤
        ((M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
      have hsw : ∑ m ∈ M1_core, ∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m) =
          ∑ m ∈ M1_core, ∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (m * d) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm]
      rw [hsw]
      exact abs_sum_lowSlice_of_subset_primeProdSet hα0 hN16 hCweb_pos hWeb hG.hz₀_lo hM1_sub fun m _ d hd =>
        ⟨(mem_primeProdSet_iff.mp (Finset.mem_filter.mp hd).1).1, by rw [mul_comm]; exact not_lt.mp (Finset.mem_filter.mp hd).2.2⟩
    have hnsq1 : |∑ m ∈ M1_core, ∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)| ≤
        ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) + ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by
      have hsw : ∑ m ∈ M1_core, ∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m) =
          ∑ m ∈ M1_core, ∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (m * d) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm]
      rw [hsw]
      exact abs_sum_nonSquarefree_of_subset_primeProdSet hα0 hN16 hCsq_pos hSqB hG.hz₀_lo (by have := hG.hYz₀; omega) hG.hz₀m1_lo hM1_sub fun m hm d hd => by
        have ⟨hdP, hdm, _, hnsq⟩ := Finset.mem_filter.mp hd
        have ⟨hd1, _, _, _, hd_pf⟩ := mem_primeProdSet_iff.mp hdP; have ⟨hm1, _, _, _, hm_pf⟩ := mem_primeProdSet_iff.mp (hM1_sub hm)
        refine ⟨hd1, by rwa [mul_comm], (not_squarefree_iff_exists_sq_prime_gt (Nat.mul_pos hm1 hd1) hz2 fun q hq hqmd => ?_).mp (by rwa [mul_comm])⟩
        rcases hq.dvd_mul.mp hqmd with hqm | hqd
        · exact (hm_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)).1
        · exact le_trans hz₀_lt_aB.le (hd_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)).1
    have habs3 : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c => by linarith [abs_sub (a - b) c, abs_sub a b]
    rw [hrew1]
    have htri := le_trans (habs3 _ _ _) (add_le_add (add_le_add hdy1 hlow1) hnsq1)
    linarith only [htri]
  -- 4. Power-interval grid `Q` for `q₂ = m.minFac` on `M2_core` (`m = q₁ * q₂`).
  set Q : ℕ → ℝ := gridB X_R a_B τ δ
  set γ_B : ℝ := 24 * δ
  have hγB0 : 0 < γ_B := by positivity
  have hQ0_eq : Q 0 = (a_B : ℝ) - 1 / 2 := by dsimp only [Q, gridB]; simp only [↓reduceIte]
  have hQ_succ : ∀ j : ℕ, Q (j + 1) = X_R ^ ((1 : ℝ) / 6 + 2 * τ + ((j + 1 : ℕ) : ℝ) * δ) := fun j => by
    dsimp only [Q, gridB]; simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hQ_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → Q j₁ ≤ Q j₂ := by
    intro j₁ j₂ hle; dsimp only [Q, gridB]; split_ifs with h1 h2
    · exact le_rfl
    · have ha_le : (a_B : ℝ) - 1 / 2 ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ) + 1 / 2 := by
        dsimp only [a_B]; push_cast; linarith [Nat.floor_le (show 0 ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ) by positivity)]
      have hprod : X_R ^ ((1 : ℝ) / 6 + 2 * τ) * X_R ^ δ ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ + (j₂ : ℝ) * δ) := by
        rw [← Real.rpow_add hXpos]; exact Real.rpow_le_rpow_of_exponent_le hG.hX1 (by
          have : (1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast (show 1 ≤ j₂ by omega)
          nlinarith [hδ0])
      have hge1 : 1 ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ) := Real.one_le_rpow hG.hX1 (by positivity)
      have hm := mul_le_mul_of_nonneg_left hG.hXδ_ge8 (by positivity : 0 ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ))
      linarith
    · omega
    · exact Real.rpow_le_rpow_of_exponent_le hG.hX1 (by gcongr)
  have hQ0_ge : (N : ℝ) ^ (2 * α) ≤ Q 0 := by
    rw [hQ0_eq]
    have : (z₀ : ℝ) ≤ (a_B : ℝ) := by exact_mod_cast hz₀_lt_aB.le
    linarith [hG.hz₀_sub_half]
  have hXτ_le_Q0 : X_R ^ τ ≤ Q 0 := by
    rw [hQ0_eq]
    have hfl : X_R ^ ((1 : ℝ) / 6 + 2 * τ) < (a_B : ℝ) := by dsimp only [a_B]; push_cast; exact Nat.lt_floor_add_one _
    have hprod : X_R ^ τ * X_R ^ (τ / 2) ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ) := by
      rw [← Real.rpow_add hXpos]; exact Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)
    have hge1 := Real.one_le_rpow hG.hX1 hτ0.le
    have hm := mul_le_mul_of_nonneg_left hG.hXτ2_ge8 (Real.rpow_nonneg hXpos.le τ)
    linarith
  have hQ_lo : ∀ j < J_B, (N : ℝ) ^ (2 * α) ≤ Q j := fun j _ => le_trans hQ0_ge (hQ_mono 0 j (Nat.zero_le j))
  have hQ_step : ∀ j < J_B, Q (j + 1) ≤ (Q j) ^ (1 + γ_B) := by
    intro j _; by_cases hj0 : j = 0
    · subst hj0
      have h1 : X_R ^ ((1 : ℝ) / 6 + 2 * τ - δ) ≤ Q 0 := by
        rw [hQ0_eq]
        have hfl : X_R ^ ((1 : ℝ) / 6 + 2 * τ) < (a_B : ℝ) := by dsimp only [a_B]; push_cast; exact Nat.lt_floor_add_one _
        have hprod : X_R ^ ((1 : ℝ) / 6 + 2 * τ - δ) * X_R ^ δ = X_R ^ ((1 : ℝ) / 6 + 2 * τ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
        have hge1 : 1 ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ - δ) := Real.one_le_rpow hG.hX1 (by linarith)
        have hm := mul_le_mul_of_nonneg_left hG.hXδ_ge8 (by positivity : 0 ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ - δ))
        linarith
      have hexp : (1 : ℝ) / 6 + 2 * τ + ((0 + 1 : ℕ) : ℝ) * δ ≤ ((1 : ℝ) / 6 + 2 * τ - δ) * (1 + γ_B) := by
        dsimp only [γ_B]; push_cast
        have hdiff : ((1 : ℝ) / 6 + 2 * τ - δ) * (1 + 24 * δ) - ((1 : ℝ) / 6 + 2 * τ + 1 * δ) = δ * (2 + 48 * τ - 24 * δ) := by ring
        linarith [mul_nonneg hδ0.le (show 0 ≤ 2 + 48 * τ - 24 * δ by linarith)]
      calc Q 1 = X_R ^ ((1 : ℝ) / 6 + 2 * τ + ((0 + 1 : ℕ) : ℝ) * δ) := hQ_succ 0
        _ ≤ X_R ^ (((1 : ℝ) / 6 + 2 * τ - δ) * (1 + γ_B)) := Real.rpow_le_rpow_of_exponent_le hG.hX1 hexp
        _ = (X_R ^ ((1 : ℝ) / 6 + 2 * τ - δ)) ^ (1 + γ_B) := Real.rpow_mul hXpos.le _ _
        _ ≤ (Q 0) ^ (1 + γ_B) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    · have hexp : (1 : ℝ) / 6 + 2 * τ + ((j + 1 : ℕ) : ℝ) * δ ≤ ((1 : ℝ) / 6 + 2 * τ + (j : ℝ) * δ) * (1 + γ_B) := by
        dsimp only [γ_B]; push_cast
        have hdiff : ((1 : ℝ) / 6 + 2 * τ + (j : ℝ) * δ) * (1 + 24 * δ) - ((1 : ℝ) / 6 + 2 * τ + ((j : ℝ) + 1) * δ) =
            δ * (3 + 48 * τ + 24 * (j : ℝ) * δ) := by ring
        linarith [mul_nonneg hδ0.le (show 0 ≤ 3 + 48 * τ + 24 * (j : ℝ) * δ by positivity)]
      calc Q (j + 1) = X_R ^ ((1 : ℝ) / 6 + 2 * τ + ((j + 1 : ℕ) : ℝ) * δ) := hQ_succ j
        _ ≤ X_R ^ (((1 : ℝ) / 6 + 2 * τ + (j : ℝ) * δ) * (1 + γ_B)) := Real.rpow_le_rpow_of_exponent_le hG.hX1 hexp
        _ = (Q j) ^ (1 + γ_B) := by dsimp only [Q, gridB]; simp only [hj0, ↓reduceIte]; exact Real.rpow_mul hXpos.le _ _
  have hQ_lt : ∀ j < J_B, Q j < Q (j + 1) := by
    intro j _; by_cases hj0 : j = 0
    · subst hj0; rw [hQ0_eq, hQ_succ 0]
      have ha_le : (a_B : ℝ) - 1 / 2 ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ) + 1 / 2 := by
        dsimp only [a_B]; push_cast; linarith [Nat.floor_le (show 0 ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ) by positivity)]
      have hprod : X_R ^ ((1 : ℝ) / 6 + 2 * τ) * X_R ^ δ = X_R ^ ((1 : ℝ) / 6 + 2 * τ + ((0 + 1 : ℕ) : ℝ) * δ) := by
        rw [← Real.rpow_add hXpos]; congr 1; push_cast; ring
      have hge1 : 1 ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ) := Real.one_le_rpow hG.hX1 (by positivity)
      have hm := mul_le_mul_of_nonneg_left hG.hXδ_ge8 (by positivity : 0 ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ))
      linarith
    · rw [hQ_succ j]; dsimp only [Q, gridB]; simp only [hj0, ↓reduceIte]
      have hprod : X_R ^ ((1 : ℝ) / 6 + 2 * τ + (j : ℝ) * δ) * X_R ^ δ = X_R ^ ((1 : ℝ) / 6 + 2 * τ + ((j + 1 : ℕ) : ℝ) * δ) := by
        rw [← Real.rpow_add hXpos]; congr 1; push_cast; ring
      have hpos : 0 < X_R ^ ((1 : ℝ) / 6 + 2 * τ + (j : ℝ) * δ) := Real.rpow_pos_of_pos hXpos _
      have hm := mul_le_mul_of_nonneg_left hG.hXδ_ge8 hpos.le
      linarith
  have hQJB_ge : X_R ^ ((1 : ℝ) / 4 - τ / 2) ≤ Q J_B := by
    dsimp only [Q, gridB]; simp only [show J_B ≠ 0 by omega, ↓reduceIte]
    refine Real.rpow_le_rpow_of_exponent_le hG.hX1 ?_
    have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (((1 : ℝ) / 4 - τ / 2 - ((1 : ℝ) / 6 + 2 * τ)) / δ)) hδ0.le
    rw [div_mul_cancel₀ _ hδ0.ne'] at hmul; dsimp only [J_B]; push_cast; linarith
  have hQJB_le : Q J_B ≤ X_R ^ ((1 : ℝ) / 4 - τ / 4) := by
    dsimp only [Q, gridB]; simp only [show J_B ≠ 0 by omega, ↓reduceIte]
    refine Real.rpow_le_rpow_of_exponent_le hG.hX1 ?_
    have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (by linarith) hδ0.le : 0 ≤ ((1 : ℝ) / 4 - τ / 2 - ((1 : ℝ) / 6 + 2 * τ)) / δ)) hδ0
    rw [add_mul, div_mul_cancel₀ _ hδ0.ne', one_mul] at hmul; dsimp only [J_B]; push_cast; linarith
  -- 5. Partition `M2_core` into `M2_good t j` (`t < T_B`, `j < J_B`) and `M2_bad`.
  let M2_good : ℕ → ℕ → Finset ℕ := fun t j =>
    ((primeProdSet 2 a_B (z_top - 1)).filter (fun m : ℕ => A_B * (2 : ℝ) ^ t < (m : ℝ) ∧ (m : ℝ) ≤ 2 * (A_B * (2 : ℝ) ^ t))).filter
      (fun m : ℕ => Q j < (m.minFac : ℝ) ∧ (m.minFac : ℝ) ≤ Q (j + 1) ∧ Q (j + 1) < ((m / m.minFac : ℕ) : ℝ) ∧
        2 * (A_B * (2 : ℝ) ^ t) / Q (j + 1) < ((m / m.minFac : ℕ) : ℝ) ∧ ((m / m.minFac : ℕ) : ℝ) ≤ (A_B * (2 : ℝ) ^ t) / Q j)
  set M2_good_all : Finset ℕ := (Finset.range T_B).biUnion (fun t => (Finset.range J_B).biUnion (M2_good t))
  set M2_bad : Finset ℕ := M2_core.filter (fun m => m ∉ M2_good_all)
  have hM2good_sub : M2_good_all ⊆ M2_core := fun m hm => by
    obtain ⟨t, ht, hm_j⟩ := Finset.mem_biUnion.mp hm; obtain ⟨j, _, hm_tj⟩ := Finset.mem_biUnion.mp hm_j
    have ⟨hmP, hlo, hhi⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm_tj).1
    have htT := Finset.mem_range.mp ht
    have h2 : 2 * (A_B * (2 : ℝ) ^ t) ≤ A_B * (2 : ℝ) ^ T_B := by
      rw [show 2 * (A_B * (2 : ℝ) ^ t) = A_B * (2 : ℝ) ^ (t + 1) by rw [pow_succ]; ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hApos.le
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmP, (lt_of_le_of_lt (hT_slices t htT).1 hlo).le, le_trans hhi (le_trans h2 (le_trans hAT_le hBB_leB))⟩,
      lt_of_le_of_lt (hT_slices t htT).1 hlo, le_trans hhi h2⟩
  have hM2_disj_j : ∀ t : ℕ, Set.PairwiseDisjoint (↑(Finset.range J_B) : Set ℕ) (M2_good t) := by
    intro t j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro m h1 h2
    have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hQ_mono (j₁ + 1) j₂ (by omega)]
    · linarith [hQ_mono (j₂ + 1) j₁ (by omega)]
  have hM2_disj_t : Set.PairwiseDisjoint (↑(Finset.range T_B) : Set ℕ) (fun t => (Finset.range J_B).biUnion (M2_good t)) := by
    intro t₁ _ t₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro m h1 h2
    obtain ⟨_, _, hm1⟩ := Finset.mem_biUnion.mp h1; obtain ⟨_, _, hm2⟩ := Finset.mem_biUnion.mp h2
    have ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm1).1
    have ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * (A_B * (2 : ℝ) ^ t₁) ≤ A_B * (2 : ℝ) ^ t₂ := by
        rw [show 2 * (A_B * (2 : ℝ) ^ t₁) = A_B * (2 : ℝ) ^ (t₁ + 1) by rw [pow_succ]; ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hApos.le
      linarith
    · have : 2 * (A_B * (2 : ℝ) ^ t₂) ≤ A_B * (2 : ℝ) ^ t₁ := by
        rw [show 2 * (A_B * (2 : ℝ) ^ t₂) = A_B * (2 : ℝ) ^ (t₂ + 1) by rw [pow_succ]; ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hApos.le
      linarith
  set D_pair_B := (primeProdSet 2 z₀ (z_top - 1)).filter (fun s => ∃ j < J_B, Q j < (s.minFac : ℝ) ∧ ((s / s.minFac : ℕ) : ℝ) ≤ Q (j + 1))
  set M2_cut := (Finset.range J_B).biUnion (fun j =>
    (primeProdSet 2 z₀ (z_top - 1)).filter (fun m : ℕ => Q j < (m.minFac : ℝ) ∧ (m.minFac : ℝ) ≤ 2 * Q j) ∪
    (primeProdSet 2 z₀ (z_top - 1)).filter (fun m : ℕ => (1 / 2 : ℝ) * Q (j + 1) < (m.minFac : ℝ) ∧ (m.minFac : ℝ) ≤ Q (j + 1)))
  have hM2bad_sub : M2_bad ⊆ D_pair_B ∪ M2_cut := by
    intro m hm; have ⟨hm_core, hm_not⟩ := Finset.mem_filter.mp hm
    have ⟨hmM2, hlo_A, hhi_AT⟩ := Finset.mem_filter.mp hm_core
    have ⟨hmP, _, hm_leB⟩ := Finset.mem_filter.mp hmM2
    have ⟨hm1, hmle, hsq, hcard, hpf⟩ := mem_primeProdSet_iff.mp hmP
    have hmP0 : m ∈ primeProdSet 2 z₀ (z_top - 1) := mem_primeProdSet_iff.mpr ⟨hm1, hmle, hsq, hcard, fun q hq => ⟨le_trans hz₀_lt_aB.le (hpf q hq).1, (hpf q hq).2⟩⟩
    have ⟨hp_pr, _, hp_aB, _⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) hmP
    have hQ0_lt : Q 0 < (m.minFac : ℝ) := by rw [hQ0_eq]; linarith [show (a_B : ℝ) ≤ (m.minFac : ℝ) by exact_mod_cast hp_aB]
    have hle_QJB : (m.minFac : ℝ) ≤ Q J_B := by
      set p := m.minFac; set u := m / p; have hm_eq : m = u * p := (Nat.div_mul_cancel (Nat.minFac_dvd m)).symm
      have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hm1 (Nat.minFac_dvd m)) hp_pr.pos
      have hu_ne1 : u ≠ 1 := fun h1 => by rw [h1, one_mul] at hm_eq; rw [hm_eq, hp_pr.primeFactors, Finset.card_singleton] at hcard; omega
      have hp_le_u : p ≤ u := le_trans (Nat.minFac_le_of_dvd (Nat.minFac_prime hu_ne1).two_le (dvd_trans (Nat.minFac_dvd u) ⟨p, hm_eq⟩)) (Nat.minFac_le hu1)
      have hp2_le : (p : ℝ) ^ 2 ≤ (X_R ^ ((1 : ℝ) / 4 - τ / 2)) ^ 2 := by
        have h1 : (p : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast (show p ^ 2 ≤ m by rw [sq, hm_eq]; exact Nat.mul_le_mul_right p hp_le_u)
        have h2 : (X_R ^ ((1 : ℝ) / 4 - τ / 2)) ^ 2 = X_R ^ ((1 : ℝ) / 2 - τ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
        linarith
      have hp_le_4 : (p : ℝ) ≤ X_R ^ ((1 : ℝ) / 4 - τ / 2) := by
        by_contra hlt; push Not at hlt; linarith [pow_lt_pow_left₀ hlt (Real.rpow_nonneg hXpos.le _) (by norm_num : 2 ≠ 0)]
      exact le_trans hp_le_4 hQJB_ge
    have hne_j : ((Finset.range J_B).filter (fun j => (m.minFac : ℝ) ≤ Q (j + 1))).Nonempty :=
      ⟨J_B - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hJB1; omega), by rwa [show J_B - 1 + 1 = J_B by have := hJB1; omega]⟩⟩
    set j := ((Finset.range J_B).filter (fun j => (m.minFac : ℝ) ≤ Q (j + 1))).min' hne_j
    have hj_mem := Finset.min'_mem _ hne_j
    have hjJ : j < J_B := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hQj_hi : (m.minFac : ℝ) ≤ Q (j + 1) := (Finset.mem_filter.mp hj_mem).2
    have hQj_lt : Q j < (m.minFac : ℝ) := by
      by_cases h0 : j = 0; · rw [h0]; exact hQ0_lt
      · by_contra hle; push Not at hle
        have hprev : j - 1 ∈ (Finset.range J_B).filter (fun j => (m.minFac : ℝ) ≤ Q (j + 1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [show j - 1 + 1 = j by omega]; exact hle⟩
        have := Finset.min'_le _ _ hprev; omega
    have hne_t : ((Finset.range T_B).filter (fun t => (m : ℝ) ≤ 2 * (A_B * (2 : ℝ) ^ t))).Nonempty := by
      by_cases hT0 : T_B = 0; · rw [hT0, pow_zero, mul_one] at hhi_AT; linarith
      · refine ⟨T_B - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        have heq : 2 * (A_B * (2 : ℝ) ^ (T_B - 1)) = A_B * (2 : ℝ) ^ T_B := by
          conv_rhs => rw [show T_B = (T_B - 1) + 1 by omega]
          rw [pow_succ]; ring
        linarith
    set t := ((Finset.range T_B).filter (fun t => (m : ℝ) ≤ 2 * (A_B * (2 : ℝ) ^ t))).min' hne_t
    have ht_mem := Finset.min'_mem _ hne_t
    have htT : t < T_B := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
    have hDt_hi : (m : ℝ) ≤ 2 * (A_B * (2 : ℝ) ^ t) := (Finset.mem_filter.mp ht_mem).2
    have hDt_lo : A_B * (2 : ℝ) ^ t < (m : ℝ) := by
      by_cases h0 : t = 0; · rw [h0, pow_zero, mul_one]; exact hlo_A
      · by_contra hle; push Not at hle
        have hprev : t - 1 ∈ (Finset.range T_B).filter (fun t => (m : ℝ) ≤ 2 * (A_B * (2 : ℝ) ^ t)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have heq : 2 * (A_B * (2 : ℝ) ^ (t - 1)) = A_B * (2 : ℝ) ^ t := by
            conv_rhs => rw [show t = (t - 1) + 1 by omega]
            rw [pow_succ]; ring
          linarith
        have := Finset.min'_le _ _ hprev; omega
    by_cases hqc : ((m / m.minFac : ℕ) : ℝ) ≤ Q (j + 1)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmP0, j, hjJ, hQj_lt, hqc⟩)
    · push Not at hqc; refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, ?_⟩)
      have hm_not_tj : m ∉ M2_good t j := fun hmem => hm_not (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr htT, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, hmem⟩⟩)
      have hmul_eq : ((m / m.minFac : ℕ) : ℝ) * (m.minFac : ℝ) = (m : ℝ) := by exact_mod_cast Nat.div_mul_cancel (Nat.minFac_dvd m)
      have hQj_pos : 0 < Q j := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _) (hQ_lo j hjJ)
      have hQj1_pos : 0 < Q (j + 1) := lt_trans hQj_pos (hQ_lt j hjJ)
      have hu_pos : (0 : ℝ) < ((m / m.minFac : ℕ) : ℝ) := lt_trans hQj1_pos hqc
      by_cases h1 : 2 * (A_B * (2 : ℝ) ^ t) / Q (j + 1) < ((m / m.minFac : ℕ) : ℝ)
      · have h2 : (A_B * (2 : ℝ) ^ t) / Q j < ((m / m.minFac : ℕ) : ℝ) := by
          by_contra hle; push Not at hle
          exact hm_not_tj (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmP, hDt_lo, hDt_hi⟩, hQj_lt, hQj_hi, hqc, h1, hle⟩)
        have ha := (div_lt_iff₀ hQj_pos).mp h2
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmP0, hQj_lt, le_of_mul_le_mul_left (by linarith) hu_pos⟩)
      · push Not at h1; have ha := (le_div_iff₀ hQj1_pos).mp h1
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmP0, lt_of_mul_lt_mul_left (by linarith) hu_pos.le, hQj_hi⟩)
  -- 6. Bound `M2_bad` via `abs_sum_pairs_le_multi_brun` + `sum_buchstabW6_grid_pair_le` + `sum_buchstabW6_minFac_band_le`.
  have hW_pairB : ∑ s ∈ D_pair_B, buchstabW6 s ≤ C_P * (48 * (γ_B + 1 / (2 * α * Real.log (N : ℝ)))) :=
    sum_buchstabW6_grid_pair_le hα0 (by linarith) hγB0 (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4 hQ_mono hQ_lo hQ_step (Dset := D_pair_B) (fun s hs => Finset.mem_filter.mp hs)
  have hM2bad_bd : |∑ m ∈ M2_bad, F_B m| ≤
      (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
        (C_P * (48 * (γ_B + 1 / (2 * α * Real.log (N : ℝ)))) + 2 * (J_B : ℝ) * (C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ))))) +
      C_rem * (N : ℝ) ^ (2 - θ) := by
    have hsw : ∑ m ∈ M2_bad, F_B m = ∑ m ∈ M2_bad, ∑ d ∈ BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac), idealDiffWeight N Y (m * d) :=
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm]
    rw [hsw]
    have hmb := abs_sum_pairs_le_multi_brun hCstrip_pos hα0 hN16 hG.hYz₀ hst (Dset := M2_bad)
      (M := fun m => BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac))
      (fun m hm => by
        have ⟨hmP, _, hm_le⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
        have ⟨hm1, _, hsq, _, hpf⟩ := mem_primeProdSet_iff.mp hmP
        exact ⟨hm1, le_trans hm_le (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) hG.hXhalf_N85), hsq, fun p hp => le_trans hz₀_lt_aB.le (hpf p hp).1⟩)
      (fun m hm d hd => by
        have hm1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1).1
        have ⟨hdB, hdm, _, _, _⟩ := Finset.mem_filter.mp hd
        have ⟨hd1, _, _, _, hd_pf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hdB).1).1
        exact mem_harmanSiftSet_iff.mpr ⟨hd1, (Nat.le_div_iff_mul_le hm1).mpr hdm,
          fun q hq hqz hqd => not_lt.mpr (hd_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)).1 hqz⟩)
    have hW_cut : ∑ m ∈ M2_cut, buchstabW6 m ≤ 2 * (J_B : ℝ) * (C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ)))) := by
      refine le_trans (sum_biUnion_le_sum_nonneg (Finset.range J_B) _ buchstabW6 buchstabW6_nonneg) ?_
      have hper : ∀ j ∈ Finset.range J_B,
          ∑ m ∈ (primeProdSet 2 z₀ (z_top - 1)).filter (fun m : ℕ => Q j < (m.minFac : ℝ) ∧ (m.minFac : ℝ) ≤ 2 * Q j) ∪
                (primeProdSet 2 z₀ (z_top - 1)).filter (fun m : ℕ => (1 / 2 : ℝ) * Q (j + 1) < (m.minFac : ℝ) ∧ (m.minFac : ℝ) ≤ Q (j + 1)),
              buchstabW6 m ≤ 2 * (C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ)))) := by
        intro j hj; have hjJ := Finset.mem_range.mp hj
        have hQj_pos : 0 < Q j := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _) (hQ_lo j hjJ)
        have hQj1_pos : 0 < Q (j + 1) := lt_trans hQj_pos (hQ_lt j hjJ)
        set F1 := (primeProdSet 2 z₀ (z_top - 1)).filter (fun m : ℕ => Q j < (m.minFac : ℝ) ∧ (m.minFac : ℝ) ≤ 2 * Q j)
        set F2 := (primeProdSet 2 z₀ (z_top - 1)).filter (fun m : ℕ => (1 / 2 : ℝ) * Q (j + 1) < (m.minFac : ℝ) ∧ (m.minFac : ℝ) ≤ Q (j + 1))
        have h1 : ∑ m ∈ F1, buchstabW6 m ≤ C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ))) :=
          sum_buchstabW6_minFac_band_le (N := N) (z₀ := z₀) (P_hi := z_top - 1) (r := 2) (by norm_num) hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4 hQj_pos (by norm_num : (1 : ℝ) ≤ 2) le_rfl
        have h2 : ∑ m ∈ F2, buchstabW6 m ≤ C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ))) :=
          sum_buchstabW6_minFac_band_le (N := N) (z₀ := z₀) (P_hi := z_top - 1) (r := 2) (by norm_num) hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4 (by positivity) (by norm_num : (1 : ℝ) ≤ 2) (by ring_nf; exact le_rfl)
        have hu := Finset.sum_union_inter (f := buchstabW6) (s₁ := F1) (s₂ := F2)
        have hnn : 0 ≤ ∑ m ∈ F1 ∩ F2, buchstabW6 m := Finset.sum_nonneg fun _ _ => buchstabW6_nonneg _
        linarith
      refine le_trans (Finset.sum_le_sum hper) ?_; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf; exact le_rfl
    have hW_bad : ∑ m ∈ M2_bad, buchstabW6 m ≤ (∑ s ∈ D_pair_B, buchstabW6 s) + ∑ m ∈ M2_cut, buchstabW6 m := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := buchstabW6) hM2bad_sub fun m _ _ => buchstabW6_nonneg m
      have hu := Finset.sum_union_inter (s₁ := D_pair_B) (s₂ := M2_cut) (f := buchstabW6)
      have hnn : 0 ≤ ∑ m ∈ D_pair_B ∩ M2_cut, buchstabW6 m := Finset.sum_nonneg fun _ _ => buchstabW6_nonneg _
      linarith
    have hmon := mul_le_mul_of_nonneg_left (le_trans hW_bad (add_le_add hW_pairB hW_cut)) (show 0 ≤ (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) by positivity)
    linarith
  -- 7. Split `M2_good t j` into `p₂`-collision (`Q j < d.minFac`) + decoupled (`¬ Q j < d.minFac`).
  let D_pcoll : ℕ → ℕ → Finset ℕ := fun j m =>
    BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac ∧ Q j < (d.minFac : ℝ))
  let D_dec : ℕ → ℕ → Finset ℕ := fun j m =>
    BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac ∧ ¬ Q j < (d.minFac : ℝ))
  have hpcoll_bd : |∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, ∑ m ∈ M2_good t j, ∑ d ∈ D_pcoll j m, idealDiffWeight N Y (d * m)| ≤
      (M_mult : ℝ) * ((2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (C_P * (48 * (γ_B + 1 / (2 * α * Real.log (N : ℝ))))) + C_rem * (N : ℝ) ^ (2 - θ)) := by
    let D_pcoll_all : ℕ → Finset ℕ := fun m =>
      BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac ∧
        ∃ j < J_B, Q j < (m.minFac : ℝ) ∧ (m.minFac : ℝ) ≤ Q (j + 1) ∧ Q j < (d.minFac : ℝ))
    have hcoll_eq : ∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, ∑ m ∈ M2_good t j, ∑ d ∈ D_pcoll j m, idealDiffWeight N Y (d * m) =
        ∑ m ∈ M2_good_all, ∑ d ∈ D_pcoll_all m, idealDiffWeight N Y (m * d) := by
      dsimp only [M2_good_all]; rw [Finset.sum_biUnion hM2_disj_t]
      refine Finset.sum_congr rfl fun t _ => by
        rw [Finset.sum_biUnion (hM2_disj_j t)]
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun m hm => ?_
        have hfeq : D_pcoll j m = D_pcoll_all m := by
          have hjJ := Finset.mem_range.mp hj; have ⟨hlo_m, hhi_m, _⟩ := (Finset.mem_filter.mp hm).2
          ext d; simp only [D_pcoll, D_pcoll_all, Finset.mem_filter]
          refine ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, j, hjJ, hlo_m, hhi_m, h6⟩,
            fun ⟨h1, h2, h3, h4, h5, j', _, hlo', hhi', h6⟩ => ?_⟩
          have hj_eq : j' = j := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · linarith [hQ_mono (j' + 1) j (by omega)]
            · linarith [hQ_mono (j + 1) j' (by omega)]
          subst hj_eq; exact ⟨h1, h2, h3, h4, h5, h6⟩
        rw [hfeq]; exact Finset.sum_congr rfl fun d _ => by rw [mul_comm]
    rw [hcoll_eq]
    have hDpair_mb : ∀ s ∈ D_pair_B, 1 ≤ s ∧ (s : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree s ∧ ∀ p ∈ s.primeFactors, z₀ ≤ p := by
      intro s hs; obtain ⟨hsP, j, hjJ, _, hhi_q⟩ := Finset.mem_filter.mp hs
      have ⟨hs1, _, hsq, _, hpf⟩ := mem_primeProdSet_iff.mp hsP
      have h1 : (s.minFac : ℝ) ≤ ((s / s.minFac : ℕ) : ℝ) := by
        have ⟨hp_pr, _, _, _⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) hsP
        have hq1 : 1 ≤ s / s.minFac := Nat.div_pos (Nat.le_of_dvd hs1 (Nat.minFac_dvd s)) hp_pr.pos
        have hq_ne1 : s / s.minFac ≠ 1 := fun h1 => by
          have h := (Nat.mul_div_cancel' (Nat.minFac_dvd s)).symm; rw [h1, mul_one] at h
          have hc := (mem_primeProdSet_iff.mp hsP).2.2.2.1; rw [h, hp_pr.primeFactors, Finset.card_singleton] at hc; omega
        exact_mod_cast le_trans (Nat.minFac_le_of_dvd (Nat.minFac_prime hq_ne1).two_le
          (dvd_trans (Nat.minFac_dvd _) ⟨s.minFac, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.minFac_dvd s)).symm⟩)) (Nat.minFac_le hq1)
      have hQ_le := le_trans (hQ_mono (j + 1) J_B (by omega)) hQJB_le
      have hsq_le : (s : ℝ) ≤ (X_R ^ ((1 : ℝ) / 4 - τ / 4)) ^ (2 : ℕ) := by
        rw [show (s : ℝ) = (s.minFac : ℝ) * ((s / s.minFac : ℕ) : ℝ) by exact_mod_cast (Nat.mul_div_cancel' (Nat.minFac_dvd s)).symm, sq]
        exact mul_le_mul (le_trans h1 (le_trans hhi_q hQ_le)) (le_trans hhi_q hQ_le) (Nat.cast_nonneg _) (by positivity)
      have hpow2 : (X_R ^ ((1 : ℝ) / 4 - τ / 4)) ^ (2 : ℕ) ≤ X_R ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; exact Real.rpow_le_rpow_of_exponent_le hG.hX1 (by push_cast; linarith)
      exact ⟨hs1, le_trans hsq_le (le_trans hpow2 hG.hXhalf_N85), hsq, fun p hp => (hpf p hp).1⟩
    have hmb := abs_sum_collision_pairs_le_multi_brun hCstrip_pos hα0 hN16 hG.hz₀_lo hG.hYz₀ hst
      (D_outer := M2_good_all) (D_pair := D_pair_B) (M_coll := D_pcoll_all)
      (hMsubX fun m hm => (Finset.mem_filter.mp (Finset.mem_filter.mp (hM2good_sub hm)).1).1) hDpair_mb fun m hm d hd => by
        have ⟨hdB, hdm, _, hsq_dm, hdmf_le_m, j, hjJ, hlo_m, hhi_m, hlo_d⟩ := Finset.mem_filter.mp hd
        have hdP := (Finset.mem_filter.mp (Finset.mem_filter.mp hdB).1).1
        have hmP := (Finset.mem_filter.mp (Finset.mem_filter.mp (hM2good_sub hm)).1).1
        have ⟨hd1, _, _, _, hd_pf⟩ := mem_primeProdSet_iff.mp hdP; have ⟨hm1, _, _, _, hm_pf⟩ := mem_primeProdSet_iff.mp hmP
        have ⟨hp_pr, _, hp_z0, hp_hi⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) hdP
        have ⟨hq_pr, _, hq_aB, hq_hi⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) hmP
        set p := d.minFac; set q := m.minFac
        have hp_ne_q : p ≠ q := fun he => hp_pr.not_isUnit (hsq_dm p (Nat.mul_dvd_mul (Nat.minFac_dvd d) (he ▸ Nat.minFac_dvd m)))
        have hp_lt_q : p < q := lt_of_le_of_ne hdmf_le_m hp_ne_q
        set s := p * q
        have hs_pf : s.primeFactors = {p, q} := by rw [Nat.primeFactors_mul hp_pr.ne_zero hq_pr.ne_zero, hp_pr.primeFactors, hq_pr.primeFactors]; ext x; simp
        have hs_P2 : s ∈ primeProdSet 2 z₀ (z_top - 1) := mem_primeProdSet_iff.mpr
          ⟨Nat.mul_pos hp_pr.pos hq_pr.pos, by rw [sq]; exact Nat.mul_le_mul hp_hi hq_hi,
           (Nat.squarefree_mul ((Nat.coprime_primes hp_pr hq_pr).mpr hp_ne_q)).mpr ⟨hp_pr.squarefree, hq_pr.squarefree⟩,
           by rw [hs_pf, Finset.card_pair hp_ne_q], fun r' hr' => by
             rw [hs_pf, Finset.mem_insert, Finset.mem_singleton] at hr'
             rcases hr' with rfl | rfl; exact ⟨hp_z0, hp_hi⟩; exact ⟨le_trans hz₀_lt_aB.le hq_aB, hq_hi⟩⟩
        have hs_mf : s.minFac = p ∧ s / s.minFac = q := by
          have h := minFac_mul_prime_of_lt hq_pr.one_le hq_pr.ne_one hp_pr (by rw [hq_pr.minFac_eq]; exact hp_lt_q); rwa [mul_comm] at h
        have hs_dvd : s ∣ m * d := by rw [mul_comm m d]; exact Nat.mul_dvd_mul (Nat.minFac_dvd d) (Nat.minFac_dvd m)
        set m' := (m * d) / s; have heq : m * d = s * m' := (Nat.mul_div_cancel' hs_dvd).symm
        refine ⟨s, Finset.mem_filter.mpr ⟨hs_P2, j, hjJ, by rw [hs_mf.1]; exact hlo_d, by rw [hs_mf.2]; exact hhi_m⟩, m',
          mem_harmanSiftSet_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hm1 hd1) hs_dvd) (Nat.mul_pos hp_pr.pos hq_pr.pos),
            (Nat.le_div_iff_mul_le (Nat.mul_pos hp_pr.pos hq_pr.pos)).mpr (by rw [mul_comm, ← heq, mul_comm]; exact hdm), fun r' hr' hr'_lt hr'_dvd => ?_⟩, heq⟩
        have hr'_md : r' ∣ m * d := by rw [heq]; exact dvd_trans hr'_dvd (dvd_mul_left m' s)
        rcases hr'.dvd_mul.mp hr'_md with h1 | h2
        · exact not_lt.mpr (le_trans hz₀_lt_aB.le (hm_pf r' (Nat.mem_primeFactors.mpr ⟨hr', h1, by omega⟩)).1) hr'_lt
        · exact not_lt.mpr (hd_pf r' (Nat.mem_primeFactors.mpr ⟨hr', h2, by omega⟩)).1 hr'_lt
    exact le_trans hmb (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hW_pairB (show 0 ≤ (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) by positivity)) le_rfl) (Nat.cast_nonneg _))
  -- 8. Bound `M2_dec` via `bandB_B2_slice_eq` + `hDyad_N` (two calls per `(t, j)`: `a_B` and `b_j + 1`).
  have hB2_dec_bd : |∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, ∑ m ∈ M2_good t j, ∑ d ∈ D_dec j m, idealDiffWeight N Y (d * m)| ≤
      (16 * (J_B : ℝ) * C_Y * C_A0 / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
      (16 * (J_B : ℝ) * C_N * (C_A0 + 1)) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
      (2 * (J_B : ℝ)) * ((M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) +
      (2 * (J_B : ℝ)) * ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) +
      (2 * (J_B : ℝ)) * ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by
    let b_of : ℕ → ℕ := fun j => ⌊Q j⌋₊
    let U_of : ℕ → ℕ := fun j => ⌊Q (j + 1)⌋₊ + 1
    let S_prev_of : ℕ → ℕ → Finset ℕ := fun t j =>
      (primeProdSet 1 (U_of j) (z_top - 1)).filter (fun u : ℕ => 2 * (A_B * (2 : ℝ) ^ t) / Q (j + 1) < (u : ℝ) ∧ (u : ℝ) ≤ (A_B * (2 : ℝ) ^ t) / Q j)
    let dyad2 : ℕ → ℕ → ℕ → ℝ := fun t j U =>
      ∑ d ∈ primeProdSet 2 U c_B, ∑ m ∈ (harmanSiftSet (X / d) (zStar (A_B * (2 : ℝ) ^ t))).filter
        (fun m : ℕ => A_B * (2 : ℝ) ^ t < (m : ℝ) ∧ (m : ℝ) ≤ 2 * (A_B * (2 : ℝ) ^ t)),
        idealDiffWeight N Y (d * m) * (if ∃ u ∈ S_prev_of t j, ∃ p : ℕ, p.Prime ∧ m = u * p then (1 : ℝ) else 0)
    let low2 : ℕ → ℕ → ℕ → ℝ := fun t j U =>
      ∑ m ∈ M2_good t j, ∑ d ∈ (primeProdSet 2 U c_B).filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)
    let nsq2 : ℕ → ℕ → ℕ → ℝ := fun t j U =>
      ∑ m ∈ M2_good t j, ∑ d ∈ (primeProdSet 2 U c_B).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)
    have hrew : ∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, ∑ m ∈ M2_good t j, ∑ d ∈ D_dec j m, idealDiffWeight N Y (d * m) =
        ((∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, dyad2 t j a_B) -
         (∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, dyad2 t j (b_of j + 1))) -
        ((∑ j ∈ Finset.range J_B, ∑ t ∈ Finset.range T_B, low2 t j a_B) -
         (∑ j ∈ Finset.range J_B, ∑ t ∈ Finset.range T_B, low2 t j (b_of j + 1))) -
        ((∑ j ∈ Finset.range J_B, ∑ t ∈ Finset.range T_B, nsq2 t j a_B) -
         (∑ j ∈ Finset.range J_B, ∑ t ∈ Finset.range T_B, nsq2 t j (b_of j + 1))) := by
      have hper : ∀ t ∈ Finset.range T_B, ∀ j ∈ Finset.range J_B,
          ∑ m ∈ M2_good t j, ∑ d ∈ D_dec j m, idealDiffWeight N Y (d * m) =
          (dyad2 t j a_B - dyad2 t j (b_of j + 1)) - (low2 t j a_B - low2 t j (b_of j + 1)) - (nsq2 t j a_B - nsq2 t j (b_of j + 1)) := by
        intro t ht j hj; have ⟨hlo, hhi⟩ := hT_slices t (Finset.mem_range.mp ht); have hjJ := Finset.mem_range.mp hj
        exact bandB_B2_slice_eq hα_le hτ0 hτ_60 hG hlo hhi (by rw [← hQ0_eq]; exact hQ_mono 0 j (Nat.zero_le j)) (hQ_lt j hjJ)
          (le_trans (hQ_mono (j + 1) J_B (by omega)) hQJB_le)
      simp_rw [Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun j hj => hper t ht j hj, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun t j => low2 t j a_B), Finset.sum_comm (f := fun t j => low2 t j (b_of j + 1)),
        Finset.sum_comm (f := fun t j => nsq2 t j a_B), Finset.sum_comm (f := fun t j => nsq2 t j (b_of j + 1))]
    have haB_le_b1 : ∀ j : ℕ, a_B ≤ b_of j + 1 := fun j => by
      have hfl := Nat.lt_floor_add_one (Q j); have hq0 : (a_B : ℝ) - 1 / 2 ≤ Q j := by rw [← hQ0_eq]; exact hQ_mono 0 j (Nat.zero_le j)
      by_contra hlt; push Not at hlt; have : ((b_of j + 1 : ℕ) : ℝ) + 1 ≤ (a_B : ℝ) := by exact_mod_cast hlt
      push_cast at this; linarith
    have hz₀_le_U : ∀ j : ℕ, z₀ ≤ U_of j := fun j => by
      have hfl := Nat.lt_floor_add_one (Q (j + 1)); have hq0 : (a_B : ℝ) - 1 / 2 ≤ Q (j + 1) := by rw [← hQ0_eq]; exact hQ_mono 0 (j + 1) (Nat.zero_le _)
      have hz_le : (z₀ : ℝ) ≤ (a_B : ℝ) := by exact_mod_cast hz₀_lt_aB.le
      by_contra hlt; push Not at hlt; have : ((U_of j : ℕ) : ℝ) + 1 ≤ (z₀ : ℝ) := by exact_mod_cast hlt
      dsimp only [U_of] at this; push_cast at this; linarith
    have hdy_per : ∀ (U_fn : ℕ → ℕ), (∀ j < J_B, a_B ≤ U_fn j) →
        |∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, dyad2 t j (U_fn j)| ≤
        (8 * (J_B : ℝ) * C_Y * C_A0 / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
        (8 * (J_B : ℝ) * C_N * (C_A0 + 1)) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
      intro U_fn hU_ge_aB
      have hpt : ∀ t ∈ Finset.range T_B, ∀ j ∈ Finset.range J_B, |dyad2 t j (U_fn j)| ≤
          C_Y * (1 / (Y : ℝ)) * C_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
          C_N * (C_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) := by
        intro t ht j hj; set D := A_B * (2 : ℝ) ^ t; have ⟨hD_lo, h2D_hi⟩ := hT_slices t (Finset.mem_range.mp ht)
        have hD_hi : D ≤ X_R ^ ((1 : ℝ) / 2 - τ) := by linarith [show 0 < D by positivity]
        have hjJ := Finset.mem_range.mp hj
        have hU_ge : X_R ^ (2 * τ) ≤ (U_fn j : ℝ) := le_trans ha_ge (by exact_mod_cast hU_ge_aB j hjJ)
        have hS_spec : ∀ u ∈ S_prev_of t j, 1 ≤ u ∧ (u : ℝ) ≤ D / D ^ (2 * τ) ∧
            (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ u) ∧ (∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ)) := by
          intro u hu; have ⟨huP, hu_lo, hu_hi⟩ := Finset.mem_filter.mp hu
          have ⟨hu1, _, _, _, hu_pf⟩ := mem_primeProdSet_iff.mp huP
          have hD1 : 1 ≤ D := le_trans hA1 hD_lo
          have hD2τ_le : D ^ (2 * τ) ≤ Q j := by
            have h1 : D ^ (2 * τ) ≤ (X_R ^ ((1 : ℝ) / 2)) ^ (2 * τ) :=
              Real.rpow_le_rpow (by positivity) (le_trans hD_hi (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith))) (by positivity)
            rw [← Real.rpow_mul hXpos.le, show ((1 : ℝ) / 2) * (2 * τ) = τ by ring] at h1
            exact le_trans h1 (le_trans hXτ_le_Q0 (hQ_mono 0 j (Nat.zero_le j)))
          have hzStar_lt := hG.hzStar_lt hD1 (le_trans hD_hi (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (Real.rpow_one X_R).le))
          have hzU := hz₀_le_U j
          refine ⟨hu1, le_trans hu_hi (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) _) hD2τ_le),
            fun q hq hq_lt hqu => by
              have hq1 := (hu_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqu, by omega⟩)).1
              exact not_lt.mpr (le_trans hzU hq1) (lt_trans hq_lt hzStar_lt),
            fun q hq hqu => ?_⟩
          have hqU : U_of j ≤ q := (hu_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqu, by omega⟩)).1
          have hfl : Q (j + 1) < (U_of j : ℝ) := by dsimp only [U_of]; push_cast; exact Nat.lt_floor_add_one _
          have hQ1_pos : 0 < Q (j + 1) := lt_trans (lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _) (hQ_lo j hjJ)) (hQ_lt j hjJ)
          have h2Du : 2 * D / (u : ℝ) < Q (j + 1) := by rw [div_lt_iff₀ (by exact_mod_cast hu1)]; linarith [(div_lt_iff₀ hQ1_pos).mp hu_lo]
          exact lt_trans h2Du (lt_of_lt_of_le hfl (by exact_mod_cast hqU))
        have hdy := hDyad_N N hN_dy hD_lo hD_hi hU_ge hc_le_X (by norm_num) (S_prev_of t j) hS_spec
        have hS_sub : S_prev_of t j ⊆ primeProdSet 1 z₀ (z_top - 1) := fun u hu => by
          have ⟨hu1, hule, husq, hucard, hupf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp hu).1
          exact mem_primeProdSet_iff.mpr ⟨hu1, hule, husq, hucard, fun q hq => ⟨le_trans (hz₀_le_U j) (hupf q hq).1, (hupf q hq).2⟩⟩
        set S_A0 : ℝ := ∑ α₀ ∈ (fundDomainFinset (D / D ^ (2 * τ))).filter (fun α₀ => α₀.norm.natAbs ∈ S_prev_of t j), (1 : ℝ) / (α₀.norm.natAbs : ℝ)
        have hSA0_le : S_A0 ≤ C_A0 := by
          have h : S_A0 ≤ (3 : ℝ) ^ (1 : ℕ) * (Real.exp 48 * (2 / α) ^ (48 : ℕ)) :=
            le_trans (S_A0_le_three_pow_mul_buchstabW6 (B_hi := D / D ^ (2 * τ)) hS_sub)
              (mul_le_mul_of_nonneg_left (sum_buchstabW6_primeProdSet_le hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4) (by positivity))
          simpa [C_A0, C_W] using h
        exact le_trans hdy (add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSA0_le (show 0 ≤ C_Y * (1 / (Y : ℝ)) by positivity)) (show 0 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show S_A0 + 1 ≤ C_A0 + 1 by linarith) hCN_pos.le) (show 0 ≤ (N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3 by positivity)))
      have hs : |∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, dyad2 t j (U_fn j)| ≤ (T_B : ℝ) * (J_B : ℝ) *
          (C_Y * (1 / (Y : ℝ)) * C_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) + C_N * (C_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3)) := by
        calc |∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, dyad2 t j (U_fn j)|
            ≤ ∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, |dyad2 t j (U_fn j)| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _t ∈ Finset.range T_B, ∑ _j ∈ Finset.range J_B,
                (C_Y * (1 / (Y : ℝ)) * C_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) + C_N * (C_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3)) :=
              Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun j hj => hpt t ht j hj
          _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT_le_L hJB_pos.le)
        (show 0 ≤ C_Y * (1 / (Y : ℝ)) * C_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) + C_N * (C_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) by positivity)
      have heq : 8 * Real.log (N : ℝ) * (J_B : ℝ) * (C_Y * (1 / (Y : ℝ)) * C_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
            C_N * (C_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3)) =
          (8 * (J_B : ℝ) * C_Y * C_A0 / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
          (8 * (J_B : ℝ) * C_N * (C_A0 + 1)) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
        field_simp [hL_pos.ne']
      linarith
    have hdisj_tj : ∀ j < J_B, Set.PairwiseDisjoint (↑(Finset.range T_B) : Set ℕ) (fun t => M2_good t j) := by
      intro j hj t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro m h1 h2
      exact Finset.disjoint_left.mp (hM2_disj_t ht₁ ht₂ hne) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, h1⟩) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, h2⟩)
    have hlow_per : ∀ (U_fn : ℕ → ℕ),
        |∑ j ∈ Finset.range J_B, ∑ t ∈ Finset.range T_B, low2 t j (U_fn j)| ≤
        (J_B : ℝ) * ((M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
      intro U_fn
      have hpt : ∀ j ∈ Finset.range J_B, |∑ t ∈ Finset.range T_B, low2 t j (U_fn j)| ≤
          ((M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
        intro j hj; dsimp only [low2]; rw [← Finset.sum_biUnion (hdisj_tj j (Finset.mem_range.mp hj))]
        have hsw : ∑ m ∈ (Finset.range T_B).biUnion (fun t => M2_good t j), ∑ d ∈ (primeProdSet 2 (U_fn j) c_B).filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m) =
            ∑ m ∈ (Finset.range T_B).biUnion (fun t => M2_good t j), ∑ d ∈ (primeProdSet 2 (U_fn j) c_B).filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (m * d) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm]
        rw [hsw]
        exact abs_sum_lowSlice_of_subset_primeProdSet hα0 hN16 hCweb_pos hWeb hG.hz₀_lo
          (hMsubX fun m hm => by obtain ⟨t, _, hmt⟩ := Finset.mem_biUnion.mp hm; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmt).1).1)
          (fun m _ d hd => ⟨(mem_primeProdSet_iff.mp (Finset.mem_filter.mp hd).1).1, by rw [mul_comm]; exact not_lt.mp (Finset.mem_filter.mp hd).2.2⟩)
      calc |∑ j ∈ Finset.range J_B, ∑ t ∈ Finset.range T_B, low2 t j (U_fn j)|
          ≤ ∑ j ∈ Finset.range J_B, |∑ t ∈ Finset.range T_B, low2 t j (U_fn j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range J_B, ((M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := Finset.sum_le_sum hpt
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hnsq_per : ∀ (U_fn : ℕ → ℕ), (∀ j < J_B, a_B ≤ U_fn j) →
        |∑ j ∈ Finset.range J_B, ∑ t ∈ Finset.range T_B, nsq2 t j (U_fn j)| ≤
        (J_B : ℝ) * ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) +
        (J_B : ℝ) * ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by
      intro U_fn hU_ge_aB
      have hpt : ∀ j ∈ Finset.range J_B, |∑ t ∈ Finset.range T_B, nsq2 t j (U_fn j)| ≤
          ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) + ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by
        intro j hj; have hjJ := Finset.mem_range.mp hj; dsimp only [nsq2]; rw [← Finset.sum_biUnion (hdisj_tj j hjJ)]
        have hsw : ∑ m ∈ (Finset.range T_B).biUnion (fun t => M2_good t j), ∑ d ∈ (primeProdSet 2 (U_fn j) c_B).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m) =
            ∑ m ∈ (Finset.range T_B).biUnion (fun t => M2_good t j), ∑ d ∈ (primeProdSet 2 (U_fn j) c_B).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (m * d) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm]
        rw [hsw]
        have hsubX : (Finset.range T_B).biUnion (fun t => M2_good t j) ⊆ primeProdSet 2 z₀ X :=
          hMsubX fun m hm => by obtain ⟨t, _, hmt⟩ := Finset.mem_biUnion.mp hm; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmt).1).1
        exact abs_sum_nonSquarefree_of_subset_primeProdSet hα0 hN16 hCsq_pos hSqB hG.hz₀_lo (by have := hG.hYz₀; omega) hG.hz₀m1_lo hsubX fun m hm d hd => by
          have ⟨hdP, hdm, _, hnsq⟩ := Finset.mem_filter.mp hd
          have ⟨hd1, _, _, _, hd_pf⟩ := mem_primeProdSet_iff.mp hdP; have ⟨hm1, _, _, _, hm_pf⟩ := mem_primeProdSet_iff.mp (hsubX hm)
          refine ⟨hd1, by rwa [mul_comm], (not_squarefree_iff_exists_sq_prime_gt (Nat.mul_pos hm1 hd1) hz2 fun q hq hqmd => ?_).mp (by rwa [mul_comm])⟩
          rcases hq.dvd_mul.mp hqmd with hqm | hqd
          · exact (hm_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)).1
          · exact le_trans hz₀_lt_aB.le (le_trans (hU_ge_aB j hjJ) (hd_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)).1)
      calc |∑ j ∈ Finset.range J_B, ∑ t ∈ Finset.range T_B, nsq2 t j (U_fn j)|
          ≤ ∑ j ∈ Finset.range J_B, |∑ t ∈ Finset.range T_B, nsq2 t j (U_fn j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range J_B, (((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) + ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2)) := Finset.sum_le_sum hpt
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have habs6 : ∀ x1 x2 x3 x4 x5 x6 : ℝ, |(x1 - x2) - (x3 - x4) - (x5 - x6)| ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| := fun x1 x2 x3 x4 x5 x6 => by
      linarith [abs_sub ((x1 - x2) - (x3 - x4)) (x5 - x6), abs_sub (x1 - x2) (x3 - x4), abs_sub x1 x2, abs_sub x3 x4, abs_sub x5 x6]
    have h1 := hdy_per (fun _ => a_B) (fun _ _ => le_rfl)
    have h2 := hdy_per (fun j => b_of j + 1) (fun j _ => haB_le_b1 j)
    have h3 := hlow_per (fun _ => a_B); have h4 := hlow_per (fun j => b_of j + 1)
    have h5 := hnsq_per (fun _ => a_B) (fun _ _ => le_rfl)
    have h6 := hnsq_per (fun j => b_of j + 1) (fun j _ => haB_le_b1 j)
    rw [hrew]
    have htri := le_trans (habs6 _ _ _ _ _ _) (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5) h6)
    exact le_trans htri (le_of_eq (by ring))
  -- 9. Assemble the full Band B identity & final budget!
  have hfull_B : ∑ d ∈ BB2, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac =
      (∑ d ∈ BB2, ∑ m ∈ (M_top_d d).filter (fun m => ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)) +
      (∑ m ∈ M1_edge, F_B m) + (∑ m ∈ M2_edge, F_B m) + (∑ m ∈ M1_core, F_B m) + (∑ m ∈ M2_bad, F_B m) +
      (∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, ∑ m ∈ M2_good t j, ∑ d ∈ D_pcoll j m, idealDiffWeight N Y (d * m)) +
      (∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, ∑ m ∈ M2_good t j, ∑ d ∈ D_dec j m, idealDiffWeight N Y (d * m)) := by
    have hsp1 := (Finset.sum_filter_add_sum_filter_not M1 (fun m : ℕ => A_B < (m : ℝ) ∧ (m : ℝ) ≤ A_B * (2 : ℝ) ^ T_B) F_B).symm
    have hsp2 := (Finset.sum_filter_add_sum_filter_not M2 (fun m : ℕ => A_B < (m : ℝ) ∧ (m : ℝ) ≤ A_B * (2 : ℝ) ^ T_B) F_B).symm
    have hsp2_good : ∑ m ∈ M2_core, F_B m = (∑ m ∈ M2_good_all, F_B m) + (∑ m ∈ M2_bad, F_B m) := by
      have hf : M2_core.filter (fun m => m ∈ M2_good_all) = M2_good_all := by
        ext m; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hM2good_sub h, h⟩⟩
      have hsp := (Finset.sum_filter_add_sum_filter_not M2_core (fun m => m ∈ M2_good_all) F_B).symm
      rwa [hf] at hsp
    have hsp_good_split : ∑ m ∈ M2_good_all, F_B m =
        (∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, ∑ m ∈ M2_good t j, ∑ d ∈ D_pcoll j m, idealDiffWeight N Y (d * m)) +
        (∑ t ∈ Finset.range T_B, ∑ j ∈ Finset.range J_B, ∑ m ∈ M2_good t j, ∑ d ∈ D_dec j m, idealDiffWeight N Y (d * m)) := by
      dsimp only [M2_good_all]; rw [Finset.sum_biUnion hM2_disj_t]
      have hper : ∀ t ∈ Finset.range T_B, ∑ m ∈ (Finset.range J_B).biUnion (M2_good t), F_B m =
          (∑ j ∈ Finset.range J_B, ∑ m ∈ M2_good t j, ∑ d ∈ D_pcoll j m, idealDiffWeight N Y (d * m)) +
          (∑ j ∈ Finset.range J_B, ∑ m ∈ M2_good t j, ∑ d ∈ D_dec j m, idealDiffWeight N Y (d * m)) := by
        intro t _; rw [Finset.sum_biUnion (hM2_disj_j t), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [F_B, D_pcoll, D_dec]
          have hs := (Finset.sum_filter_add_sum_filter_not
            (BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac))
            (fun d : ℕ => Q j < (d.minFac : ℝ)) (fun d => idealDiffWeight N Y (d * m))).symm
          rw [show (BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac)).filter (fun d : ℕ => Q j < (d.minFac : ℝ)) =
              BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac ∧ Q j < (d.minFac : ℝ)) by ext d; simp [and_assoc],
            show (BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac)).filter (fun d : ℕ => ¬ Q j < (d.minFac : ℝ)) =
              BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac ∧ ¬ Q j < (d.minFac : ℝ)) by ext d; simp [and_assoc]] at hs
          exact hs
      rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib]
    dsimp only [M1_core, M1_edge, M2_core, M2_edge, F_B] at hsp1 hsp2 hsp2_good hsp_good_split ⊢
    dsimp only [BB2, M_top_d, M1, M2, a_B, A_B] at hsplit_nsq hswap ⊢
    linarith only [hsplit_nsq, hswap, hsp1, hsp2, hsp2_good, hsp_good_split]
  have habs7 : ∀ a1 a2 a3 a4 a5 a6 a7 : ℝ, |a1 + a2 + a3 + a4 + a5 + a6 + a7| ≤ |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| := fun a1 a2 a3 a4 a5 a6 a7 => by
    linarith [abs_add_le (a1 + a2 + a3 + a4 + a5 + a6) a7, abs_add_le (a1 + a2 + a3 + a4 + a5) a6, abs_add_le (a1 + a2 + a3 + a4) a5,
      abs_add_le (a1 + a2 + a3) a4, abs_add_le (a1 + a2) a3, abs_add_le a1 a2]
  rw [hfull_B]
  have htri7 := le_trans (habs7 _ _ _ _ _ _ _)
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hnsq_BB2_bd hedge1_bd) hedge2_bd) hB1_core_bd) hM2bad_bd) hpcoll_bd) hB2_dec_bd)
  have hδ_coll : (C_coll * δ) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) ≤ (ε / 8) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have h1 : δ ≤ (ε / 8) / C_coll := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left h1 hCcoll_pos.le; rw [mul_div_cancel₀ _ hCcoll_pos.ne'] at hm
    rw [show (ε / 8) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) = (ε / 8) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have hY_tot : (C_Y_tot / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) ≤ (ε / 8) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have h1 : C_Y_tot / (ε / 8) ≤ (Y : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hY_ge))
    have h2 : C_Y_tot / (Y : ℝ) ≤ ε / 8 := by rw [div_le_iff₀ hYpos]; have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε / 8 by positivity); rwa [mul_div_cancel₀ _ (by positivity)] at hm
    rw [show (ε / 8) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) = (ε / 8) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hN_ll := hNll N (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_L))
  have hN_log2 := hNlog2 N (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN_R))
  have hN_rem := hNrem N (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN_R))
  have hN_nsq1 := hNnsq1 N (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_R)))
  have hN_nsq2 := hNnsq2 N (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_R)))
  have hN_low := hNlow N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_R)))
  have halg : (8 * C_Y / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
        (16 * (J_B : ℝ) * C_Y * C_A0 / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
        2 * (((2 * C_strip / α) * (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * 12 / α)) *
          ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2)) +
        (16 * C_N) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
        (16 * (J_B : ℝ) * C_N * (C_A0 + 1)) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
        (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
          (C_P * (48 * (γ_B + 1 / (2 * α * Real.log (N : ℝ)))) + 2 * (J_B : ℝ) * (C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ))))) +
        (M_mult : ℝ) * ((2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (C_P * (48 * (γ_B + 1 / (2 * α * Real.log (N : ℝ)))))) =
      (C_Y_tot / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
      (C_coll * δ) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
      (C_edge + C_cn) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
      C_cut * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (2 : ℝ)) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [C_Y_tot, C_coll, C_edge, C_cn, C_cut, C_W, γ_B]; field_simp [hα0.ne', hL_pos.ne']; ring
  have hrem_le : 3 * C_rem * (N : ℝ) ^ (2 - θ) + (M_mult : ℝ) * (C_rem * (N : ℝ) ^ (2 - θ)) ≤ ((4 + (M_mult : ℝ)) * C_rem) * (N : ℝ) ^ (2 - θ) := by
    linarith [show 0 ≤ C_rem * (N : ℝ) ^ (2 - θ) by positivity]
  have hnsq1_eq : (1 + 1 + 2 * (J_B : ℝ)) * ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) = C_nsq1 * (N : ℝ) ^ (2 - 2 * α) := by dsimp only [C_nsq1]; ring
  have hnsq2_eq : (1 + 1 + 2 * (J_B : ℝ)) * ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) = C_nsq2 * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by dsimp only [C_nsq2]; ring
  have hlow_eq : (1 + 2 * (J_B : ℝ)) * ((M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) = C_low * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := rfl
  have hfin : (ε / 8) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) + (ε / 8) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (ε / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) + (ε / 8) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (ε / 8) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) + (ε / 12) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (ε / 12) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) + (ε / 12) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
      ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
  linarith only [htri7, halg, hrem_le, hnsq1_eq, hnsq2_eq, hlow_eq, hδ_coll, hY_tot, hN_ll, hN_log2, hN_rem, hN_nsq1, hN_nsq2, hN_low, hfin]

/-! ## Master Bridge Theorem `typeII_topSlice_of_dyadic` -/

private lemma bandA_all_depths_topSlice_bound
    (hDyadic : TypeIIDyadicConvDiffHyp)
    {α τ ε : ℝ} (hα0 : 0 < α) (hα_le : α ≤ 1 / 12000)
    (hτ0 : 0 < τ) (hτ_60 : τ ≤ 1 / 60) (h8τ : 8 * τ ≤ α) (hε : 0 < ε) (R : ℕ) :
    ∃ Y_min : ℕ, 24 ≤ Y_min ∧
      ∀ {Y : ℕ}, Y_min ≤ Y →
        ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          let X : ℕ := 3 * N ^ 3
          let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
          let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
          let z₀ : ℕ := ⌊X_R ^ α⌋₊
          let z_top : ℕ := buchstabZTop N
          ∀ r ∈ Finset.Icc 1 R,
            |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
              harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| ≤
              ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
  induction R with
  | zero =>
    exact ⟨24, le_rfl, fun {_} _ => ⟨16, le_rfl, fun _ _ r hr => by simp at hr⟩⟩
  | succ R ih =>
    obtain ⟨Y1, hY1, h1⟩ := ih
    have hstep : ∃ Y2 : ℕ, 24 ≤ Y2 ∧ ∀ {Y : ℕ}, Y2 ≤ Y → ∃ N2 : ℕ, 16 ≤ N2 ∧ ∀ N : ℕ, N2 ≤ N →
        let X : ℕ := 3 * N ^ 3
        let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
        let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
        let z₀ : ℕ := ⌊X_R ^ α⌋₊
        let z_top : ℕ := buchstabZTop N
        |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R (R + 1),
          harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| ≤
          ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      by_cases hR0 : R = 0
      · subst hR0; exact bandA_one_topSlice_bound hDyadic hα0 hα_le hτ0 hτ_60 h8τ hε
      · exact bandA_ge_two_topSlice_bound hDyadic hα0 hα_le hτ0 hτ_60 h8τ hε (by omega)
    obtain ⟨Y2, hY2, h2⟩ := hstep
    refine ⟨max Y1 Y2, le_trans hY1 (le_max_left _ _), fun {Y} hY => ?_⟩
    obtain ⟨N1, hN1, hb1⟩ := h1 (le_trans (le_max_left _ _) hY)
    obtain ⟨N2, hN2, hb2⟩ := h2 (le_trans (le_max_right _ _) hY)
    refine ⟨max N1 N2, le_trans hN1 (le_max_left _ _), fun N hN r hr => ?_⟩
    by_cases hrR : r ≤ R
    · exact hb1 N (le_trans (le_max_left _ _) hN) r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, hrR⟩)
    · have hreq : r = R + 1 := by have := (Finset.mem_Icc.mp hr).2; omega
      subst hreq; exact hb2 N (le_trans (le_max_right _ _) hN)

/-- **Master Buchstab-to-Dyadic Type II Bridge Theorem**:
    Derives `TypeIITopSliceCancellationHyp` directly from `TypeIIDyadicConvDiffHyp`. -/
theorem typeII_topSlice_of_dyadic
    (hDyadic : TypeIIDyadicConvDiffHyp) :
    TypeIITopSliceCancellationHyp := by
  intro α τ hα0 hα_le hτ0 hτ_60 h8τ ε hε Y₁ hY₁
  obtain ⟨Y_A, hYA24, hA⟩ := bandA_all_depths_topSlice_bound hDyadic hα0 hα_le hτ0 hτ_60 h8τ hε (⌊2 / (3 * α)⌋₊ + 2)
  obtain ⟨Y_B, hYB24, hB⟩ := bandB_two_topSlice_bound hDyadic hα0 hα_le hτ0 hτ_60 h8τ hε
  set Y : ℕ := max Y₁ (max Y_A Y_B)
  obtain ⟨N_A, hNA16, hbA⟩ := hA (le_trans (le_max_left _ _) (le_max_right Y₁ _))
  obtain ⟨N_B, hNB16, hbB⟩ := hB (le_trans (le_max_right _ _) (le_max_right Y₁ _))
  refine ⟨Y, le_max_left _ _, max N_A N_B, le_trans hNA16 (le_max_left _ _), fun N hN =>
    ⟨hbA N (le_trans (le_max_left _ _) hN), hbB N (le_trans (le_max_right _ _) hN)⟩⟩

end

end HeathBrown2001
