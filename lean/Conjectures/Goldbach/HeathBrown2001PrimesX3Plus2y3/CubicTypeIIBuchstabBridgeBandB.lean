import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIBuchstabBridgeCore

/-!
# Band A (`r = 1`) and Band B (`r = 2`) Helper Module for the Buchstab-to-Dyadic Bridge

Provides:
1. `bandA_one_topSlice_bound`: Band A depth `r = 1` cancellation via `hDyadic` (`r = 1`).
2. `gridB`, `bandB_swap_eq`, `bandB_B1_slice_eq`, `bandB_B2_slice_eq`, and `bandB_edge_strip_le`:
   the role-swap, prime/semiprime slice identities, and edge `m`-strip bounds powering
   `bandB_two_topSlice_bound` in `CubicTypeIIBuchstabBridge`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Band A Depth `r = 1` -/

private lemma bandA_one_slice_eq {N Y : ℕ} {α τ δ D : ℝ}
    (hα_le : α ≤ 1 / 12000) (hτ0 : 0 < τ) (hτ_60 : τ ≤ 1 / 60)
    (hG : BridgeGeom N Y α τ δ)
    (hD_lo : ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + τ) ≤ D)
    (h2D_hi : 2 * D ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - τ)) :
    let X : ℕ := 3 * N ^ 3
    let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
    let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
    let z₀ : ℕ := ⌊X_R ^ α⌋₊
    let z_top : ℕ := buchstabZTop N
    let U_lo : ℕ := ⌈X_R ^ ((1 : ℝ) / 2)⌉₊
    let M_set := primeProdSet 1 U_lo X
    (∑ d ∈ (buchstabTypeIIBandA z₀ z_top τ X_R 1).filter (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac) =
    (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (X / m) (zStar D)).filter (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        idealDiffWeight N Y (m * d) *
          (if ∃ u ∈ ({1} : Finset ℕ), ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)) -
    (∑ d ∈ (buchstabTypeIIBandA z₀ z_top τ X_R 1).filter (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        ∑ m ∈ M_set.filter (fun m => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)) := by
  intro X X_R V_lo z₀ z_top U_lo M_set
  have hXpos : 0 < X_R := by linarith [hG.hX1]
  have hD_ge1 : 1 ≤ D := le_trans (Real.one_le_rpow hG.hX1 (by positivity)) hD_lo
  have hD_leX : D ≤ X_R := by
    have h1 := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show (1 : ℝ) / 2 - τ ≤ 1 by linarith)) (Real.rpow_one X_R).le
    linarith
  have hzStar_lt : zStar D < z₀ := hG.hzStar_lt hD_ge1 hD_leX
  have hz₀_le_D : (z₀ : ℝ) ≤ D :=
    le_trans (Nat.floor_le (by positivity)) (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) hD_lo)
  set D_good := (buchstabTypeIIBandA z₀ z_top τ X_R 1).filter (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)
  have hD_iff : ∀ d : ℕ, d ∈ D_good ↔
      1 ≤ d ∧ d ≤ X ∧ D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D ∧
      (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ d) ∧
      (∃ u ∈ ({1} : Finset ℕ), ∃ p : ℕ, p.Prime ∧ d = u * p) := by
    intro d; constructor
    · intro hd
      have ⟨hdA, hlo, hhi⟩ := Finset.mem_filter.mp hd
      have hdP := (Finset.mem_filter.mp (Finset.mem_filter.mp hdA).1).1
      have ⟨hd1, _, hsq, hcard, hpf⟩ := mem_primeProdSet_iff.mp hdP
      have hpr : d.Prime := by
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
        have hdp : d = p := by have := Nat.prod_primeFactors_of_squarefree hsq; rw [hp, Finset.prod_singleton] at this; exact this.symm
        rw [hdp]; exact Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
      have hdX : d ≤ X := by
        have h1 : (d : ℝ) ≤ X_R := le_trans hhi (le_trans h2D_hi
          (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (Real.rpow_one X_R).le))
        dsimp only [X, X_R] at h1 ⊢; exact_mod_cast h1
      exact ⟨hd1, hdX, hlo, hhi, fun q hq hq_lt hqd => by
          have := (hpf q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)).1; omega,
        ⟨1, Finset.mem_singleton_self 1, d, hpr, (one_mul d).symm⟩⟩
    · rintro ⟨_, _, hlo, hhi, _, u, hu1, p, hp, rfl⟩
      rw [Finset.mem_singleton] at hu1; subst hu1; rw [one_mul] at hlo hhi ⊢
      have hp_z0 : z₀ ≤ p := by exact_mod_cast (lt_of_le_of_lt hz₀_le_D hlo).le
      have hp_ztop : p ≤ z_top - 1 := by exact_mod_cast le_trans hhi (le_trans h2D_hi hG.hztop_ge_half)
      have hp_P1 : p ∈ primeProdSet 1 z₀ (z_top - 1) := mem_primeProdSet_iff.mpr
        ⟨hp.one_le, by simpa using hp_ztop, hp.squarefree, by rw [hp.primeFactors, Finset.card_singleton],
         fun q hq => by rw [hp.primeFactors, Finset.mem_singleton] at hq; subst hq; exact ⟨hp_z0, hp_ztop⟩⟩
      have h1_lt : (1 : ℝ) < X_R ^ ((1 : ℝ) / 3 - τ) := by
        linarith [hG.hXτ2_ge8, Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ (1 : ℝ) / 3 - τ by linarith)]
      have hp_leaf : p ∈ buchstabLeafSet z₀ z_top (X_R ^ ((1 : ℝ) / 3 - τ)) 1 := Finset.mem_filter.mpr
        ⟨hp_P1, by rw [hp.minFac_eq, Nat.div_self hp.pos]; simpa using h1_lt,
         le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (le_trans hD_lo hlo.le)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_leaf, le_trans hD_lo hlo.le, le_trans hhi h2D_hi⟩, hlo, hhi⟩
  rw [dyadic_conv_sum_eq_swap (idealDiffWeight N Y) M_set {1} D_good
    (fun m hm => (mem_primeProdSet_iff.mp hm).1) hD_iff]
  have hmatch : ∀ d ∈ D_good,
      harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac =
      (∑ m ∈ M_set.filter (fun m => d * m ≤ X), idealDiffWeight N Y (d * m)) -
      (∑ m ∈ M_set.filter (fun m => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)) := by
    intro d hd
    have hsplit := (Finset.sum_filter_add_sum_filter_not (M_set.filter (fun m => d * m ≤ X))
      (fun m => V_lo < ((d * m : ℕ) : ℝ)) (fun m => idealDiffWeight N Y (d * m))).symm
    rw [show (M_set.filter (fun m => d * m ≤ X)).filter (fun m => ¬ V_lo < ((d * m : ℕ) : ℝ)) =
      M_set.filter (fun m => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)) by ext m; simp [and_assoc]] at hsplit
    suffices htop : (harmanSiftSet (X / d) d.minFac).filter (fun m => V_lo < ((d * m : ℕ) : ℝ)) =
        (M_set.filter (fun m => d * m ≤ X)).filter (fun m => V_lo < ((d * m : ℕ) : ℝ)) by
      unfold harmanSiftSumTop; rw [htop]; linarith
    have ⟨_, _, hlo, hhi, _, u, hu1, _, hp_pr', hdeq⟩ := (hD_iff d).mp hd
    rw [Finset.mem_singleton] at hu1; subst hu1; rw [one_mul] at hdeq
    have hd_pr : d.Prime := hdeq ▸ hp_pr'
    rw [hd_pr.minFac_eq]; ext m; simp only [M_set, Finset.mem_filter, mem_harmanSiftSet_iff, mem_primeProdSet_iff]
    constructor
    · rintro ⟨⟨hm1, hm_div, hm_rough⟩, hm_top⟩
      have hdm_le : d * m ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pr.pos).mp hm_div
      have hm_le_X : m ≤ X := le_trans (Nat.le_mul_of_pos_left m hd_pr.pos) hdm_le
      have hm_gt_half : (U_lo : ℝ) ≤ (m : ℝ) := by
        have hlog_pos : 0 < (Real.log X_R) ^ (4 : ℕ) := by
          have := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ 1 by linarith)) (Real.rpow_one X_R).le
          exact pow_pos (Real.log_pos (by linarith [hG.hXτ2_ge8])) 4
        have hV_ge : 4 * X_R ^ (1 - τ / 2) ≤ V_lo := by
          dsimp only [V_lo]; rw [le_div_iff₀ hlog_pos]
          have h1 := mul_le_mul_of_nonneg_left hG.hlog4_le (Real.rpow_nonneg hXpos.le (1 - τ / 2))
          have h2 : X_R ^ (1 - τ / 2) * X_R ^ (τ / 2) = X_R := by rw [← Real.rpow_add hXpos]; ring_nf; exact Real.rpow_one X_R
          linarith
        have hdm_gt : 4 * X_R ^ (1 - τ / 2) < (d : ℝ) * (m : ℝ) := by push_cast at hm_top; linarith
        have hd_le_half : (d : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 - τ) := le_trans hhi h2D_hi
        have hm_gt2 : 4 * X_R ^ ((1 : ℝ) / 2 + τ / 2) < (m : ℝ) := by
          have hprod : X_R ^ ((1 : ℝ) / 2 - τ) * X_R ^ ((1 : ℝ) / 2 + τ / 2) = X_R ^ (1 - τ / 2) := by rw [← Real.rpow_add hXpos]; congr 1; ring
          nlinarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 2 - τ), Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 2 + τ / 2)]
        have hc := Nat.ceil_lt_add_one (show 0 ≤ X_R ^ ((1 : ℝ) / 2) by positivity)
        have h1 := Real.rpow_le_rpow_of_exponent_le hG.hX1 (show (1 : ℝ) / 2 ≤ (1 : ℝ) / 2 + τ / 2 by linarith)
        have hge1 := Real.one_le_rpow hG.hX1 (show (0 : ℝ) ≤ (1 : ℝ) / 2 + τ / 2 by positivity)
        linarith
      have hm_ne1 : m ≠ 1 := by
        intro h1; subst h1
        have := Nat.le_ceil (X_R ^ ((1 : ℝ) / 2))
        have := Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ (1 : ℝ) / 2 by linarith)
        have h1le : (U_lo : ℝ) ≤ (1 : ℝ) := by simpa using hm_gt_half
        linarith [hG.hXτ2_ge8]
      have hm_pr : m.Prime := by
        set q := m.minFac; have hq_pr := Nat.minFac_prime hm_ne1; have hq_dvd := Nat.minFac_dvd m
        have hq_ge : d ≤ q := by by_contra hlt; push Not at hlt; exact hm_rough q hq_pr hlt hq_dvd
        set r' := m / q; have hm_eq : m = q * r' := (Nat.mul_div_cancel' hq_dvd).symm
        by_cases hr1 : r' = 1
        · rw [hm_eq, hr1, mul_one]; exact hq_pr
        · exfalso
          have hr_pos : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd hm1 hq_dvd) hq_pr.pos
          have hr_ge : d ≤ r' := by
            have hge : d ≤ r'.minFac := by
              by_contra hlt; push Not at hlt
              exact hm_rough _ (Nat.minFac_prime hr1) hlt (dvd_trans (Nat.minFac_dvd r') ⟨q, by rw [hm_eq, mul_comm]⟩)
            exact le_trans hge (Nat.minFac_le hr_pos)
          have hd3 : (d : ℝ) ^ 3 ≤ X_R := by
            have hnat : d ^ 3 ≤ X := calc d ^ 3 = d * (d * d) := by ring
              _ ≤ d * (q * r') := Nat.mul_le_mul_left d (Nat.mul_le_mul hq_ge hr_ge)
              _ = d * m := by rw [← hm_eq]
              _ ≤ X := hdm_le
            dsimp only [X, X_R] at hnat ⊢; exact_mod_cast hnat
          have hpow3 : X_R ^ (1 + 3 * τ) < (d : ℝ) ^ 3 := by
            have h1 : (X_R ^ ((1 : ℝ) / 3 + τ)) ^ (3 : ℕ) < (d : ℝ) ^ (3 : ℕ) :=
              pow_lt_pow_left₀ (lt_of_le_of_lt hD_lo hlo) (by positivity) (by norm_num)
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le] at h1; convert h1 using 2; push_cast; ring
          have hX_lt : X_R < X_R ^ (1 + 3 * τ) := by
            have h1 : X_R ^ (1 + 3 * τ) = X_R * X_R ^ (3 * τ) := by rw [Real.rpow_add hXpos, Real.rpow_one]
            have h2 := le_trans hG.hXτ2_ge8 (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ 3 * τ by linarith))
            nlinarith
          linarith
      exact ⟨⟨⟨hm1, by simpa using hm_le_X, hm_pr.squarefree, by rw [hm_pr.primeFactors, Finset.card_singleton],
        fun q hq => by rw [hm_pr.primeFactors, Finset.mem_singleton] at hq; subst hq; exact ⟨by exact_mod_cast hm_gt_half, hm_le_X⟩⟩, hdm_le⟩, hm_top⟩
    · rintro ⟨⟨⟨hm1, _, _, _, hpf⟩, hdm_le⟩, hm_top⟩
      refine ⟨⟨hm1, (Nat.le_div_iff_mul_le hd_pr.pos).mpr (by rwa [mul_comm]), fun q hq hqd hqm => ?_⟩, hm_top⟩
      have hqR : (U_lo : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hpf q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)).1
      have hd_lt_U : (d : ℝ) < (U_lo : ℝ) := by
        have h1 : (d : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 - τ) := le_trans hhi h2D_hi
        have hprod : X_R ^ ((1 : ℝ) / 2 - τ) * X_R ^ τ = X_R ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hXpos]; congr 1; ring
        have hτ2 := le_trans hG.hXτ2_ge8 (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ τ by linarith))
        have hpos1 := Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 2 - τ)
        have h3 := Nat.le_ceil (X_R ^ ((1 : ℝ) / 2))
        nlinarith
      have hqdR : (q : ℝ) < (d : ℝ) := by exact_mod_cast hqd
      linarith
  rw [Finset.sum_congr rfl hmatch, Finset.sum_sub_distrib]

set_option maxHeartbeats 600000 in
theorem bandA_one_topSlice_bound
    (hDyadic : TypeIIDyadicConvDiffHyp)
    {α τ ε : ℝ} (hα0 : 0 < α) (hα_le : α ≤ 1 / 12000)
    (hτ0 : 0 < τ) (hτ_60 : τ ≤ 1 / 60) (_h8τ : 8 * τ ≤ α) (hε : 0 < ε) :
    ∃ Y_min : ℕ, 24 ≤ Y_min ∧
      ∀ {Y : ℕ}, Y_min ≤ Y →
        ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          let X : ℕ := 3 * N ^ 3
          let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
          let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
          let z₀ : ℕ := ⌊X_R ^ α⌋₊
          let z_top : ℕ := buchstabZTop N
          |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R 1,
            harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| ≤
            ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
  obtain ⟨Y₀, C_Y, hY₀24, hCY_pos, hDyad1⟩ := hDyadic (τ := τ) hτ0 (by linarith) (r := 1) le_rfl
  obtain ⟨C_strip, hCstrip_pos, hStrip⟩ := exists_multi_brun_thin_strip_upper_ab
  obtain ⟨C_web, hCweb_pos, hWeb⟩ := weber_ideal_count
  set Y_min : ℕ := max Y₀ (⌈8 * C_Y / (ε / 4)⌉₊ + 1)
  refine ⟨Y_min, le_trans hY₀24 (le_max_left _ _), fun {Y} hY_ge => ?_⟩
  have hY₀_le : Y₀ ≤ Y := le_trans (le_max_left _ _) hY_ge
  have hY24 : 24 ≤ Y := le_trans hY₀24 hY₀_le
  obtain ⟨C_N, N_dyad, hCN_pos, _, hDyad1_N⟩ := hDyad1 hY₀_le
  obtain ⟨C_rem, θ, N_st, hCrem_pos, hθ_pos, _, hSt_N⟩ := hStrip hY24 hα0 hα_le
  obtain ⟨N_geom, _, hGeom⟩ := exists_bridge_geom hα0 hα_le hτ0 hτ_60 (δ := α / 4) (by positivity) le_rfl hY24
  set C_edge : ℝ := (2 * C_strip / α) * (2 * (Real.exp 48 * (2 / α) ^ (48 : ℕ) * (24 * (Real.log 2 + 1) / α)))
  obtain ⟨N_e1, _, hNe1⟩ := bridge_eventually_div_log_rpow_le C_edge (p := 2) (ε := ε / 8) (by norm_num) (by positivity)
  obtain ⟨N_e2, _, hNe2⟩ := bridge_eventually_rpow_le_div_log C_rem (η := θ) (ε := ε / 8) hθ_pos (by positivity)
  set C_low : ℝ := ((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))
  obtain ⟨N_low, _, hNlow⟩ := bridge_eventually_div_log_rpow_le C_low (p := (8 : ℝ) / 3) (ε := ε / 4) (by norm_num) (by positivity)
  obtain ⟨N_cn, _, hNcn⟩ := bridge_eventually_log_add_one_sq_div_log_sq_le (16 * C_N) (ε := ε / 4) (by positivity)
  set N₀ : ℕ := max (max (max N_dyad N_st) (max N_geom N_cn)) (max (max N_e1 N_e2) (max N_low 16))
  refine ⟨N₀, le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), fun N hN => ?_⟩
  intro X X_R V_lo z₀ z_top
  have hN_L := le_trans (le_max_left _ _) hN
  have hN_R := le_trans (le_max_right _ _) hN
  have hG := hGeom N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_L))
  have hN16 : 16 ≤ N := hG.hN16
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hXpos : 0 < X_R := by linarith [hG.hX1]
  set A : ℝ := X_R ^ ((1 : ℝ) / 3 + τ)
  set B : ℝ := X_R ^ ((1 : ℝ) / 2 - τ)
  have hA1 : 1 ≤ A := Real.one_le_rpow hG.hX1 (by positivity)
  have hApos : 0 < A := by linarith
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)
  have hBX : B ≤ X_R := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (Real.rpow_one X_R).le
  set T : ℕ := ⌊Real.log (B / A) / Real.log 2⌋₊
  have ⟨hAT_le, hB_lt, hT_slices⟩ := dyadic_slice_count_props hApos hAB
  have hT_le_L : (T : ℝ) ≤ 8 * Real.log (N : ℝ) := dyadic_slice_count_le_log hN16 hA1 hAB hBX
  set BA1 := buchstabTypeIIBandA z₀ z_top τ X_R 1
  set D_core := BA1.filter (fun d : ℕ => A < (d : ℝ) ∧ (d : ℝ) ≤ A * (2 : ℝ) ^ T)
  set D_edge := BA1.filter (fun d : ℕ => ¬ (A < (d : ℝ) ∧ (d : ℝ) ≤ A * (2 : ℝ) ^ T))
  have hsplit_BA := (Finset.sum_filter_add_sum_filter_not BA1
    (fun d : ℕ => A < (d : ℝ) ∧ (d : ℝ) ≤ A * (2 : ℝ) ^ T)
    (fun d => harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)).symm
  have hedge_bd : |∑ d ∈ D_edge, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| ≤
      (ε / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have hmb := abs_sum_pairs_le_multi_brun hCstrip_pos hα0 hN16 hG.hYz₀
      (hSt_N N (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN_L)))
      (Dset := D_edge) (M := fun d => (harmanSiftSet (X / d) d.minFac).filter (fun m => V_lo < ((d * m : ℕ) : ℝ)))
      (fun d hd => by
        have ⟨hdL, _, hd_leB⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
        have ⟨hd1, _, hsq, _, hpf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp hdL).1
        exact ⟨hd1, le_trans hd_leB (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) hG.hXhalf_N85), hsq, fun p hp => (hpf p hp).1⟩)
      (fun d hd m hm => by
        have hmf_ge := (minFac_mem_of_mem_primeProdSet le_rfl (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1).2.2.1
        have ⟨hm1, hmle, hrough⟩ := mem_harmanSiftSet_iff.mp (Finset.mem_filter.mp hm).1
        exact mem_harmanSiftSet_iff.mpr ⟨hm1, hmle, fun q hq hqz => hrough q hq (lt_of_lt_of_le hqz hmf_ge)⟩)
    set S1 := (primeProdSet 1 z₀ (z_top - 1)).filter (fun d : ℕ => A ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * A)
    set S2 := (primeProdSet 1 z₀ (z_top - 1)).filter (fun d : ℕ => B / 2 ≤ (d : ℝ) ∧ (d : ℝ) ≤ B)
    have hsub_union : D_edge ⊆ S1 ∪ S2 := fun d hd => by
      have ⟨hdA, hnot⟩ := Finset.mem_filter.mp hd; have ⟨hdL, hgeA, hleB⟩ := Finset.mem_filter.mp hdA
      have hdP := (Finset.mem_filter.mp hdL).1
      by_cases hgtA : A < (d : ℝ)
      · have hgtAT : A * (2 : ℝ) ^ T < (d : ℝ) := by by_contra h; push Not at h; exact hnot ⟨hgtA, h⟩
        have : B < 2 * (A * (2 : ℝ) ^ T) := by linarith [show A * (2 : ℝ) ^ (T + 1) = 2 * (A * (2 : ℝ) ^ T) by rw [pow_succ]; ring]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdP, by linarith, hleB⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdP, hgeA, by linarith⟩)
    have hW_edge : ∑ d ∈ D_edge, buchstabW6 d ≤ 2 * (Real.exp 48 * (2 / α) ^ (48 : ℕ) * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ)))) := by
      have hz2 : 2 ≤ z₀ := by have := hG.hYz₀; dsimp only [z₀, X_R]; omega
      have h1 := sum_buchstabW6_band_le (N := N) (z₀ := z₀) (P_hi := z_top - 1) (r := 1) le_rfl hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4 hApos (by norm_num : (1 : ℝ) ≤ 2) le_rfl
      have h2 := sum_buchstabW6_band_le (N := N) (z₀ := z₀) (P_hi := z_top - 1) (r := 1) le_rfl hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4 (show 0 < B / 2 by positivity) (by norm_num : (1 : ℝ) ≤ 2) (by ring_nf; exact le_rfl)
      have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := buchstabW6)
      have hnn : 0 ≤ ∑ d ∈ S1 ∩ S2, buchstabW6 d := Finset.sum_nonneg fun _ _ => buchstabW6_nonneg _
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := buchstabW6) hsub_union fun d _ _ => buchstabW6_nonneg d
      linarith
    have hmon := mul_le_mul_of_nonneg_left hW_edge (show 0 ≤ (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) by positivity)
    have he1 := hNe1 N (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN_R))
    have he2 := hNe2 N (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN_R))
    have hrew : (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
          (2 * (Real.exp 48 * (2 / α) ^ (48 : ℕ) * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ))))) =
        C_edge * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (2 : ℝ)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [C_edge]; field_simp [hα0.ne', hL_pos.ne']; push_cast; ring
    rw [hrew] at hmon; unfold harmanSiftSumTop; dsimp only [X, X_R, z₀] at hmb ⊢
    linarith [show ε / 8 * (N : ℝ) ^ 2 / Real.log (N : ℝ) + ε / 8 * (N : ℝ) ^ 2 / Real.log (N : ℝ) = ε / 4 * (N : ℝ) ^ 2 / Real.log (N : ℝ) by ring]
  set U_lo : ℕ := ⌈X_R ^ ((1 : ℝ) / 2)⌉₊
  set M_set := primeProdSet 1 U_lo X
  have hcore_eq : ∑ d ∈ D_core, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac =
      (∑ t ∈ Finset.range T,
        ∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (X / m) (zStar (A * (2 : ℝ) ^ t))).filter
            (fun d : ℕ => A * (2 : ℝ) ^ t < (d : ℝ) ∧ (d : ℝ) ≤ 2 * (A * (2 : ℝ) ^ t)),
          idealDiffWeight N Y (m * d) * (if ∃ u ∈ ({1} : Finset ℕ), ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)) -
      (∑ d ∈ D_core, ∑ m ∈ M_set.filter (fun m => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)) := by
    rw [sum_dyadic_partition (S := BA1) hApos T (fun d => harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)]
    rw [Finset.sum_congr rfl (fun t ht => by
      have ⟨hlo, hhi⟩ := hT_slices t (Finset.mem_range.mp ht); exact bandA_one_slice_eq hα_le hτ0 hτ_60 hG hlo hhi), Finset.sum_sub_distrib]
    congr 1
    exact (sum_dyadic_partition (S := BA1) hApos T
      (fun d => ∑ m ∈ M_set.filter (fun m => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m))).symm
  have hlow_bd : |∑ d ∈ D_core, ∑ m ∈ M_set.filter (fun m => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)),
      idealDiffWeight N Y (d * m)| ≤ (ε / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have hD_sub : D_core ⊆ primeProdSet 1 z₀ X := fun d hd => by
      have ⟨hd1, hdle, hsq, hcard, hpf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
      have hzt_X : z_top - 1 ≤ X := by rw [show z_top - 1 = Nat.sqrt (3 * N ^ 3) by dsimp only [z_top]; unfold buchstabZTop; omega]; exact Nat.sqrt_le_self _
      exact mem_primeProdSet_iff.mpr ⟨hd1, by rw [pow_one] at hdle ⊢; exact le_trans hdle hzt_X, hsq, hcard, fun p hp => ⟨(hpf p hp).1, le_trans (hpf p hp).2 hzt_X⟩⟩
    exact le_trans (abs_sum_lowSlice_of_subset_primeProdSet hα0 hN16 hCweb_pos hWeb hG.hz₀_lo hD_sub
      (M := fun d => M_set.filter (fun m => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)))
      (fun d _ m hm => ⟨(mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm).1).1, not_lt.mp (Finset.mem_filter.mp hm).2.2⟩))
      (hNlow N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_R)))
  have hdyad_bd : |∑ t ∈ Finset.range T,
      ∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (X / m) (zStar (A * (2 : ℝ) ^ t))).filter
          (fun d : ℕ => A * (2 : ℝ) ^ t < (d : ℝ) ∧ (d : ℝ) ≤ 2 * (A * (2 : ℝ) ^ t)),
        idealDiffWeight N Y (m * d) * (if ∃ u ∈ ({1} : Finset ℕ), ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)| ≤
      (ε / 2) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have hper_t : ∀ t ∈ Finset.range T,
        |∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (X / m) (zStar (A * (2 : ℝ) ^ t))).filter
            (fun d : ℕ => A * (2 : ℝ) ^ t < (d : ℝ) ∧ (d : ℝ) ≤ 2 * (A * (2 : ℝ) ^ t)),
          idealDiffWeight N Y (m * d) * (if ∃ u ∈ ({1} : Finset ℕ), ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)| ≤
        C_Y * (1 / (Y : ℝ)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
        2 * C_N * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) := by
      intro t ht; set D := A * (2 : ℝ) ^ t
      have ⟨hD_lo, h2D_hi⟩ := hT_slices t (Finset.mem_range.mp ht)
      have hD_hi : D ≤ B := by linarith [show 0 < D by positivity]
      have hU_lo_ge : X_R ^ (2 * τ) ≤ (U_lo : ℝ) := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (Nat.le_ceil _)
      have hU_lo_hi : (U_lo : ℝ) ≤ V_lo / (2 * D) := by
        have hlog_pos : 0 < (Real.log X_R) ^ (4 : ℕ) := by
          have := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ 1 by linarith)) (Real.rpow_one X_R).le
          exact pow_pos (Real.log_pos (by linarith [hG.hXτ2_ge8])) 4
        have hV_ge : 4 * X_R ^ (1 - τ / 2) ≤ V_lo := by
          dsimp only [V_lo]; rw [le_div_iff₀ hlog_pos]
          have h1 := mul_le_mul_of_nonneg_left hG.hlog4_le (Real.rpow_nonneg hXpos.le (1 - τ / 2))
          have h2 : X_R ^ (1 - τ / 2) * X_R ^ (τ / 2) = X_R := by rw [← Real.rpow_add hXpos]; ring_nf; exact Real.rpow_one X_R
          linarith
        rw [le_div_iff₀ (show 0 < 2 * D by positivity)]
        have hc : (U_lo : ℝ) ≤ 2 * X_R ^ ((1 : ℝ) / 2) := by
          linarith [Nat.ceil_lt_add_one (show 0 ≤ X_R ^ ((1 : ℝ) / 2) by positivity), Real.one_le_rpow hG.hX1 (show (0 : ℝ) ≤ (1 : ℝ) / 2 by positivity)]
        have hprod : X_R ^ ((1 : ℝ) / 2) * X_R ^ ((1 : ℝ) / 2 - τ) = X_R ^ (1 - τ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
        have h1m := Real.rpow_le_rpow_of_exponent_le hG.hX1 (show 1 - τ ≤ 1 - τ / 2 by linarith)
        calc (U_lo : ℝ) * (2 * D) ≤ (2 * X_R ^ ((1 : ℝ) / 2)) * X_R ^ ((1 : ℝ) / 2 - τ) := mul_le_mul hc h2D_hi (by positivity) (by positivity)
          _ = 2 * X_R ^ (1 - τ) := by linarith
          _ ≤ 4 * X_R ^ (1 - τ / 2) := by linarith [Real.rpow_pos_of_pos hXpos (1 - τ / 2)]
          _ ≤ V_lo := hV_ge
      have hS1 : ∀ u ∈ ({1} : Finset ℕ), 1 ≤ u ∧ (u : ℝ) ≤ D / D ^ (2 * τ) ∧
          (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ u) ∧ (∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ)) := by
        intro u hu; rw [Finset.mem_singleton] at hu; subst hu
        refine ⟨le_rfl, ?_, fun q hq _ hqd => hq.not_dvd_one hqd, fun q hq hqd => absurd hqd hq.not_dvd_one⟩
        have hD1 : 1 ≤ D := le_trans hA1 hD_lo
        rw [Nat.cast_one, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _), one_mul]
        exact le_trans (Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)) (Real.rpow_one D).le
      have hdy := hDyad1_N N (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN_L))
        hD_lo hD_hi hU_lo_ge le_rfl (fun _ => ⟨hU_lo_hi, div_le_self hXpos.le (le_trans hA1 hD_lo)⟩) {1} hS1
      set S_A0 : ℝ := ∑ α₀ ∈ (fundDomainFinset (D / D ^ (2 * τ))).filter (fun α₀ => α₀.norm.natAbs ∈ ({1} : Finset ℕ)), (1 : ℝ) / (α₀.norm.natAbs : ℝ)
      have hSA0_le1 : S_A0 ≤ 1 := S_A0_singleton_one_le_one (D / D ^ (2 * τ))
      have h1 : C_Y * (1 / (Y : ℝ)) * S_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) ≤
          C_Y * (1 / (Y : ℝ)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSA0_le1 (show 0 ≤ C_Y * (1 / (Y : ℝ)) by positivity)) (show 0 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 by positivity)
        linarith
      have h2 : C_N * (S_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) ≤
          2 * C_N * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show S_A0 + 1 ≤ 2 by linarith) hCN_pos.le) (show 0 ≤ (N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3 by positivity)
        linarith
      exact le_trans hdy (add_le_add h1 h2)
    have hsum_t : |∑ t ∈ Finset.range T, _| ≤
        (T : ℝ) * (C_Y * (1 / (Y : ℝ)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
          2 * C_N * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3)) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum hper_t) (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have hT_mul : (T : ℝ) * (C_Y * (1 / (Y : ℝ)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
          2 * C_N * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3)) ≤
        (8 * C_Y / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
        (16 * C_N) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hT_le_L (show 0 ≤ C_Y * (1 / (Y : ℝ)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
          2 * C_N * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) by positivity)
      have heq : (8 * Real.log (N : ℝ)) * (C_Y * (1 / (Y : ℝ)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
            2 * C_N * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3)) =
          (8 * C_Y / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
          (16 * C_N) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
        field_simp [hL_pos.ne']; ring
      linarith
    have hY_coeff : 8 * C_Y / (Y : ℝ) ≤ ε / 4 := by
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      have h1 : 8 * C_Y / (ε / 4) ≤ (Y : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hY_ge))
      rw [div_le_iff₀ hYpos]; have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε / 4 by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    have hp1 : (8 * C_Y / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) ≤ (ε / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      rw [show (ε / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) = (ε / 4) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right hY_coeff (by positivity)
    have hp2 := hNcn N (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_L))
    linarith [show ε / 4 * (N : ℝ) ^ 2 / Real.log (N : ℝ) + ε / 4 * (N : ℝ) ^ 2 / Real.log (N : ℝ) = ε / 2 * (N : ℝ) ^ 2 / Real.log (N : ℝ) by ring]
  have habs3 : ∀ a b c : ℝ, |(a - b) + c| ≤ |a| + |b| + |c| := fun a b c => by linarith [abs_add_le (a - b) c, abs_sub a b]
  rw [hsplit_BA, hcore_eq]
  have htri3 := le_trans (habs3 _ _ _) (add_le_add (add_le_add hdyad_bd hlow_bd) hedge_bd)
  linarith only [htri3, show ε / 2 * (N : ℝ) ^ 2 / Real.log (N : ℝ) + ε / 4 * (N : ℝ) ^ 2 / Real.log (N : ℝ) + ε / 4 * (N : ℝ) ^ 2 / Real.log (N : ℝ) = ε * (N : ℝ) ^ 2 / Real.log (N : ℝ) by ring]

/-! ## Section 2: Band B (`r = 2`) Role Swap, Slice Identities & Edge Bound -/

def gridB (X_R : ℝ) (a_B : ℕ) (τ δ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (a_B : ℝ) - 1 / 2 else X_R ^ ((1 : ℝ) / 6 + 2 * τ + (j : ℝ) * δ)

lemma bandB_swap_eq {N Y : ℕ} {α τ δ : ℝ}
    (_hα_le : α ≤ 1 / 12000) (hτ0 : 0 < τ) (hτ_60 : τ ≤ 1 / 60) (hG : BridgeGeom N Y α τ δ) :
    let X : ℕ := 3 * N ^ 3
    let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
    let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
    let z₀ : ℕ := ⌊X_R ^ α⌋₊
    let z_top : ℕ := buchstabZTop N
    let a_B : ℕ := ⌊X_R ^ ((1 : ℝ) / 6 + 2 * τ)⌋₊ + 1
    let BB2 := buchstabTypeIIBandB z₀ z_top τ X_R 2
    let M1 := (primeProdSet 1 a_B (z_top - 1)).filter
      (fun m : ℕ => X_R ^ ((1 : ℝ) / 3 + τ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 - τ))
    let M2 := (primeProdSet 2 a_B (z_top - 1)).filter
      (fun m : ℕ => X_R ^ ((1 : ℝ) / 3 + τ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 - τ))
    (∑ d ∈ BB2, ∑ m ∈ ((harmanSiftSet (X / d) d.minFac).filter (fun m => V_lo < ((d * m : ℕ) : ℝ))).filter
        (fun m => Squarefree (d * m)), idealDiffWeight N Y (d * m)) =
    (∑ m ∈ M1, ∑ d ∈ BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac),
        idealDiffWeight N Y (d * m)) +
    (∑ m ∈ M2, ∑ d ∈ BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac),
        idealDiffWeight N Y (d * m)) := by
  intro X X_R V_lo z₀ z_top a_B BB2 M1 M2
  have hXpos : 0 < X_R := by linarith [hG.hX1]
  have hlog_le : (Real.log X_R) ^ (4 : ℕ) ≤ X_R ^ τ := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ τ by linarith)
    linarith [hG.hlog4_le, pow_nonneg (Real.log_nonneg hG.hX1) 4]
  have hdisj : Disjoint M1 M2 := by
    rw [Finset.disjoint_left]; intro m h1 h2
    have c1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp h1).1).2.2.2.1
    have c2 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp h2).1).2.2.2.1; omega
  rw [← Finset.sum_union hdisj]
  set M_all := M1 ∪ M2
  have hinner : ∀ d ∈ BB2,
      ((harmanSiftSet (X / d) d.minFac).filter (fun m => V_lo < ((d * m : ℕ) : ℝ))).filter (fun m => Squarefree (d * m)) =
      M_all.filter (fun m => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac) := by
    intro d hd
    have ⟨hdL, hd_gt⟩ := Finset.mem_filter.mp hd
    have ⟨hdP, hdiv_lt, _⟩ := Finset.mem_filter.mp hdL
    have ⟨hd1, _, _, _, _⟩ := mem_primeProdSet_iff.mp hdP
    have hdmf_ge_aB : a_B ≤ d.minFac := by
      have hmul : ((d / d.minFac : ℕ) : ℝ) * (d.minFac : ℝ) = (d : ℝ) := by exact_mod_cast Nat.div_mul_cancel (Nat.minFac_dvd d)
      have hprod : X_R ^ ((1 : ℝ) / 3 - τ) * X_R ^ ((1 : ℝ) / 6 + 2 * τ) = X_R ^ ((1 : ℝ) / 2 + τ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
      exact (Nat.floor_lt (by positivity)).mpr (by nlinarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 6 + 2 * τ), Nat.cast_nonneg (α := ℝ) (d / d.minFac)])
    ext m; simp only [Finset.mem_filter, mem_harmanSiftSet_iff]
    constructor
    · rintro ⟨⟨⟨hm1, hm_div, hm_rough⟩, htop⟩, hsq⟩
      have hdm : d * m ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hm_div
      have ⟨hm_lo, hm_hi⟩ := mem_typeII_regime_of_bandB_topSlice hτ0 (by have := hG.hN16; omega) hlog_le hd
        (Finset.mem_filter.mpr ⟨mem_harmanSiftSet_iff.mpr ⟨hm1, hm_div, hm_rough⟩, htop⟩)
      have hm_ne1 : m ≠ 1 := by
        intro h1; subst h1
        have h8 : (8 : ℝ) ≤ X_R ^ ((1 : ℝ) / 3 + τ) := le_trans hG.hXτ2_ge8 (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ (1 : ℝ) / 3 + τ by linarith))
        rw [Nat.cast_one] at hm_lo; linarith
      have hmf_ge : d.minFac ≤ m.minFac := by
        by_contra hlt; push Not at hlt; exact hm_rough m.minFac (Nat.minFac_prime hm_ne1) hlt (Nat.minFac_dvd m)
      have hsq_m : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_left m d)
      have hm_le_zt : m ≤ z_top - 1 := by exact_mod_cast le_trans hm_hi hG.hztop_ge_half
      have hm_pf : ∀ q ∈ m.primeFactors, a_B ≤ q ∧ q ≤ z_top - 1 := fun q hq => by
        have hq_pr := Nat.prime_of_mem_primeFactors hq; have hq_dvd := Nat.dvd_of_mem_primeFactors hq
        exact ⟨le_trans hdmf_ge_aB (le_trans hmf_ge (Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd)),
          le_trans (Nat.le_of_dvd hm1 hq_dvd) hm_le_zt⟩
      have hcard_ge1 : 1 ≤ m.primeFactors.card :=
        Finset.card_pos.mpr ⟨m.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm_ne1, Nat.minFac_dvd m, by omega⟩⟩
      have hcard_le2 : m.primeFactors.card ≤ 2 := by
        by_contra hgt; push Not at hgt
        have hpow_nat : a_B ^ 3 ≤ m := by
          calc a_B ^ 3 ≤ a_B ^ m.primeFactors.card := Nat.pow_le_pow_right (by omega) hgt
            _ = ∏ _q ∈ m.primeFactors, a_B := (Finset.prod_const a_B).symm
            _ ≤ ∏ q ∈ m.primeFactors, q := Finset.prod_le_prod fun q hq => (hm_pf q hq).1
            _ = m := Nat.prod_primeFactors_of_squarefree hsq_m
        have ha_gt : X_R ^ ((1 : ℝ) / 6 + 2 * τ) < (a_B : ℝ) := by dsimp only [a_B]; push_cast; exact Nat.lt_floor_add_one _
        have h3R : X_R ^ ((1 : ℝ) / 2 + 6 * τ) < (a_B : ℝ) ^ (3 : ℕ) := by
          have h1 := pow_lt_pow_left₀ ha_gt (by positivity) (by norm_num : 3 ≠ 0)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le] at h1; convert h1 using 2; push_cast; ring
        have hle_m : ((a_B : ℝ) ^ (3 : ℕ)) ≤ (m : ℝ) := by exact_mod_cast hpow_nat
        have hmono := Real.rpow_le_rpow_of_exponent_le hG.hX1 (show (1 : ℝ) / 2 - τ ≤ (1 : ℝ) / 2 + 6 * τ by linarith)
        linarith
      have hm_all : m ∈ M_all := by
        rcases (show m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 by omega) with hc1 | hc2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_primeProdSet_iff.mpr ⟨hm1, by simpa using hm_le_zt, hsq_m, hc1, hm_pf⟩, hm_lo, hm_hi⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_primeProdSet_iff.mpr ⟨hm1, le_trans hm_le_zt (Nat.le_self_pow (by norm_num) _), hsq_m, hc2, hm_pf⟩, hm_lo, hm_hi⟩)
      exact ⟨hm_all, hdm, htop, hsq, hmf_ge⟩
    · rintro ⟨hm_all, hdm, htop, hsq, hmf_ge⟩
      have hm1 : 1 ≤ m := by
        rcases Finset.mem_union.mp hm_all with h1 | h2
        · exact (mem_primeProdSet_iff.mp (Finset.mem_filter.mp h1).1).1
        · exact (mem_primeProdSet_iff.mp (Finset.mem_filter.mp h2).1).1
      refine ⟨⟨⟨hm1, (Nat.le_div_iff_mul_le hd1).mpr (by rwa [mul_comm]), fun q hq hq_lt hqm => ?_⟩, htop⟩, hsq⟩
      have := Nat.minFac_le_of_dvd hq.two_le hqm; omega
  rw [Finset.sum_congr rfl fun d hd => by rw [hinner d hd]]
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]

/-- Shared characterization of `d ∈ BB2` for `m ≤ B_B` on the top slice `V_lo < d * m ≤ X`. -/
private lemma mem_bandB_iff_mem_primeProdSet_two {N Y d m : ℕ} {α τ δ : ℝ}
    (hα_le : α ≤ 1 / 12000) (hτ0 : 0 < τ) (hτ_60 : τ ≤ 1 / 60) (hG : BridgeGeom N Y α τ δ)
    (_hm_pos : (0 : ℝ) < (m : ℝ))
    (hm_hi : (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - τ) / (2 * (Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ (4 : ℕ)))
    (htop : ((3 * N ^ 3 : ℕ) : ℝ) / (Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ (4 : ℕ) < ((d * m : ℕ) : ℝ)) :
    let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
    let z₀ : ℕ := ⌊X_R ^ α⌋₊
    let z_top : ℕ := buchstabZTop N
    let a_B : ℕ := ⌊X_R ^ ((1 : ℝ) / 6 + 2 * τ)⌋₊ + 1
    let c_B : ℕ := ⌈X_R ^ ((1 : ℝ) / 3 - τ)⌉₊ - 1
    d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2 ↔ d ∈ primeProdSet 2 a_B c_B := by
  intro X_R z₀ z_top a_B c_B
  have hXpos : 0 < X_R := by linarith [hG.hX1]
  have hlog_ge1 : 1 ≤ Real.log X_R := by
    have := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ 1 by linarith)) (Real.rpow_one X_R).le
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [hG.hXτ2_ge8, Real.exp_one_lt_d9] : Real.exp 1 ≤ X_R)
    rwa [Real.log_exp] at h
  have hz₀_lt_aB : z₀ < a_B := Nat.lt_succ_of_le (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)))
  have hc_ge1 : 1 ≤ ⌈X_R ^ ((1 : ℝ) / 3 - τ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    have h1 := Real.one_le_rpow hG.hX1 (show (0 : ℝ) ≤ (1 : ℝ) / 3 - τ by linarith)
    have h2 := Nat.le_ceil (X_R ^ ((1 : ℝ) / 3 - τ)); intro h0; rw [h0] at h2; norm_num at h2; linarith)
  have hc_lt : ∀ p : ℕ, p ≤ c_B ↔ (p : ℝ) < X_R ^ ((1 : ℝ) / 3 - τ) := fun p => by
    rw [show p ≤ c_B ↔ p < ⌈X_R ^ ((1 : ℝ) / 3 - τ)⌉₊ by dsimp only [c_B]; omega, Nat.lt_ceil]
  simp only [buchstabTypeIIBandB, buchstabLeafSet, Finset.mem_filter, mem_primeProdSet_iff]
  constructor
  · rintro ⟨⟨⟨hd1, _, hsq, hcard, hpf⟩, hdiv_lt, _⟩, hd_gt⟩
    have hdP : d ∈ primeProdSet 2 z₀ (z_top - 1) := mem_primeProdSet_iff.mpr ⟨hd1, by
      calc d = ∏ q ∈ d.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsq).symm
        _ ≤ ∏ _q ∈ d.primeFactors, (z_top - 1) := Finset.prod_le_prod fun q hq => (hpf q hq).2
        _ = (z_top - 1) ^ 2 := by rw [Finset.prod_const, hcard], hsq, hcard, hpf⟩
    have ⟨hp_pr, _, _, _⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) hdP
    have hdmf_ge_aB : a_B ≤ d.minFac := by
      have hmul : ((d / d.minFac : ℕ) : ℝ) * (d.minFac : ℝ) = (d : ℝ) := by exact_mod_cast Nat.div_mul_cancel (Nat.minFac_dvd d)
      have hprod : X_R ^ ((1 : ℝ) / 3 - τ) * X_R ^ ((1 : ℝ) / 6 + 2 * τ) = X_R ^ ((1 : ℝ) / 2 + τ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
      exact (Nat.floor_lt (by positivity)).mpr (by nlinarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 6 + 2 * τ), Nat.cast_nonneg (α := ℝ) (d / d.minFac)])
    have hpf_B : ∀ q ∈ d.primeFactors, a_B ≤ q ∧ q ≤ c_B := fun q hq => by
      have hq_pr := Nat.prime_of_mem_primeFactors hq; have hq_dvd := Nat.dvd_of_mem_primeFactors hq
      have hq_le_div : q ≤ d / d.minFac := by
        by_cases hqm : q = d.minFac
        · subst hqm
          have hq1 : 1 ≤ d / d.minFac := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.minFac_dvd d)) hp_pr.pos
          have hq_ne1 : d / d.minFac ≠ 1 := fun h1 => by
            have h := (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm; rw [h1, mul_one] at h; rw [h, hp_pr.primeFactors, Finset.card_singleton] at hcard; omega
          exact le_trans (Nat.minFac_le_of_dvd (Nat.minFac_prime hq_ne1).two_le
            (dvd_trans (Nat.minFac_dvd _) ⟨d.minFac, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm⟩)) (Nat.minFac_le hq1)
        · have hcop : Nat.Coprime q d.minFac := (Nat.coprime_primes hq_pr hp_pr).mpr hqm
          exact Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hd1 (Nat.minFac_dvd d)) hp_pr.pos)
            (hcop.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' (Nat.minFac_dvd d)]))
      exact ⟨le_trans hdmf_ge_aB (Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd), (hc_lt q).mpr (lt_of_le_of_lt (by exact_mod_cast hq_le_div) hdiv_lt)⟩
    have hd_le_c2 : d ≤ c_B ^ 2 := by
      calc d = ∏ q ∈ d.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsq).symm
        _ ≤ ∏ _q ∈ d.primeFactors, c_B := Finset.prod_le_prod fun q hq => (hpf_B q hq).2
        _ = c_B ^ 2 := by rw [Finset.prod_const, hcard]
    exact ⟨hd1, hd_le_c2, hsq, hcard, hpf_B⟩
  · rintro ⟨hd1, hd_le, hsq, hcard, hpf⟩
    have hc_le_zt : c_B ≤ z_top - 1 := by
      exact_mod_cast le_trans ((hc_lt c_B).mp le_rfl).le (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) hG.hztop_ge_half)
    have hd_gt : X_R ^ ((1 : ℝ) / 2 + τ) < (d : ℝ) := by
      set V_lo := X_R / (Real.log X_R) ^ (4 : ℕ)
      have hdm_gt : V_lo < (d : ℝ) * (m : ℝ) := by push_cast at htop; exact htop
      have hmul : X_R ^ ((1 : ℝ) / 2 + τ) * (X_R ^ ((1 : ℝ) / 2 - τ) / (2 * (Real.log X_R) ^ (4 : ℕ))) = V_lo / 2 := by
        have hadd : X_R ^ ((1 : ℝ) / 2 + τ) * X_R ^ ((1 : ℝ) / 2 - τ) = X_R := by rw [← Real.rpow_add hXpos]; norm_num
        dsimp only [V_lo]; rw [← mul_div_assoc, hadd]; ring
      have h1 : X_R ^ ((1 : ℝ) / 2 + τ) * (m : ℝ) ≤ V_lo / 2 := by
        have := mul_le_mul_of_nonneg_left hm_hi (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2 + τ)); linarith
      have hVpos : 0 < V_lo := div_pos hXpos (pow_pos (by linarith) 4)
      nlinarith
    have hdiv_lt : ((d / d.minFac : ℕ) : ℝ) < X_R ^ ((1 : ℝ) / 3 - τ) := by
      have ⟨hp_pr, _, _, _⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) (mem_primeProdSet_iff.mpr ⟨hd1, hd_le, hsq, hcard, hpf⟩)
      have hq_pr : (d / d.minFac).Prime := by
        have hq1 : 1 ≤ d / d.minFac := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.minFac_dvd d)) hp_pr.pos
        have hq_ne1 : d / d.minFac ≠ 1 := fun h1 => by
          have h := (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm; rw [h1, mul_one] at h; rw [h, hp_pr.primeFactors, Finset.card_singleton] at hcard; omega
        have hcop : Nat.Coprime d.minFac (d / d.minFac) := (Nat.Prime.coprime_iff_not_dvd hp_pr).mpr fun ⟨k, hk⟩ =>
          hp_pr.not_isUnit (hsq d.minFac ⟨k, by have h := (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm; rw [hk] at h; linarith⟩)
        have hpf_eq : d.primeFactors = insert d.minFac (d / d.minFac).primeFactors := by
          conv_lhs => rw [← Nat.mul_div_cancel' (Nat.minFac_dvd d)]
          rw [Nat.primeFactors_mul hp_pr.ne_zero (by omega), hp_pr.primeFactors]; ext x; simp
        have hnot : d.minFac ∉ (d / d.minFac).primeFactors := fun h => (Nat.Prime.coprime_iff_not_dvd hp_pr).mp hcop (Nat.dvd_of_mem_primeFactors h)
        have hcard_q : (d / d.minFac).primeFactors.card = 1 := by rw [hpf_eq, Finset.card_insert_of_notMem hnot] at hcard; omega
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard_q
        have hsq_q := hsq.squarefree_of_dvd ⟨d.minFac, by rw [mul_comm, Nat.mul_div_cancel' (Nat.minFac_dvd d)]⟩
        have heq : d / d.minFac = q := by have := Nat.prod_primeFactors_of_squarefree hsq_q; rw [hq, Finset.prod_singleton] at this; exact this.symm
        rw [heq]; exact Nat.prime_of_mem_primeFactors (hq ▸ Finset.mem_singleton_self q)
      exact (hc_lt _).mp (hpf _ (Nat.mem_primeFactors.mpr ⟨hq_pr, ⟨d.minFac, by rw [mul_comm, Nat.mul_div_cancel' (Nat.minFac_dvd d)]⟩, by omega⟩)).2
    exact ⟨⟨⟨hd1, le_trans hd_le (Nat.pow_le_pow_left hc_le_zt 2), hsq, hcard,
      fun q hq => ⟨le_trans hz₀_lt_aB.le (hpf q hq).1, le_trans (hpf q hq).2 hc_le_zt⟩⟩,
      hdiv_lt, le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) hd_gt.le⟩, hd_gt⟩

lemma bandB_B1_slice_eq {N Y : ℕ} {α τ δ D : ℝ}
    (hα_le : α ≤ 1 / 12000) (hτ0 : 0 < τ) (hτ_60 : τ ≤ 1 / 60) (hG : BridgeGeom N Y α τ δ)
    (hD_lo : ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + τ) ≤ D)
    (h2D_hi : 2 * D ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - τ) / (2 * (Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ (4 : ℕ))) :
    let X : ℕ := 3 * N ^ 3
    let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
    let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
    let z₀ : ℕ := ⌊X_R ^ α⌋₊
    let z_top : ℕ := buchstabZTop N
    let a_B : ℕ := ⌊X_R ^ ((1 : ℝ) / 6 + 2 * τ)⌋₊ + 1
    let c_B : ℕ := ⌈X_R ^ ((1 : ℝ) / 3 - τ)⌉₊ - 1
    let BB2 := buchstabTypeIIBandB z₀ z_top τ X_R 2
    let M1_t := (primeProdSet 1 a_B (z_top - 1)).filter (fun m : ℕ => D < (m : ℝ) ∧ (m : ℝ) ≤ 2 * D)
    let D_set := primeProdSet 2 a_B c_B
    (∑ m ∈ M1_t, ∑ d ∈ BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac),
        idealDiffWeight N Y (d * m)) =
    (∑ d ∈ D_set, ∑ m ∈ (harmanSiftSet (X / d) (zStar D)).filter (fun m : ℕ => D < (m : ℝ) ∧ (m : ℝ) ≤ 2 * D),
        idealDiffWeight N Y (d * m) * (if ∃ u ∈ ({1} : Finset ℕ), ∃ p : ℕ, p.Prime ∧ m = u * p then (1 : ℝ) else 0)) -
    (∑ m ∈ M1_t, ∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)) -
    (∑ m ∈ M1_t, ∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)) := by
  intro X X_R V_lo z₀ z_top a_B c_B BB2 M1_t D_set
  have hXpos : 0 < X_R := by linarith [hG.hX1]
  have hlog_ge1 : 1 ≤ Real.log X_R := by
    have := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ 1 by linarith)) (Real.rpow_one X_R).le
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [hG.hXτ2_ge8, Real.exp_one_lt_d9] : Real.exp 1 ≤ X_R)
    rwa [Real.log_exp] at h
  have h2D_leB : 2 * D ≤ X_R ^ ((1 : ℝ) / 2 - τ) :=
    le_trans h2D_hi (div_le_self (by positivity) (by nlinarith [one_le_pow₀ hlog_ge1 (n := 4)]))
  have hD_ge1 : 1 ≤ D := le_trans (Real.one_le_rpow hG.hX1 (by positivity)) hD_lo
  have hD_leX : D ≤ X_R := by
    have := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show (1 : ℝ) / 2 - τ ≤ 1 by linarith)) (Real.rpow_one X_R).le; linarith
  have hz₀_lt_aB : z₀ < a_B := Nat.lt_succ_of_le (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)))
  have hzStar_lt : zStar D < z₀ := hG.hzStar_lt hD_ge1 hD_leX
  have hM_iff : ∀ m : ℕ, m ∈ M1_t ↔ 1 ≤ m ∧ m ≤ X ∧ D < (m : ℝ) ∧ (m : ℝ) ≤ 2 * D ∧
      (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ m) ∧ (∃ u ∈ ({1} : Finset ℕ), ∃ p : ℕ, p.Prime ∧ m = u * p) := by
    intro m; constructor
    · intro hm; have ⟨hmP, hlo, hhi⟩ := Finset.mem_filter.mp hm
      have ⟨hm1, _, hsq, hcard, hpf⟩ := mem_primeProdSet_iff.mp hmP
      have hpr : m.Prime := by
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
        have hmp : m = p := by have := Nat.prod_primeFactors_of_squarefree hsq; rw [hp, Finset.prod_singleton] at this; exact this.symm
        rw [hmp]; exact Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
      have hmX : m ≤ X := by
        have h1 : (m : ℝ) ≤ X_R := le_trans hhi (le_trans h2D_leB (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (Real.rpow_one X_R).le))
        dsimp only [X, X_R] at h1 ⊢; exact_mod_cast h1
      exact ⟨hm1, hmX, hlo, hhi, fun q hq hq_lt hqm => by have := (hpf q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)).1; omega,
        ⟨1, Finset.mem_singleton_self 1, m, hpr, (one_mul m).symm⟩⟩
    · rintro ⟨_, _, hlo, hhi, _, u, hu1, p, hp, rfl⟩
      rw [Finset.mem_singleton] at hu1; subst hu1; rw [one_mul] at hlo hhi ⊢
      have hp_aB : a_B ≤ p := (Nat.floor_lt (by positivity)).mpr
        (lt_of_le_of_lt (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) hD_lo) hlo)
      have hp_zt : p ≤ z_top - 1 := by exact_mod_cast le_trans hhi (le_trans h2D_leB hG.hztop_ge_half)
      exact Finset.mem_filter.mpr ⟨mem_primeProdSet_iff.mpr ⟨hp.one_le, by simpa using hp_zt, hp.squarefree,
        by rw [hp.primeFactors, Finset.card_singleton], fun q hq => by rw [hp.primeFactors, Finset.mem_singleton] at hq; subst hq; exact ⟨hp_aB, hp_zt⟩⟩, hlo, hhi⟩
  rw [dyadic_conv_sum_eq_swap (idealDiffWeight N Y) D_set {1} M1_t (fun d hd => (mem_primeProdSet_iff.mp hd).1) hM_iff]
  have hcomm : ∑ m ∈ M1_t, ∑ d ∈ D_set.filter (fun d => m * d ≤ X), idealDiffWeight N Y (m * d) =
      ∑ m ∈ M1_t, ∑ d ∈ D_set.filter (fun d => d * m ≤ X), idealDiffWeight N Y (d * m) :=
    Finset.sum_congr rfl fun m _ => by simp_rw [mul_comm m]
  rw [hcomm]
  have hc_ge1 : 1 ≤ ⌈X_R ^ ((1 : ℝ) / 3 - τ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    have h1 := Real.one_le_rpow hG.hX1 (show (0 : ℝ) ≤ (1 : ℝ) / 3 - τ by linarith)
    have h2 := Nat.le_ceil (X_R ^ ((1 : ℝ) / 3 - τ)); intro h0; rw [h0] at h2; norm_num at h2; linarith)
  have hc_lt : ∀ p : ℕ, p ≤ c_B ↔ (p : ℝ) < X_R ^ ((1 : ℝ) / 3 - τ) := fun p => by
    rw [show p ≤ c_B ↔ p < ⌈X_R ^ ((1 : ℝ) / 3 - τ)⌉₊ by dsimp only [c_B]; omega, Nat.lt_ceil]
  have hmatch : ∀ m ∈ M1_t,
      (∑ d ∈ BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac), idealDiffWeight N Y (d * m)) =
      (∑ d ∈ D_set.filter (fun d => d * m ≤ X), idealDiffWeight N Y (d * m)) -
      (∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)) -
      (∑ d ∈ D_set.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)) := by
    intro m hm
    have hsp1 := (Finset.sum_filter_add_sum_filter_not (D_set.filter (fun d => d * m ≤ X))
      (fun d => V_lo < ((d * m : ℕ) : ℝ)) (fun d => idealDiffWeight N Y (d * m))).symm
    have hsp2 := (Finset.sum_filter_add_sum_filter_not ((D_set.filter (fun d => d * m ≤ X)).filter (fun d => V_lo < ((d * m : ℕ) : ℝ)))
      (fun d => Squarefree (d * m)) (fun d => idealDiffWeight N Y (d * m))).symm
    rw [show (D_set.filter (fun d => d * m ≤ X)).filter (fun d => ¬ V_lo < ((d * m : ℕ) : ℝ)) =
      D_set.filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)) by ext d; simp [and_assoc]] at hsp1
    rw [show ((D_set.filter (fun d => d * m ≤ X)).filter (fun d => V_lo < ((d * m : ℕ) : ℝ))).filter (fun d => ¬ Squarefree (d * m)) =
      D_set.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)) by ext d; simp [and_assoc]] at hsp2
    suffices heq : BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac) =
        ((D_set.filter (fun d => d * m ≤ X)).filter (fun d => V_lo < ((d * m : ℕ) : ℝ))).filter (fun d => Squarefree (d * m)) by
      rw [heq]; linarith
    have ⟨hmP, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm_lo
    have hm_pr : m.Prime := by
      have ⟨_, _, hsq, hcard, _⟩ := mem_primeProdSet_iff.mp hmP
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
      have hmp : m = p := by have := Nat.prod_primeFactors_of_squarefree hsq; rw [hp, Finset.prod_singleton] at this; exact this.symm
      rw [hmp]; exact Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
    ext d; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hdB, hdm, htop, hsq_dm, _⟩
      exact ⟨⟨⟨(mem_bandB_iff_mem_primeProdSet_two hα_le hτ0 hτ_60 hG hm_pos (le_trans hm_hi h2D_hi) htop).mp hdB, hdm⟩, htop⟩, hsq_dm⟩
    · rintro ⟨⟨⟨hdD, hdm⟩, htop⟩, hsq_dm⟩
      have hdB := (mem_bandB_iff_mem_primeProdSet_two hα_le hτ0 hτ_60 hG hm_pos (le_trans hm_hi h2D_hi) htop).mpr hdD
      have hdmf_le_m : d.minFac ≤ m.minFac := by
        rw [hm_pr.minFac_eq]
        have ⟨_, _, _, hmf_hi⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) hdD
        have h1 : (d.minFac : ℝ) < (m : ℝ) := lt_trans
          (lt_of_lt_of_le ((hc_lt _).mp hmf_hi) (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)))
          (lt_of_le_of_lt hD_lo hm_lo)
        exact_mod_cast h1.le
      exact ⟨hdB, hdm, htop, hsq_dm, hdmf_le_m⟩
  rw [Finset.sum_congr rfl hmatch, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

lemma bandB_B2_slice_eq {N Y : ℕ} {α τ δ D Q_lo Q_hi : ℝ}
    (hα_le : α ≤ 1 / 12000) (hτ0 : 0 < τ) (hτ_60 : τ ≤ 1 / 60) (hG : BridgeGeom N Y α τ δ)
    (hD_lo : ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + τ) ≤ D)
    (h2D_hi : 2 * D ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - τ) / (2 * (Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ (4 : ℕ)))
    (hQlo_ge : ((⌊((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 6 + 2 * τ)⌋₊ + 1 : ℕ) : ℝ) - 1 / 2 ≤ Q_lo)
    (hQlo_lt : Q_lo < Q_hi)
    (hQhi_le : Q_hi ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4 - τ / 4)) :
    let X : ℕ := 3 * N ^ 3
    let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
    let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
    let z₀ : ℕ := ⌊X_R ^ α⌋₊
    let z_top : ℕ := buchstabZTop N
    let a_B : ℕ := ⌊X_R ^ ((1 : ℝ) / 6 + 2 * τ)⌋₊ + 1
    let c_B : ℕ := ⌈X_R ^ ((1 : ℝ) / 3 - τ)⌉₊ - 1
    let b_j : ℕ := ⌊Q_lo⌋₊
    let U_q : ℕ := ⌊Q_hi⌋₊ + 1
    let BB2 := buchstabTypeIIBandB z₀ z_top τ X_R 2
    let S_prev := (primeProdSet 1 U_q (z_top - 1)).filter (fun u : ℕ => 2 * D / Q_hi < (u : ℝ) ∧ (u : ℝ) ≤ D / Q_lo)
    let M2_good := ((primeProdSet 2 a_B (z_top - 1)).filter (fun m : ℕ => D < (m : ℝ) ∧ (m : ℝ) ≤ 2 * D)).filter
      (fun m : ℕ => Q_lo < (m.minFac : ℝ) ∧ (m.minFac : ℝ) ≤ Q_hi ∧ Q_hi < ((m / m.minFac : ℕ) : ℝ) ∧
        2 * D / Q_hi < ((m / m.minFac : ℕ) : ℝ) ∧ ((m / m.minFac : ℕ) : ℝ) ≤ D / Q_lo)
    (∑ m ∈ M2_good, ∑ d ∈ BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac ∧ ¬ Q_lo < (d.minFac : ℝ)),
        idealDiffWeight N Y (d * m)) =
    ((∑ d ∈ primeProdSet 2 a_B c_B, ∑ m ∈ (harmanSiftSet (X / d) (zStar D)).filter (fun m : ℕ => D < (m : ℝ) ∧ (m : ℝ) ≤ 2 * D),
        idealDiffWeight N Y (d * m) * (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ m = u * p then (1 : ℝ) else 0)) -
     (∑ d ∈ primeProdSet 2 (b_j + 1) c_B, ∑ m ∈ (harmanSiftSet (X / d) (zStar D)).filter (fun m : ℕ => D < (m : ℝ) ∧ (m : ℝ) ≤ 2 * D),
        idealDiffWeight N Y (d * m) * (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ m = u * p then (1 : ℝ) else 0))) -
    ((∑ m ∈ M2_good, ∑ d ∈ (primeProdSet 2 a_B c_B).filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)) -
     (∑ m ∈ M2_good, ∑ d ∈ (primeProdSet 2 (b_j + 1) c_B).filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m))) -
    ((∑ m ∈ M2_good, ∑ d ∈ (primeProdSet 2 a_B c_B).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)) -
     (∑ m ∈ M2_good, ∑ d ∈ (primeProdSet 2 (b_j + 1) c_B).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m))) := by
  intro X X_R V_lo z₀ z_top a_B c_B b_j U_q BB2 S_prev M2_good
  have hXpos : 0 < X_R := by linarith [hG.hX1]
  have hlog_ge1 : 1 ≤ Real.log X_R := by
    have := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ 1 by linarith)) (Real.rpow_one X_R).le
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [hG.hXτ2_ge8, Real.exp_one_lt_d9] : Real.exp 1 ≤ X_R)
    rwa [Real.log_exp] at h
  have h2D_leB : 2 * D ≤ X_R ^ ((1 : ℝ) / 2 - τ) :=
    le_trans h2D_hi (div_le_self (by positivity) (by nlinarith [one_le_pow₀ hlog_ge1 (n := 4)]))
  have hD_ge1 : 1 ≤ D := le_trans (Real.one_le_rpow hG.hX1 (by positivity)) hD_lo
  have hD_leX : D ≤ X_R := by
    have := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show (1 : ℝ) / 2 - τ ≤ 1 by linarith)) (Real.rpow_one X_R).le; linarith
  have hz₀_lt_aB : z₀ < a_B := Nat.lt_succ_of_le (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)))
  have hzStar_lt : zStar D < z₀ := hG.hzStar_lt hD_ge1 hD_leX
  have haB_ge2 : 2 ≤ a_B := by
    have : 1 ≤ X_R ^ ((1 : ℝ) / 6 + 2 * τ) := Real.one_le_rpow hG.hX1 (by positivity)
    have : 1 ≤ ⌊X_R ^ ((1 : ℝ) / 6 + 2 * τ)⌋₊ := Nat.le_floor this; dsimp only [a_B]; omega
  have hQlo_pos : 0 < Q_lo := by
    have : (2 : ℝ) ≤ (a_B : ℝ) := by exact_mod_cast haB_ge2
    linarith
  have hQhi_pos : 0 < Q_hi := lt_trans hQlo_pos hQlo_lt
  have hUq_gt : Q_hi < (U_q : ℝ) := by dsimp only [U_q]; push_cast; exact Nat.lt_floor_add_one Q_hi
  have haB_le_Uq : a_B ≤ U_q := by
    by_contra hlt; push Not at hlt
    have : (U_q : ℝ) + 1 ≤ (a_B : ℝ) := by exact_mod_cast hlt
    linarith
  have hM_iff : ∀ m : ℕ, m ∈ M2_good ↔ 1 ≤ m ∧ m ≤ X ∧ D < (m : ℝ) ∧ (m : ℝ) ≤ 2 * D ∧
      (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ m) ∧ (∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ m = u * p) := by
    intro m; constructor
    · intro hm
      have ⟨hm1', hlo_q, hhi_q, hgt_q1, hu_lo, hu_hi⟩ := Finset.mem_filter.mp hm
      have ⟨hmP, hlo, hhi⟩ := Finset.mem_filter.mp hm1'
      have ⟨hm1, _, hsq, hcard, hpf⟩ := mem_primeProdSet_iff.mp hmP
      have ⟨hp_pr, _, _, _⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) hmP
      have hmX : m ≤ X := by
        have h1 : (m : ℝ) ≤ X_R := le_trans hhi (le_trans h2D_leB (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (Real.rpow_one X_R).le))
        dsimp only [X, X_R] at h1 ⊢; exact_mod_cast h1
      set p := m.minFac; set u := m / p
      have hm_eq : m = u * p := (Nat.div_mul_cancel (Nat.minFac_dvd m)).symm
      have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hm1 (Nat.minFac_dvd m)) hp_pr.pos
      have hcop : Nat.Coprime u p := ((Nat.Prime.coprime_iff_not_dvd hp_pr).mpr fun ⟨k, hk⟩ =>
        hp_pr.not_isUnit (hsq p ⟨k, by rw [hm_eq, hk]; ring⟩)).symm
      have hpf_eq : m.primeFactors = insert p u.primeFactors := by
        rw [hm_eq, Nat.primeFactors_mul (by omega) hp_pr.ne_zero, hp_pr.primeFactors]; ext x; simp
      have hu_card : u.primeFactors.card = 1 := by
        have hp_not : p ∉ u.primeFactors := fun h => (Nat.Prime.coprime_iff_not_dvd hp_pr).mp hcop.symm (Nat.dvd_of_mem_primeFactors h)
        rw [hpf_eq, Finset.card_insert_of_notMem hp_not] at hcard; omega
      have hu_pf : ∀ q ∈ u.primeFactors, U_q ≤ q ∧ q ≤ z_top - 1 := fun q hq => by
        obtain ⟨q0, hq0⟩ := Finset.card_eq_one.mp hu_card
        have huq : u = q0 := by have := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd ⟨p, hm_eq⟩); rw [hq0, Finset.prod_singleton] at this; exact this.symm
        rw [hq0, Finset.mem_singleton] at hq; subst hq; rw [← huq]
        have hu_mem : u ∈ u.primeFactors := by rw [hq0, huq]; exact Finset.mem_singleton_self _
        exact ⟨(Nat.floor_lt hQhi_pos.le).mpr hgt_q1, (hpf u (hpf_eq ▸ Finset.mem_insert_of_mem hu_mem)).2⟩
      have hu_le : u ≤ (z_top - 1) ^ 1 := by
        rw [pow_one]; obtain ⟨q0, hq0⟩ := Finset.card_eq_one.mp hu_card
        have huq : u = q0 := by have := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd ⟨p, hm_eq⟩); rw [hq0, Finset.prod_singleton] at this; exact this.symm
        rw [huq]; exact (hu_pf q0 (hq0 ▸ Finset.mem_singleton_self q0)).2
      exact ⟨hm1, hmX, hlo, hhi, fun q hq hq_lt hqm => by have := (hpf q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)).1; omega,
        ⟨u, Finset.mem_filter.mpr ⟨mem_primeProdSet_iff.mpr ⟨hu1, hu_le, hsq.squarefree_of_dvd ⟨p, hm_eq⟩, hu_card, hu_pf⟩, hu_lo, hu_hi⟩, p, hp_pr, hm_eq⟩⟩
    · rintro ⟨_, _, hlo, hhi, _, u, huS, p, hp_pr, rfl⟩
      have ⟨huP, hu_lo, hu_hi⟩ := Finset.mem_filter.mp huS
      have ⟨hu1, hu_le, hu_sqf, hu_card, hu_pf⟩ := mem_primeProdSet_iff.mp huP
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
      have hp_gt : Q_lo < (p : ℝ) := by
        have h1 := (le_div_iff₀ hQlo_pos).mp hu_hi; have h2 : D < (u : ℝ) * (p : ℝ) := by push_cast at hlo; exact hlo
        nlinarith
      have hp_le : (p : ℝ) ≤ Q_hi := by
        have h1 := (div_lt_iff₀ hQhi_pos).mp hu_lo; have h2 : (u : ℝ) * (p : ℝ) ≤ 2 * D := by push_cast at hhi; exact hhi
        nlinarith
      have hu_ne1 : u ≠ 1 := by intro h1; subst h1; simp at hu_card
      have hp_lt_umf : p < u.minFac := by
        have ⟨_, _, humf_ge, _⟩ := minFac_mem_of_mem_primeProdSet le_rfl huP
        have h1 : (p : ℝ) < (u.minFac : ℝ) := lt_of_le_of_lt hp_le (lt_of_lt_of_le hUq_gt (by exact_mod_cast humf_ge))
        exact_mod_cast h1
      have ⟨hmf, hdiv⟩ := minFac_mul_prime_of_lt hu1 hu_ne1 hp_pr hp_lt_umf
      have hp_aB : a_B ≤ p := by
        have h1 : (a_B : ℝ) - 1 / 2 < (p : ℝ) := lt_of_le_of_lt hQlo_ge hp_gt
        by_contra hlt; push Not at hlt; have : (p : ℝ) + 1 ≤ (a_B : ℝ) := by exact_mod_cast hlt
        linarith
      have hp_zt : p ≤ z_top - 1 := by
        exact_mod_cast le_trans hp_le (le_trans hQhi_le (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) hG.hztop_ge_half))
      have hp_not_u : p ∉ u.primeFactors := fun h => by have := Nat.minFac_le_of_dvd hp_pr.two_le (Nat.dvd_of_mem_primeFactors h); omega
      have hcop : Nat.Coprime u p := ((Nat.Prime.coprime_iff_not_dvd hp_pr).mpr fun h => hp_not_u (Nat.mem_primeFactors.mpr ⟨hp_pr, h, by omega⟩)).symm
      have hpf_eq : (u * p).primeFactors = insert p u.primeFactors := by
        rw [Nat.primeFactors_mul (by omega) hp_pr.ne_zero, hp_pr.primeFactors]; ext x; simp
      have hm_P2 : u * p ∈ primeProdSet 2 a_B (z_top - 1) := mem_primeProdSet_iff.mpr
        ⟨Nat.mul_pos hu1 hp_pr.pos, by rw [pow_two]; rw [pow_one] at hu_le; exact Nat.mul_le_mul hu_le hp_zt,
         (Nat.squarefree_mul hcop).mpr ⟨hu_sqf, hp_pr.squarefree⟩, by rw [hpf_eq, Finset.card_insert_of_notMem hp_not_u, hu_card],
         fun q hq => by rw [hpf_eq, Finset.mem_insert] at hq; rcases hq with rfl | hq'; exact ⟨hp_aB, hp_zt⟩; exact ⟨le_trans haB_le_Uq (hu_pf q hq').1, (hu_pf q hq').2⟩⟩
      have hu_gt_Qhi : Q_hi < (u : ℝ) := by
        have ⟨_, _, humf_ge, _⟩ := minFac_mem_of_mem_primeProdSet le_rfl huP
        exact lt_of_lt_of_le hUq_gt (by exact_mod_cast le_trans humf_ge (Nat.minFac_le hu1))
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm_P2, hlo, hhi⟩,
        by rwa [hmf], by rwa [hmf], by rwa [hdiv], by rwa [hdiv], by rwa [hdiv]⟩
  have hswap := fun (U : ℕ) => dyadic_conv_sum_eq_swap (idealDiffWeight N Y) (primeProdSet 2 U c_B) S_prev M2_good
    (fun d hd => (mem_primeProdSet_iff.mp hd).1) hM_iff
  rw [hswap a_B, hswap (b_j + 1)]
  have hcomm : ∀ (U : ℕ), ∑ m ∈ M2_good, ∑ d ∈ (primeProdSet 2 U c_B).filter (fun d => m * d ≤ X), idealDiffWeight N Y (m * d) =
      ∑ m ∈ M2_good, ∑ d ∈ (primeProdSet 2 U c_B).filter (fun d => d * m ≤ X), idealDiffWeight N Y (d * m) := fun U =>
    Finset.sum_congr rfl fun m _ => by simp_rw [mul_comm m]
  rw [hcomm a_B, hcomm (b_j + 1)]
  have hc_ge1 : 1 ≤ ⌈X_R ^ ((1 : ℝ) / 3 - τ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    have h1 := Real.one_le_rpow hG.hX1 (show (0 : ℝ) ≤ (1 : ℝ) / 3 - τ by linarith)
    have h2 := Nat.le_ceil (X_R ^ ((1 : ℝ) / 3 - τ)); intro h0; rw [h0] at h2; norm_num at h2; linarith)
  have hc_lt : ∀ p : ℕ, p ≤ c_B ↔ (p : ℝ) < X_R ^ ((1 : ℝ) / 3 - τ) := fun p => by
    rw [show p ≤ c_B ↔ p < ⌈X_R ^ ((1 : ℝ) / 3 - τ)⌉₊ by dsimp only [c_B]; omega, Nat.lt_ceil]
  have haB_le_b1 : a_B ≤ b_j + 1 := by
    have hfl := Nat.lt_floor_add_one Q_lo
    by_contra hlt; push Not at hlt; have : ((b_j + 1 : ℕ) : ℝ) + 1 ≤ (a_B : ℝ) := by exact_mod_cast hlt
    push_cast at this; linarith
  have hb_le_cB : b_j ≤ c_B := (hc_lt b_j).mpr (lt_of_le_of_lt (Nat.floor_le hQlo_pos.le)
    (lt_of_lt_of_le hQlo_lt (le_trans hQhi_le (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)))))
  have hmatch : ∀ m ∈ M2_good,
      (∑ d ∈ BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac ∧ ¬ Q_lo < (d.minFac : ℝ)), idealDiffWeight N Y (d * m)) =
      ((∑ d ∈ (primeProdSet 2 a_B c_B).filter (fun d => d * m ≤ X), idealDiffWeight N Y (d * m)) -
       (∑ d ∈ (primeProdSet 2 (b_j + 1) c_B).filter (fun d => d * m ≤ X), idealDiffWeight N Y (d * m))) -
      ((∑ d ∈ (primeProdSet 2 a_B c_B).filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)) -
       (∑ d ∈ (primeProdSet 2 (b_j + 1) c_B).filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m))) -
      ((∑ d ∈ (primeProdSet 2 a_B c_B).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)) -
       (∑ d ∈ (primeProdSet 2 (b_j + 1) c_B).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m))) := by
    intro m hm
    have hsplit_U : ∀ U : ℕ,
        (∑ d ∈ (primeProdSet 2 U c_B).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m)), idealDiffWeight N Y (d * m)) =
        (∑ d ∈ (primeProdSet 2 U c_B).filter (fun d => d * m ≤ X), idealDiffWeight N Y (d * m)) -
        (∑ d ∈ (primeProdSet 2 U c_B).filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)) -
        (∑ d ∈ (primeProdSet 2 U c_B).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)) := fun U => by
      have h1 := (Finset.sum_filter_add_sum_filter_not ((primeProdSet 2 U c_B).filter (fun d => d * m ≤ X))
        (fun d => V_lo < ((d * m : ℕ) : ℝ)) (fun d => idealDiffWeight N Y (d * m))).symm
      have h2 := (Finset.sum_filter_add_sum_filter_not (((primeProdSet 2 U c_B).filter (fun d => d * m ≤ X)).filter (fun d => V_lo < ((d * m : ℕ) : ℝ)))
        (fun d => Squarefree (d * m)) (fun d => idealDiffWeight N Y (d * m))).symm
      rw [show ((primeProdSet 2 U c_B).filter (fun d => d * m ≤ X)).filter (fun d => ¬ V_lo < ((d * m : ℕ) : ℝ)) =
        (primeProdSet 2 U c_B).filter (fun d => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)) by ext d; simp [and_assoc]] at h1
      rw [show (((primeProdSet 2 U c_B).filter (fun d => d * m ≤ X)).filter (fun d => V_lo < ((d * m : ℕ) : ℝ))).filter (fun d => ¬ Squarefree (d * m)) =
        (primeProdSet 2 U c_B).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)) by ext d; simp [and_assoc]] at h2
      rw [show (((primeProdSet 2 U c_B).filter (fun d => d * m ≤ X)).filter (fun d => V_lo < ((d * m : ℕ) : ℝ))).filter (fun d => Squarefree (d * m)) =
        (primeProdSet 2 U c_B).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m)) by ext d; simp [and_assoc]] at h2
      linarith
    have hie := sum_primeProdSet_two_minFac_le haB_le_b1 hb_le_cB
      (fun d => if d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) then idealDiffWeight N Y (d * m) else 0)
    simp_rw [← Finset.sum_filter] at hie
    have hset_eq : BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac ∧ ¬ Q_lo < (d.minFac : ℝ)) =
        ((primeProdSet 2 a_B c_B).filter (fun d => d.minFac ≤ b_j)).filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m)) := by
      have ⟨hm1', hm_lo_q, _⟩ := Finset.mem_filter.mp hm
      have ⟨_, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hm1'
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm_lo
      ext d; simp only [Finset.mem_filter, not_lt]
      constructor
      · rintro ⟨hdB, hdm, htop, hsq_dm, _, hdmf_leQ⟩
        exact ⟨⟨(mem_bandB_iff_mem_primeProdSet_two hα_le hτ0 hτ_60 hG hm_pos (le_trans hm_hi h2D_hi) htop).mp hdB,
          (Nat.le_floor_iff hQlo_pos.le).mpr hdmf_leQ⟩, hdm, htop, hsq_dm⟩
      · rintro ⟨⟨hdD, hdmf_leb⟩, hdm, htop, hsq_dm⟩
        have hdB := (mem_bandB_iff_mem_primeProdSet_two hα_le hτ0 hτ_60 hG hm_pos (le_trans hm_hi h2D_hi) htop).mpr hdD
        have hdmf_leQ : (d.minFac : ℝ) ≤ Q_lo := le_trans (by exact_mod_cast hdmf_leb) (Nat.floor_le hQlo_pos.le)
        exact ⟨hdB, hdm, htop, hsq_dm, by exact_mod_cast (lt_of_le_of_lt hdmf_leQ hm_lo_q).le, hdmf_leQ⟩
    rw [hset_eq, hie, hsplit_U a_B, hsplit_U (b_j + 1)]
    ring
  rw [Finset.sum_congr rfl hmatch, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

lemma bandB_edge_strip_le {N Y s : ℕ} {α τ δ C_strip C_rem θ : ℝ}
    (hs1 : 1 ≤ s) (hα0 : 0 < α) (hα_le : α ≤ 1 / 12000) (hτ0 : 0 < τ) (hτ_60 : τ ≤ 1 / 60)
    (hCstrip_pos : 0 < C_strip) (hG : BridgeGeom N Y α τ δ)
    (hst : ∀ (Dset : Finset ℕ),
      (∀ d ∈ Dset, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree d ∧ Nat.Coprime d (primorial Y) ∧
        ∀ p ∈ (Finset.Ico (Y + 1) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊).filter Nat.Prime, ¬ p ∣ d) →
      (∑ d ∈ Dset, (harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ +
        harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊)) ≤
        (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (∑ d ∈ Dset, (typeIDensity d + idealTypeIDensityMul d)) + C_rem * (N : ℝ) ^ (2 - θ)) :
    let X : ℕ := 3 * N ^ 3
    let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
    let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
    let z₀ : ℕ := ⌊X_R ^ α⌋₊
    let z_top : ℕ := buchstabZTop N
    let a_B : ℕ := ⌊X_R ^ ((1 : ℝ) / 6 + 2 * τ)⌋₊ + 1
    let A_B : ℝ := X_R ^ ((1 : ℝ) / 3 + τ)
    let B_B : ℝ := X_R ^ ((1 : ℝ) / 2 - τ) / (2 * (Real.log X_R) ^ (4 : ℕ))
    let T_B : ℕ := ⌊Real.log (B_B / A_B) / Real.log 2⌋₊
    let BB2 := buchstabTypeIIBandB z₀ z_top τ X_R 2
    let M_edge := ((primeProdSet s a_B (z_top - 1)).filter
      (fun m : ℕ => A_B ≤ (m : ℝ) ∧ (m : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 - τ))).filter
      (fun m : ℕ => ¬ (A_B < (m : ℝ) ∧ (m : ℝ) ≤ A_B * (2 : ℝ) ^ T_B))
    |∑ m ∈ M_edge, ∑ d ∈ BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac),
        idealDiffWeight N Y (d * m)| ≤
      ((2 * C_strip / α) * (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * 12 / α)) *
        ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
      C_rem * (N : ℝ) ^ (2 - θ) := by
  intro X X_R V_lo z₀ z_top a_B A_B B_B T_B BB2 M_edge
  have hN16 : 16 ≤ N := hG.hN16
  have hXpos : 0 < X_R := by linarith [hG.hX1]
  have hL_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_trans (by linarith [Real.exp_one_lt_d9]) (show (16 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN16))
    rwa [Real.log_exp] at h
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogX_ge1 : 1 ≤ Real.log X_R := le_trans hL_ge1 (Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
    (by dsimp only [X_R]; exact_mod_cast (show N ≤ 3 * N ^ 3 by have : 1 ≤ N ^ 2 := one_le_pow₀ (by omega); nlinarith)))
  have hlogX_le4L : Real.log X_R ≤ 4 * Real.log (N : ℝ) := by
    have h := Real.log_le_log hXpos hG.hX_N4; rwa [Real.log_rpow (by exact_mod_cast (show 0 < N by omega))] at h
  have hApos : 0 < A_B := Real.rpow_pos_of_pos hXpos _
  have hAB : A_B ≤ B_B := by
    dsimp only [A_B, B_B]; rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos (by linarith) 4))]
    have h1 := mul_le_mul_of_nonneg_left (show 2 * (Real.log X_R) ^ (4 : ℕ) ≤ X_R ^ (τ / 2) by linarith [hG.hlog4_le, pow_nonneg (by linarith : 0 ≤ Real.log X_R) 4]) hApos.le
    have h2 : X_R ^ ((1 : ℝ) / 3 + τ) * X_R ^ (τ / 2) ≤ X_R ^ ((1 : ℝ) / 2 - τ) := by
      rw [← Real.rpow_add hXpos]; exact Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)
    linarith
  have ⟨_, hB_lt, _⟩ := dyadic_slice_count_props hApos hAB
  have hz₀_lt_aB : z₀ < a_B := Nat.lt_succ_of_le (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)))
  have hz2 : 2 ≤ z₀ := by have := hG.hYz₀; dsimp only [z₀, X_R]; omega
  have hcomm_sum : ∑ m ∈ M_edge, ∑ d ∈ BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac),
        idealDiffWeight N Y (d * m) =
      ∑ m ∈ M_edge, ∑ d ∈ BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac),
        idealDiffWeight N Y (m * d) := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm]
  rw [hcomm_sum]
  have hmb := abs_sum_pairs_le_multi_brun hCstrip_pos hα0 hN16 hG.hYz₀ hst (Dset := M_edge)
    (M := fun m => BB2.filter (fun d => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ d.minFac ≤ m.minFac))
    (fun m hm => by
      have ⟨hmP, _, hm_le⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
      have ⟨hm1, _, hsq, _, hpf⟩ := mem_primeProdSet_iff.mp hmP
      exact ⟨hm1, le_trans hm_le (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) hG.hXhalf_N85), hsq,
        fun p hp => le_trans hz₀_lt_aB.le (hpf p hp).1⟩)
    (fun m hm d hd => by
      have hm1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
      have ⟨hdB, hdm, _, _, _⟩ := Finset.mem_filter.mp hd
      have ⟨hd1, _, _, _, hd_pf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hdB).1).1
      exact mem_harmanSiftSet_iff.mpr ⟨hd1, (Nat.le_div_iff_mul_le hm1).mpr hdm,
        fun q hq hqz hqd => not_lt.mpr (hd_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)).1 hqz⟩)
  set K_hi : ℝ := 4 * (Real.log X_R) ^ (4 : ℕ)
  set S1 := (primeProdSet s z₀ (z_top - 1)).filter (fun m : ℕ => A_B ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * A_B)
  set S2 := (primeProdSet s z₀ (z_top - 1)).filter (fun m : ℕ => X_R ^ ((1 : ℝ) / 2 - τ) / K_hi ≤ (m : ℝ) ∧ (m : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 - τ))
  have hsub : M_edge ⊆ S1 ∪ S2 := fun m hm => by
    have ⟨hm1', hnot⟩ := Finset.mem_filter.mp hm; have ⟨hmP, hgeA, hleB⟩ := Finset.mem_filter.mp hm1'
    have ⟨hm1, hmle, hsq, hcard, hpf⟩ := mem_primeProdSet_iff.mp hmP
    have hmP0 : m ∈ primeProdSet s z₀ (z_top - 1) := mem_primeProdSet_iff.mpr ⟨hm1, hmle, hsq, hcard, fun q hq => ⟨le_trans hz₀_lt_aB.le (hpf q hq).1, (hpf q hq).2⟩⟩
    by_cases hgtA : A_B < (m : ℝ)
    · have hgtAT : A_B * (2 : ℝ) ^ T_B < (m : ℝ) := by by_contra h; push Not at h; exact hnot ⟨hgtA, h⟩
      have hB_lt2 : B_B < 2 * (A_B * (2 : ℝ) ^ T_B) := by linarith [show A_B * (2 : ℝ) ^ (T_B + 1) = 2 * (A_B * (2 : ℝ) ^ T_B) by rw [pow_succ]; ring]
      have heq : X_R ^ ((1 : ℝ) / 2 - τ) / K_hi = B_B / 2 := by dsimp only [K_hi, B_B]; ring
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmP0, by linarith, hleB⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmP0, hgeA, by linarith⟩)
  have hK1 : 1 ≤ K_hi := by dsimp only [K_hi]; nlinarith [one_le_pow₀ hlogX_ge1 (n := 4)]
  have hKpos : 0 < K_hi := by linarith
  have h1 := sum_buchstabW6_band_le (N := N) (z₀ := z₀) (P_hi := z_top - 1) (r := s) hs1 hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4 hApos (by norm_num : (1 : ℝ) ≤ 2) le_rfl
  have h2 := sum_buchstabW6_band_le (N := N) (z₀ := z₀) (P_hi := z_top - 1) (r := s)
    (A := X_R ^ ((1 : ℝ) / 2 - τ) / K_hi) (B := X_R ^ ((1 : ℝ) / 2 - τ)) (K := K_hi)
    hs1 hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4
    (div_pos (Real.rpow_pos_of_pos hXpos _) hKpos) hK1 (by rw [mul_div_cancel₀ _ hKpos.ne'])
  have hlogK_le : Real.log 2 + 1 + (Real.log K_hi + 1) ≤ 12 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 := by
    have hK_le : K_hi ≤ 1024 * (Real.log (N : ℝ)) ^ (4 : ℕ) := by
      dsimp only [K_hi]
      have h4 := pow_le_pow_left₀ (by linarith) hlogX_le4L 4
      have heq : (4 * Real.log (N : ℝ)) ^ (4 : ℕ) = 256 * (Real.log (N : ℝ)) ^ (4 : ℕ) := by ring
      linarith
    have hlogK : Real.log K_hi ≤ Real.log 1024 + 4 * Real.log (Real.log (N : ℝ)) := by
      have h := Real.log_le_log hKpos hK_le
      rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hL_pos.ne'), Real.log_pow] at h; simpa using h
    have hlog1024 : Real.log 1024 ≤ 8 := by
      have h1 : (1024 : ℝ) ≤ Real.exp 8 := by
        have he2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he8 : (2.7 : ℝ) ^ (8 : ℕ) ≤ Real.exp 8 := by
          calc (2.7 : ℝ) ^ (8 : ℕ) ≤ (Real.exp 1) ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 8
            _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
        linarith [show (1024 : ℝ) ≤ (2.7 : ℝ) ^ (8 : ℕ) by norm_num]
      have h := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hll_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL_ge1
    nlinarith [sq_nonneg (Real.log (Real.log (N : ℝ)))]
  have hW_edge : ∑ m ∈ M_edge, buchstabW6 m ≤
      (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * 12 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (α * Real.log (N : ℝ))) := by
    have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := buchstabW6)
    have hnn : 0 ≤ ∑ m ∈ S1 ∩ S2, buchstabW6 m := Finset.sum_nonneg fun _ _ => buchstabW6_nonneg _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := buchstabW6) hsub fun m _ _ => buchstabW6_nonneg m
    have hsum12 : (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ))) +
        (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * (Real.log K_hi + 1) / (α * Real.log (N : ℝ))) ≤
        (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * 12 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (α * Real.log (N : ℝ))) := by
      have hfac := mul_le_mul_of_nonneg_left hlogK_le (show 0 ≤ (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 / (α * Real.log (N : ℝ))) by positivity)
      linarith [show (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 / (α * Real.log (N : ℝ))) * (Real.log 2 + 1 + (Real.log K_hi + 1)) =
        (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ))) +
        (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * (Real.log K_hi + 1) / (α * Real.log (N : ℝ))) by ring,
        show (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 / (α * Real.log (N : ℝ))) * (12 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2) =
        (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * 12 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (α * Real.log (N : ℝ))) by ring]
    linarith
  have hmon := mul_le_mul_of_nonneg_left hW_edge (show 0 ≤ (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) by positivity)
  have hrew : (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
        ((Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * 12 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (α * Real.log (N : ℝ)))) =
      ((2 * C_strip / α) * (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * 12 / α)) *
        ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
    field_simp [hα0.ne', hL_pos.ne']
  rw [hrew] at hmon; linarith

end

end HeathBrown2001
