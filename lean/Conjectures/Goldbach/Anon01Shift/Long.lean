import Conjectures.Goldbach.Anon01Shift.Twist
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuLongMajor

/- SPDX-License-Identifier: Apache-2.0
Adapted from ChowlaLiouvilleUniformShifts.CuLongMajor by Goldbach-Proofs contributors.
Keep the original dyadic decomposition for the first pool but use the enlarged
roughness cutoff in the Mobius polynomial. Its bound is supplied by long_supp. -/
open Finset ArithmeticFunction MeasureTheory Complex
open scoped ArithmeticFunction.Moebius BigOperators Classical FourierTransform
noncomputable section
open private CU.single_dyadic_pointwise_bound from Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuLongMajor
open private CU.real_one_le_prod from Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuLongMajor
namespace DeltaShift
open CU.Long ChowlaMajor

set_option maxHeartbeats 2200000 in
private theorem major_from_sqrt (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ε A0 C_beta A_maj : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (hCb : 0 ≤ C_beta) (hAmaj : 1 ≤ A_maj) {k : ℕ} (hk : 1 ≤ k) :
    ∃ H₀ : ℕ, 100 ≤ H₀ ∧
      ∀ (H h M N : ℕ) (P : GoldbachQuasiRh.PrimePoolData k) (β : ℕ → ℂ) (j : ℤ),
        H₀ ≤ H → h ∣ H →
        Real.exp (Real.log (H : ℝ) / 2) ≤ (h : ℝ) →
        1 ≤ M → 1 ≤ N → M * N ≤ h →
        (h : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ) →
        (h : ℝ) ^ (1 / 50 : ℝ) ≤ (N : ℝ) →
        (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) →
        (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i) →
        (∀ i : Fin k, ∀ p ∈ P.pool i,
          p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        ‖majSum P h M N ⌊Real.exp ((Real.log (H : ℝ)) ^ (1 - ε / 8))⌋₊ j A0 (Real.log (H : ℝ)) β‖ ≤
          (h : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_maj) := by
  let A₁ : ℝ := 10 * A0 + C_beta + A_maj + 30
  let k_τ : ℕ := ⌈12 * A0 + 2 * C_beta + A_maj + 40⌉₊
  let k_ξ : ℕ := ⌈12 * A0 + 2 * C_beta + A_maj + 40⌉₊
  have hkτ_ge : 40 ≤ k_τ := by
    have : (40 : ℝ) ≤ 12 * A0 + 2 * C_beta + A_maj + 40 := by linarith
    have : (40 : ℝ) ≤ (k_τ : ℝ) := this.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hkξ_ge : 40 ≤ k_ξ := hkτ_ge
  let C_M := (1:ℝ)
  have hCM : 1 ≤ C_M := le_rfl
  obtain ⟨H₁, hsupp⟩ := Filter.eventually_atTop.mp (long_supp hGRH hε0 hε1 A0 A₁)
  obtain ⟨C_HM, hCHM, hqhj⟩ := GoldbachQuasiRh.qhj (Θ := 1 / 2) (eps := 1 / 10000) (by norm_num) (by norm_num) hGRH (by norm_num)
  obtain ⟨C_ξk, hCξk, hq7a_k⟩ := GoldbachMod8a.q7a k_ξ
  obtain ⟨C_ξ2, hCξ2, hq7a_2⟩ := GoldbachMod8a.q7a 2
  obtain ⟨C_τk, hCτk, hqg3_k⟩ := GoldbachMod8a.qg3 k_τ
  obtain ⟨C_τ2, hCτ2, hqg3_2⟩ := GoldbachMod8a.qg3 2
  obtain ⟨L_1, _, hL_1⟩ := exp_rpow_beats_poly_maj (C := 64) (α := 3 * A0 + 1) (c := 1) (β := ε / 8)
    zero_lt_one (by linarith)
  obtain ⟨L_2, _, hL_2⟩ := exp_rpow_beats_poly_maj (C := 64 * C_M) (α := 2 * A0 + A₁ + 10)
    (c := (1 / 1000 : ℝ)) (β := 1) (by norm_num) zero_lt_one
  let L_3 := (1:ℝ)
  obtain ⟨L_4, _, hL_4⟩ := exp_rpow_beats_poly_maj (C := 16 * C_HM) (α := A0 + 2)
    (c := (1 / 4000 : ℝ)) (β := 1) (by norm_num) zero_lt_one
  let K_ξtail : ℝ := 10 ^ 12 * (C_ξk + 1) * (C_τ2 + 1) ^ 2
  let K_τtail : ℝ := 10 ^ 12 * (C_ξ2 + 1) * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ
  let K_bulk : ℝ := 10 ^ 24 * (C_ξ2 + 1) * (C_τ2 + 1) ^ 2
  let L_poly : ℝ := max (max (10000 : ℝ) (max K_ξtail (max K_τtail K_bulk)))
    (max ((10 ^ 6 : ℝ) ^ (8 / ε)) ((10 ^ 6 * (2 * A₁ + 10) * (16 / ε)) ^ (16 / ε)))
  let L_thr : ℝ := max (max L_1 L_2) (max (max L_3 L_4) L_poly)
  let H₀ : ℕ := max 100 (⌈Real.exp L_thr⌉₊ + 1)
  refine ⟨max H₀ H₁, (le_max_left _ _).trans (le_max_left _ _), fun H h M N P β j hH hhdvd hh_lo hM1 hN1 hMN_h hM_ge hN_ge hV_eq hV_lo hpool hβ_bd hβ_cop => ?_⟩
  obtain ⟨hH,hH₁⟩ := max_le_iff.mp hH
  set L : ℝ := Real.log (H : ℝ)
  set Y : ℝ := (2 : ℝ) ^ j
  set V : ℝ := ∏ i : Fin k, P.V i
  set Z : ℕ := ⌊Real.exp (L ^ (1 - ε / 8))⌋₊
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hV_pos : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  by_cases hex_jv : ∃ b ∈ prodSet P, GoldbachVaughan.jv j b ≠ 0
  swap
  · push Not at hex_jv
    have h0 : majSum P h M N Z j A0 L β = 0 := by
      unfold majSum
      rw [mul_eq_zero]; right
      refine sum_eq_zero fun a ha => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ?_
      rw [hex_jv a ha]; simp
    rw [h0, norm_zero]
    have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
    positivity
  have hL_ge : L_thr ≤ L := by
    have hH_gt : Real.exp L_thr < (H : ℝ) := by
      have h1 : (⌈Real.exp L_thr⌉₊ + 1 : ℕ) ≤ H := (le_max_right 100 _).trans hH
      have h2 : Real.exp L_thr ≤ (⌈Real.exp L_thr⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ((⌈Real.exp L_thr⌉₊ : ℝ) + 1) ≤ (H : ℝ) := by exact_mod_cast h1
      linarith
    calc L_thr = Real.log (Real.exp L_thr) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) hH_gt.le
  have hL10000 : 10000 ≤ L :=
    (le_trans (le_max_left 10000 _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hL_ge
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLA0_ge1 : 1 ≤ L ^ A0 := Real.one_le_rpow hL1 (by linarith)
  have hL_ge_L1 : L_1 ≤ L := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge
  have hL_ge_L2 : L_2 ≤ L := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge
  have hL_ge_L4 : L_4 ≤ L := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hL_ge
  have hL_ge_Kξ : K_ξtail ≤ L :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right 10000 _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hL_ge
  have hL_ge_Kτ : K_τtail ≤ L :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right 10000 _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))).trans hL_ge
  have hL_ge_Kbulk : K_bulk ≤ L :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right 10000 _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))).trans hL_ge
  have hL_eps8 : (10 ^ 6 : ℝ) ≤ L ^ (ε / 8) := by
    have h1 : (10 ^ 6 : ℝ) ^ (8 / ε) ≤ L :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hL_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ ε / 8 by linarith)
    rw [← Real.rpow_mul (by positivity), show (8 / ε) * (ε / 8) = 1 by field_simp [hε0.ne'], Real.rpow_one] at h2
    exact h2
  have hL_eps16 : 10 ^ 6 * (2 * A₁ + 10) * (16 / ε) ≤ L ^ (ε / 16) := by
    have h1 : (10 ^ 6 * (2 * A₁ + 10) * (16 / ε)) ^ (16 / ε) ≤ L :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hL_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ ε / 16 by linarith)
    rw [← Real.rpow_mul (by positivity), show (16 / ε) * (ε / 16) = 1 by field_simp [hε0.ne'], Real.rpow_one] at h2
    exact h2

  have hh_ge_Hhalf : Real.exp (L / 2) ≤ (h : ℝ) := hh_lo
  have hh_pos : 1 ≤ h := by
    have h1 : (1 : ℝ) < (h : ℝ) := lt_of_lt_of_le (by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ < Real.exp (L / 2) := Real.exp_lt_exp.mpr (by linarith)) hh_ge_Hhalf
    exact_mod_cast h1.le
  have hh_posR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
  have hh_ge1R : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
  have hh_le_H : h ≤ H := Nat.le_of_dvd (by omega) hhdvd
  have hh_le_expL : (h : ℝ) ≤ Real.exp L := by
    have hH_eq : (H : ℝ) = Real.exp L := (Real.exp_log (by exact_mod_cast (by omega : 0 < H))).symm
    rw [← hH_eq]; exact_mod_cast hh_le_H
  have hexp_eps8_big : 64 * L ^ (3 * A0 + 1) ≤ Real.exp (L ^ (ε / 8)) := by
    simpa [one_mul] using hL_1 L hL_ge_L1
  have hL2_ev : 64 * C_M * L ^ (2 * A0 + A₁ + 10) ≤ Real.exp (L / 1000) := by
    have := hL_2 L hL_ge_L2; rwa [Real.rpow_one, one_div_mul_eq_div] at this
  have hL4_ev : 16 * C_HM * L ^ (A0 + 2) ≤ Real.exp (L / 4000) := by
    have := hL_4 L hL_ge_L4; rwa [Real.rpow_one, one_div_mul_eq_div] at this
  have hY_big : 8 * (L ^ A0) ^ 3 < Y := by
    obtain ⟨b0, hb0, hjv0⟩ := hex_jv
    have h0v := GoldbachVaughan.q0v hjv0
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hb0
    have hf' : ∀ i, f i ∈ P.pool i := Fintype.mem_piFinset.mp hf
    have hb0_ge : Real.exp (L ^ (ε / 8)) < ((∏ i : Fin k, f i : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      have h0_gt : Real.exp (L ^ (ε / 8)) < (f ⟨0, hk⟩ : ℝ) := (hpool ⟨0, hk⟩ _ (hf' ⟨0, hk⟩)).2.1
      rw [← Finset.mul_prod_erase univ _ (mem_univ ⟨0, hk⟩)]
      have hrest : 1 ≤ ∏ i ∈ univ.erase ⟨0, hk⟩, (f i : ℝ) :=
        CU.real_one_le_prod _ _ fun i _ => by exact_mod_cast (P.prime_mem i _ (hf' i)).one_le
      calc Real.exp (L ^ (ε / 8)) < (f ⟨0, hk⟩ : ℝ) := h0_gt
        _ = (f ⟨0, hk⟩ : ℝ) * 1 := (mul_one _).symm
        _ ≤ (f ⟨0, hk⟩ : ℝ) * ∏ i ∈ univ.erase ⟨0, hk⟩, (f i : ℝ) :=
            mul_le_mul_of_nonneg_left hrest (Nat.cast_nonneg _)
    have hpow3 : (L ^ A0) ^ 3 * L = L ^ (3 * A0 + 1) := by
      rw [← Real.rpow_natCast (L ^ A0), ← Real.rpow_mul hLpos.le, ← Real.rpow_add_one hLpos.ne']
      congr 1; push_cast; ring
    have h32 : 32 * (L ^ A0) ^ 3 < 64 * L ^ (3 * A0 + 1) := by
      rw [← hpow3]; nlinarith only [pow_pos (Real.rpow_pos_of_pos hLpos A0) 3, hL10000]
    linarith only [h0v.2.2, hb0_ge, hexp_eps8_big, h32]
  have hZ_ge8 : 8 ≤ Z := by
    have h1 : (8 : ℝ) ≤ Real.exp (L ^ (1 - ε / 8)) := by
      have h2 : L ^ (ε / 8) ≤ L ^ (1 - ε / 8) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have h3 : (8 : ℝ) ≤ 64 * L ^ (3 * A0 + 1) := by
        have := Real.one_le_rpow hL1 (show (0 : ℝ) ≤ 3 * A0 + 1 by linarith); linarith
      exact h3.trans (hexp_eps8_big.trans (Real.exp_le_exp.mpr h2))
    exact Nat.le_floor h1
  have hZ_gt_LA0 : L ^ A0 < (Z : ℝ) := by
    have h1 : L ^ A0 + 1 < Real.exp (L ^ (1 - ε / 8)) := by
      have h2 : L ^ (ε / 8) ≤ L ^ (1 - ε / 8) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have h3 : L ^ A0 + 1 < 64 * L ^ (3 * A0 + 1) := by
        have hle : L ^ A0 ≤ L ^ (3 * A0 + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        linarith only [hle, hLA0_ge1]
      exact h3.trans_le (hexp_eps8_big.trans (Real.exp_le_exp.mpr h2))
    have hfl := Nat.lt_floor_add_one (Real.exp (L ^ (1 - ε / 8)))
    linarith
  have hherm := hermitian_major_bound (M := M) (N := N) (Z := Z) P hh_pos j hLA0_ge1 hY_big β
  let Z₀ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
  have hZ₀pos : 0 < Z₀ := by
    have : (1:ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := Real.one_le_exp (by positivity)
    exact Nat.le_floor (by simpa)
  let dyadP : Finset ℕ := (range (Nat.log 2 Z₀ + 1)).image (fun r => 2 ^ r)
  let dyadP' : Finset ℕ := dyadP.filter fun P0 => ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0)).Nonempty
  have hdyad'_card_le : (dyadP'.card : ℝ) ≤ 2 * L := by
    have h1 : dyadP'.card ≤ Nat.log 2 Z₀ + 1 := (card_le_card (filter_subset _ _)).trans (card_image_le.trans (by simp))
    have hlog2Z : (Nat.log 2 Z₀ : ℝ) ≤ L ^ (1 / 2 - ε / 16) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ Nat.log 2 Z₀ ≤ (Z₀ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hZ₀pos.ne'
      have hlog := Real.log_le_log (by positivity) (hpow.trans (Nat.floor_le (Real.exp_nonneg _)))
      rw [Real.log_pow, Real.log_exp] at hlog
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv_le : L ^ (1 / 2 - ε / 16) / Real.log 2 ≤ 2 * L ^ (1 / 2 - ε / 16) := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith only [hlog2_ge, Real.rpow_nonneg hLpos.le (1 / 2 - ε / 16)]
    have hrpow_le : L ^ (1 / 2 - ε / 16) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hsqrt_le : L ^ (1 / 2 : ℝ) ≤ L / 4 := by
      have hsq : (4 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
        have h16 : (4 : ℝ) ^ (2 : ℕ) ≤ L := by linarith
        have h := Real.rpow_le_rpow (by positivity) h16 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; norm_num at h; exact h
      have hmul := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hLpos.le (1 / 2 : ℝ))
      rw [← Real.rpow_add hLpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
      linarith
    have h1R : (dyadP'.card : ℝ) ≤ (Nat.log 2 Z₀ : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hdyad'_cover : ∀ p ∈ P.pool ⟨0, hk⟩, ∃ P0 ∈ dyadP', P0 ≤ p ∧ p < 2 * P0 := by
    intro p hp
    have hpb := hpool ⟨0, hk⟩ p hp
    have hp_pos : 0 < p := (P.prime_mem ⟨0, hk⟩ p hp).pos
    have hp_le_Z : p ≤ Z₀ := Nat.le_floor (hpb.2.2.trans (Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))))
    let r : ℕ := Nat.log 2 p
    have hr_lt : r < Nat.log 2 Z₀ + 1 := Nat.lt_succ_of_le (Nat.log_mono_right hp_le_Z)
    have hlo : 2 ^ r ≤ p := Nat.pow_log_le_self 2 hp_pos.ne'
    have hhi : p < 2 * 2 ^ r := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p; rw [pow_succ'] at this; exact this
    refine ⟨2 ^ r, mem_filter.mpr ⟨mem_image.mpr ⟨r, mem_range.mpr hr_lt, rfl⟩,
      ⟨p, mem_filter.mpr ⟨hp, hlo, hhi⟩⟩⟩, hlo, hhi⟩
  have hdyad'_disj : ∀ P1 ∈ dyadP', ∀ P2 ∈ dyadP', P1 ≠ P2 →
      Disjoint ((P.pool ⟨0, hk⟩).filter (fun p => P1 ≤ p ∧ p < 2 * P1))
        ((P.pool ⟨0, hk⟩).filter (fun p => P2 ≤ p ∧ p < 2 * P2)) := by
    intro P1 hP1 P2 hP2 hne
    obtain ⟨r1, _, rfl⟩ := mem_image.mp (mem_filter.mp hP1).1
    obtain ⟨r2, _, rfl⟩ := mem_image.mp (mem_filter.mp hP2).1
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (mem_filter.mp hp1).2; have h2 := (mem_filter.mp hp2).2
    have hrne : r1 ≠ r2 := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · have : 2 * 2 ^ r1 ≤ 2 ^ r2 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
      omega
    · have : 2 * 2 ^ r2 ≤ 2 ^ r1 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
      omega
  have hdyad'_bounds : ∀ P0 ∈ dyadP',
      2 ≤ P0 ∧ Real.exp (L ^ (ε / 8)) / 2 < (P0 : ℝ) ∧ (P0 : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 8)) := by
    intro P0 hP0
    obtain ⟨p, hp⟩ := (mem_filter.mp hP0).2
    rcases mem_filter.mp hp with ⟨hpp, hlo, hhi⟩
    have hpb := hpool ⟨0, hk⟩ p hpp
    have hP0_gt : Real.exp (L ^ (ε / 8)) / 2 < (P0 : ℝ) := by
      have hhiR : (p : ℝ) < 2 * (P0 : ℝ) := by exact_mod_cast hhi
      linarith [hpb.2.1]
    have hP0_ge2 : 2 ≤ P0 := by
      have h2 : (2 : ℝ) < (P0 : ℝ) := by
        have h1 : (4 : ℝ) ≤ 64 * L ^ (3 * A0 + 1) := by
          have := Real.one_le_rpow hL1 (show (0 : ℝ) ≤ 3 * A0 + 1 by linarith); linarith
        linarith only [h1, hexp_eps8_big, hP0_gt]
      exact_mod_cast h2.le
    exact ⟨hP0_ge2, hP0_gt, (Nat.cast_le.mpr hlo).trans hpb.2.2⟩

  obtain ⟨h2int, h2val⟩ := GoldbachQuasiRh.q7l (B0 := 1) (j := 2) zero_lt_one le_rfl
  have h2int' : Integrable (fun ξ : ℝ => (1 + |ξ|) ^ (-(2 : ℝ))) volume := by simpa [div_one] using h2int
  have h2val' : ∫ ξ : ℝ, (1 + |ξ|) ^ (-(2 : ℝ)) = 2 := by
    have h := h2val
    simp only [div_one, Nat.cast_ofNat] at h
    linarith only [h]
  have hq39_L1 : ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖ ≤ 2 * (C_ξ2 + 1) := by
    have hint2 : Integrable (fun ξ : ℝ => ‖𝓕 GoldbachMod8a.q39 ξ‖) volume :=
      (h2int'.const_mul C_ξ2).mono' continuous_fourier_q39.norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hq7a_2 ξ)
    calc ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖
        ≤ ∫ ξ : ℝ, C_ξ2 * (1 + |ξ|) ^ (-(2 : ℝ)) := integral_mono hint2 (h2int'.const_mul C_ξ2) hq7a_2
      _ = C_ξ2 * 2 := by rw [MeasureTheory.integral_const_mul, h2val']
      _ ≤ 2 * (C_ξ2 + 1) := by linarith
  have hq39_tail4 : ∫ ξ in (Set.Icc (-(L ^ 2)) (L ^ 2))ᶜ, ‖𝓕 GoldbachMod8a.q39 ξ‖ * (1 + |ξ|) ^ 4 ≤
      2 * (C_ξk + 1) * L ^ (2 * (6 - (k_ξ : ℝ))) := by
    have hdom : ∀ ξ ∈ (Set.Icc (-(L ^ 2)) (L ^ 2))ᶜ,
        ‖𝓕 GoldbachMod8a.q39 ξ‖ * (1 + |ξ|) ^ 4 ≤
          (C_ξk * L ^ (2 * (6 - (k_ξ : ℝ)))) * (1 + |ξ|) ^ (-(2 : ℝ)) := by
      intro ξ hξ
      have hgt : L ^ 2 < |ξ| := by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hξ
        rcases hξ with h1 | h2
        · rw [abs_of_neg (by nlinarith only [h1, hLpos])]; nlinarith only [h1, hLpos]
        · rw [abs_of_pos (by nlinarith only [h2, hLpos])]; linarith only [h2]
      have h1ξ : 0 < 1 + |ξ| := by positivity
      have hpow : (1 + |ξ|) ^ (-(k_ξ : ℝ)) * (1 + |ξ|) ^ 4 =
          (1 + |ξ|) ^ (6 - (k_ξ : ℝ)) * (1 + |ξ|) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast (1 + |ξ|) 4, ← Real.rpow_add h1ξ, ← Real.rpow_add h1ξ]
        congr 1; push_cast; ring
      have hmono : (1 + |ξ|) ^ (6 - (k_ξ : ℝ)) ≤ L ^ (2 * (6 - (k_ξ : ℝ))) := by
        have h40 : (40 : ℝ) ≤ (k_ξ : ℝ) := by exact_mod_cast hkξ_ge
        have hexp_np : 6 - (k_ξ : ℝ) ≤ 0 := by linarith only [h40]
        have hL2_pos : 0 < L ^ 2 := by positivity
        calc (1 + |ξ|) ^ (6 - (k_ξ : ℝ)) ≤ (L ^ 2) ^ (6 - (k_ξ : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hL2_pos (by linarith only [hgt]) hexp_np
          _ = L ^ (2 * (6 - (k_ξ : ℝ))) := by
              rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hLpos.le]
              simp only [Nat.cast_ofNat]
      calc ‖𝓕 GoldbachMod8a.q39 ξ‖ * (1 + |ξ|) ^ 4
          ≤ (C_ξk * (1 + |ξ|) ^ (-(k_ξ : ℝ))) * (1 + |ξ|) ^ 4 :=
            mul_le_mul_of_nonneg_right (hq7a_k ξ) (by positivity)
        _ = C_ξk * ((1 + |ξ|) ^ (6 - (k_ξ : ℝ)) * (1 + |ξ|) ^ (-(2 : ℝ))) := by rw [mul_assoc, hpow]
        _ ≤ C_ξk * (L ^ (2 * (6 - (k_ξ : ℝ))) * (1 + |ξ|) ^ (-(2 : ℝ))) := by gcongr
        _ = _ := by ring
    have hint_lhs : IntegrableOn (fun ξ : ℝ => ‖𝓕 GoldbachMod8a.q39 ξ‖ * (1 + |ξ|) ^ 4)
        (Set.Icc (-(L ^ 2)) (L ^ 2))ᶜ volume := by
      refine ((h2int'.const_mul (C_ξk * L ^ (2 * (6 - (k_ξ : ℝ))))).integrableOn).mono'
        (continuous_fourier_q39.norm.mul ((continuous_const.add continuous_abs).pow 4)).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Icc.compl).mpr (Filter.Eventually.of_forall fun ξ hξ => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hdom ξ hξ))
    calc ∫ ξ in (Set.Icc (-(L ^ 2)) (L ^ 2))ᶜ, ‖𝓕 GoldbachMod8a.q39 ξ‖ * (1 + |ξ|) ^ 4
        ≤ ∫ ξ in (Set.Icc (-(L ^ 2)) (L ^ 2))ᶜ, (C_ξk * L ^ (2 * (6 - (k_ξ : ℝ)))) * (1 + |ξ|) ^ (-(2 : ℝ)) :=
          setIntegral_mono_on hint_lhs (h2int'.const_mul _).integrableOn measurableSet_Icc.compl hdom
      _ ≤ ∫ ξ : ℝ, (C_ξk * L ^ (2 * (6 - (k_ξ : ℝ)))) * (1 + |ξ|) ^ (-(2 : ℝ)) :=
          setIntegral_le_integral (h2int'.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity)
      _ = (C_ξk * L ^ (2 * (6 - (k_ξ : ℝ)))) * 2 := by rw [MeasureTheory.integral_const_mul, h2val']
      _ ≤ 2 * (C_ξk + 1) * L ^ (2 * (6 - (k_ξ : ℝ))) := by
          have : 0 ≤ L ^ (2 * (6 - (k_ξ : ℝ))) := by positivity
          nlinarith only [this]

  have hinner_q : ∀ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∀ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
      ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
        ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖ *
          ((q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2) ≤
      (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (-A_maj - 2 * A0) := by
    intro q hq j_arc _
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hq_le : (q : ℝ) ≤ L ^ A0 := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
    have : NeZero q := ⟨by omega⟩
    have : NeZero h := ⟨by omega⟩
    have : NeZero (q * h) := ⟨by positivity⟩
    have hq_le_h500 : (q : ℝ) ≤ (h : ℝ) ^ (1 / 500 : ℝ) := by
      have h1 : L ^ A0 ≤ Real.exp (L / 1000) := by
        have ha : L ^ A0 ≤ L ^ (2 * A0 + A₁ + 10) := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A₁]; linarith)
        have hle : L ^ A0 ≤ 64 * C_M * L ^ (2 * A0 + A₁ + 10) := by nlinarith only [hCM, ha, hLA0_ge1]
        exact hle.trans hL2_ev
      have h2 : Real.exp (L / 1000) ≤ (h : ℝ) ^ (1 / 500 : ℝ) := by
        have : Real.exp (L / 1000) = (Real.exp (L / 2)) ^ (1 / 500 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
        rw [this]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hh_ge_Hhalf (by norm_num)
      exact hq_le.trans (h1.trans h2)
    have hq_le_h : (q : ℝ) ≤ (h : ℝ) :=
      hq_le_h500.trans ((Real.rpow_le_rpow_of_exponent_le hh_ge1R (by norm_num)).trans_eq (Real.rpow_one _))
    have hNq : q ≤ N := by
      have : (q : ℝ) ≤ (N : ℝ) := hq_le_h500.trans ((Real.rpow_le_rpow_of_exponent_le hh_ge1R (by norm_num)).trans hN_ge)
      exact_mod_cast this
    have hpool_cop_qh : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime (q * h) := fun i p hp => by
      have hpb := hpool i p hp
      have hp_pr := P.prime_mem i p hp
      have hp_gt_q : q < p := by
        have h1 : (q : ℝ) < (p : ℝ) := by
          have : L ^ A0 < 64 * L ^ (3 * A0 + 1) := by
            have := Real.rpow_le_rpow_of_exponent_le hL1 (show A0 ≤ 3 * A0 + 1 by linarith)
            linarith only [this, hLA0_ge1]
          linarith only [hq_le, this, hexp_eps8_big, hpb.2.1]
        exact_mod_cast h1
      exact Nat.Coprime.mul_right ((hp_pr.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hq1 hp_gt_q)) hpb.1
    have hcop_b_qh : ∀ b ∈ prodSet P, b.Coprime (q * h) := fun b hb => (prodSet_mem_props P hpool_cop_qh hb).2
    have hcop_m_qh : ∀ m ∈ Ioc M (2 * M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime (q * h) := by
      intro m hm hmh hq25
      refine Nat.Coprime.mul_right ?_ hmh
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hp_m : p ∣ m := hp_dvd.trans (Nat.gcd_dvd_left m q)
      have hp_q : p ∣ q := hp_dvd.trans (Nat.gcd_dvd_right m q)
      have hm_ne : m ≠ 0 := by have := (mem_Ioc.mp hm).1; omega
      have hrough : ∀ r ∈ m.primeFactors, Z < r := by
        unfold GoldbachQuasiRh.q25 at hq25; split_ifs at hq25 with h
        · exact h
        · exact absurd rfl hq25
      have hp_gt_Z : Z < p := hrough p (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_m, hm_ne⟩)
      have hp_le_q : p ≤ q := Nat.le_of_dvd hq1 hp_q
      have hZ_lt_q : (Z : ℝ) < (q : ℝ) := by exact_mod_cast (hp_gt_Z.trans_le hp_le_q)
      linarith only [hq_le, hZ_gt_LA0, hZ_lt_q]

    let B_in : ℝ := (h : ℝ) * V ^ 2 * Y ^ 2 *
      (10 ^ 20 * (C_τ2 + 1) ^ 2 * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁) +
       10 ^ 8 * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ * L ^ (4 * A0 + 2 * C_beta + 15 - 2 * (k_τ : ℝ)))
    let B_out : ℝ := (h : ℝ) * V ^ 2 * Y ^ 2 *
      (10 ^ 8 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0 + 2 * C_beta + 3))
    have hpt_Gfull : ∀ ω ∈ Set.Icc (-2 * L ^ A0) (2 * L ^ A0), ∀ ξ : ℝ,
        (q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2 ≤
          4 * L ^ (2 * A0) * (if |ξ| ≤ L ^ 2 then B_in else B_out * (1 + |ξ|) ^ 4) := by
      intro ω hω_mem ξ
      have hω : |ω| ≤ 2 * L ^ A0 := abs_le.mpr ⟨by linarith [hω_mem.1], hω_mem.2⟩
      have hred := dyadic_gcd_reduction P hq1 hh_pos hM1 hNq j (j_arc : ℤ) ω ξ hcop_b_qh hcop_m_qh hβ_cop
      refine (mul_le_mul_of_nonneg_left hred (Nat.cast_nonneg q)).trans ?_
      have hg1_bd : ∀ g₁ ∈ q.divisors,
          let Q := (q / g₁) * h
          let N₀ := N / g₁
          let β₁ : ℕ → ℂ := fun n' =>
            if n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
          let β₂ : ℕ → ℂ := fun n' =>
            if n' = 2 * N₀ + 1 ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
          (∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
              ‖G_dyad P h Q M N₀ Z j q (j_arc : ℤ) ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * (N₀ : ℝ)) / (h : ℝ)) β₁ r''‖ ^ 2) +
          (∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
              ‖G_dyad P h Q M (N₀ + 1) Z j q (j_arc : ℤ) ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * ((N₀ + 1 : ℕ) : ℝ)) / (h : ℝ)) β₂ r''‖ ^ 2) ≤
          2 * (if |ξ| ≤ L ^ 2 then B_in else B_out * (1 + |ξ|) ^ 4) := by
        intro g₁ hg₁
        dsimp only
        have hg₁q : g₁ ∣ q := (Nat.mem_divisors.mp hg₁).1
        have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁q (by omega)
        have hg₁_le : g₁ ≤ q := Nat.le_of_dvd hq1 hg₁q
        have hq1_pos : 1 ≤ q / g₁ := Nat.div_pos hg₁_le hg₁_pos
        set Q : ℕ := (q / g₁) * h
        set N₀ : ℕ := N / g₁
        have hQ_pos : 1 ≤ Q := Nat.mul_pos hq1_pos hh_pos
        have : NeZero Q := ⟨by omega⟩
        have hQ_dvd : Q ∣ q * h := Nat.mul_dvd_mul_right (Nat.div_dvd_of_dvd hg₁q) h
        have hq_dvd : q ∣ q * h := dvd_mul_right q h
        have hQ_ge_h : (h : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left h hq1_pos
        have hQ_le : (Q : ℝ) ≤ L ^ A0 * (h : ℝ) := by
          have h1 : Q ≤ q * h := Nat.le_of_dvd (Nat.mul_pos hq1 hh_pos) hQ_dvd
          calc (Q : ℝ) ≤ ((q * h : ℕ) : ℝ) := by exact_mod_cast h1
            _ = (q : ℝ) * (h : ℝ) := Nat.cast_mul q h
            _ ≤ L ^ A0 * (h : ℝ) := mul_le_mul_of_nonneg_right hq_le hh_posR.le
        have hlog_Q : Real.log (Q : ℝ) ≤ 2 * L := by
          have h1 : (Q : ℝ) ≤ Real.exp (2 * L) := by
            have hLA0_le_h : L ^ A0 ≤ (h : ℝ) := by
              have ha := Real.rpow_le_rpow_of_exponent_le hL1 (show A0 ≤ 2 * A0 + A₁ + 10 by dsimp [A₁]; linarith only [hA0, hCb, hAmaj])
              have hle : L ^ A0 ≤ Real.exp (L / 1000) := (by nlinarith only [hCM, ha, hLA0_ge1] : L ^ A0 ≤ 64 * C_M * L ^ (2 * A0 + A₁ + 10)).trans hL2_ev
              exact hle.trans ((Real.exp_le_exp.mpr (by linarith only [hL10000])).trans hh_ge_Hhalf)
            have h2 : (Q : ℝ) ≤ (h : ℝ) * (h : ℝ) := hQ_le.trans (mul_le_mul_of_nonneg_right hLA0_le_h hh_posR.le)
            have h3 : (h : ℝ) * (h : ℝ) ≤ Real.exp L * Real.exp L := mul_le_mul hh_le_expL hh_le_expL hh_posR.le (Real.exp_nonneg _)
            rw [← Real.exp_add, show L + L = 2 * L by ring] at h3
            exact h2.trans h3
          calc Real.log (Q : ℝ) ≤ Real.log (Real.exp (2 * L)) := Real.log_le_log (Nat.cast_pos.mpr hQ_pos) h1
            _ = 2 * L := Real.log_exp _
        have hN₀_ge : (h : ℝ) ^ (1 / 100 : ℝ) ≤ (N₀ : ℝ) := by
          have h1 : (h : ℝ) ^ (1 / 50 : ℝ) / (h : ℝ) ^ (1 / 500 : ℝ) ≤ (N : ℝ) / (g₁ : ℝ) :=
            div_le_div₀ (by positivity) hN_ge (Nat.cast_pos.mpr hg₁_pos)
              ((Nat.cast_le.mpr hg₁_le).trans hq_le_h500)
          rw [← Real.rpow_sub hh_posR, show (1 / 50 : ℝ) - 1 / 500 = 9 / 500 by norm_num] at h1
          have h2 : (h : ℝ) ^ (1 / 100 : ℝ) + 1 ≤ (h : ℝ) ^ (9 / 500 : ℝ) := by
            have hh100_ge2 : (2 : ℝ) ≤ (h : ℝ) ^ (4 / 500 : ℝ) := by
              have h3 : Real.exp (4 * L / 1000) ≤ (h : ℝ) ^ (4 / 500 : ℝ) := by
                have : Real.exp (4 * L / 1000) = (Real.exp (L / 2)) ^ (4 / 500 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
                rw [this]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hh_ge_Hhalf (by norm_num)
              have h4 : (2 : ℝ) ≤ Real.exp (4 * L / 1000) := by linarith only [hL10000, Real.add_one_le_exp (4 * L / 1000)]
              exact h4.trans h3
            have hmul := mul_le_mul_of_nonneg_left hh100_ge2 (Real.rpow_nonneg hh_posR.le (1 / 100 : ℝ))
            rw [← Real.rpow_add hh_posR, show (1 / 100 : ℝ) + 4 / 500 = 9 / 500 by norm_num] at hmul
            have hge1 : (1 : ℝ) ≤ (h : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow hh_ge1R (by norm_num)
            linarith only [hmul, hge1]
          have hdiv_fl : (N : ℝ) / (g₁ : ℝ) - 1 < (N₀ : ℝ) := by
            have hdm := Nat.div_add_mod N g₁
            have hrem : N % g₁ < g₁ := Nat.mod_lt N hg₁_pos
            have hR : (N : ℝ) = (g₁ : ℝ) * (N₀ : ℝ) + ((N % g₁ : ℕ) : ℝ) := by exact_mod_cast hdm.symm
            have hremR : ((N % g₁ : ℕ) : ℝ) < (g₁ : ℝ) := by exact_mod_cast hrem
            have hg1R : (0 : ℝ) < (g₁ : ℝ) := Nat.cast_pos.mpr hg₁_pos
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hg1R]; nlinarith only [hR, hremR, hg1R]
          linarith only [h1, h2, hdiv_fl]

        have happly_N' : ∀ (N' : ℕ) (hN'_le : g₁ * N' ≤ 2 * N) (hN'_ge : (h : ℝ) ^ (1 / 100 : ℝ) ≤ (N' : ℝ))
            (β' : ℕ → ℂ) (hβ'_bd : ∀ n' ∈ Ioc N' (2 * N'), ‖β' n'‖ ≤ L ^ C_beta)
            (hβ'_cop : ∀ n' ∈ Ioc N' (2 * N'), β' n' ≠ 0 → n'.Coprime Q),
            (∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
              ‖G_dyad P h Q M N' Z j q (j_arc : ℤ) ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * (N' : ℝ)) / (h : ℝ)) β' r''‖ ^ 2) ≤
            if |ξ| ≤ L ^ 2 then B_in else B_out * (1 + |ξ|) ^ 4 := by
          intro N' hN'_le hN'_ge β' hβ'_bd hβ'_cop
          have hN'1 : 1 ≤ N' := by
            have : (1 : ℝ) ≤ (N' : ℝ) := (Real.one_le_rpow hh_ge1R (by norm_num)).trans hN'_ge
            exact_mod_cast this
          have hMN'_le : ((M * N' : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by
            have h1 : g₁ * (M * N') ≤ 2 * (M * N) := by
              calc g₁ * (M * N') = M * (g₁ * N') := by ring
                _ ≤ M * (2 * N) := Nat.mul_le_mul_left M hN'_le
                _ = 2 * (M * N) := by ring
            have h2 : M * N' ≤ 2 * h := by
              have : 1 * (M * N') ≤ g₁ * (M * N') := Nat.mul_le_mul_right _ hg₁_pos
              omega
            exact_mod_cast h2
          have hMN'_Q : ((M * N' : ℕ) : ℝ) / (Q : ℝ) ≤ 2 := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hQ_pos)]
            have h1 : g₁ * (M * N') ≤ 2 * (g₁ * Q) := by
              have h2 : M * (g₁ * N') ≤ 2 * (M * N) := by
                calc M * (g₁ * N') ≤ M * (2 * N) := Nat.mul_le_mul_left M hN'_le
                  _ = 2 * (M * N) := by ring
              have h3 : 2 * (M * N) ≤ 2 * h := Nat.mul_le_mul_left 2 hMN_h
              have h4 : 2 * h ≤ 2 * (q * h) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left h hq1)
              have h5 : q * h = g₁ * Q := by dsimp only [Q]; rw [← mul_assoc, Nat.mul_div_cancel' hg₁q]
              have hcomm : g₁ * (M * N') = M * (g₁ * N') := by ring
              omega
            have h2 : M * N' ≤ 2 * Q := Nat.le_of_mul_le_mul_left (by rw [mul_left_comm 2 g₁ Q] at h1; exact h1) hg₁_pos
            exact_mod_cast h2
          have hlog_4MN' : 1 + Real.log ((4 * (M * N') : ℕ) : ℝ) ≤ 2 * L := by
            have h1 : ((4 * (M * N') : ℕ) : ℝ) ≤ 8 * Real.exp L := by
              rw [Nat.cast_mul, Nat.cast_ofNat]; linarith only [hMN'_le, hh_le_expL]
            have hlog := Real.log_le_log (by exact_mod_cast (by have := Nat.mul_pos hM1 hN'1; omega : 0 < 4 * (M * N'))) h1
            rw [Real.log_mul (by norm_num) (Real.exp_ne_zero L), Real.log_exp] at hlog
            have hlog8 : Real.log 8 ≤ 3 := by
              have : (8 : ℝ) ≤ Real.exp 3 := by
                have h2 := Real.add_one_le_exp (1 : ℝ)
                have : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [h2]) 3
                rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this]
              calc Real.log 8 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) this
                _ = 3 := Real.log_exp 3
            linarith only [hlog, hlog8, hL10000]
          have hα₀_le : |(ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * (N' : ℝ)) / (h : ℝ)| ≤ 2 * |ξ - ω| := by
            rw [abs_div, abs_mul, abs_of_pos hh_posR, abs_of_nonneg (show (0 : ℝ) ≤ (g₁ : ℝ) * (M : ℝ) * (N' : ℝ) by positivity)]
            have hfac : (g₁ : ℝ) * (M : ℝ) * (N' : ℝ) / (h : ℝ) ≤ 2 := by
              rw [div_le_iff₀ hh_posR]
              have h1 : g₁ * M * N' ≤ 2 * h := by
                calc g₁ * M * N' = M * (g₁ * N') := by ring
                  _ ≤ M * (2 * N) := Nat.mul_le_mul_left M hN'_le
                  _ = 2 * (M * N) := by ring
                  _ ≤ 2 * h := Nat.mul_le_mul_left 2 hMN_h
              exact_mod_cast h1
            calc |ξ - ω| * ((g₁ : ℝ) * (M : ℝ) * (N' : ℝ)) / (h : ℝ)
                = |ξ - ω| * ((g₁ : ℝ) * (M : ℝ) * (N' : ℝ) / (h : ℝ)) := by ring
              _ ≤ |ξ - ω| * 2 := mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
              _ = 2 * |ξ - ω| := by ring
          have hcop_m_Q : ∀ m ∈ Ioc M (2 * M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime Q :=
            fun m hm hmh hq25 => (hcop_m_qh m hm hmh hq25).coprime_dvd_right hQ_dvd
          refine (CU.single_dyadic_pointwise_bound hk P hV_eq (hV_lo ⟨0, hk⟩) hM1 hN'1 hQ_dvd hq_dvd
            hpool_cop_qh hcop_m_Q hL10000 hA0 hCb (by dsimp [A₁]; linarith) hβ'_bd hβ'_cop
            hMN'_le hMN'_Q hlog_4MN' hQ_le hlog_Q hQ_ge_h
            (fun P0 hP0 => by have := (hdyad'_bounds P0 hP0).1; omega) hdyad'_card_le hdyad'_cover hdyad'_disj
            hq_le j (j_arc : ℤ) hω hα₀_le (by omega) hCτ2 hCτk hqg3_2 hqg3_k
            (fun _ τ hτ => ⟨fun χ =>
              hsupp H hH₁ hh_pos hhdvd hh_ge_Hhalf hM_ge hQ_le
                (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) χ,
              fun ψ P0 hP0 ξ' =>
                qmx_qhj_bound hε0 hε1 hA0 (by dsimp [A₁]; linarith) hCb hCHM hqhj hQ_dvd hq_dvd hN'1
                  (fun p hp => ⟨P.prime_mem ⟨0, hk⟩ p (mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
                    (mem_filter.mp hp).2.2, hpool_cop_qh ⟨0, hk⟩ p (mem_filter.mp hp).1⟩)
                  hL10000 hh_ge_Hhalf hh_le_expL hq_le hq_le_h hN'_ge
                  (hdyad'_bounds P0 hP0).1 (hdyad'_bounds P0 hP0).2.1 (hdyad'_bounds P0 hP0).2.2
                  hL4_ev hL_eps16 ψ hβ'_bd τ ξ'⟩)).trans_eq ?_
          dsimp only [B_in, B_out]; split_ifs <;> ring

        have hcop_from_gcd : ∀ n' : ℕ, g₁ * n' ∈ Ioc N (2 * N) → (g₁ * n').gcd q = g₁ →
            β (g₁ * n') ≠ 0 → n'.Coprime Q := by
          intro n' hmem hgcd hnz
          have hcop_h : n'.Coprime h := (hβ_cop (g₁ * n') hmem hnz).coprime_dvd_left (dvd_mul_left n' g₁)
          have hcop_q1 : n'.Coprime (q / g₁) := by
            rw [Nat.coprime_iff_gcd_eq_one]
            have hmul : g₁ * n'.gcd (q / g₁) = g₁ * 1 := by
              rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hg₁q, hgcd, mul_one]
            exact Nat.eq_of_mul_eq_mul_left hg₁_pos hmul
          exact Nat.Coprime.mul_right hcop_q1 hcop_h
        have h1_le := happly_N' N₀ (le_trans (Nat.mul_div_le N g₁) (by omega)) hN₀_ge
          (fun n' => if n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0)
          (fun n' _ => by
            split_ifs with hc
            · exact hβ_bd _ hc.2.1
            · rw [norm_zero]; positivity)
          (fun n' _ hnz => by
            split_ifs at hnz with hc
            · exact hcop_from_gcd n' hc.2.1 hc.2.2 hnz
            · exact absurd rfl hnz)
        have h2_le := happly_N' (N₀ + 1)
          (by
            have hmul : g₁ * N₀ ≤ N := Nat.mul_div_le N g₁
            have hdist : g₁ * (N₀ + 1) = g₁ * N₀ + g₁ := by ring
            omega)
          (hN₀_ge.trans (by exact_mod_cast Nat.le_succ N₀))
          (fun n' => if n' = 2 * N₀ + 1 ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0)
          (fun n' _ => by
            split_ifs with hc
            · exact hβ_bd _ hc.2.1
            · rw [norm_zero]; positivity)
          (fun n' _ hnz => by
            split_ifs at hnz with hc
            · exact hcop_from_gcd n' hc.2.1 hc.2.2 hnz
            · exact absurd rfl hnz)
        linarith
      calc (q : ℝ) * (2 * ∑ g₁ ∈ q.divisors, _)
          ≤ (q : ℝ) * (2 * ∑ _g₁ ∈ q.divisors, (2 * (if |ξ| ≤ L ^ 2 then B_in else B_out * (1 + |ξ|) ^ 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum hg1_bd) (by norm_num)) (Nat.cast_nonneg q)
        _ = 4 * ((q : ℝ) * (q.divisors.card : ℝ)) * (if |ξ| ≤ L ^ 2 then B_in else B_out * (1 + |ξ|) ^ 4) := by
            simp only [sum_const, nsmul_eq_mul]; ring
        _ ≤ 4 * L ^ (2 * A0) * (if |ξ| ≤ L ^ 2 then B_in else B_out * (1 + |ξ|) ^ 4) := by
            have hqdiv : (q.divisors.card : ℝ) ≤ (q : ℝ) := by
              have hsub : q.divisors ⊆ Icc 1 q := fun d hd =>
                mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq1,
                  Nat.le_of_dvd hq1 (Nat.mem_divisors.mp hd).1⟩
              exact_mod_cast (card_le_card hsub).trans (by simp)
            have hqq : (q : ℝ) * (q.divisors.card : ℝ) ≤ L ^ (2 * A0) := by
              calc (q : ℝ) * (q.divisors.card : ℝ) ≤ (q : ℝ) * (q : ℝ) :=
                    mul_le_mul_of_nonneg_left hqdiv (Nat.cast_nonneg q)
                _ ≤ L ^ A0 * L ^ A0 := mul_le_mul hq_le hq_le (Nat.cast_nonneg q) (by positivity)
                _ = L ^ (2 * A0) := by rw [← Real.rpow_add hLpos]; congr 1; ring
            have hif_nn : 0 ≤ if |ξ| ≤ L ^ 2 then B_in else B_out * (1 + |ξ|) ^ 4 := by
              split_ifs <;> (dsimp only [B_in, B_out]; positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqq (by norm_num)) hif_nn

    have hξ_int_le : ∀ ω ∈ Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
        ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖ *
          ((q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2) ≤
        4 * L ^ (2 * A0) * (2 * (C_ξ2 + 1) * B_in + 2 * (C_ξk + 1) * L ^ (2 * (6 - (k_ξ : ℝ))) * B_out) := by
      intro ω hω_mem
      let g_ξ (ξ : ℝ) : ℝ := ‖𝓕 GoldbachMod8a.q39 ξ‖ *
        ((q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2)
      let dom_ξ (ξ : ℝ) : ℝ := 4 * L ^ (2 * A0) *
        (‖𝓕 GoldbachMod8a.q39 ξ‖ * (if |ξ| ≤ L ^ 2 then B_in else B_out * (1 + |ξ|) ^ 4))
      have hdom_split : (fun ξ : ℝ => ‖𝓕 GoldbachMod8a.q39 ξ‖ * (if |ξ| ≤ L ^ 2 then B_in else B_out * (1 + |ξ|) ^ 4)) =
          fun ξ => (Set.Icc (-(L ^ 2)) (L ^ 2)).indicator (fun ξ => ‖𝓕 GoldbachMod8a.q39 ξ‖ * B_in) ξ +
            ((Set.Icc (-(L ^ 2)) (L ^ 2))ᶜ).indicator (fun ξ => ‖𝓕 GoldbachMod8a.q39 ξ‖ * (B_out * (1 + |ξ|) ^ 4)) ξ := by
        funext ξ
        by_cases hξ : |ξ| ≤ L ^ 2
        · have hm : ξ ∈ Set.Icc (-(L ^ 2)) (L ^ 2) := abs_le.mp hξ
          simp [hξ, hm]
        · have hm : ξ ∉ Set.Icc (-(L ^ 2)) (L ^ 2) := fun h => hξ (abs_le.mpr h)
          simp [hξ, hm]
      have hint_in : Integrable ((Set.Icc (-(L ^ 2)) (L ^ 2)).indicator (fun ξ => ‖𝓕 GoldbachMod8a.q39 ξ‖ * B_in)) volume := by
        have hq39_n : Integrable (fun ξ : ℝ => ‖𝓕 GoldbachMod8a.q39 ξ‖) volume :=
          (h2int'.const_mul C_ξ2).mono' continuous_fourier_q39.norm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hq7a_2 ξ)
        exact (hq39_n.mul_const B_in).indicator measurableSet_Icc
      have hint_out : Integrable (((Set.Icc (-(L ^ 2)) (L ^ 2))ᶜ).indicator (fun ξ => ‖𝓕 GoldbachMod8a.q39 ξ‖ * (B_out * (1 + |ξ|) ^ 4))) volume := by
        have hint_tail : IntegrableOn (fun ξ : ℝ => ‖𝓕 GoldbachMod8a.q39 ξ‖ * (1 + |ξ|) ^ 4)
            (Set.Icc (-(L ^ 2)) (L ^ 2))ᶜ volume := by
          refine ((h2int'.const_mul (C_ξk * L ^ (2 * (6 - (k_ξ : ℝ))))).integrableOn).mono'
            (continuous_fourier_q39.norm.mul ((continuous_const.add continuous_abs).pow 4)).aestronglyMeasurable
            ((ae_restrict_iff' measurableSet_Icc.compl).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_))
          rw [Real.norm_of_nonneg (by positivity)]
          have hgt : L ^ 2 < |ξ| := by
            simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hξ
            rcases hξ with h1 | h2
            · rw [abs_of_neg (by nlinarith only [h1, hLpos])]; nlinarith only [h1, hLpos]
            · rw [abs_of_pos (by nlinarith only [h2, hLpos])]; linarith only [h2]
          have h1ξ : 0 < 1 + |ξ| := by positivity
          have hpow : (1 + |ξ|) ^ (-(k_ξ : ℝ)) * (1 + |ξ|) ^ 4 =
              (1 + |ξ|) ^ (6 - (k_ξ : ℝ)) * (1 + |ξ|) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_natCast (1 + |ξ|) 4, ← Real.rpow_add h1ξ, ← Real.rpow_add h1ξ]
            congr 1; push_cast; ring
          have hmono : (1 + |ξ|) ^ (6 - (k_ξ : ℝ)) ≤ L ^ (2 * (6 - (k_ξ : ℝ))) := by
            have h40 : (40 : ℝ) ≤ (k_ξ : ℝ) := by exact_mod_cast hkξ_ge
            have hexp_np : 6 - (k_ξ : ℝ) ≤ 0 := by linarith only [h40]
            calc (1 + |ξ|) ^ (6 - (k_ξ : ℝ)) ≤ (L ^ 2) ^ (6 - (k_ξ : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hgt]) hexp_np
              _ = L ^ (2 * (6 - (k_ξ : ℝ))) := by
                  rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hLpos.le]
                  simp only [Nat.cast_ofNat]
          calc ‖𝓕 GoldbachMod8a.q39 ξ‖ * (1 + |ξ|) ^ 4
              ≤ (C_ξk * (1 + |ξ|) ^ (-(k_ξ : ℝ))) * (1 + |ξ|) ^ 4 :=
                mul_le_mul_of_nonneg_right (hq7a_k ξ) (by positivity)
            _ = C_ξk * ((1 + |ξ|) ^ (6 - (k_ξ : ℝ)) * (1 + |ξ|) ^ (-(2 : ℝ))) := by rw [mul_assoc, hpow]
            _ ≤ C_ξk * (L ^ (2 * (6 - (k_ξ : ℝ))) * (1 + |ξ|) ^ (-(2 : ℝ))) := by gcongr
            _ = _ := by ring
        have hrew : (fun ξ : ℝ => ‖𝓕 GoldbachMod8a.q39 ξ‖ * (B_out * (1 + |ξ|) ^ 4)) =
            fun ξ => B_out * (‖𝓕 GoldbachMod8a.q39 ξ‖ * (1 + |ξ|) ^ 4) := by funext ξ; ring
        rw [hrew]
        exact IntegrableOn.integrable_indicator (hint_tail.const_mul B_out) measurableSet_Icc.compl
      have hdom_eq : dom_ξ = fun ξ => 4 * L ^ (2 * A0) *
          ((Set.Icc (-(L ^ 2)) (L ^ 2)).indicator (fun ξ => ‖𝓕 GoldbachMod8a.q39 ξ‖ * B_in) ξ +
            ((Set.Icc (-(L ^ 2)) (L ^ 2))ᶜ).indicator (fun ξ => ‖𝓕 GoldbachMod8a.q39 ξ‖ * (B_out * (1 + |ξ|) ^ 4)) ξ) := by
        funext ξ; dsimp only [dom_ξ]; rw [congrFun hdom_split ξ]
      have hdom_int : Integrable dom_ξ volume := by
        rw [hdom_eq]; exact (hint_in.add hint_out).const_mul _
      calc ∫ ξ : ℝ, g_ξ ξ
          ≤ ∫ ξ : ℝ, dom_ξ ξ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by dsimp only [g_ξ]; positivity) hdom_int
              (Filter.Eventually.of_forall fun ξ => by
                dsimp only [g_ξ, dom_ξ]
                exact (mul_le_mul_of_nonneg_left (hpt_Gfull ω hω_mem ξ) (norm_nonneg _)).trans_eq (by ring))
        _ = 4 * L ^ (2 * A0) *
              ((∫ ξ in Set.Icc (-(L ^ 2)) (L ^ 2), ‖𝓕 GoldbachMod8a.q39 ξ‖ * B_in) +
               ∫ ξ in (Set.Icc (-(L ^ 2)) (L ^ 2))ᶜ, ‖𝓕 GoldbachMod8a.q39 ξ‖ * (B_out * (1 + |ξ|) ^ 4)) := by
            rw [hdom_eq, MeasureTheory.integral_const_mul,
              MeasureTheory.integral_add hint_in hint_out,
              MeasureTheory.integral_indicator measurableSet_Icc,
              MeasureTheory.integral_indicator measurableSet_Icc.compl]
        _ ≤ 4 * L ^ (2 * A0) * (2 * (C_ξ2 + 1) * B_in + 2 * (C_ξk + 1) * L ^ (2 * (6 - (k_ξ : ℝ))) * B_out) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · have hq39_n : Integrable (fun ξ : ℝ => ‖𝓕 GoldbachMod8a.q39 ξ‖) volume :=
                (h2int'.const_mul C_ξ2).mono' continuous_fourier_q39.norm.aestronglyMeasurable
                  (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hq7a_2 ξ)
              calc ∫ ξ in Set.Icc (-(L ^ 2)) (L ^ 2), ‖𝓕 GoldbachMod8a.q39 ξ‖ * B_in
                  ≤ ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖ * B_in :=
                    setIntegral_le_integral (hq39_n.mul_const B_in) (Filter.Eventually.of_forall fun _ => by dsimp only [B_in]; positivity)
                _ = (∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖) * B_in := MeasureTheory.integral_mul_const _ _
                _ ≤ 2 * (C_ξ2 + 1) * B_in := mul_le_mul_of_nonneg_right hq39_L1 (by dsimp only [B_in]; positivity)
            · have hrew : (fun ξ : ℝ => ‖𝓕 GoldbachMod8a.q39 ξ‖ * (B_out * (1 + |ξ|) ^ 4)) =
                  fun ξ => B_out * (‖𝓕 GoldbachMod8a.q39 ξ‖ * (1 + |ξ|) ^ 4) := by funext ξ; ring
              rw [hrew, MeasureTheory.integral_const_mul]
              exact (mul_le_mul_of_nonneg_left hq39_tail4 (by dsimp only [B_out]; positivity)).trans_eq (by ring)

    let C_ω : ℝ := 4 * L ^ (2 * A0) * (2 * (C_ξ2 + 1) * B_in + 2 * (C_ξk + 1) * L ^ (2 * (6 - (k_ξ : ℝ))) * B_out)
    have hω_int :
        ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
          ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖ *
            ((q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2) ≤
        (4 * L ^ A0) * C_ω := by
      have hlen : (volume.real (Set.Icc (-2 * L ^ A0) (2 * L ^ A0))) = 4 * L ^ A0 := by
        rw [Real.volume_real_Icc_of_le (by linarith)]; ring
      calc ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0), _
          ≤ ∫ _ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0), C_ω :=
            integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)
              (integrableOn_const (hs := measure_Icc_lt_top.ne))
              ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hξ_int_le))
        _ = (4 * L ^ A0) * C_ω := by rw [setIntegral_const, smul_eq_mul, hlen]
    refine hω_int.trans ?_




    have hA_le : 32 * (C_ξ2 + 1) * (10 ^ 20 * (C_τ2 + 1) ^ 2) * L ^ (3 * A0) *
        L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁) ≤ (1 / 3 : ℝ) * L ^ (-A_maj - 2 * A0) := by
      have hcoef : 32 * (C_ξ2 + 1) * (10 ^ 20 * (C_τ2 + 1) ^ 2) ≤ (1 / 3 : ℝ) * L := by
        have h1 : 32 * (C_ξ2 + 1) * (10 ^ 20 * (C_τ2 + 1) ^ 2) ≤ (1 / 3 : ℝ) * K_bulk := by
          dsimp only [K_bulk]
          have hpos : 0 ≤ (C_ξ2 + 1) * (C_τ2 + 1) ^ 2 := by positivity
          nlinarith only [hpos]
        linarith only [h1, hL_ge_Kbulk]
      have hexp : L * L ^ (3 * A0) * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁) ≤ L ^ (-A_maj - 2 * A0) := by
        have hL1p : L * L ^ (3 * A0) = L ^ (1 + 3 * A0) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]
        rw [hL1p, ← Real.rpow_add hLpos]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A₁]; linarith)
      calc 32 * (C_ξ2 + 1) * (10 ^ 20 * (C_τ2 + 1) ^ 2) * L ^ (3 * A0) * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁)
          ≤ ((1 / 3 : ℝ) * L) * L ^ (3 * A0) * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁) := by gcongr
        _ = (1 / 3 : ℝ) * (L * L ^ (3 * A0) * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁)) := by ring
        _ ≤ (1 / 3 : ℝ) * L ^ (-A_maj - 2 * A0) := mul_le_mul_of_nonneg_left hexp (by norm_num)
    have hB_le : 32 * (C_ξ2 + 1) * (10 ^ 8 * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ) * L ^ (3 * A0) *
        L ^ (4 * A0 + 2 * C_beta + 15 - 2 * (k_τ : ℝ)) ≤ (1 / 3 : ℝ) * L ^ (-A_maj - 2 * A0) := by
      have hcoef : 32 * (C_ξ2 + 1) * (10 ^ 8 * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ) ≤ (1 / 3 : ℝ) * L := by
        have h1 : 32 * (C_ξ2 + 1) * (10 ^ 8 * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ) ≤ (1 / 3 : ℝ) * K_τtail := by
          dsimp only [K_τtail]
          have hpos : 0 ≤ (C_ξ2 + 1) * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ := by positivity
          nlinarith only [hpos]
        linarith only [h1, hL_ge_Kτ]
      have hkτ_real : 12 * A0 + 2 * C_beta + A_maj + 40 ≤ (k_τ : ℝ) := Nat.le_ceil _
      have hexp : L * L ^ (3 * A0) * L ^ (4 * A0 + 2 * C_beta + 15 - 2 * (k_τ : ℝ)) ≤ L ^ (-A_maj - 2 * A0) := by
        have hL1p : L * L ^ (3 * A0) = L ^ (1 + 3 * A0) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]
        rw [hL1p, ← Real.rpow_add hLpos]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc 32 * (C_ξ2 + 1) * (10 ^ 8 * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ) * L ^ (3 * A0) *
            L ^ (4 * A0 + 2 * C_beta + 15 - 2 * (k_τ : ℝ))
          ≤ ((1 / 3 : ℝ) * L) * L ^ (3 * A0) * L ^ (4 * A0 + 2 * C_beta + 15 - 2 * (k_τ : ℝ)) := by gcongr
        _ = (1 / 3 : ℝ) * (L * L ^ (3 * A0) * L ^ (4 * A0 + 2 * C_beta + 15 - 2 * (k_τ : ℝ))) := by ring
        _ ≤ (1 / 3 : ℝ) * L ^ (-A_maj - 2 * A0) := mul_le_mul_of_nonneg_left hexp (by norm_num)
    have hC_le : 32 * (C_ξk + 1) * (10 ^ 8 * (C_τ2 + 1) ^ 2) * L ^ (3 * A0) *
        L ^ (2 * (6 - (k_ξ : ℝ))) * L ^ (4 * A0 + 2 * C_beta + 3) ≤ (1 / 3 : ℝ) * L ^ (-A_maj - 2 * A0) := by
      have hcoef : 32 * (C_ξk + 1) * (10 ^ 8 * (C_τ2 + 1) ^ 2) ≤ (1 / 3 : ℝ) * L := by
        have h1 : 32 * (C_ξk + 1) * (10 ^ 8 * (C_τ2 + 1) ^ 2) ≤ (1 / 3 : ℝ) * K_ξtail := by
          dsimp only [K_ξtail]
          have hpos : 0 ≤ (C_ξk + 1) * (C_τ2 + 1) ^ 2 := by positivity
          nlinarith only [hpos]
        linarith only [h1, hL_ge_Kξ]
      have hkξ_real : 12 * A0 + 2 * C_beta + A_maj + 40 ≤ (k_ξ : ℝ) := Nat.le_ceil _
      have hexp : L * L ^ (3 * A0) * L ^ (2 * (6 - (k_ξ : ℝ))) * L ^ (4 * A0 + 2 * C_beta + 3) ≤
          L ^ (-A_maj - 2 * A0) := by
        have hL1p : L * L ^ (3 * A0) = L ^ (1 + 3 * A0) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]
        rw [hL1p, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc 32 * (C_ξk + 1) * (10 ^ 8 * (C_τ2 + 1) ^ 2) * L ^ (3 * A0) *
            L ^ (2 * (6 - (k_ξ : ℝ))) * L ^ (4 * A0 + 2 * C_beta + 3)
          ≤ ((1 / 3 : ℝ) * L) * L ^ (3 * A0) * L ^ (2 * (6 - (k_ξ : ℝ))) * L ^ (4 * A0 + 2 * C_beta + 3) := by gcongr
        _ = (1 / 3 : ℝ) * (L * L ^ (3 * A0) * L ^ (2 * (6 - (k_ξ : ℝ))) * L ^ (4 * A0 + 2 * C_beta + 3)) := by ring
        _ ≤ (1 / 3 : ℝ) * L ^ (-A_maj - 2 * A0) := mul_le_mul_of_nonneg_left hexp (by norm_num)
    have hL3A : L ^ A0 * L ^ (2 * A0) = L ^ (3 * A0) := by rw [← Real.rpow_add hLpos]; congr 1; ring
    have heq_Cω : (4 * L ^ A0) * C_ω =
        (h : ℝ) * V ^ 2 * Y ^ 2 *
          (32 * (C_ξ2 + 1) * (10 ^ 20 * (C_τ2 + 1) ^ 2) * L ^ (3 * A0) * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁) +
           32 * (C_ξ2 + 1) * (10 ^ 8 * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ) * L ^ (3 * A0) * L ^ (4 * A0 + 2 * C_beta + 15 - 2 * (k_τ : ℝ)) +
           32 * (C_ξk + 1) * (10 ^ 8 * (C_τ2 + 1) ^ 2) * L ^ (3 * A0) * L ^ (2 * (6 - (k_ξ : ℝ))) * L ^ (4 * A0 + 2 * C_beta + 3)) := by
      dsimp only [C_ω, B_in, B_out]
      rw [← hL3A]; ring
    rw [heq_Cω]
    exact mul_le_mul_of_nonneg_left (by linarith only [hA_le, hB_le, hC_le]) (by positivity)

  have hsum_qj :
      ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∑ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
        ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
          ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖ *
            ((q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2) ≤
      (L ^ A0) ^ 2 * ((h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (-A_maj - 2 * A0)) := by
    calc ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∑ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q), _
        ≤ ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∑ _j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
            ((h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (-A_maj - 2 * A0)) :=
          sum_le_sum fun q hq => sum_le_sum fun j_arc hj => hinner_q q hq j_arc hj
      _ ≤ ∑ _q ∈ Icc 1 ⌊L ^ A0⌋₊, (L ^ A0 * ((h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (-A_maj - 2 * A0))) := by
          refine sum_le_sum fun q hq => ?_
          simp only [sum_const, nsmul_eq_mul]
          have hcard : (((range q).filter (fun j_arc => j_arc.Coprime q)).card : ℝ) ≤ L ^ A0 := by
            have h1 : ((range q).filter (fun j_arc => j_arc.Coprime q)).card ≤ q :=
              (card_le_card (filter_subset _ _)).trans (by simp)
            exact (Nat.cast_le.mpr h1).trans ((Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity)))
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (⌊L ^ A0⌋₊ : ℝ) * (L ^ A0 * ((h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (-A_maj - 2 * A0))) := by
          simp [Nat.card_Icc]
      _ ≤ L ^ A0 * (L ^ A0 * ((h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (-A_maj - 2 * A0))) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = (L ^ A0) ^ 2 * ((h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (-A_maj - 2 * A0)) := by ring
  refine hherm.trans ?_
  calc V ^ (-2 : ℝ) * Y⁻¹ * _
      ≤ V ^ (-2 : ℝ) * Y⁻¹ * ((L ^ A0) ^ 2 * ((h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (-A_maj - 2 * A0))) :=
        mul_le_mul_of_nonneg_left hsum_qj (by positivity)
    _ = (h : ℝ) * Y * L ^ (-A_maj) := by
        have hV2 : V ^ (-2 : ℝ) * V ^ 2 = 1 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hV_pos.le, Real.rpow_natCast,
            inv_mul_cancel₀ (pow_ne_zero 2 hV_pos.ne')]
        have hL2A : (L ^ A0) ^ 2 * L ^ (-A_maj - 2 * A0) = L ^ (-A_maj) := by
          rw [← Real.rpow_natCast (L ^ A0), ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
          congr 1; push_cast; ring
        calc V ^ (-2 : ℝ) * Y⁻¹ * ((L ^ A0) ^ 2 * ((h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (-A_maj - 2 * A0)))
            = (V ^ (-2 : ℝ) * V ^ 2) * (Y⁻¹ * Y ^ 2) * (h : ℝ) * ((L ^ A0) ^ 2 * L ^ (-A_maj - 2 * A0)) := by ring
          _ = 1 * Y * (h : ℝ) * L ^ (-A_maj) := by
              rw [hV2, hL2A, sq, inv_mul_cancel_left₀ hY_pos.ne']
          _ = (h : ℝ) * Y * L ^ (-A_maj) := by ring

theorem major_arc_long (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ε A0 C_beta A_maj : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (hCb : 0 ≤ C_beta) (hAmaj : 1 ≤ A_maj) {k : ℕ} (hk : 1 ≤ k) :
    ∃ H₀ : ℕ, 100 ≤ H₀ ∧
      ∀ (H X h M N : ℕ) (P : GoldbachQuasiRh.PrimePoolData k) (β : ℕ → ℂ) (j : ℤ),
        H₀ ≤ H → h ∣ H → 1 ≤ h → h ≤ X → X ≤ H →
        (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
        1 ≤ M → 1 ≤ N → M * N ≤ X →
        (X : ℝ) / (Real.log (H : ℝ)) ^ (A_maj + 5) ≤ ((M * N : ℕ) : ℝ) →
        M * N ≤ h →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ) →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (N : ℝ) →
        (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) →
        (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i) →
        (∀ i : Fin k, ∀ p ∈ P.pool i,
          p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        ‖majSum P h M N ⌊Real.exp ((Real.log (H : ℝ)) ^ (1 - ε / 8))⌋₊ j A0 (Real.log (H : ℝ)) β‖ ≤
          (X : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_maj) := by
  obtain ⟨H₁,hH₁,hmajor⟩ := major_from_sqrt hGRH hε0 hε1 hA0 hCb hAmaj hk
  obtain ⟨L₀,hL₀,hshift⟩ := shift_size (A_maj + 5)
  refine ⟨max H₁ ⌈Real.exp L₀⌉₊, hH₁.trans (le_max_left _ _), ?_⟩
  intro H X h M N P β j hH hd _ hhX _ hX hM hN _ hMN hMNh hMX hNX hV hV' hp hb hc
  obtain ⟨hH',hL⟩ := max_le_iff.mp hH
  have hL' : L₀ ≤ Real.log (H : ℝ) := by
    exact (Real.log_exp L₀).symm.trans_le
      (Real.log_le_log (Real.exp_pos _) (Nat.ceil_le.mp hL))
  have hs := hshift H X h hL' hX (hMN.trans (Nat.cast_le.mpr hMNh))
  have hhX' : (h : ℝ) ≤ X := Nat.cast_le.mpr hhX
  have hmon := Real.rpow_le_rpow (Nat.cast_nonneg h) hhX' (by norm_num : (0:ℝ) ≤ 1/50)
  have hLpos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le (by linarith only [hL₀]) hL'
  exact (hmajor H h M N P β j hH' hd hs hM hN hMNh (hmon.trans hMX)
    (hmon.trans hNX) hV hV' hp hb hc).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhX' (by positivity))
        (Real.rpow_nonneg hLpos.le _))

end DeltaShift
end
