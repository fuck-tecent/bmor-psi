import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.KcOmegaTargetModmV2.MainTermZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhiRough
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalRoughBounds
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharProgZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharDecompZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.TypeIPrincipalZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.TypeISbotPrincipalZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.TypeICharZ

namespace KcOmegaTargetModmV2.TypeIBoundsZ

open Finset ArithmeticFunction
open KcOmegaTargetModmV2.MainTermZ
open KcOmegaTargetModmV2.PrincipalMuPhi
open KcOmegaTargetModmV2.PrincipalMuPhiRough
open KcOmegaTargetModmV2.PrincipalRoughBounds
open KcOmegaTargetModmV2.CharProgZ
open KcOmegaTargetModmV2.CharDecompZ
open KcOmegaTargetModmV2.TypeIPrincipalZ
open KcOmegaTargetModmV2.TypeISbotPrincipalZ
open KcOmegaTargetModmV2.TypeICharZ
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

/-- Quantitative GRH asymptotic for Vaughan Type I sum `T₁(F_J)`. -/
theorem typeI_T1_J_asymp (hGRH : Goldbach.GRH) (k : ℕ) {A_tot : ℝ} (hA : 10 ≤ A_tot) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := Real.log (N : ℝ)
      let z : ℕ := z_val N
      let W : ℕ := W_val N
      let B : ℕ := B_val N
      ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (J Avoid : Finset ℕ), J ⊆ Finset.range B → J.card = 3 * k → Avoid ⊆ Finset.range B →
      ‖(∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
          (μ d : ℂ) * ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
            (Real.log (c : ℝ) : ℂ) * F_J_val N J Avoid z_c (N - d * c)) -
        ∑ u ∈ (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u)),
          (S0 (N * u) : ℂ) * F_J_val N J Avoid z_c u‖ ≤
        (N : ℝ) / L ^ A_tot := by
  obtain ⟨N_r, hNr100, hParams⟩ := exists_rough_params_threshold hGRH hA
  obtain ⟨N_c, hNc100, hCD⟩ := exists_char_decomp_threshold hGRH k hA
  refine ⟨max N_r N_c, le_trans hNr100 (le_max_left _ _), fun N hN => ?_⟩
  intro L z W B z_c hz_c J Avoid hJsub hJcard hAvsub
  have hP := hParams N ((le_max_left _ _).trans hN)
  dsimp only at hP
  rcases hP with ⟨hL10000, _, hz8, hW16, h2W2N, hlog_z, _, hexp_2SP1, hexp_3SP1, hEbonf,
    _, hS0_le, hRough_bd, hW_small1, hW_small2⟩
  have hC := hCD N ((le_max_right _ _).trans hN) z_c hz_c J Avoid hJsub hJcard hAvsub
  have hN100 : 100 ≤ N := (le_trans hNr100 (le_max_left _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set R := R_val A_tot N
  set S1 := (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R)
  set D_set := (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ isRoughZ z d)
  let Princ : ℂ := ∑ d ∈ D_set, (μ d : ℂ) *
      ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
        ∑ u ∈ (Finset.Ioc (N - d * ((N - 1) / d) - 1) (N - d * (W / d) - 1)).filter
          (fun u => u.Coprime (N * d * ∏ p ∈ s, p) ∧ Even (N * u)),
          ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F_J_val N J Avoid z_c u
  have hdiff_cd : ‖(∑ d ∈ D_set, (μ d : ℂ) *
        ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
          (Real.log (c : ℝ) : ℂ) * F_J_val N J Avoid z_c (N - d * c)) - Princ‖ ≤
      (N : ℝ) / (2 * L ^ A_tot) := by
    dsimp only [Princ]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_d : ∀ d ∈ D_set,
        ‖(μ d : ℂ) * ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
            (Real.log (c : ℝ) : ℂ) * F_J_val N J Avoid z_c (N - d * c) -
          (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ u ∈ (Finset.Ioc (N - d * ((N - 1) / d) - 1) (N - d * (W / d) - 1)).filter
              (fun u => u.Coprime (N * d * ∏ p ∈ s, p) ∧ Even (N * u)),
              ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F_J_val N J Avoid z_c u‖ ≤
          ((N : ℝ) / (d : ℝ)) / L ^ (A_tot + 20) + (N : ℝ) ^ (91 / 100 : ℝ) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdN, hd_r⟩
      rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdW⟩
      rw [← mul_sub, norm_mul]
      have hmu1 : ‖(μ d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      refine (mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)).trans ?_
      rw [one_mul]
      let wd : ℕ → ℝ := fun u => Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ)
      have hW_le_N1 : W ≤ N - 1 := by
        have hW1N : W + 1 ≤ N := by nlinarith only [hW16, h2W2N]
        omega
      have hN12 : W / d ≤ (N - 1) / d := Nat.div_le_div_right hW_le_N1
      have hdN2 : d * ((N - 1) / d) < N := lt_of_le_of_lt (Nat.mul_div_le (N - 1) d) (by omega)
      have hW_div_pos : 1 ≤ W / d := Nat.div_pos hdW (by omega)
      have hwd_bd : ∀ u ∈ Finset.Ioc (N - d * ((N - 1) / d) - 1) (N - d * (W / d) - 1), 0 ≤ wd u ∧ wd u ≤ L := by
        intro u hu
        have hu2 := (Finset.mem_Ioc.mp hu).2
        have hd_le_Nu : d ≤ N - u := by
          have : d ≤ d * (W / d) := Nat.le_mul_of_pos_right d hW_div_pos
          omega
        have hlog_ge : Real.log (d : ℝ) ≤ Real.log ((N - u : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hd_le_Nu)
        have hlog_le : Real.log ((N - u : ℕ) : ℝ) ≤ L :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le N u)
        have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
        exact ⟨by dsimp only [wd]; linarith only [hlog_ge], by dsimp only [wd]; linarith only [hlog_le, hlogd_nn]⟩
      have hwd_anti : AntitoneOn wd (Finset.Ioc (N - d * ((N - 1) / d) - 1) (N - d * (W / d) - 1) : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ h12
        dsimp only [wd]
        have hu2_le : u₂ ≤ N - d * (W / d) - 1 := (Finset.mem_Ioc.mp hu₂).2
        have hNu2_pos : 0 < N - u₂ := by have : d ≤ d * (W / d) := Nat.le_mul_of_pos_right d hW_div_pos; omega
        have hsub : N - u₂ ≤ N - u₁ := Nat.sub_le_sub_left h12 N
        linarith only [Real.log_le_log (Nat.cast_pos.mpr hNu2_pos) (by exact_mod_cast hsub : ((N - u₂ : ℕ) : ℝ) ≤ ((N - u₁ : ℕ) : ℝ))]
      have hcongr_c : (∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
            (Real.log (c : ℝ) : ℂ) * F_J_val N J Avoid z_c (N - d * c)) =
          ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
            (wd (N - d * c) : ℂ) * F_J_val N J Avoid z_c (N - d * c) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hcI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hc).1
        have hdc_lt : d * c < N := lt_of_le_of_lt (Nat.mul_le_mul_left d hcI.2) hdN2
        have hsub : N - (N - d * c) = d * c := Nat.sub_sub_self hdc_lt.le
        have hlogc : wd (N - d * c) = Real.log (c : ℝ) := by
          dsimp only [wd]
          rw [hsub, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
          ring
        rw [hlogc]
      rw [hcongr_c]
      have hcd_d := hC d (W / d) ((N - 1) / d) hd1 (hdW.trans (by nlinarith only [hW16])) hdN hd_r hN12 hdN2 wd hwd_bd (Or.inr hwd_anti)
      refine hcd_d.trans (add_le_add (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hLpos _).le) le_rfl)
      have hle : (((N - 1) / d - W / d : ℕ) : ℝ) ≤ ((N - 1) / d : ℕ) := by exact_mod_cast Nat.sub_le _ _
      have hdiv : (((N - 1) / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
        have hm : ((N - 1) / d) * d ≤ N := by rw [mul_comm]; exact (Nat.mul_div_le (N - 1) d).trans (Nat.sub_le N 1)
        exact_mod_cast hm
      exact hle.trans hdiv
    calc ∑ d ∈ D_set, ‖_‖
        ≤ ∑ d ∈ D_set, (((N : ℝ) / (d : ℝ)) / L ^ (A_tot + 20) + (N : ℝ) ^ (91 / 100 : ℝ)) := Finset.sum_le_sum hper_d
      _ = ((N : ℝ) / L ^ (A_tot + 20)) * (∑ d ∈ D_set, (1 : ℝ) / (d : ℝ)) + (D_set.card : ℝ) * (N : ℝ) ^ (91 / 100 : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ ((N : ℝ) / L ^ (A_tot + 20)) * (1 + L) + (W : ℝ) * (N : ℝ) ^ (91 / 100 : ℝ) := by
          have hsum_inv : ∑ d ∈ D_set, (1 : ℝ) / (d : ℝ) ≤ 1 + L := by
            have h1 : ∑ d ∈ D_set, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 W, (1 : ℝ) / (d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            have h2 := sum_Icc_inv_le W
            rw [Nat.max_eq_right (by omega : 1 ≤ W)] at h2
            have hlogW : Real.log (W : ℝ) ≤ L :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show W ≤ N by nlinarith only [hW16, h2W2N]))
            linarith only [h1, h2, hlogW]
          have hD_card : (D_set.card : ℝ) ≤ (W : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
          exact add_le_add (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
            (mul_le_mul_of_nonneg_right hD_card (by positivity))
      _ ≤ (N : ℝ) / (2 * L ^ A_tot) := by
          have h1 : ((N : ℝ) / L ^ (A_tot + 20)) * (1 + L) ≤ (N : ℝ) / (4 * L ^ A_tot) := by
            rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (by positivity)]
            have hpow : L ^ (A_tot + 20) = L ^ (20 : ℝ) * L ^ A_tot := by rw [← Real.rpow_add hLpos]; congr 1; ring
            have h4 : 4 * (1 + L) ≤ L ^ (20 : ℝ) := by
              have hL2 : L ^ 2 ≤ L ^ (20 : ℝ) := by
                rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
              nlinarith only [hL2, hL10000]
            rw [hpow]
            calc (1 + L) * (N : ℝ) * (4 * L ^ A_tot) = (N : ℝ) * (4 * (1 + L)) * L ^ A_tot := by ring
              _ ≤ (N : ℝ) * L ^ (20 : ℝ) * L ^ A_tot :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hNpos.le) (by positivity)
              _ = (N : ℝ) * (L ^ (20 : ℝ) * L ^ A_tot) := by ring
          have h2 : (W : ℝ) * (N : ℝ) ^ (91 / 100 : ℝ) ≤ (N : ℝ) / (16 * L ^ A_tot) := by
            have hW_le : (W : ℝ) ≤ 2 * (W : ℝ) ^ 2 * L := by
              have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
              nlinarith only [hW1, hL1]
            exact (mul_le_mul_of_nonneg_right hW_le (by positivity)).trans hW_small2
          have hnn : 0 ≤ (N : ℝ) / L ^ A_tot := by positivity
          linarith only [h1, h2, hnn,
            show (N : ℝ) / (4 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 4 by ring,
            show (N : ℝ) / (16 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 16 by ring,
            show (N : ℝ) / (2 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 2 by ring]
  have hprinc_bd : ‖Princ - ∑ u ∈ (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u)),
        (S0 (N * u) : ℂ) * F_J_val N J Avoid z_c u‖ ≤ (N : ℝ) / (2 * L ^ A_tot) := by
    have hpt1 := principal_T1_eval (z := z) (N := N) (W := W) (R₁ := R)
      (E_r := L ^ (-(A_tot + 30))) (S0_max := L) hz8 hW16 (by nlinarith only [hW16, h2W2N]) hlog_z
      (by positivity) hLpos.le (fun M hM2 _ hMN2 => hS0_le M (by omega) hMN2)
      (fun M hM2 hMev hMN2 => hRough_bd W M le_rfl (by omega) hM2 hMev (hMN2.trans (Nat.le_mul_of_pos_right _ (by omega))))
      (F_J_val N J Avoid z_c) (norm_F_J_val_le_one hz_c)
    dsimp only at hpt1
    refine hpt1.trans ?_
    set S_P1 := ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)
    have hT_a : 6 * (W : ℝ) * L * Real.exp (2 * S_P1) ≤ (N : ℝ) / (16 * L ^ A_tot) := by
      have h1 : 6 * (W : ℝ) * L * Real.exp (2 * S_P1) ≤ 6 * (W : ℝ) ^ 2 * L ^ (7 : ℝ) := by
        have hW_le : (W : ℝ) ≤ (W : ℝ) ^ 2 := by
          have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
          nlinarith only [hW1]
        have hL7 : L * L ^ (6 : ℝ) = L ^ (7 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]; norm_num
        calc 6 * (W : ℝ) * L * Real.exp (2 * S_P1)
            ≤ 6 * (W : ℝ) ^ 2 * L * L ^ (6 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_le (by norm_num)) hLpos.le)
                hexp_2SP1 (Real.exp_nonneg _) (by positivity)
          _ = 6 * (W : ℝ) ^ 2 * (L * L ^ (6 : ℝ)) := by ring
          _ = 6 * (W : ℝ) ^ 2 * L ^ (7 : ℝ) := by rw [hL7]
      exact h1.trans hW_small1
    have hT_b : (N : ℝ) * (L * Real.exp (2 * S_P1) * L ^ (-(A_tot + 30)) +
          Real.exp (2 * S_P1) * (1 + L) * L ^ (-(A_tot + 30)) +
          L * Real.exp (3 * S_P1) * (Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)))) ≤
        (N : ℝ) / (4 * L ^ A_tot) := by
      have hinner : L * Real.exp (2 * S_P1) * L ^ (-(A_tot + 30)) +
          Real.exp (2 * S_P1) * (1 + L) * L ^ (-(A_tot + 30)) +
          L * Real.exp (3 * S_P1) * (Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) ≤
          1 / (4 * L ^ A_tot) := by
        have hb1 : L * Real.exp (2 * S_P1) ≤ L ^ (10 : ℝ) := by
          have h1 : L * Real.exp (2 * S_P1) ≤ L * L ^ (6 : ℝ) := mul_le_mul_of_nonneg_left hexp_2SP1 hLpos.le
          have h2 : L * L ^ (6 : ℝ) = L ^ (7 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos]; norm_num
          exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
        have hb2 : Real.exp (2 * S_P1) * (1 + L) ≤ 2 * L ^ (10 : ℝ) := by
          have h1 : Real.exp (2 * S_P1) * (1 + L) ≤ L ^ (6 : ℝ) * (2 * L) :=
            mul_le_mul hexp_2SP1 (by linarith only [hL1]) (by linarith only [hL1]) (Real.rpow_nonneg hLpos.le _)
          have h2 : L ^ (6 : ℝ) * L = L ^ (7 : ℝ) := by
            conv_lhs => arg 2; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos]; norm_num
          have h3 : L ^ (7 : ℝ) ≤ L ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          calc Real.exp (2 * S_P1) * (1 + L) ≤ L ^ (6 : ℝ) * (2 * L) := h1
            _ = 2 * L ^ (7 : ℝ) := by rw [← h2]; ring
            _ ≤ 2 * L ^ (10 : ℝ) := by linarith only [h3]
        have hb3 : L * Real.exp (3 * S_P1) ≤ L ^ (10 : ℝ) := by
          have h1 : L * Real.exp (3 * S_P1) ≤ L * L ^ (9 : ℝ) := mul_le_mul_of_nonneg_left hexp_3SP1 hLpos.le
          have h2 : L * L ^ (9 : ℝ) = L ^ (10 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos]; norm_num
          exact h1.trans h2.le
        have htot : L * Real.exp (2 * S_P1) * L ^ (-(A_tot + 30)) +
            Real.exp (2 * S_P1) * (1 + L) * L ^ (-(A_tot + 30)) +
            L * Real.exp (3 * S_P1) * (Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) ≤
            4 * L ^ (10 : ℝ) * L ^ (-(A_tot + 30)) := by
          have h1 := mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg hLpos.le (-(A_tot + 30)))
          have h2 := mul_le_mul_of_nonneg_right hb2 (Real.rpow_nonneg hLpos.le (-(A_tot + 30)))
          have h3 := mul_le_mul hb3 hEbonf
            (mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)) _) (Nat.cast_nonneg _)))
            (Real.rpow_nonneg hLpos.le _)
          linarith only [h1, h2, h3]
        refine htot.trans ?_
        rw [le_div_iff₀ (by positivity)]
        have hpow : L ^ (10 : ℝ) * L ^ (-(A_tot + 30)) * L ^ A_tot = L ^ (-20 : ℝ) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        have h16 : 16 * L ^ (-20 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
          exact (by linarith only [hL10000] : (16 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
            (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
        calc 4 * L ^ (10 : ℝ) * L ^ (-(A_tot + 30)) * (4 * L ^ A_tot)
            = 16 * (L ^ (10 : ℝ) * L ^ (-(A_tot + 30)) * L ^ A_tot) := by ring
          _ = 16 * L ^ (-20 : ℝ) := by rw [hpow]
          _ ≤ 1 := h16
      calc (N : ℝ) * _ ≤ (N : ℝ) * (1 / (4 * L ^ A_tot)) := mul_le_mul_of_nonneg_left hinner hNpos.le
        _ = (N : ℝ) / (4 * L ^ A_tot) := by ring
    have hnn : 0 ≤ (N : ℝ) / L ^ A_tot := by positivity
    linarith [hT_a, hT_b,
      show (N : ℝ) / (16 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 16 by ring,
      show (N : ℝ) / (4 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 4 by ring,
      show (N : ℝ) / (2 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 2 by ring]
  have htri : (∑ d ∈ D_set, (μ d : ℂ) *
        ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
          (Real.log (c : ℝ) : ℂ) * F_J_val N J Avoid z_c (N - d * c)) -
      ∑ u ∈ (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u)),
        (S0 (N * u) : ℂ) * F_J_val N J Avoid z_c u =
      ((∑ d ∈ D_set, (μ d : ℂ) *
        ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
          (Real.log (c : ℝ) : ℂ) * F_J_val N J Avoid z_c (N - d * c)) - Princ) +
      (Princ - ∑ u ∈ (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u)),
        (S0 (N * u) : ℂ) * F_J_val N J Avoid z_c u) := by ring
  have hD_eq : (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d) = D_set := by
    ext d; simp [D_set, isRough_eq_isRoughZ]
  have hC_eq : ∀ d : ℕ, (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c) =
      (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ isRoughZ z c) := fun d => by
    ext c; simp [isRough_eq_isRoughZ]
  simp_rw [hD_eq, hC_eq]
  rw [htri]
  exact (norm_add_le _ _).trans ((add_le_add hdiff_cd hprinc_bd).trans_eq (by ring))

/-- Quantitative GRH upper bound for Vaughan Type I bilinear sum `T₂(F_J)`. -/
theorem typeI_T2_J_bound (hGRH : Goldbach.GRH) (k : ℕ) {A_tot : ℝ} (hA : 10 ≤ A_tot) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := Real.log (N : ℝ)
      let z : ℕ := z_val N
      let W : ℕ := W_val N
      let B : ℕ := B_val N
      ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (J Avoid : Finset ℕ), J ⊆ Finset.range B → J.card = 3 * k → Avoid ⊆ Finset.range B →
      ‖∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
        ∑ r ∈ (Finset.Icc 1 W).filter (fun r => r.Coprime N ∧ ChowlaCore.isRough z r),
          (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter
              (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
              F_J_val N J Avoid z_c (N - (d * r) * c)‖ ≤
        (N : ℝ) / L ^ A_tot := by
  obtain ⟨N_r, hNr100, hParams⟩ := exists_rough_params_threshold hGRH hA
  obtain ⟨N_c, hNc100, hCD⟩ := exists_char_decomp_threshold hGRH k hA
  refine ⟨max N_r N_c, le_trans hNr100 (le_max_left _ _), fun N hN => ?_⟩
  intro L z W B z_c hz_c J Avoid hJsub hJcard hAvsub
  have hP := hParams N ((le_max_left _ _).trans hN)
  dsimp only at hP
  rcases hP with ⟨hL10000, _, hz8, hW16, h2W2N, hlog_z, _, hexp_2SP1, _, _,
    hinv_z, _, hRough_bd, hW_small1, hW_small2⟩
  have hC := hCD N ((le_max_right _ _).trans hN) z_c hz_c J Avoid hJsub hJcard hAvsub
  have hN100 : 100 ≤ N := (le_trans hNr100 (le_max_left _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set R := R_val A_tot N
  set S1 := (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R)
  set D_set := (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ isRoughZ z d)
  let Princ : ℂ := ∑ d ∈ D_set, ∑ r ∈ D_set,
      (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (N - (d * r) * ((N - 1) / (d * r)) - 1) (N - (d * r) * (W / (d * r)) - 1)).filter
            (fun u => u.Coprime (N * (d * r) * ∏ p ∈ s, p) ∧ Even (N * u)), F_J_val N J Avoid z_c u
  have hdiff_cd : ‖(∑ d ∈ D_set, ∑ r ∈ D_set,
        (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter (fun c => c.Coprime N ∧ isRoughZ z c),
            F_J_val N J Avoid z_c (N - (d * r) * c)) - Princ‖ ≤
      (N : ℝ) / (2 * L ^ A_tot) := by
    dsimp only [Princ]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_dr : ∀ d ∈ D_set, ∀ r ∈ D_set,
        ‖(((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter (fun c => c.Coprime N ∧ isRoughZ z c),
              F_J_val N J Avoid z_c (N - (d * r) * c) -
          (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
              ∑ u ∈ (Finset.Ioc (N - (d * r) * ((N - 1) / (d * r)) - 1) (N - (d * r) * (W / (d * r)) - 1)).filter
                (fun u => u.Coprime (N * (d * r) * ∏ p ∈ s, p) ∧ Even (N * u)), F_J_val N J Avoid z_c u‖ ≤
          L * (((N : ℝ) / ((d : ℝ) * (r : ℝ))) / L ^ (A_tot + 20) + (N : ℝ) ^ (91 / 100 : ℝ)) := by
      intro d hd r hr
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdN, hd_r⟩
      rcases Finset.mem_filter.mp hr with ⟨hrI, hrN, hr_r⟩
      rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdW⟩
      rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrW⟩
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcoeff : |(μ d : ℝ) * ArithmeticFunction.vonMangoldt r| ≤ L := by
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hmu1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have hLr : ArithmeticFunction.vonMangoldt r ≤ L :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hr1) (by exact_mod_cast (hrW.trans (by nlinarith only [hW16, h2W2N]))))
        exact (mul_le_mul hmu1 hLr ArithmeticFunction.vonMangoldt_nonneg zero_le_one).trans_eq (one_mul L)
      refine mul_le_mul hcoeff ?_ (norm_nonneg _) hLpos.le
      have hq1 : 1 ≤ d * r := Nat.mul_pos hd1 hr1
      have hqW : d * r ≤ 2 * W * W := (Nat.mul_le_mul hdW hrW).trans (by nlinarith only [hW16])
      have hq_r : isRoughZ z (d * r) := by
        refine ⟨hq1, fun p hp => ?_⟩
        rw [Nat.primeFactors_mul (by omega) (by omega)] at hp
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · exact hd_r.2 p hp1
        · exact hr_r.2 p hp2
      have hW_le_N1 : W ≤ N - 1 := by
        have hW1N : W + 1 ≤ N := by nlinarith only [hW16, h2W2N]
        omega
      have hN12 : W / (d * r) ≤ (N - 1) / (d * r) := Nat.div_le_div_right hW_le_N1
      have hqN2 : (d * r) * ((N - 1) / (d * r)) < N := lt_of_le_of_lt (Nat.mul_div_le (N - 1) (d * r)) (by omega)
      have hcd := hC (d * r) (W / (d * r)) ((N - 1) / (d * r)) hq1 hqW (hdN.mul_left hrN) hq_r hN12 hqN2
        (fun _ => 1) (fun _ _ => ⟨zero_le_one, hL1⟩) (Or.inl fun _ _ _ _ _ => le_rfl)
      simp only [Complex.ofReal_one, one_mul] at hcd
      refine hcd.trans (add_le_add (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hLpos _).le) le_rfl)
      have hle : (((N - 1) / (d * r) - W / (d * r) : ℕ) : ℝ) ≤ ((N - 1) / (d * r) : ℕ) := by exact_mod_cast Nat.sub_le _ _
      have hdiv : (((N - 1) / (d * r) : ℕ) : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity), ← Nat.cast_mul]
        have hm : ((N - 1) / (d * r)) * (d * r) ≤ N := by
          rw [mul_comm]; exact (Nat.mul_div_le (N - 1) (d * r)).trans (Nat.sub_le N 1)
        exact_mod_cast hm
      exact hle.trans hdiv
    have hsum_inv : ∑ d ∈ D_set, (1 : ℝ) / (d : ℝ) ≤ 1 + L := by
      have h1 : ∑ d ∈ D_set, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 W, (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have h2 := sum_Icc_inv_le W
      rw [Nat.max_eq_right (by omega : 1 ≤ W)] at h2
      have hlogW : Real.log (W : ℝ) ≤ L :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show W ≤ N by nlinarith only [hW16, h2W2N]))
      linarith only [h1, h2, hlogW]
    have hD_card : (D_set.card : ℝ) ≤ (W : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    calc ∑ d ∈ D_set, ‖_‖
        ≤ ∑ d ∈ D_set, ∑ r ∈ D_set, L * (((N : ℝ) / ((d : ℝ) * (r : ℝ))) / L ^ (A_tot + 20) + (N : ℝ) ^ (91 / 100 : ℝ)) :=
          Finset.sum_le_sum fun d hd => by
            rw [← Finset.sum_sub_distrib]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => hper_dr d hd r hr)
      _ = L * ((N : ℝ) / L ^ (A_tot + 20)) * ((∑ d ∈ D_set, (1 : ℝ) / (d : ℝ)) * (∑ r ∈ D_set, (1 : ℝ) / (r : ℝ))) +
          (D_set.card : ℝ) * (D_set.card : ℝ) * L * (N : ℝ) ^ (91 / 100 : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h1 : ∑ d ∈ D_set, ∑ r ∈ D_set, L * (((N : ℝ) / ((d : ℝ) * (r : ℝ))) / L ^ (A_tot + 20)) =
              L * ((N : ℝ) / L ^ (A_tot + 20)) * ((∑ d ∈ D_set, (1 : ℝ) / (d : ℝ)) * (∑ r ∈ D_set, (1 : ℝ) / (r : ℝ))) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [h1]; ring
      _ ≤ L * ((N : ℝ) / L ^ (A_tot + 20)) * ((1 + L) * (1 + L)) + (W : ℝ) ^ 2 * L * (N : ℝ) ^ (91 / 100 : ℝ) := by
          have hsq1 : (∑ d ∈ D_set, (1 : ℝ) / (d : ℝ)) * (∑ r ∈ D_set, (1 : ℝ) / (r : ℝ)) ≤ (1 + L) * (1 + L) :=
            mul_le_mul hsum_inv hsum_inv (Finset.sum_nonneg fun _ _ => by positivity) (by linarith only [hL1])
          have hsq2 : (D_set.card : ℝ) * (D_set.card : ℝ) ≤ (W : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul hD_card hD_card (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          exact add_le_add (mul_le_mul_of_nonneg_left hsq1 (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 hLpos.le) (by positivity))
      _ ≤ (N : ℝ) / (2 * L ^ A_tot) := by
          have h1 : L * ((N : ℝ) / L ^ (A_tot + 20)) * ((1 + L) * (1 + L)) ≤ (N : ℝ) / (4 * L ^ A_tot) := by
            have h4 : 4 * (L * ((1 + L) * (1 + L))) ≤ L ^ (20 : ℝ) := by
              have hL4 : L ^ 4 ≤ L ^ (20 : ℝ) := by
                rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
              have hL1p : 1 + L ≤ 2 * L := by linarith only [hL1]
              have hsq : (1 + L) * (1 + L) ≤ 4 * L ^ 2 := by nlinarith only [hL1p, hLpos]
              have hcube : 4 * (L * ((1 + L) * (1 + L))) ≤ 16 * L ^ 3 := by nlinarith only [hsq, hLpos]
              have h16 : 16 * L ^ 3 ≤ L ^ 4 := by
                have hL3 : 0 ≤ L ^ 3 := pow_nonneg hLpos.le 3
                nlinarith only [hL10000, hL3]
              linarith only [hcube, h16, hL4]
            have hpow : L ^ (A_tot + 20) = L ^ (20 : ℝ) * L ^ A_tot := by rw [← Real.rpow_add hLpos]; congr 1; ring
            rw [show L * ((N : ℝ) / L ^ (A_tot + 20)) * ((1 + L) * (1 + L)) =
              (N : ℝ) * (L * ((1 + L) * (1 + L))) / L ^ (A_tot + 20) by ring,
              div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (by positivity), hpow]
            calc (N : ℝ) * (L * ((1 + L) * (1 + L))) * (4 * L ^ A_tot)
                = (N : ℝ) * (4 * (L * ((1 + L) * (1 + L)))) * L ^ A_tot := by ring
              _ ≤ (N : ℝ) * L ^ (20 : ℝ) * L ^ A_tot :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hNpos.le) (by positivity)
              _ = (N : ℝ) * (L ^ (20 : ℝ) * L ^ A_tot) := by ring
          have h2 : (W : ℝ) ^ 2 * L * (N : ℝ) ^ (91 / 100 : ℝ) ≤ (N : ℝ) / (16 * L ^ A_tot) := by
            have hnnW : 0 ≤ (W : ℝ) ^ 2 * L * (N : ℝ) ^ (91 / 100 : ℝ) := by positivity
            exact (by linarith only [hnnW] : (W : ℝ) ^ 2 * L * (N : ℝ) ^ (91 / 100 : ℝ) ≤
              2 * (W : ℝ) ^ 2 * L * (N : ℝ) ^ (91 / 100 : ℝ)).trans hW_small2
          have hnn : 0 ≤ (N : ℝ) / L ^ A_tot := by positivity
          linarith only [h1, h2, hnn,
            show (N : ℝ) / (4 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 4 by ring,
            show (N : ℝ) / (16 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 16 by ring,
            show (N : ℝ) / (2 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 2 by ring]
  have hprinc_bd : ‖Princ‖ ≤ (N : ℝ) / (2 * L ^ A_tot) := by
    have hpt2 := principal_T2_eval (z := z) (N := N) (W := W) (R₁ := R)
      (E_r := L ^ (-(A_tot + 30))) hz8 hW16 h2W2N hlog_z (by positivity)
      (fun M hM2 hMev hMN3 => (hRough_bd W M le_rfl (by omega) hM2 hMev hMN3).1)
      (F_J_val N J Avoid z_c) (norm_F_J_val_le_one hz_c)
    dsimp only at hpt2
    refine hpt2.trans ?_
    set S_P1 := ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)
    have hT_a : 6 * (W : ℝ) ^ 2 * L * Real.exp (2 * S_P1) ≤ (N : ℝ) / (16 * L ^ A_tot) := by
      have hL7 : L * L ^ (6 : ℝ) = L ^ (7 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos]; norm_num
      have h1 : 6 * (W : ℝ) ^ 2 * L * Real.exp (2 * S_P1) ≤ 6 * (W : ℝ) ^ 2 * L ^ (7 : ℝ) := by
        calc _ ≤ 6 * (W : ℝ) ^ 2 * L * L ^ (6 : ℝ) := mul_le_mul_of_nonneg_left hexp_2SP1 (by positivity)
          _ = 6 * (W : ℝ) ^ 2 * (L * L ^ (6 : ℝ)) := by ring
          _ = 6 * (W : ℝ) ^ 2 * L ^ (7 : ℝ) := by rw [hL7]
      exact h1.trans hW_small1
    have hT_b : (N : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
          (L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) ≤ (N : ℝ) / (4 * L ^ A_tot) := by
      have hlogW : 1 + Real.log (W : ℝ) ≤ 2 * L := by
        have h1 : Real.log (W : ℝ) ≤ L :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show W ≤ N by nlinarith only [hW16, h2W2N]))
        linarith only [h1, hL1]
      have hlogW_nn : 0 ≤ 1 + Real.log (W : ℝ) := by
        have h1 := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W) : (1 : ℝ) ≤ (W : ℝ))
        linarith only [h1]
      have hfac1 : Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) ≤ 6 * L ^ (8 : ℝ) := by
        have h1 : Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) ≤ L ^ (6 : ℝ) * (6 * L ^ 2) :=
          mul_le_mul hexp_2SP1 (by nlinarith only [hlogW, hLpos]) (mul_nonneg (mul_nonneg (by norm_num) hLpos.le) hlogW_nn) (Real.rpow_nonneg hLpos.le _)
        have h2 : L ^ (6 : ℝ) * L ^ 2 = L ^ (8 : ℝ) := by
          rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; norm_num
        exact h1.trans_eq (by rw [show L ^ (6 : ℝ) * (6 * L ^ 2) = 6 * (L ^ (6 : ℝ) * L ^ 2) by ring, h2])
      have hfac2 : L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ) ≤ 7 * L * L ^ (-(A_tot + 30)) := by
        have h1 : 3 * (1 + Real.log (W : ℝ)) / (z : ℝ) ≤ 6 * L * L ^ (-(A_tot + 30)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul (by linarith only [hlogW]) hinv_z (by positivity) (by positivity)
        have h2 : L ^ (-(A_tot + 30)) ≤ L * L ^ (-(A_tot + 30)) := le_mul_of_one_le_left (Real.rpow_nonneg hLpos.le _) hL1
        linarith only [h1, h2]
      have hprod : Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
          (L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) ≤ 1 / (4 * L ^ A_tot) := by
        have h1 : Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
            (L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) ≤
            (6 * L ^ (8 : ℝ)) * (7 * L * L ^ (-(A_tot + 30))) :=
          mul_le_mul hfac1 hfac2 (add_nonneg (Real.rpow_nonneg hLpos.le _) (div_nonneg (mul_nonneg (by norm_num) hlogW_nn) (Nat.cast_nonneg _)))
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
        refine h1.trans ?_
        rw [le_div_iff₀ (by positivity)]
        have hpow : L ^ (8 : ℝ) * L * L ^ (-(A_tot + 30)) * L ^ A_tot = L ^ (-21 : ℝ) := by
          conv_lhs => arg 1; arg 1; arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        have h168 : 168 * L ^ (-21 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
          exact (by linarith only [hL10000] : (168 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
            (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
        calc (6 * L ^ (8 : ℝ)) * (7 * L * L ^ (-(A_tot + 30))) * (4 * L ^ A_tot)
            = 168 * (L ^ (8 : ℝ) * L * L ^ (-(A_tot + 30)) * L ^ A_tot) := by ring
          _ = 168 * L ^ (-21 : ℝ) := by rw [hpow]
          _ ≤ 1 := h168
      calc (N : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
            (L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ))
          = (N : ℝ) * (Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
            (L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ))) := by ring
        _ ≤ (N : ℝ) * (1 / (4 * L ^ A_tot)) := mul_le_mul_of_nonneg_left hprod hNpos.le
        _ = (N : ℝ) / (4 * L ^ A_tot) := by ring
    have hnn : 0 ≤ (N : ℝ) / L ^ A_tot := by positivity
    linarith only [hT_a, hT_b, hnn,
      show (N : ℝ) / (16 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 16 by ring,
      show (N : ℝ) / (4 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 4 by ring,
      show (N : ℝ) / (2 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 2 by ring]
  have htri : (∑ d ∈ D_set, ∑ r ∈ D_set, (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter (fun c => c.Coprime N ∧ isRoughZ z c),
          F_J_val N J Avoid z_c (N - (d * r) * c)) =
      ((∑ d ∈ D_set, ∑ r ∈ D_set, (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter (fun c => c.Coprime N ∧ isRoughZ z c),
          F_J_val N J Avoid z_c (N - (d * r) * c)) - Princ) + Princ := by ring
  have hD_eq : (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d) = D_set := by
    ext d; simp [D_set, isRough_eq_isRoughZ]
  have hC_eq : ∀ q : ℕ, (Finset.Ioc (W / q) ((N - 1) / q)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c) =
      (Finset.Ioc (W / q) ((N - 1) / q)).filter (fun c => c.Coprime N ∧ isRoughZ z c) := fun q => by
    ext c; simp [isRough_eq_isRoughZ]
  simp_rw [hD_eq, hC_eq]
  rw [htri]
  exact (norm_add_le _ _).trans ((add_le_add hdiff_cd hprinc_bd).trans_eq (by ring))

/-- Quantitative GRH upper bound for each Type II bottom-strip geometric block. -/
theorem typeII_Sbot_J_bound (hGRH : Goldbach.GRH) (k : ℕ) {A_tot : ℝ} (hA : 10 ≤ A_tot) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := Real.log (N : ℝ)
      let z : ℕ := z_val N
      let W : ℕ := W_val N
      let B : ℕ := B_val N
      ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (J Avoid : Finset ℕ), J ⊆ Finset.range B → J.card = 3 * k → Avoid ⊆ Finset.range B →
      ∀ (uT lo hi : ℕ), uT ≤ 2 * W → W ≤ lo → lo ≤ hi → uT * hi < N →
      ‖∑ m ∈ Finset.Ioc W uT, ∑ u ∈ Finset.Ioc lo hi,
          ((if m.Coprime N ∧ ChowlaCore.isRough z m then (μ m : ℝ) else 0 : ℝ) : ℂ) *
          ((if u.Coprime N ∧ ChowlaCore.isRough z u then
              ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r else 0 : ℝ) : ℂ) *
          F_J_val N J Avoid z_c (N - m * u)‖ ≤
        (N : ℝ) / L ^ A_tot := by
  obtain ⟨N_r, hNr100, hParams⟩ := exists_rough_params_threshold hGRH hA
  obtain ⟨N_c, hNc100, hCD⟩ := exists_char_decomp_threshold hGRH k hA
  refine ⟨max N_r N_c, le_trans hNr100 (le_max_left _ _), fun N hN => ?_⟩
  intro L z W B z_c hz_c J Avoid hJsub hJcard hAvsub uT lo hi huT hlo hlohi huThi
  have hP := hParams N ((le_max_left _ _).trans hN)
  dsimp only at hP
  rcases hP with ⟨hL10000, _, hz8, hW16, h2W2N, hlog_z, _, hexp_2SP1, _, _,
    hinv_z, hS0_le, hRough_bd, _, hW_small2⟩
  have hC := hCD N ((le_max_right _ _).trans hN) z_c hz_c J Avoid hJsub hJcard hAvsub
  have hN100 : 100 ≤ N := (le_trans hNr100 (le_max_left _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set R := R_val A_tot N
  set S1 := (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R)
  set M_set := (Finset.Ioc W uT).filter (fun m => m.Coprime N ∧ isRoughZ z m)
  set R_set := (Finset.Icc 1 W).filter (fun r => r.Coprime N ∧ isRoughZ z r)
  rw [sbot_block_split_eq (by omega) hlo huThi (F_J_val N J Avoid z_c)]
  have hM_card_uT : M_set.card ≤ uT := by
    have h1 : M_set.card ≤ (Finset.Ioc W uT).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Ioc] at h1; omega
  have hM_card_2W : (M_set.card : ℝ) ≤ 2 * (W : ℝ) := by exact_mod_cast (hM_card_uT.trans huT)
  -- Part 1: `‖S_log‖ ≤ N / (2 * L ^ A_tot)`
  let Princ_log : ℂ := ∑ m ∈ M_set, (μ m : ℂ) *
      ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((m * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
        ∑ v ∈ (Finset.Ioc (N - m * hi - 1) (N - m * lo - 1)).filter
          (fun v => v.Coprime (N * m * ∏ p ∈ s, p) ∧ Even (N * v)),
          ((Real.log ((N - v : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F_J_val N J Avoid z_c v
  have hSlog_cd : ‖(∑ m ∈ M_set, (μ m : ℂ) *
        ∑ u ∈ (Finset.Ioc lo hi).filter (fun u => u.Coprime N ∧ isRoughZ z u),
          ((Real.log ((N - (N - m * u) : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F_J_val N J Avoid z_c (N - m * u)) -
      Princ_log‖ ≤ (N : ℝ) / (4 * L ^ A_tot) := by
    dsimp only [Princ_log]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_m : ∀ m ∈ M_set,
        ‖(μ m : ℂ) * ∑ u ∈ (Finset.Ioc lo hi).filter (fun u => u.Coprime N ∧ isRoughZ z u),
            ((Real.log ((N - (N - m * u) : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F_J_val N J Avoid z_c (N - m * u) -
          (μ m : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((m * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ v ∈ (Finset.Ioc (N - m * hi - 1) (N - m * lo - 1)).filter
              (fun v => v.Coprime (N * m * ∏ p ∈ s, p) ∧ Even (N * v)),
              ((Real.log ((N - v : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F_J_val N J Avoid z_c v‖ ≤
          ((hi - lo : ℕ) : ℝ) / L ^ (A_tot + 20) + (N : ℝ) ^ (91 / 100 : ℝ) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmN, hm_r⟩
      rcases Finset.mem_Ioc.mp hmI with ⟨hWm, hmuT⟩
      rw [← mul_sub, norm_mul]
      have hmu1 : ‖(μ m : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      refine (mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)).trans ?_
      rw [one_mul]
      let wm : ℕ → ℝ := fun v => Real.log ((N - v : ℕ) : ℝ) - Real.log (m : ℝ)
      have hm1 : 1 ≤ m := by omega
      have hmW2 : m ≤ 2 * W * W := (hmuT.trans huT).trans (by nlinarith only [hW16])
      have hmhi : m * hi < N := lt_of_le_of_lt (Nat.mul_le_mul_right hi hmuT) huThi
      have hmlo : m * lo < N := lt_of_le_of_lt (Nat.mul_le_mul_left m hlohi) hmhi
      have hwm_bd : ∀ v ∈ Finset.Ioc (N - m * hi - 1) (N - m * lo - 1), 0 ≤ wm v ∧ wm v ≤ L := by
        intro v hv
        have hv2 := (Finset.mem_Ioc.mp hv).2
        have hm_le_Nv : m ≤ N - v := by
          have : m ≤ m * lo := Nat.le_mul_of_pos_right m (by omega)
          omega
        have h1 : Real.log (m : ℝ) ≤ Real.log ((N - v : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hm1) (by exact_mod_cast hm_le_Nv)
        have h2 : Real.log ((N - v : ℕ) : ℝ) ≤ L :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le N v)
        have h3 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
        exact ⟨by dsimp only [wm]; linarith only [h1], by dsimp only [wm]; linarith only [h2, h3]⟩
      have hwm_anti : AntitoneOn wm (Finset.Ioc (N - m * hi - 1) (N - m * lo - 1) : Set ℕ) := by
        intro v₁ _ v₂ hv₂ h12
        dsimp only [wm]
        have hv2_le := (Finset.mem_Ioc.mp hv₂).2
        have hNv2 : 0 < N - v₂ := by have : m ≤ m * lo := Nat.le_mul_of_pos_right m (by omega); omega
        have hsub : N - v₂ ≤ N - v₁ := Nat.sub_le_sub_left h12 N
        linarith only [Real.log_le_log (Nat.cast_pos.mpr hNv2) (by exact_mod_cast hsub : ((N - v₂ : ℕ) : ℝ) ≤ ((N - v₁ : ℕ) : ℝ))]
      exact hC m lo hi hm1 hmW2 hmN hm_r hlohi hmhi wm hwm_bd (Or.inr hwm_anti)
    calc ∑ m ∈ M_set, ‖_‖
        ≤ ∑ _m ∈ M_set, (((hi - lo : ℕ) : ℝ) / L ^ (A_tot + 20) + (N : ℝ) ^ (91 / 100 : ℝ)) :=
          Finset.sum_le_sum hper_m
      _ = (M_set.card : ℝ) * ((hi - lo : ℕ) : ℝ) / L ^ (A_tot + 20) + (M_set.card : ℝ) * (N : ℝ) ^ (91 / 100 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (N : ℝ) / L ^ (A_tot + 20) + (2 * (W : ℝ)) * (N : ℝ) ^ (91 / 100 : ℝ) := by
          have h1 : (M_set.card : ℝ) * ((hi - lo : ℕ) : ℝ) ≤ (N : ℝ) := by
            have hnat : M_set.card * (hi - lo) ≤ N :=
              (Nat.mul_le_mul hM_card_uT (Nat.sub_le hi lo)).trans huThi.le
            exact_mod_cast hnat
          exact add_le_add (div_le_div_of_nonneg_right h1 (Real.rpow_pos_of_pos hLpos _).le)
            (mul_le_mul_of_nonneg_right hM_card_2W (by positivity))
      _ ≤ (N : ℝ) / (4 * L ^ A_tot) := by
          have h1 : (N : ℝ) / L ^ (A_tot + 20) ≤ (N : ℝ) / (16 * L ^ A_tot) := by
            refine div_le_div_of_nonneg_left hNpos.le (by positivity) ?_
            have hpow : L ^ (A_tot + 20) = L ^ (20 : ℝ) * L ^ A_tot := by rw [← Real.rpow_add hLpos]; congr 1; ring
            rw [hpow]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (by linarith only [hL10000] : (16 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
              (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
          have h2 : (2 * (W : ℝ)) * (N : ℝ) ^ (91 / 100 : ℝ) ≤ (N : ℝ) / (16 * L ^ A_tot) := by
            have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
            have hWle : 2 * (W : ℝ) ≤ 2 * (W : ℝ) ^ 2 * L := by nlinarith only [hW1, hL1]
            exact (mul_le_mul_of_nonneg_right hWle (by positivity)).trans hW_small2
          have hnn : 0 ≤ (N : ℝ) / L ^ A_tot := by positivity
          linarith only [h1, h2, hnn,
            show (N : ℝ) / (16 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 16 by ring,
            show (N : ℝ) / (4 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 4 by ring]
  have hSlog_princ : ‖Princ_log‖ ≤ (N : ℝ) / (4 * L ^ A_tot) := by
    have hpl := principal_Sbot_log_eval (z := z) (N := N) (W := W) (uT := uT) (lo := lo) (hi := hi) (R₁ := R)
      (E_r := L ^ (-(A_tot + 30))) (S0_max := L) hz8 hW16 (by nlinarith only [hW16, h2W2N]) huT (by omega) hlohi huThi
      (by positivity) hLpos.le (fun M hM2 _ hMN2 => hS0_le M (by omega) hMN2)
      (fun M hM2 hMev hMN2 X hWX hX2W => hRough_bd X M hWX hX2W hM2 hMev (hMN2.trans (Nat.le_mul_of_pos_right _ (by omega))))
      (F_J_val N J Avoid z_c) (norm_F_J_val_le_one hz_c)
    dsimp only at hpl
    refine hpl.trans ?_
    set S_P1 := ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)
    have hinner : Real.exp (2 * S_P1) * (2 * L * L ^ (-(A_tot + 30)) + 2 * (1 + L) * L ^ (-(A_tot + 30))) ≤
        1 / (4 * L ^ A_tot) := by
      have h1 : 2 * L * L ^ (-(A_tot + 30)) + 2 * (1 + L) * L ^ (-(A_tot + 30)) ≤ 6 * L * L ^ (-(A_tot + 30)) := by
        have hnn : 0 ≤ L ^ (-(A_tot + 30)) := Real.rpow_nonneg hLpos.le _
        nlinarith only [hL1, hnn]
      have h2 : Real.exp (2 * S_P1) * (2 * L * L ^ (-(A_tot + 30)) + 2 * (1 + L) * L ^ (-(A_tot + 30))) ≤
          L ^ (6 : ℝ) * (6 * L * L ^ (-(A_tot + 30))) :=
        mul_le_mul hexp_2SP1 h1 (by positivity) (Real.rpow_nonneg hLpos.le _)
      refine h2.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have hpow : L ^ (6 : ℝ) * L * L ^ (-(A_tot + 30)) * L ^ A_tot = L ^ (-23 : ℝ) := by
        conv_lhs => arg 1; arg 1; arg 2; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      have h24 : 24 * L ^ (-23 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
        exact (by linarith only [hL10000] : (24 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
      calc L ^ (6 : ℝ) * (6 * L * L ^ (-(A_tot + 30))) * (4 * L ^ A_tot)
          = 24 * (L ^ (6 : ℝ) * L * L ^ (-(A_tot + 30)) * L ^ A_tot) := by ring
        _ = 24 * L ^ (-23 : ℝ) := by rw [hpow]
        _ ≤ 1 := h24
    calc (N : ℝ) * Real.exp (2 * S_P1) * (2 * L * L ^ (-(A_tot + 30)) + 2 * (1 + L) * L ^ (-(A_tot + 30)))
        = (N : ℝ) * (Real.exp (2 * S_P1) * (2 * L * L ^ (-(A_tot + 30)) + 2 * (1 + L) * L ^ (-(A_tot + 30)))) := by ring
      _ ≤ (N : ℝ) * (1 / (4 * L ^ A_tot)) := mul_le_mul_of_nonneg_left hinner hNpos.le
      _ = (N : ℝ) / (4 * L ^ A_tot) := by ring
  have hSlog_bd : ‖∑ m ∈ M_set, (μ m : ℂ) *
        ∑ u ∈ (Finset.Ioc lo hi).filter (fun u => u.Coprime N ∧ isRoughZ z u),
          ((Real.log ((N - (N - m * u) : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F_J_val N J Avoid z_c (N - m * u)‖ ≤
      (N : ℝ) / (2 * L ^ A_tot) := by
    have htri : (∑ m ∈ M_set, (μ m : ℂ) *
          ∑ u ∈ (Finset.Ioc lo hi).filter (fun u => u.Coprime N ∧ isRoughZ z u),
            ((Real.log ((N - (N - m * u) : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F_J_val N J Avoid z_c (N - m * u)) =
        ((∑ m ∈ M_set, (μ m : ℂ) *
          ∑ u ∈ (Finset.Ioc lo hi).filter (fun u => u.Coprime N ∧ isRoughZ z u),
            ((Real.log ((N - (N - m * u) : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F_J_val N J Avoid z_c (N - m * u)) - Princ_log) +
        Princ_log := by ring
    rw [htri]
    exact (norm_add_le _ _).trans ((add_le_add hSlog_cd hSlog_princ).trans_eq (by ring))
  -- Part 2: `‖S_rem‖ ≤ N / (2 * L ^ A_tot)`
  let Princ_rem : ℂ := ∑ m ∈ M_set, ∑ r ∈ R_set,
      (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((m * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ v ∈ (Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1)).filter
            (fun v => v.Coprime (N * (m * r) * ∏ p ∈ s, p) ∧ Even (N * v)), F_J_val N J Avoid z_c v
  have hSrem_cd : ‖(∑ m ∈ M_set, ∑ r ∈ R_set, (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ c ∈ (Finset.Ioc (lo / r) (hi / r)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
          F_J_val N J Avoid z_c (N - (m * r) * c)) - Princ_rem‖ ≤ (N : ℝ) / (4 * L ^ A_tot) := by
    dsimp only [Princ_rem]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_mr : ∀ m ∈ M_set, ∀ r ∈ R_set,
        ‖(((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            ∑ c ∈ (Finset.Ioc (lo / r) (hi / r)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
              F_J_val N J Avoid z_c (N - (m * r) * c) -
          (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((m * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
              ∑ v ∈ (Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1)).filter
                (fun v => v.Coprime (N * (m * r) * ∏ p ∈ s, p) ∧ Even (N * v)), F_J_val N J Avoid z_c v‖ ≤
          L * (((hi : ℝ) / (r : ℝ)) / L ^ (A_tot + 20) + (N : ℝ) ^ (91 / 100 : ℝ)) := by
      intro m hm r hr
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmN, hm_r⟩
      rcases Finset.mem_filter.mp hr with ⟨hrI, hrN, hr_r⟩
      rcases Finset.mem_Ioc.mp hmI with ⟨hWm, hmuT⟩
      rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrW⟩
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcoeff : |(μ m : ℝ) * ArithmeticFunction.vonMangoldt r| ≤ L := by
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hmu1 : |(μ m : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        have hLr : ArithmeticFunction.vonMangoldt r ≤ L :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hr1) (by exact_mod_cast (hrW.trans (by nlinarith only [hW16, h2W2N]))))
        exact (mul_le_mul hmu1 hLr ArithmeticFunction.vonMangoldt_nonneg zero_le_one).trans_eq (one_mul L)
      refine mul_le_mul hcoeff ?_ (norm_nonneg _) hLpos.le
      have hq1 : 1 ≤ m * r := Nat.mul_pos (by omega) hr1
      have hqW : m * r ≤ 2 * W * W := Nat.mul_le_mul (hmuT.trans huT) hrW
      have hq_r : isRoughZ z (m * r) := by
        refine ⟨hq1, fun p hp => ?_⟩
        rw [Nat.primeFactors_mul (by omega) (by omega)] at hp
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · exact hm_r.2 p hp1
        · exact hr_r.2 p hp2
      have hN12 : lo / r ≤ hi / r := Nat.div_le_div_right hlohi
      have hqN2 : (m * r) * (hi / r) < N := by
        have h1 : r * (hi / r) ≤ hi := Nat.mul_div_le hi r
        have h2 : m * (r * (hi / r)) ≤ uT * hi := Nat.mul_le_mul hmuT h1
        have h3 : (m * r) * (hi / r) = m * (r * (hi / r)) := by ring
        omega
      have hcd := hC (m * r) (lo / r) (hi / r) hq1 hqW (hmN.mul_left hrN) hq_r hN12 hqN2
        (fun _ => 1) (fun _ _ => ⟨zero_le_one, hL1⟩) (Or.inl fun _ _ _ _ _ => le_rfl)
      simp only [Complex.ofReal_one, one_mul] at hcd
      refine hcd.trans (add_le_add (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hLpos _).le) le_rfl)
      have hle : ((hi / r - lo / r : ℕ) : ℝ) ≤ (hi / r : ℕ) := by exact_mod_cast Nat.sub_le _ _
      have hdiv : ((hi / r : ℕ) : ℝ) ≤ (hi : ℝ) / (r : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
        have hm : (hi / r) * r ≤ hi := by rw [mul_comm]; exact Nat.mul_div_le hi r
        exact_mod_cast hm
      exact hle.trans hdiv
    have hsum_inv : ∑ r ∈ R_set, (1 : ℝ) / (r : ℝ) ≤ 1 + L := by
      have h1 : ∑ r ∈ R_set, (1 : ℝ) / (r : ℝ) ≤ ∑ r ∈ Finset.Icc 1 W, (1 : ℝ) / (r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have h2 := sum_Icc_inv_le W
      rw [Nat.max_eq_right (by omega : 1 ≤ W)] at h2
      have hlogW : Real.log (W : ℝ) ≤ L :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show W ≤ N by nlinarith only [hW16, h2W2N]))
      linarith only [h1, h2, hlogW]
    have hR_card : (R_set.card : ℝ) ≤ (W : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    calc ∑ m ∈ M_set, ‖_‖
        ≤ ∑ m ∈ M_set, ∑ r ∈ R_set, L * (((hi : ℝ) / (r : ℝ)) / L ^ (A_tot + 20) + (N : ℝ) ^ (91 / 100 : ℝ)) :=
          Finset.sum_le_sum fun m hm => by
            rw [← Finset.sum_sub_distrib]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => hper_mr m hm r hr)
      _ = L * ((M_set.card : ℝ) * (hi : ℝ) / L ^ (A_tot + 20)) * (∑ r ∈ R_set, (1 : ℝ) / (r : ℝ)) +
          (M_set.card : ℝ) * (R_set.card : ℝ) * L * (N : ℝ) ^ (91 / 100 : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h1 : (M_set.card : ℝ) * ∑ r ∈ R_set, L * (((hi : ℝ) / (r : ℝ)) / L ^ (A_tot + 20)) =
              L * ((M_set.card : ℝ) * (hi : ℝ) / L ^ (A_tot + 20)) * (∑ r ∈ R_set, (1 : ℝ) / (r : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [h1]; ring
      _ ≤ L * ((N : ℝ) / L ^ (A_tot + 20)) * (1 + L) + (2 * (W : ℝ) ^ 2) * L * (N : ℝ) ^ (91 / 100 : ℝ) := by
          have hMhi : (M_set.card : ℝ) * (hi : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Nat.mul_le_mul_right hi hM_card_uT).trans huThi.le
          have hMR : (M_set.card : ℝ) * (R_set.card : ℝ) ≤ 2 * (W : ℝ) ^ 2 := by
            rw [sq]; have hm := mul_le_mul hM_card_2W hR_card (Nat.cast_nonneg _) (by positivity); linarith only [hm]
          exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMhi (Real.rpow_pos_of_pos hLpos _).le) hLpos.le)
              hsum_inv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMR hLpos.le) (by positivity))
      _ ≤ (N : ℝ) / (4 * L ^ A_tot) := by
          have h1 : L * ((N : ℝ) / L ^ (A_tot + 20)) * (1 + L) ≤ (N : ℝ) / (16 * L ^ A_tot) := by
            have h16 : 16 * (L * (1 + L)) ≤ L ^ (20 : ℝ) := by
              have hL3 : L ^ 3 ≤ L ^ (20 : ℝ) := by
                rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
              have hL1p : 1 + L ≤ 2 * L := by linarith only [hL1]
              have hsq : 16 * (L * (1 + L)) ≤ 32 * L ^ 2 := by nlinarith only [hL1p, hLpos]
              have h32 : 32 * L ^ 2 ≤ L ^ 3 := by nlinarith only [hL10000, sq_nonneg L]
              linarith only [hsq, h32, hL3]
            have hpow : L ^ (A_tot + 20) = L ^ (20 : ℝ) * L ^ A_tot := by rw [← Real.rpow_add hLpos]; congr 1; ring
            rw [show L * ((N : ℝ) / L ^ (A_tot + 20)) * (1 + L) = (N : ℝ) * (L * (1 + L)) / L ^ (A_tot + 20) by ring,
              div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (by positivity), hpow]
            calc (N : ℝ) * (L * (1 + L)) * (16 * L ^ A_tot) = (N : ℝ) * (16 * (L * (1 + L))) * L ^ A_tot := by ring
              _ ≤ (N : ℝ) * L ^ (20 : ℝ) * L ^ A_tot :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16 hNpos.le) (by positivity)
              _ = (N : ℝ) * (L ^ (20 : ℝ) * L ^ A_tot) := by ring
          have hnn : 0 ≤ (N : ℝ) / L ^ A_tot := by positivity
          linarith only [h1, hW_small2, hnn,
            show (N : ℝ) / (16 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 16 by ring,
            show (N : ℝ) / (4 * L ^ A_tot) = ((N : ℝ) / L ^ A_tot) / 4 by ring]
  have hSrem_princ : ‖Princ_rem‖ ≤ (N : ℝ) / (4 * L ^ A_tot) := by
    have hpr := principal_Sbot_rem_eval (z := z) (N := N) (W := W) (uT := uT) (lo := lo) (hi := hi) (R₁ := R)
      (E_r := L ^ (-(A_tot + 30))) hz8 hW16 h2W2N hlog_z huT hlohi huThi (by positivity)
      (fun M hM2 hMev hMN3 X hWX hX2W => (hRough_bd X M hWX hX2W hM2 hMev hMN3).1)
      (F_J_val N J Avoid z_c) (norm_F_J_val_le_one hz_c)
    dsimp only at hpr
    refine hpr.trans ?_
    set S_P1 := ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)
    have hlogW : 1 + Real.log (W : ℝ) ≤ 2 * L := by
      have h1 : Real.log (W : ℝ) ≤ L :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show W ≤ N by nlinarith only [hW16, h2W2N]))
      linarith only [h1, hL1]
    have hlog2W : 1 + Real.log ((2 * W : ℕ) : ℝ) ≤ 2 * L := by
      have h1 : Real.log ((2 * W : ℕ) : ℝ) ≤ L :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show 2 * W ≤ N by nlinarith only [hW16, h2W2N]))
      linarith only [h1, hL1]
    have hlogW_nn : 0 ≤ 1 + Real.log (W : ℝ) := by
      have h1 := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W) : (1 : ℝ) ≤ (W : ℝ))
      linarith only [h1]
    have hlog2W_nn : 0 ≤ 1 + Real.log ((2 * W : ℕ) : ℝ) := by
      have h1 := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * W) : (1 : ℝ) ≤ ((2 * W : ℕ) : ℝ))
      linarith only [h1]
    have hfac1 : Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) ≤ 6 * L ^ (8 : ℝ) := by
      have h1 : Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) ≤ L ^ (6 : ℝ) * (6 * L ^ 2) :=
        mul_le_mul hexp_2SP1 (by nlinarith only [hlogW, hLpos]) (mul_nonneg (mul_nonneg (by norm_num) hLpos.le) hlogW_nn) (Real.rpow_nonneg hLpos.le _)
      have h2 : L ^ (6 : ℝ) * L ^ 2 = L ^ (8 : ℝ) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; norm_num
      exact h1.trans_eq (by rw [show L ^ (6 : ℝ) * (6 * L ^ 2) = 6 * (L ^ (6 : ℝ) * L ^ 2) by ring, h2])
    have hfac2 : 2 * L ^ (-(A_tot + 30)) + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ) ≤ 14 * L * L ^ (-(A_tot + 30)) := by
      have h1 : 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ) ≤ 12 * L * L ^ (-(A_tot + 30)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul (by linarith only [hlog2W]) hinv_z (by positivity) (by positivity)
      have h2 : 2 * L ^ (-(A_tot + 30)) ≤ 2 * L * L ^ (-(A_tot + 30)) := by
        have h3 := le_mul_of_one_le_left (Real.rpow_nonneg hLpos.le (-(A_tot + 30))) hL1
        linarith only [h3]
      linarith only [h1, h2]
    have hinner : Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
        (2 * L ^ (-(A_tot + 30)) + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ)) ≤ 1 / (4 * L ^ A_tot) := by
      have h1 := mul_le_mul hfac1 hfac2
        (add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)) (div_nonneg (mul_nonneg (by norm_num) hlog2W_nn) (Nat.cast_nonneg _)))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
      refine h1.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have hpow : L ^ (8 : ℝ) * L * L ^ (-(A_tot + 30)) * L ^ A_tot = L ^ (-21 : ℝ) := by
        conv_lhs => arg 1; arg 1; arg 2; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      have h336 : 336 * L ^ (-21 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
        exact (by linarith only [hL10000] : (336 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
      calc (6 * L ^ (8 : ℝ)) * (14 * L * L ^ (-(A_tot + 30))) * (4 * L ^ A_tot)
          = 336 * (L ^ (8 : ℝ) * L * L ^ (-(A_tot + 30)) * L ^ A_tot) := by ring
        _ = 336 * L ^ (-21 : ℝ) := by rw [hpow]
        _ ≤ 1 := h336
    calc (N : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
          (2 * L ^ (-(A_tot + 30)) + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ))
        = (N : ℝ) * (Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
          (2 * L ^ (-(A_tot + 30)) + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ))) := by ring
      _ ≤ (N : ℝ) * (1 / (4 * L ^ A_tot)) := mul_le_mul_of_nonneg_left hinner hNpos.le
      _ = (N : ℝ) / (4 * L ^ A_tot) := by ring
  have hSrem_bd : ‖∑ m ∈ M_set, ∑ r ∈ R_set, (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ c ∈ (Finset.Ioc (lo / r) (hi / r)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
          F_J_val N J Avoid z_c (N - (m * r) * c)‖ ≤ (N : ℝ) / (2 * L ^ A_tot) := by
    have htri : (∑ m ∈ M_set, ∑ r ∈ R_set, (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ c ∈ (Finset.Ioc (lo / r) (hi / r)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
            F_J_val N J Avoid z_c (N - (m * r) * c)) =
        ((∑ m ∈ M_set, ∑ r ∈ R_set, (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ c ∈ (Finset.Ioc (lo / r) (hi / r)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
            F_J_val N J Avoid z_c (N - (m * r) * c)) - Princ_rem) + Princ_rem := by ring
    rw [htri]
    exact (norm_add_le _ _).trans ((add_le_add hSrem_cd hSrem_princ).trans_eq (by ring))
  exact (norm_sub_le _ _).trans ((add_le_add hSlog_bd hSrem_bd).trans_eq (by ring))

end

end KcOmegaTargetModmV2.TypeIBoundsZ
