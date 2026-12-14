import Mathlib
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L1Interface
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Base
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Model
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4SmallAndMinor
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4EulerA
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Pretentious
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4RoughConv
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4PeriodicBase

/-!
# PROB-L4 Module 5b: Periodic Rough-Convolution Calibration & Major-Arc Assembly (L4PeriodicMajor)

Proves periodic_rough_diff_bound and cal_nonsmall_major_arc_bound : HalaszMeanValueHyp → CalNonsmallMajorHyp.
-/

namespace Conjectures.Goldbach.Ogp07.L4

open Finset
open Conjectures.Goldbach.Ogp07.Common
open scoped BigOperators Classical

noncomputable section

private lemma norm_roughInd_le_one (X n : ℕ) : ‖roughInd X n‖ ≤ 1 := by
  unfold roughInd; split_ifs <;> simp

/-- Per-divisor bound for small `d ≤ D` in `periodic_calH_approx_Cstar`. -/
private lemma periodic_calH_small_term
    {X q P₀ u d : ℕ} {f : ℕ → ℂ} {χ : DirichletCharacter ℂ q} {t t_osc γ : ℝ}
    (hP02 : 2 ≤ P₀) (hu_pos : 0 < u) (hd_pos : 0 < d)
    (hiff : ∀ n : ℕ, 0 < n → (calRough X n ↔ Nat.Coprime n P₀))
    {W : ℕ → ℂ} (hW_per : ∀ n, W (n + P₀) = W n) (hW_bdd : ∀ n, ‖W n‖ ≤ 1)
    (hosc_fac : 3 + |t_osc| * (Real.log (u : ℝ) + 1) + 2 * Real.pi * |γ| * (u : ℝ) ≤
      4 * (Real.log (X : ℝ)) ^ 2) :
    ‖roughConvK X f q χ t d *
      ((∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)) -
        periodicMean P₀ (fun r => roughInd X r * W r) * ((d : ℂ))⁻¹ *
          (∑ n ∈ Finset.Icc 1 u, oscWeight t_osc γ n))‖ ≤
    roughG X f q χ t d * (12 * (P₀ : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
  have hP0_pos : 0 < P₀ := by omega
  set μW : ℂ := periodicMean P₀ (fun r => roughInd X r * W r)
  set Sw : ℂ := ∑ n ∈ Finset.Icc 1 u, oscWeight t_osc γ n
  rw [norm_mul]
  by_cases hr : calRough X d
  · have hcop : Nat.Coprime d P₀ := (hiff d hd_pos).mp hr
    let Fd : ℕ → ℂ := fun m => roughInd X m * W (d * m)
    have hFd_per : ∀ m, Fd (m + P₀) = Fd m := fun m => by
      dsimp only [Fd]
      rw [roughInd_add_period hP02 hiff m]
      have hW : W (d * (m + P₀)) = W (d * m) := by
        have h1 := periodic_mod_eq hW_per (d * (m + P₀))
        have h2 := periodic_mod_eq hW_per (d * m)
        have h3 : (d * (m + P₀)) % P₀ = (d * m) % P₀ := by
          rw [mul_add, Nat.add_mul_mod_self_right]
        rw [h1, h3, ← h2]
      rw [hW]
    have hFd_bdd : ∀ m, ‖Fd m‖ ≤ 1 := fun m => by
      dsimp only [Fd]; rw [norm_mul]
      exact (mul_le_mul (norm_roughInd_le_one X m) (hW_bdd _) (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    have hμ_eq : periodicMean P₀ Fd = μW :=
      periodicMean_roughInd_mul_scale_eq hP02 hiff hW_per hcop
    have hdecomp :
        (∑ m ∈ Finset.Icc 1 (u / d), Fd m * oscWeight t_osc γ (d * m)) - μW * ((d : ℂ))⁻¹ * Sw =
        (∑ m ∈ Finset.Icc 1 (u / d), (Fd m - μW) * oscWeight t_osc γ (d * m)) +
          μW * ((∑ m ∈ Finset.Icc 1 (u / d), oscWeight t_osc γ (d * m)) - ((d : ℂ))⁻¹ * Sw) := by
      have hsub : ∑ m ∈ Finset.Icc 1 (u / d), (Fd m - μW) * oscWeight t_osc γ (d * m) =
          (∑ m ∈ Finset.Icc 1 (u / d), Fd m * oscWeight t_osc γ (d * m)) -
          ∑ m ∈ Finset.Icc 1 (u / d), μW * oscWeight t_osc γ (d * m) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsub, mul_sub, Finset.mul_sum (s := Finset.Icc 1 (u / d))]; ring
    have hb1 := periodic_zero_mean_osc_abel_le hP0_pos hd_pos hFd_per hFd_bdd t_osc γ (L := u / d)
    rw [hμ_eq] at hb1
    have hmax_le : Real.log (max 1 ((u / d : ℕ) : ℝ)) ≤ Real.log (u : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      exact max_le (by exact_mod_cast hu_pos) (by exact_mod_cast Nat.div_le_self u d)
    have hdu_le : (d : ℝ) * ((u / d : ℕ) : ℝ) ≤ (u : ℝ) := by
      exact_mod_cast Nat.mul_div_le u d
    have hb1' : ‖∑ m ∈ Finset.Icc 1 (u / d), (Fd m - μW) * oscWeight t_osc γ (d * m)‖ ≤
        2 * (P₀ : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) := by
      refine hb1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h1 : |t_osc| * (Real.log (max 1 ((u / d : ℕ) : ℝ)) + 1) ≤ |t_osc| * (Real.log (u : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h2 : 2 * Real.pi * |γ| * (d : ℝ) * ((u / d : ℕ) : ℝ) ≤ 2 * Real.pi * |γ| * (u : ℝ) := by
        have : 2 * Real.pi * |γ| * (d : ℝ) * ((u / d : ℕ) : ℝ) =
            (2 * Real.pi * |γ|) * ((d : ℝ) * ((u / d : ℕ) : ℝ)) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hdu_le (by positivity)
      linarith
    have hb2 := discrete_step_sum_sub_full_le hd_pos hu_pos t_osc γ
    have hμ_le1 : ‖μW‖ ≤ 1 := by
      have h1 := norm_periodicMean_roughInd_mul_le hP02 hiff hW_bdd
      have h2 : roughDensity P₀ ≤ 1 := by
        unfold roughDensity
        rw [div_le_one (by exact_mod_cast hP0_pos)]
        have hc : ((Finset.range P₀).filter (fun r : ℕ => Nat.Coprime r P₀)).card ≤ (Finset.range P₀).card :=
          Finset.card_filter_le _ _
        rw [Finset.card_range] at hc; exact_mod_cast hc
      exact h1.trans h2
    have hinner : ‖(∑ m ∈ Finset.Icc 1 (u / d), Fd m * oscWeight t_osc γ (d * m)) - μW * ((d : ℂ))⁻¹ * Sw‖ ≤
        12 * (P₀ : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      rw [hdecomp]
      have hP01 : (1 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP0_pos
      calc ‖(∑ m ∈ Finset.Icc 1 (u / d), (Fd m - μW) * oscWeight t_osc γ (d * m)) +
              μW * ((∑ m ∈ Finset.Icc 1 (u / d), oscWeight t_osc γ (d * m)) - ((d : ℂ))⁻¹ * Sw)‖
          ≤ ‖∑ m ∈ Finset.Icc 1 (u / d), (Fd m - μW) * oscWeight t_osc γ (d * m)‖ +
              ‖μW‖ * ‖(∑ m ∈ Finset.Icc 1 (u / d), oscWeight t_osc γ (d * m)) - ((d : ℂ))⁻¹ * Sw‖ := by
            calc _ ≤ ‖∑ m ∈ Finset.Icc 1 (u / d), (Fd m - μW) * oscWeight t_osc γ (d * m)‖ +
                  ‖μW * ((∑ m ∈ Finset.Icc 1 (u / d), oscWeight t_osc γ (d * m)) - ((d : ℂ))⁻¹ * Sw)‖ :=
                  norm_add_le _ _
              _ = _ := by rw [norm_mul]
        _ ≤ 2 * (P₀ : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) + 1 * (4 * (Real.log (X : ℝ)) ^ 2) := by
            gcongr; exact hb2.trans hosc_fac
        _ ≤ 2 * (P₀ : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) + (P₀ : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) := by
            nlinarith [sq_nonneg (Real.log (X : ℝ))]
        _ = 12 * (P₀ : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
    exact mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
  · rw [roughConvK_eq_zero_of_not_rough X f q χ t hr, norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (by positivity)

/-- Tail bound for large divisors `D < d ≤ u` in `periodic_calH_approx_Cstar`. -/
private lemma periodic_calH_large_d_bound
    {X q u : ℕ} {f W : ℕ → ℂ} {χ : DirichletCharacter ℂ q} {t t_osc γ : ℝ}
    (hX_big : Real.exp (Real.exp 20000000) ≤ (X : ℝ))
    (hD_le_u : roughCutoffD X ≤ u) (hu_hi : u ≤ X)
    (hW_bdd : ∀ n, ‖W n‖ ≤ 1)
    (htail_bd : ∑ d ∈ Finset.Ioc (roughCutoffD X) u, roughG X f q χ t d / (d : ℝ) ≤
      300 * Real.exp 2 * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) *
        (3 + Real.log ((u : ℝ) / (roughCutoffD X : ℝ)))) :
    ‖∑ d ∈ Finset.Ioc (roughCutoffD X) u, roughConvK X f q χ t d *
      ∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)‖ ≤
    4000 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) ((Real.le_log_iff_exp_le hX_pos).mpr hX_big)
  set Y : ℝ := calY X
  set D : ℕ := roughCutoffD X
  obtain ⟨_hY_e20, hY_ge16, _h2Y2, _h20log, _h4ll, hE_le, h12Y_le, hD_ge_sqrt, h13Y⟩ :=
    rough_scale_bounds hX_big
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hD_ge_sqrt
  have hu_posR : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le hD_pos (by exact_mod_cast hD_le_u)
  have hlog_uD : 3 + Real.log ((u : ℝ) / (D : ℝ)) ≤ 13 * Y := by
    have hD_lb : (X : ℝ) / (2 * Real.exp (12 * Y)) ≤ (D : ℝ) := by
      have hfl : (X : ℝ) / (Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4) <
          (D : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (X : ℝ) / Real.exp (12 * Y) ≤
          (X : ℝ) / (Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4) :=
        div_le_div_of_nonneg_left hX_pos.le (by positivity) hE_le
      have h2 : (2 : ℝ) ≤ (X : ℝ) / Real.exp (12 * Y) := by
        rw [le_div_iff₀ (Real.exp_pos _)]
        have hX34 : (2 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
          have h16 : (16 : ℝ) ≤ (X : ℝ) := by
            have h1' : (16 : ℝ) ≤ Real.exp 20000000 :=
              (by norm_num : (16 : ℝ) ≤ 20000000 + 1).trans (Real.add_one_le_exp 20000000)
            linarith [(by linarith : Real.exp 20000000 ≤ Real.exp 20000000 + 1).trans (Real.add_one_le_exp _)]
          have h := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 3 / 4)
          have h2' : (2 : ℝ) ≤ (16 : ℝ) ^ (3 / 4 : ℝ) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        have hmul : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        calc 2 * Real.exp (12 * Y) ≤ 2 * (X : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left h12Y_le (by norm_num)
          _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hX34 (by positivity)
          _ = (X : ℝ) := hmul
      have hhalf : (X : ℝ) / (2 * Real.exp (12 * Y)) = ((X : ℝ) / Real.exp (12 * Y)) / 2 := by ring
      linarith
    have hrat : (u : ℝ) / (D : ℝ) ≤ 2 * Real.exp (12 * Y) := by
      rw [div_le_iff₀ hD_pos]
      have h1 : (X : ℝ) ≤ (2 * Real.exp (12 * Y)) * (D : ℝ) := by
        have := mul_le_mul_of_nonneg_left hD_lb (by positivity : (0 : ℝ) ≤ 2 * Real.exp (12 * Y))
        have hne : (2 * Real.exp (12 * Y) : ℝ) ≠ 0 := by positivity
        have heq : (2 * Real.exp (12 * Y)) * ((X : ℝ) / (2 * Real.exp (12 * Y))) = (X : ℝ) := by
          field_simp [hne]
        linarith
      have huX : (u : ℝ) ≤ (X : ℝ) := by exact_mod_cast hu_hi
      linarith
    have hlog_le := Real.log_le_log (div_pos hu_posR hD_pos) hrat
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  calc ‖∑ d ∈ Finset.Ioc D u, _‖
      ≤ ∑ d ∈ Finset.Ioc D u, ‖roughConvK X f q χ t d *
          ∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Ioc D u, roughG X f q χ t d * ((u : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)‖
            ≤ ∑ m ∈ Finset.Icc 1 (u / d), ‖roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Icc 1 (u / d), (1 : ℝ) := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [norm_mul, norm_mul, norm_oscWeight, mul_one]
              exact (mul_le_mul (norm_roughInd_le_one X m) (hW_bdd _) (norm_nonneg _) zero_le_one).trans
                (by norm_num)
          _ = ((u / d : ℕ) : ℝ) := by simp [Nat.card_Icc]
          _ ≤ (u : ℝ) / (d : ℝ) := Nat.cast_div_le
    _ = (u : ℝ) * ∑ d ∈ Finset.Ioc D u, roughG X f q χ t d / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (u : ℝ) * (300 * Real.exp 2 * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) *
          (3 + Real.log ((u : ℝ) / (D : ℝ)))) :=
        mul_le_mul_of_nonneg_left htail_bd hu_posR.le
    _ ≤ (u : ℝ) * (300 * Real.exp 2 * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) * (13 * Y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_uD (by positivity)) hu_posR.le
    _ = 300 * Real.exp 2 * (u : ℝ) * (13 * Y * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ))) := by ring
    _ ≤ 300 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left h13Y (by positivity)
    _ ≤ 4000 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
        have : (0 : ℝ) ≤ Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by positivity
        linarith

/-- Astra's periodic rough-convolution approximation for `calH * W * oscWeight`. -/
private lemma periodic_calH_approx_Cstar :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
        IsBoundedMult f → f 1 = 1 → calDistRough X f q χ t ≤ 48 * Real.log (calY X) →
        ∀ (Q : ℕ), 0 < Q → (Q : ℝ) ≤ 2 * (calY X) ^ 2 →
          (∀ p ∈ Q.primeFactors, (p : ℝ) ≤ 4 * calY X) →
          ∀ (W : ℕ → ℂ), (∀ n, W (n + Q * primorial4Y X) = W n) → (∀ n, ‖W n‖ ≤ 1) →
          ∀ (u : ℕ) (t_osc γ : ℝ),
            (X : ℝ) / (4 * Real.exp (20 * (Real.log (4 * calY X)) ^ 2)) ≤ (u : ℝ) → u ≤ X →
            |t_osc| ≤ Real.log (X : ℝ) → |γ| * (u : ℝ) ≤ 2 * calY X →
            ‖(∑ a ∈ Finset.Icc 1 u, calH X f q χ t a * W a * oscWeight t_osc γ a) -
              periodicMean (Q * primorial4Y X) (fun r => roughInd X r * W r) *
                (∑ d ∈ Finset.Icc 1 (roughCutoffD X), roughConvK X f q χ t d / (d : ℂ)) *
                (∑ n ∈ Finset.Icc 1 u, oscWeight t_osc γ n)‖ ≤
              5000 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
  obtain ⟨X₁, hX1_16, hMean⟩ := sum_roughG_le
  obtain ⟨X₂, hX2_16, hTail⟩ := sum_roughG_div_tail_le
  let X₀ : ℕ := max (max X₁ X₂) (⌈Real.exp (Real.exp 20000000)⌉₊ + 100)
  refine ⟨X₀, by omega, fun X hX f q χ t hf hf1 hDR Q hQ_pos hQ_le hQ_sm W hW_per hW_bdd u t_osc γ hu_lo hu_hi ht_le hγu => ?_⟩
  have hXX1 : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXX2 : X₂ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX_big : Real.exp (Real.exp 20000000) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X by
      have := (le_max_right _ _).trans hX; omega))
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hlogX_ge : Real.exp 20000000 ≤ Real.log (X : ℝ) := (Real.le_log_iff_exp_le hX_pos).mpr hX_big
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  set Y : ℝ := calY X
  obtain ⟨hY_ge_e20, hY_ge16, h2Y2, h20log, _h4loglog, hE_le, h12Y_le, hD_ge_sqrt, h13Y⟩ :=
    rough_scale_bounds hX_big
  set P₀ : ℕ := Q * primorial4Y X
  set D : ℕ := roughCutoffD X
  set μW : ℂ := periodicMean P₀ (fun r => roughInd X r * W r)
  set Sw : ℂ := ∑ n ∈ Finset.Icc 1 u, oscWeight t_osc γ n
  have hY4 : 4 ≤ Y := by linarith
  have hP02 : 2 ≤ P₀ := by
    have h2 : 2 ∣ primorial4Y X := two_dvd_primorial4Y hY4
    have h2le : 2 ≤ primorial4Y X := Nat.le_of_dvd (primorial4Y_pos X) h2
    calc 2 ≤ primorial4Y X := h2le
      _ = 1 * primorial4Y X := (one_mul _).symm
      _ ≤ Q * primorial4Y X := Nat.mul_le_mul_right _ hQ_pos
  have hP0_pos : 0 < P₀ := by omega
  have hP0_le : (P₀ : ℝ) ≤ Real.exp (9 * Y) := by
    have hP := primorial4Y_le_exp hY4
    have hmul : (P₀ : ℝ) = (Q : ℝ) * (primorial4Y X : ℝ) := by exact_mod_cast rfl
    rw [hmul]
    calc (Q : ℝ) * (primorial4Y X : ℝ)
        ≤ Real.exp Y * Real.exp (8 * Y) :=
          mul_le_mul (hQ_le.trans h2Y2) hP (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (9 * Y) := by rw [← Real.exp_add]; congr 1; ring
  have hiff : ∀ n : ℕ, 0 < n → (calRough X n ↔ Nat.Coprime n P₀) :=
    fun n hn => calRough_iff_coprime_mul_primorial4Y hQ_pos hQ_sm hn
  have hD_le_u : D ≤ u := by
    have h1 : (D : ℝ) ≤ (X : ℝ) / (Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4) :=
      Nat.floor_le (by positivity)
    have hden : 4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2) ≤
        Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4 := by
      rw [Real.exp_add]
      have h4 : (4 : ℝ) ≤ Real.exp (10 * Y) * (Real.log (X : ℝ)) ^ 4 := by
        have he : (4 : ℝ) ≤ Real.exp (10 * Y) :=
          (by linarith : (4 : ℝ) ≤ 10 * Y + 1).trans (Real.add_one_le_exp _)
        have hl : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 :=
          one_le_pow₀ (by linarith [Real.add_one_le_exp 20000000])
        nlinarith
      nlinarith [Real.exp_pos (20 * (Real.log (4 * Y)) ^ 2)]
    have h2 := div_le_div_of_nonneg_left hX_pos.le (by positivity) hden
    exact_mod_cast (h1.trans (h2.trans hu_lo))
  have hD_le_X : D ≤ X := hD_le_u.trans hu_hi
  have hu_pos : 0 < u := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hD_ge_sqrt
    have hD1 : 0 < D := by exact_mod_cast hD_pos
    omega
  have hu_posR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  -- Rewrite LHS via hyperbola identity and split d ∈ Icc 1 u into Icc 1 D ∪ Ioc D u
  have hhyp := calH_sum_hyperbola X f q χ t (fun n => W n * oscWeight t_osc γ n) u
  have hlhs_eq : ∑ a ∈ Finset.Icc 1 u, calH X f q χ t a * W a * oscWeight t_osc γ a =
      ∑ d ∈ Finset.Icc 1 u, roughConvK X f q χ t d *
        ∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m) := by
    calc ∑ a ∈ Finset.Icc 1 u, calH X f q χ t a * W a * oscWeight t_osc γ a
        = ∑ a ∈ Finset.Icc 1 u, calH X f q χ t a * (W a * oscWeight t_osc γ a) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ d ∈ Finset.Icc 1 u, roughConvK X f q χ t d *
            ∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * (W (d * m) * oscWeight t_osc γ (d * m)) := hhyp
      _ = _ := by
            refine Finset.sum_congr rfl fun d _ => ?_
            have hi : ∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * (W (d * m) * oscWeight t_osc γ (d * m)) =
                ∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m) :=
              Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
            rw [hi]
  have hunion : Finset.Icc 1 u = Finset.Icc 1 D ∪ Finset.Ioc D u := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D u) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    exact absurd (Finset.mem_Icc.mp h1).2 (not_le_of_gt (Finset.mem_Ioc.mp h2).1)
  have hmain_split :
      (∑ a ∈ Finset.Icc 1 u, calH X f q χ t a * W a * oscWeight t_osc γ a) -
        μW * (∑ d ∈ Finset.Icc 1 D, roughConvK X f q χ t d / (d : ℂ)) * Sw =
      (∑ d ∈ Finset.Icc 1 D, roughConvK X f q χ t d *
        ((∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)) -
          μW * ((d : ℂ))⁻¹ * Sw)) +
      (∑ d ∈ Finset.Ioc D u, roughConvK X f q χ t d *
        ∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)) := by
    rw [hlhs_eq, hunion, Finset.sum_union hdisj]
    have hsub : ∑ d ∈ Finset.Icc 1 D, roughConvK X f q χ t d *
          ((∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)) -
            μW * ((d : ℂ))⁻¹ * Sw) =
        (∑ d ∈ Finset.Icc 1 D, roughConvK X f q χ t d *
          ∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)) -
        μW * (∑ d ∈ Finset.Icc 1 D, roughConvK X f q χ t d / (d : ℂ)) * Sw := by
      have h1 : μW * (∑ d ∈ Finset.Icc 1 D, roughConvK X f q χ t d / (d : ℂ)) * Sw =
          ∑ d ∈ Finset.Icc 1 D, roughConvK X f q χ t d * (μW * ((d : ℂ))⁻¹ * Sw) := by
        rw [Finset.mul_sum (s := Finset.Icc 1 D), Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by rw [div_eq_mul_inv]; ring
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hsub]; ring
  rw [hmain_split]
  -- Bound Part 1 (small d ≤ D)
  have hosc_fac : 3 + |t_osc| * (Real.log (u : ℝ) + 1) + 2 * Real.pi * |γ| * (u : ℝ) ≤
      4 * (Real.log (X : ℝ)) ^ 2 := by
    have hlogu : Real.log (u : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hu_posR (by exact_mod_cast hu_hi)
    have hlogX10 : 10 ≤ Real.log (X : ℝ) := by linarith [Real.add_one_le_exp 20000000]
    have hY_le_logX : Y ≤ Real.log (X : ℝ) := by
      dsimp only [Y, calY]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by norm_num : (1 / 1000000 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h2pi : 2 * Real.pi * (|γ| * (u : ℝ)) ≤ 16 * Y := by
      have h1 : 2 * Real.pi * (|γ| * (u : ℝ)) ≤ 2 * 4 * (2 * Y) :=
        mul_le_mul (by linarith) hγu (by positivity) (by positivity)
      linarith
    have ht1 : |t_osc| * (Real.log (u : ℝ) + 1) ≤ Real.log (X : ℝ) * (Real.log (X : ℝ) + 1) :=
      mul_le_mul ht_le (by linarith) (by linarith [Real.log_nonneg (by exact_mod_cast hu_pos : (1 : ℝ) ≤ u)])
        hlogX_pos.le
    nlinarith [show 2 * Real.pi * |γ| * (u : ℝ) = 2 * Real.pi * (|γ| * (u : ℝ)) by ring]
  have hsmall_term : ∀ d ∈ Finset.Icc 1 D,
      ‖roughConvK X f q χ t d *
        ((∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)) -
          μW * ((d : ℂ))⁻¹ * Sw)‖ ≤
      roughG X f q χ t d * (12 * (P₀ : ℝ) * (Real.log (X : ℝ)) ^ 2) := fun d hd =>
    periodic_calH_small_term hP02 hu_pos (Finset.mem_Icc.mp hd).1 hiff hW_per hW_bdd hosc_fac
  have hpart1 : ‖∑ d ∈ Finset.Icc 1 D, roughConvK X f q χ t d *
        ((∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)) -
          μW * ((d : ℂ))⁻¹ * Sw)‖ ≤
      1000 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
    have hG_D := hMean X hXX1 f q χ t hf hf1 hDR D hD_ge_sqrt hD_le_X
    have hD_P0 : (D : ℝ) * (P₀ : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (u : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have hD_le : (D : ℝ) ≤ (X : ℝ) / (Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4) :=
        Nat.floor_le (by positivity)
      have hX_le : (X : ℝ) ≤ 4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2) * (u : ℝ) := by
        have := mul_le_mul_of_nonneg_left hu_lo (by positivity : (0 : ℝ) ≤ 4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2))
        have hne : (4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2) : ℝ) ≠ 0 := by positivity
        have heq : 4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2) *
            ((X : ℝ) / (4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2))) = (X : ℝ) := by field_simp [hne]
        linarith
      have h4_le_eY : (4 : ℝ) ≤ Real.exp Y := (by linarith : (4 : ℝ) ≤ Y + 1).trans (Real.add_one_le_exp Y)
      calc (D : ℝ) * (P₀ : ℝ) * (Real.log (X : ℝ)) ^ 2
          ≤ ((X : ℝ) / (Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4)) *
              Real.exp (9 * Y) * (Real.log (X : ℝ)) ^ 2 := by gcongr
        _ ≤ ((4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2) * (u : ℝ)) /
              (Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4)) *
              Real.exp (9 * Y) * (Real.log (X : ℝ)) ^ 2 := by gcongr
        _ = (4 / Real.exp Y) * ((u : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
            have hexp : Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) =
                Real.exp (20 * (Real.log (4 * Y)) ^ 2) * Real.exp (9 * Y) * Real.exp Y := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [hexp]
            have hne1 : Real.exp (20 * (Real.log (4 * Y)) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
            have hne2 : Real.exp (9 * Y) ≠ 0 := (Real.exp_pos _).ne'
            have hne3 : Real.exp Y ≠ 0 := (Real.exp_pos _).ne'
            have hne4 : Real.log (X : ℝ) ≠ 0 := hlogX_pos.ne'
            field_simp [hne1, hne2, hne3, hne4]
        _ ≤ 1 * ((u : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (Real.exp_pos Y)]; exact h4_le_eY
        _ = (u : ℝ) / (Real.log (X : ℝ)) ^ 2 := one_mul _
    have hlog_red : 3600 * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) / (Real.log (X : ℝ)) ^ 2 ≤
        1000 * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
      have h1 : (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) / (Real.log (X : ℝ)) ^ 2 =
          (Real.log (X : ℝ)) ^ (-(179 / 60 : ℝ)) := by
        rw [div_eq_mul_inv, show (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ (2 : ℝ) by simp,
          ← Real.rpow_neg hlogX_pos.le, ← Real.rpow_add hlogX_pos]
        congr 1; norm_num
      have h2 : 4 * (Real.log (X : ℝ)) ^ (-(179 / 60 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
        have hexp : -(179 / 60 : ℝ) = -(9 / 10 : ℝ) + -(125 / 60 : ℝ) := by norm_num
        rw [hexp, Real.rpow_add hlogX_pos]
        have h4 : 4 * (Real.log (X : ℝ)) ^ (-(125 / 60 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv, div_le_one (by positivity)]
          have h4le : (4 : ℝ) ≤ Real.log (X : ℝ) := by linarith [Real.add_one_le_exp 20000000]
          have hpow : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (125 / 60 : ℝ) := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log (X : ℝ))
              (by norm_num : (1 : ℝ) ≤ 125 / 60)
          linarith
        have := mul_le_mul_of_nonneg_left h4 (Real.rpow_pos_of_pos hlogX_pos (-(9 / 10 : ℝ))).le
        linarith
      have hpos9 : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by positivity
      rw [mul_div_assoc, h1]; linarith
    calc ‖∑ d ∈ Finset.Icc 1 D, _‖
        ≤ ∑ d ∈ Finset.Icc 1 D, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 D, roughG X f q χ t d * (12 * (P₀ : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
          Finset.sum_le_sum hsmall_term
      _ = (∑ d ∈ Finset.Icc 1 D, roughG X f q χ t d) * (12 * (P₀ : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (300 * Real.exp 2 * (D : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ))) *
            (12 * (P₀ : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hG_D (by positivity)
      _ = 3600 * Real.exp 2 * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) *
            ((D : ℝ) * (P₀ : ℝ) * (Real.log (X : ℝ)) ^ 2) := by ring
      _ ≤ 3600 * Real.exp 2 * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) *
            ((u : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hD_P0 (by positivity)
      _ = Real.exp 2 * (u : ℝ) * (3600 * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) / (Real.log (X : ℝ)) ^ 2) := by ring
      _ ≤ Real.exp 2 * (u : ℝ) * (1000 * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_red (by positivity)
      _ = 1000 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by ring
  -- Bound Part 2 (large D < d ≤ u)
  have hpart2 : ‖∑ d ∈ Finset.Ioc D u, roughConvK X f q χ t d *
        ∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * W (d * m) * oscWeight t_osc γ (d * m)‖ ≤
      4000 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) :=
    periodic_calH_large_d_bound hX_big hD_le_u hu_hi hW_bdd
      (hTail X hXX2 f q χ t hf hf1 hDR D u hD_ge_sqrt hD_le_u hu_hi)
  exact (norm_add_le _ _).trans (by linarith)

/-- Analogous periodic approximation for `roughInd * W * oscWeight` (direct `d = 1` case). -/
private lemma periodic_roughInd_approx :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (Q : ℕ), 0 < Q → (Q : ℝ) ≤ 2 * (calY X) ^ 2 →
        (∀ p ∈ Q.primeFactors, (p : ℝ) ≤ 4 * calY X) →
        ∀ (W : ℕ → ℂ), (∀ n, W (n + Q * primorial4Y X) = W n) → (∀ n, ‖W n‖ ≤ 1) →
        ∀ (u : ℕ) (t_osc γ : ℝ),
          (X : ℝ) / (4 * Real.exp (20 * (Real.log (4 * calY X)) ^ 2)) ≤ (u : ℝ) → u ≤ X →
          |t_osc| ≤ Real.log (X : ℝ) → |γ| * (u : ℝ) ≤ 2 * calY X →
          ‖(∑ a ∈ Finset.Icc 1 u, roughInd X a * W a * oscWeight t_osc γ a) -
            periodicMean (Q * primorial4Y X) (fun r => roughInd X r * W r) *
              (∑ n ∈ Finset.Icc 1 u, oscWeight t_osc γ n)‖ ≤
            (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
  let X₀ : ℕ := ⌈Real.exp (Real.exp 20000000)⌉₊ + 100
  refine ⟨X₀, by omega, fun X hX Q hQ_pos hQ_le hQ_sm W hW_per hW_bdd u t_osc γ hu_lo hu_hi ht_le hγu => ?_⟩
  have hX_big : Real.exp (Real.exp 20000000) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X by omega))
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hlogX_ge : Real.exp 20000000 ≤ Real.log (X : ℝ) := (Real.le_log_iff_exp_le hX_pos).mpr hX_big
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  set Y : ℝ := calY X
  obtain ⟨hY_ge_e20, hY_ge16, h2Y2, h20log, _h4loglog, hE_le, h12Y_le, hD_ge_sqrt, _h13Y⟩ :=
    rough_scale_bounds hX_big
  set P₀ : ℕ := Q * primorial4Y X
  have hY4 : 4 ≤ Y := by linarith
  have hP02 : 2 ≤ P₀ := by
    have h2le : 2 ≤ primorial4Y X := Nat.le_of_dvd (primorial4Y_pos X) (two_dvd_primorial4Y hY4)
    calc 2 ≤ primorial4Y X := h2le
      _ = 1 * primorial4Y X := (one_mul _).symm
      _ ≤ Q * primorial4Y X := Nat.mul_le_mul_right _ hQ_pos
  have hP0_pos : 0 < P₀ := by omega
  have hP0_le : (P₀ : ℝ) ≤ Real.exp (9 * Y) := by
    have hmul : (P₀ : ℝ) = (Q : ℝ) * (primorial4Y X : ℝ) := by exact_mod_cast rfl
    rw [hmul]
    calc (Q : ℝ) * (primorial4Y X : ℝ)
        ≤ Real.exp Y * Real.exp (8 * Y) :=
          mul_le_mul (hQ_le.trans h2Y2) (primorial4Y_le_exp hY4) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (9 * Y) := by rw [← Real.exp_add]; congr 1; ring
  have hiff : ∀ n : ℕ, 0 < n → (calRough X n ↔ Nat.Coprime n P₀) :=
    fun n hn => calRough_iff_coprime_mul_primorial4Y hQ_pos hQ_sm hn
  let F : ℕ → ℂ := fun n => roughInd X n * W n
  have hF_per : ∀ n, F (n + P₀) = F n := fun n => by
    dsimp only [F]; rw [roughInd_add_period hP02 hiff n, hW_per n]
  have hF_bdd : ∀ n, ‖F n‖ ≤ 1 := fun n => by
    dsimp only [F]; rw [norm_mul]
    exact (mul_le_mul (norm_roughInd_le_one X n) (hW_bdd n) (norm_nonneg _) zero_le_one).trans
      (by norm_num)
  have hsub_eq : (∑ a ∈ Finset.Icc 1 u, F a * oscWeight t_osc γ a) -
        periodicMean P₀ F * ∑ n ∈ Finset.Icc 1 u, oscWeight t_osc γ n =
      ∑ m ∈ Finset.Icc 1 u, (F m - periodicMean P₀ F) * oscWeight t_osc γ (1 * m) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by rw [one_mul]; ring
  rw [show (∑ a ∈ Finset.Icc 1 u, roughInd X a * W a * oscWeight t_osc γ a) -
        periodicMean P₀ (fun r => roughInd X r * W r) * ∑ n ∈ Finset.Icc 1 u, oscWeight t_osc γ n =
        (∑ a ∈ Finset.Icc 1 u, F a * oscWeight t_osc γ a) -
        periodicMean P₀ F * ∑ n ∈ Finset.Icc 1 u, oscWeight t_osc γ n from rfl, hsub_eq]
  have habel := periodic_zero_mean_osc_abel_le hP0_pos zero_lt_one hF_per hF_bdd t_osc γ (L := u)
  have hu_pos : 0 < u := by
    have hD_pos : (0 : ℝ) < (roughCutoffD X : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hD_ge_sqrt
    have h1 : (roughCutoffD X : ℝ) ≤ (u : ℝ) := by
      have hfl : (roughCutoffD X : ℝ) ≤ (X : ℝ) / (Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4) :=
        Nat.floor_le (by positivity)
      have hden : 4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2) ≤
          Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4 := by
        rw [Real.exp_add]
        have he : (4 : ℝ) ≤ Real.exp (10 * Y) := (by linarith : (4 : ℝ) ≤ 10 * Y + 1).trans (Real.add_one_le_exp _)
        have hl : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 := one_le_pow₀ (by linarith [Real.add_one_le_exp 20000000])
        have h4 : (4 : ℝ) ≤ Real.exp (10 * Y) * (Real.log (X : ℝ)) ^ 4 := by nlinarith
        have hepos : 0 < Real.exp (20 * (Real.log (4 * Y)) ^ 2) := Real.exp_pos _
        calc 4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2)
            ≤ (Real.exp (10 * Y) * (Real.log (X : ℝ)) ^ 4) * Real.exp (20 * (Real.log (4 * Y)) ^ 2) :=
              mul_le_mul_of_nonneg_right h4 hepos.le
          _ = Real.exp (20 * (Real.log (4 * Y)) ^ 2) * Real.exp (10 * Y) * (Real.log (X : ℝ)) ^ 4 := by ring
      exact hfl.trans ((div_le_div_of_nonneg_left hX_pos.le (by positivity) hden).trans hu_lo)
    exact_mod_cast (lt_of_lt_of_le hD_pos h1)
  have hu_posR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have hosc_bd : 2 + |t_osc| * (Real.log (max 1 u : ℝ) + 1) + 2 * Real.pi * |γ| * ((1 : ℕ) : ℝ) * (u : ℝ) ≤
      4 * (Real.log (X : ℝ)) ^ 2 := by
    have hmax : (max 1 u : ℝ) = (u : ℝ) := by exact_mod_cast (max_eq_right hu_pos)
    rw [hmax, Nat.cast_one, mul_one]
    have hlogu : Real.log (u : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hu_posR (by exact_mod_cast hu_hi)
    have hlogX10 : 10 ≤ Real.log (X : ℝ) := by linarith [Real.add_one_le_exp 20000000]
    have hY_le_logX : Y ≤ Real.log (X : ℝ) := by
      dsimp only [Y, calY]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by norm_num : (1 / 1000000 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h2pi : 2 * Real.pi * (|γ| * (u : ℝ)) ≤ 16 * Y := by
      have := mul_le_mul (by linarith : 2 * Real.pi ≤ 2 * 4) hγu (by positivity) (by positivity)
      linarith
    have ht1 : |t_osc| * (Real.log (u : ℝ) + 1) ≤ Real.log (X : ℝ) * (Real.log (X : ℝ) + 1) :=
      mul_le_mul ht_le (by linarith) (by linarith [Real.log_nonneg (by exact_mod_cast hu_pos : (1 : ℝ) ≤ u)])
        hlogX_pos.le
    nlinarith [show 2 * Real.pi * |γ| * (u : ℝ) = 2 * Real.pi * (|γ| * (u : ℝ)) by ring]
  have hfinal : 2 * (P₀ : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) ≤ (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
    have hu_ge_X12 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (u : ℝ) := by
      have hden : 4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        have h4e : 4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2) ≤ Real.exp (12 * Y) := by
          have h4 : (4 : ℝ) ≤ Real.exp (11 * Y) := (by linarith : (4 : ℝ) ≤ 11 * Y + 1).trans (Real.add_one_le_exp _)
          calc 4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2)
              ≤ Real.exp (11 * Y) * Real.exp Y :=
                mul_le_mul h4 (Real.exp_le_exp.mpr h20log) (Real.exp_pos _).le (Real.exp_pos _).le
            _ = Real.exp (12 * Y) := by rw [← Real.exp_add]; congr 1; ring
        have hX14_le : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le
            (by linarith [Real.add_one_le_exp 20000000, Real.add_one_le_exp (Real.exp 20000000)])
            (by norm_num)
        exact h4e.trans (h12Y_le.trans hX14_le)
      have hmul : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      calc (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ) := by
            rw [eq_div_iff (Real.rpow_pos_of_pos hX_pos _).ne', hmul]
        _ ≤ (X : ℝ) / (4 * Real.exp (20 * (Real.log (4 * Y)) ^ 2)) :=
            div_le_div_of_nonneg_left hX_pos.le (by positivity) hden
        _ ≤ (u : ℝ) := hu_lo
    have hlog3 : (Real.log (X : ℝ)) ^ (3 : ℝ) ≤ Real.exp (2 * Y) := by
      have h1 : Real.log (X : ℝ) = Real.exp (Real.log (Real.log (X : ℝ))) := (Real.exp_log hlogX_pos).symm
      rw [Real.rpow_def_of_pos hlogX_pos]
      have h4 := (rough_scale_bounds hX_big).2.2.2.2.1
      have h3 : Real.log (Real.log (X : ℝ)) * 3 ≤ 2 * Y := by linarith
      exact Real.exp_le_exp.mpr h3
    have h8_le : (8 : ℝ) ≤ Real.exp Y := (by linarith : (8 : ℝ) ≤ Y + 1).trans (Real.add_one_le_exp Y)
    have hlog_pow : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (9 / 10 : ℝ) ≤ (Real.log (X : ℝ)) ^ (3 : ℝ) := by
      have h2 : (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ (2 : ℝ) := by simp
      rw [h2, ← Real.rpow_add hlogX_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 20000000])
        (by norm_num : (2 : ℝ) + 9 / 10 ≤ 3)
    rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc 2 * (P₀ : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) * (Real.log (X : ℝ)) ^ (9 / 10 : ℝ)
        = 8 * (P₀ : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (9 / 10 : ℝ)) := by ring
      _ ≤ Real.exp Y * Real.exp (9 * Y) * Real.exp (2 * Y) := by
          gcongr; exact hlog_pow.trans hlog3
      _ = Real.exp (12 * Y) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := h12Y_le
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le
            (by linarith [Real.add_one_le_exp 20000000, Real.add_one_le_exp (Real.exp 20000000)])
            (by norm_num)
      _ ≤ (u : ℝ) := hu_ge_X12
  exact habel.trans ((mul_le_mul_of_nonneg_left hosc_bd (by positivity)).trans hfinal)

/-- Main calibrated periodic rough-difference bound: eliminates `C*` against `calB` at `(W = 1, w = 1, u = X)`. -/
theorem periodic_rough_diff_bound :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
        IsBoundedMult f → f 1 = 1 → calDistRough X f q χ t ≤ 48 * Real.log (calY X) →
        ∀ (Q : ℕ), 0 < Q → (Q : ℝ) ≤ 2 * (calY X) ^ 2 →
          (∀ p ∈ Q.primeFactors, (p : ℝ) ≤ 4 * calY X) →
          ∀ (W : ℕ → ℂ), (∀ n, W (n + Q * primorial4Y X) = W n) → (∀ n, ‖W n‖ ≤ 1) →
          ∀ (u : ℕ) (t_osc γ : ℝ),
            (X : ℝ) / (4 * Real.exp (20 * (Real.log (4 * calY X)) ^ 2)) ≤ (u : ℝ) → u ≤ X →
            |t_osc| ≤ Real.log (X : ℝ) → |γ| * (u : ℝ) ≤ 2 * calY X →
            ‖∑ a ∈ Finset.Icc 1 u,
              (calH X f q χ t a - calB X f q χ t * roughInd X a) * W a * oscWeight t_osc γ a‖ ≤
              10002 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
  obtain ⟨X₁, hX1_16, hCalH⟩ := periodic_calH_approx_Cstar
  obtain ⟨X₂, hX2_16, hRough⟩ := periodic_roughInd_approx
  let X₀ : ℕ := max (max X₁ X₂) (⌈Real.exp (Real.exp 20000000)⌉₊ + 100)
  refine ⟨X₀, by omega, fun X hX f q χ t hf hf1 hDR Q hQ_pos hQ_le hQ_sm W hW_per hW_bdd u t_osc γ hu_lo hu_hi ht_le hγu => ?_⟩
  have hXX1 : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXX2 : X₂ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX_big : Real.exp (Real.exp 20000000) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X by
      have := (le_max_right _ _).trans hX; omega))
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hX1 : 1 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) ((Real.le_log_iff_exp_le hX_pos).mpr hX_big)
  set P₀ : ℕ := Q * primorial4Y X
  set b : ℂ := calB X f q χ t
  set Cstar : ℂ := ∑ d ∈ Finset.Icc 1 (roughCutoffD X), roughConvK X f q χ t d / (d : ℂ)
  set μW : ℂ := periodicMean P₀ (fun r => roughInd X r * W r)
  set Sw : ℂ := ∑ n ∈ Finset.Icc 1 u, oscWeight t_osc γ n
  have hY4 : 4 ≤ calY X := by linarith [(rough_scale_bounds hX_big).2.1]
  have hP02 : 2 ≤ P₀ := by
    have h2le : 2 ≤ primorial4Y X := Nat.le_of_dvd (primorial4Y_pos X) (two_dvd_primorial4Y hY4)
    calc 2 ≤ primorial4Y X := h2le
      _ = 1 * primorial4Y X := (one_mul _).symm
      _ ≤ Q * primorial4Y X := Nat.mul_le_mul_right _ hQ_pos
  have hiff : ∀ n : ℕ, 0 < n → (calRough X n ↔ Nat.Coprime n P₀) :=
    fun n hn => calRough_iff_coprime_mul_primorial4Y hQ_pos hQ_sm hn
  have hb_le1 : ‖b‖ ≤ 1 := norm_calB_le_one hX1 hf χ t
  -- Step 1: Calibrate Cstar against b at W = 1, t_osc = 0, γ = 0, u = X
  have hX_lo : (X : ℝ) / (4 * Real.exp (20 * (Real.log (4 * calY X)) ^ 2)) ≤ (X : ℝ) := by
    refine div_le_self hX_pos.le ?_
    have : (1 : ℝ) ≤ Real.exp (20 * (Real.log (4 * calY X)) ^ 2) :=
      Real.one_le_exp (by positivity)
    linarith
  have hcalH_1 := hCalH X hXX1 f q χ t hf hf1 hDR Q hQ_pos hQ_le hQ_sm (fun _ => 1)
    (fun _ => rfl) (fun _ => by simp) X 0 0 hX_lo le_rfl (by simp; linarith) (by simp; linarith)
  have hrough_1 := hRough X hXX2 Q hQ_pos hQ_le hQ_sm (fun _ => 1)
    (fun _ => rfl) (fun _ => by simp) X 0 0 hX_lo le_rfl (by simp; linarith) (by simp; linarith)
  have hSw1 : (∑ n ∈ Finset.Icc 1 X, oscWeight 0 0 n) = (X : ℂ) := by
    simp [oscWeight_zero_zero, Nat.card_Icc]
  have hH_eq_bR : (∑ a ∈ Finset.Icc 1 X, calH X f q χ t a * 1 * oscWeight 0 0 a) =
      b * (∑ a ∈ Finset.Icc 1 X, roughInd X a * 1 * oscWeight 0 0 a) := by
    have hR : ∑ a ∈ Finset.Icc 1 X, roughInd X a * 1 * oscWeight 0 0 a = ((calS X).card : ℂ) := by
      simp_rw [mul_one, oscWeight_zero_zero, mul_one]
      calc ∑ a ∈ Finset.Icc 1 X, roughInd X a
          = ∑ a ∈ Finset.Icc 1 X, (if calRough X a then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha1 : 0 < a := (Finset.mem_Icc.mp ha).1
            unfold roughInd; simp only [ha1, true_and]
        _ = ((calS X).card : ℂ) := by unfold calS; rw [← Finset.sum_filter]; simp
    have hH : ∑ a ∈ Finset.Icc 1 X, calH X f q χ t a * 1 * oscWeight 0 0 a =
        ∑ a ∈ calS X, f a * star (χ (a : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (a : ℝ)) := by
      simp_rw [mul_one, oscWeight_zero_zero, mul_one]
      calc ∑ a ∈ Finset.Icc 1 X, calH X f q χ t a
          = ∑ a ∈ Finset.Icc 1 X,
              (if calRough X a then f a * star (χ (a : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (a : ℝ)) else 0) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha1 : 0 < a := (Finset.mem_Icc.mp ha).1
            unfold calH roughInd; simp only [ha1, true_and]; split_ifs <;> ring
        _ = _ := by unfold calS; exact (Finset.sum_filter _ _).symm
    rw [hH, hR]
    have hcard_ne : ((calS X).card : ℂ) ≠ 0 := by exact_mod_cast (calS_card_pos hX1).ne'
    dsimp only [b, calB]
    rw [div_mul_cancel₀ _ hcard_ne]
  have hμ1_eq : periodicMean P₀ (fun r => roughInd X r * 1) = (roughDensity P₀ : ℂ) := by
    simp_rw [mul_one]; exact periodicMean_roughInd_eq_density hP02 hiff
  rw [hSw1, hμ1_eq] at hcalH_1 hrough_1
  have hcalib_X : ‖((roughDensity P₀ : ℂ) * (Cstar - b)) * (X : ℂ)‖ ≤
      5001 * Real.exp 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
    have hident : ((roughDensity P₀ : ℂ) * (Cstar - b)) * (X : ℂ) =
        b * ((∑ a ∈ Finset.Icc 1 X, roughInd X a * 1 * oscWeight 0 0 a) - (roughDensity P₀ : ℂ) * (X : ℂ)) -
        ((∑ a ∈ Finset.Icc 1 X, calH X f q χ t a * 1 * oscWeight 0 0 a) - (roughDensity P₀ : ℂ) * Cstar * (X : ℂ)) := by
      rw [hH_eq_bR]; ring
    rw [hident]
    have hexp2_ge1 : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc ‖b * ((∑ a ∈ Finset.Icc 1 X, roughInd X a * 1 * oscWeight 0 0 a) - (roughDensity P₀ : ℂ) * (X : ℂ)) -
            ((∑ a ∈ Finset.Icc 1 X, calH X f q χ t a * 1 * oscWeight 0 0 a) - (roughDensity P₀ : ℂ) * Cstar * (X : ℂ))‖
        ≤ ‖b‖ * ‖(∑ a ∈ Finset.Icc 1 X, roughInd X a * 1 * oscWeight 0 0 a) - (roughDensity P₀ : ℂ) * (X : ℂ)‖ +
            ‖(∑ a ∈ Finset.Icc 1 X, calH X f q χ t a * 1 * oscWeight 0 0 a) - (roughDensity P₀ : ℂ) * Cstar * (X : ℂ)‖ := by
          calc _ ≤ ‖b * _‖ + ‖_‖ := norm_sub_le _ _
            _ = _ := by rw [norm_mul]
      _ ≤ 1 * ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ))) +
            5000 * Real.exp 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by gcongr
      _ ≤ Real.exp 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) +
            5000 * Real.exp 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
          have hX_e : (X : ℝ) ≤ Real.exp 2 * (X : ℝ) := by nlinarith
          rw [one_mul]; gcongr
      _ = 5001 * Real.exp 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by ring
  have hcalib : roughDensity P₀ * ‖Cstar - b‖ ≤ 5001 * Real.exp 2 * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (roughDensity_nonneg P₀),
      Complex.norm_natCast] at hcalib_X
    have hmul : (roughDensity P₀ * ‖Cstar - b‖) * (X : ℝ) ≤
        (5001 * Real.exp 2 * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ))) * (X : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hX_pos
  -- Step 2: Combine H-approx, R-approx, and calibration for general (W, t_osc, γ, u)
  have hH_u := hCalH X hXX1 f q χ t hf hf1 hDR Q hQ_pos hQ_le hQ_sm W hW_per hW_bdd u t_osc γ hu_lo hu_hi ht_le hγu
  have hR_u := hRough X hXX2 Q hQ_pos hQ_le hQ_sm W hW_per hW_bdd u t_osc γ hu_lo hu_hi ht_le hγu
  have hμW_le : ‖μW‖ ≤ roughDensity P₀ := norm_periodicMean_roughInd_mul_le hP02 hiff hW_bdd
  have hSw_le : ‖Sw‖ ≤ (u : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc 1 u, oscWeight t_osc γ n‖
        ≤ ∑ n ∈ Finset.Icc 1 u, ‖oscWeight t_osc γ n‖ := norm_sum_le _ _
      _ = (u : ℝ) := by simp [norm_oscWeight, Nat.card_Icc]
  have hident_u :
      ∑ a ∈ Finset.Icc 1 u, (calH X f q χ t a - b * roughInd X a) * W a * oscWeight t_osc γ a =
      ((∑ a ∈ Finset.Icc 1 u, calH X f q χ t a * W a * oscWeight t_osc γ a) - μW * Cstar * Sw) +
        (μW * (Cstar - b) * Sw) -
        b * ((∑ a ∈ Finset.Icc 1 u, roughInd X a * W a * oscWeight t_osc γ a) - μW * Sw) := by
    have h1 : ∑ a ∈ Finset.Icc 1 u, (calH X f q χ t a - b * roughInd X a) * W a * oscWeight t_osc γ a =
        (∑ a ∈ Finset.Icc 1 u, calH X f q χ t a * W a * oscWeight t_osc γ a) -
        b * (∑ a ∈ Finset.Icc 1 u, roughInd X a * W a * oscWeight t_osc γ a) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1]; ring
  rw [hident_u]
  have hmid : ‖μW * (Cstar - b) * Sw‖ ≤ 5001 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
    rw [norm_mul, norm_mul]
    calc ‖μW‖ * ‖Cstar - b‖ * ‖Sw‖
        ≤ (roughDensity P₀ * ‖Cstar - b‖) * (u : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hμW_le (norm_nonneg _)) hSw_le (norm_nonneg _)
            (mul_nonneg (roughDensity_nonneg P₀) (norm_nonneg _))
      _ ≤ (5001 * Real.exp 2 * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ))) * (u : ℝ) :=
          mul_le_mul_of_nonneg_right hcalib (Nat.cast_nonneg u)
      _ = 5001 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by ring
  have hexp2_ge1 : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc ‖((∑ a ∈ Finset.Icc 1 u, calH X f q χ t a * W a * oscWeight t_osc γ a) - μW * Cstar * Sw) +
          μW * (Cstar - b) * Sw -
          b * ((∑ a ∈ Finset.Icc 1 u, roughInd X a * W a * oscWeight t_osc γ a) - μW * Sw)‖
      ≤ ‖(∑ a ∈ Finset.Icc 1 u, calH X f q χ t a * W a * oscWeight t_osc γ a) - μW * Cstar * Sw‖ +
          ‖μW * (Cstar - b) * Sw‖ +
          ‖b‖ * ‖(∑ a ∈ Finset.Icc 1 u, roughInd X a * W a * oscWeight t_osc γ a) - μW * Sw‖ := by
        calc _ ≤ ‖(_ + _)‖ + ‖b * _‖ := norm_sub_le _ _
          _ ≤ (‖_‖ + ‖_‖) + ‖b‖ * ‖_‖ := by rw [norm_mul]; gcongr; exact norm_add_le _ _
    _ ≤ 5000 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) +
          5001 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) +
          1 * ((u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ))) := by gcongr
    _ ≤ 5000 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) +
          5001 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) +
          Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
        have hu_e : (u : ℝ) ≤ Real.exp 2 * (u : ℝ) := by
          have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
          nlinarith
        rw [one_mul]; gcongr
    _ = 10002 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by ring

/-! ### Section 4: Smooth × Rough Major-Arc Assembly (`cal_nonsmall_major_arc_bound`) -/

/-- Exact smooth × rough factorization of a sum over `Finset.Icc 1 M`. -/
private lemma sum_Icc_eq_sum_smooth_rough (B : ℝ) (M : ℕ) (F : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 M, F n =
      ∑ d ∈ (Finset.Icc 1 M).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, (p : ℝ) ≤ B),
        ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, B < (p : ℝ)),
          F (d * a) := by
  let S_sm := (Finset.Icc 1 M).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, (p : ℝ) ≤ B)
  let R_of : ℕ → Finset ℕ := fun d =>
    (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, B < (p : ℝ))
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun n _ => ⟨smoothPart B n, roughPart B n⟩) ?_ ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
    have hd_pos := smoothPart_pos B n
    have ha_pos := roughPart_pos B n
    have hmul := smoothPart_mul_roughPart B hn1
    have hd_leM : smoothPart B n ≤ M := (Nat.le_mul_of_pos_right _ ha_pos).trans (hmul.le.trans hnM)
    have ha_le : roughPart B n ≤ M / smoothPart B n :=
      (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hmul]; exact hnM)
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_leM⟩, smoothPart_primeFactors_le B n⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, roughPart_primeFactors_gt B n⟩⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    have h1 := smoothPart_mul_roughPart B (Finset.mem_Icc.mp hn₁).1
    have h2 := smoothPart_mul_roughPart B (Finset.mem_Icc.mp hn₂).1
    have hd : smoothPart B n₁ = smoothPart B n₂ := congrArg Sigma.fst heq
    have ha : roughPart B n₁ = roughPart B n₂ := by simpa using congrArg Sigma.snd heq
    rw [← h1, ← h2, hd, ha]
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hd, ha⟩
    rcases Finset.mem_filter.mp hd with ⟨hdI, hds⟩
    rcases Finset.mem_filter.mp ha with ⟨haI, har⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, _⟩
    rcases Finset.mem_Icc.mp haI with ⟨ha1, ha_hi⟩
    have hpos : 0 < x.1 * x.2 := Nat.mul_pos hd1 ha1
    have hle : x.1 * x.2 ≤ M := by
      have := (Nat.le_div_iff_mul_le hd1).mp ha_hi
      linarith [mul_comm x.2 x.1]
    have huniq := smoothPart_roughPart_unique B hd1 ha1 hds har
    refine ⟨x.1 * x.2, Finset.mem_Icc.mpr ⟨hpos, hle⟩, ?_⟩
    exact Sigma.ext huniq.1 (by simpa using huniq.2)
  · intro n hn
    dsimp only
    rw [smoothPart_mul_roughPart B (Finset.mem_Icc.mp hn).1]

/-- Pointwise algebraic rewrite of the rough inner sum on a major arc for fixed smooth divisor `d`. -/
private lemma major_arc_inner_d_rew
    {X M q q₀ d : ℕ} {f g : ℕ → ℂ} {χ : DirichletCharacter ℂ q} {t α : ℝ} {a₀ : ℤ}
    (hf : IsBoundedMult f) (hM_leX : M ≤ X) (hq_pos : 0 < q) (hq_le : (q : ℝ) ≤ 2 * calY X)
    (hY_pos : 0 < calY X) (hd_pos : 0 < d)
    (hds : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * calY X)
    (hg_eq : ∀ d' a : ℕ, 0 < d' → a ∈ calS X → d' * a ≤ X →
      (∀ p ∈ d'.primeFactors, (p : ℝ) ≤ 4 * calY X) →
      g (d' * a) = f d' * calB X f q χ t * χ a * Complex.exp (Complex.I * t * Real.log (a : ℝ))) :
    ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * calY X < (p : ℝ)),
      (f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ)) =
    f d * ∑ a ∈ Finset.Icc 1 (M / d),
      (calH X f q χ t a - calB X f q χ t * roughInd X a) *
        (χ (a : ZMod q) * eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ))) *
        oscWeight t ((α - (a₀ : ℝ) / (q₀ : ℝ)) * (d : ℝ)) a := by
  set β : ℝ := α - (a₀ : ℝ) / (q₀ : ℝ)
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haI := Finset.mem_Icc.mp ha
  have ha_pos : 0 < a := haI.1
  split_ifs with har
  · have ha_calS : a ∈ calS X := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha_pos, (haI.2.trans (Nat.div_le_self M d)).trans hM_leX⟩, har⟩
    have hda_leX : d * a ≤ X := by
      have := (Nat.le_div_iff_mul_le hd_pos).mp haI.2
      have hM : d * a ≤ M := by linarith [mul_comm a d]
      exact hM.trans hM_leX
    have hcop_da : Nat.Coprime d a := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd d a).minFac
      have hp := Nat.minFac_prime hne
      have hpd := Nat.minFac_dvd (Nat.gcd d a)
      have h1 := hds p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), hd_pos.ne'⟩)
      have h2 := har p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), ha_pos.ne'⟩)
      linarith
    have hcop_aq : Nat.Coprime a q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd a q).minFac
      have hp := Nat.minFac_prime hne
      have hpd := Nat.minFac_dvd (Nat.gcd a q)
      have h1 := har p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), ha_pos.ne'⟩)
      have h2 : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq_pos (hpd.trans (Nat.gcd_dvd_right _ _))
      linarith
    have hχ_unit : star (χ (a : ZMod q)) * χ (a : ZMod q) = 1 := by
      have : NeZero q := ⟨hq_pos.ne'⟩
      let ua : (ZMod q)ˣ := ZMod.unitOfCoprime a hcop_aq
      have hua : (ua : ZMod q) = (a : ZMod q) := ZMod.coe_unitOfCoprime a hcop_aq
      have hn : ‖χ (a : ZMod q)‖ = 1 := by rw [← hua]; exact norm_dirichletChar_unit_eq_one q χ ua
      rw [mul_comm]
      change χ (a : ZMod q) * (starRingEnd ℂ) (χ (a : ZMod q)) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    have hexp_cancel : Complex.exp (-Complex.I * (t : ℂ) * Real.log (a : ℝ)) *
        Complex.exp (Complex.I * (t : ℂ) * Real.log (a : ℝ)) = 1 := by
      rw [← Complex.exp_add]; have : -Complex.I * (t : ℂ) * Real.log (a : ℝ) +
        Complex.I * (t : ℂ) * Real.log (a : ℝ) = 0 := by ring
      rw [this, Complex.exp_zero]
    have heC_split : eC (α * ((d * a : ℕ) : ℝ)) =
        eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ)) * eC4 (β * (d : ℝ) * (a : ℝ)) := by
      have harg : α * ((d * a : ℕ) : ℝ) =
          ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ)) + (β * (d : ℝ) * (a : ℝ)) := by
        dsimp only [β]; push_cast; ring
      change eC4 (α * ((d * a : ℕ) : ℝ)) = _
      rw [harg, eC4_add]
    have hfda : f (d * a) = f d * f a := hf.2 d a hd_pos ha_pos hcop_da
    have hgda : g (d * a) = f d * calB X f q χ t * χ (a : ZMod q) *
        Complex.exp (Complex.I * (t : ℂ) * Real.log (a : ℝ)) := hg_eq d a hd_pos ha_calS hda_leX hds
    have hR1 : roughInd X a = 1 := roughInd_eq_one ha_pos har
    have hcalH_eq : calH X f q χ t a = f a * star (χ (a : ZMod q)) *
        Complex.exp (-Complex.I * (t : ℂ) * Real.log (a : ℝ)) := by
      unfold calH; rw [hR1, one_mul]
    rw [hfda, hgda, heC_split, hcalH_eq, hR1]
    unfold oscWeight
    have hH_term : f a * star (χ (a : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (a : ℝ)) *
        (χ (a : ZMod q) * eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ))) *
        (Complex.exp (Complex.I * (t : ℂ) * Real.log (a : ℝ)) * eC4 (β * (d : ℝ) * (a : ℝ))) =
        f a * (eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ)) * eC4 (β * (d : ℝ) * (a : ℝ))) := by
      calc _ = f a * (star (χ (a : ZMod q)) * χ (a : ZMod q)) *
            (Complex.exp (-Complex.I * (t : ℂ) * Real.log (a : ℝ)) *
              Complex.exp (Complex.I * (t : ℂ) * Real.log (a : ℝ))) *
            (eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ)) * eC4 (β * (d : ℝ) * (a : ℝ))) := by ring
        _ = _ := by rw [hχ_unit, hexp_cancel, mul_one, mul_one]
    calc (f d * f a - f d * calB X f q χ t * χ (a : ZMod q) * Complex.exp (Complex.I * (t : ℂ) * Real.log (a : ℝ))) *
          (eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ)) * eC4 (β * (d : ℝ) * (a : ℝ)))
        = f d * (f a * (eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ)) * eC4 (β * (d : ℝ) * (a : ℝ))) -
            calB X f q χ t * 1 * (χ (a : ZMod q) * eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ))) *
              (Complex.exp (Complex.I * (t : ℂ) * Real.log (a : ℝ)) * eC4 (β * (d : ℝ) * (a : ℝ)))) := by ring
      _ = f d * ((f a * star (χ (a : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (a : ℝ)) -
            calB X f q χ t * 1) *
            (χ (a : ZMod q) * eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ))) *
            (Complex.exp (Complex.I * (t : ℂ) * Real.log (a : ℝ)) * eC4 (β * (d : ℝ) * (a : ℝ)))) := by
          rw [← hH_term]; ring
  · have hR0 : roughInd X a = 0 := by unfold roughInd calRough; simp only [har, and_false, ↓reduceIte]
    have hH0 : calH X f q χ t a = 0 := by unfold calH; rw [hR0]; ring
    rw [hH0, hR0]; ring

/-- Rankin smooth-tail bound (`d > Z`) for major-arc smooth × rough assembly. -/
private lemma major_arc_smooth_tail_bound
    {X M : ℕ} {f g : ℕ → ℂ} {α : ℝ}
    (hf : IsBoundedMult f) (hg_bdd : ∀ n : ℕ, 1 ≤ n → n ≤ X → ‖g n‖ ≤ 1)
    (hM_leX : M ≤ X) (hlogX_pos : 0 < Real.log (X : ℝ)) (hY4 : 4 ≤ calY X)
    (hlog_pow_mono : (Real.log (X : ℝ)) ^ (-(5 / 1000000 : ℝ)) ≤ (Real.log (M : ℝ)) ^ (-(5 / 1000000 : ℝ))) :
    ‖∑ d ∈ ((Finset.Icc 1 M).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * calY X)).filter
          (fun d : ℕ => Real.exp (20 * (Real.log (4 * calY X)) ^ 2) < (d : ℝ)),
        ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * calY X < (p : ℝ)),
          (f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ))‖ ≤
      (M : ℝ) * (8 * Real.exp 4) * (Real.log (M : ℝ)) ^ (-(5 / 1000000 : ℝ)) := by
  set Y : ℝ := calY X
  set Z : ℝ := Real.exp (20 * (Real.log (4 * Y)) ^ 2)
  have hZ_ge1 : 1 ≤ Z := Real.one_le_exp (by positivity)
  let S_hi : Finset ℕ := ((Finset.Icc 1 M).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * Y)).filter
    (fun d : ℕ => Z < (d : ℝ))
  have hhi_eq : S_hi = (Finset.Icc 1 M).filter (fun d : ℕ => (∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * Y) ∧ Z < (d : ℝ)) := by
    ext d; simp only [S_hi, Finset.mem_filter, and_assoc]
  have hrankin := sum_inv_smooth_tail_le (B := 4 * Y) (Z := Z) (by linarith) hZ_ge1 M
  have hZ_pow : Z ^ (-(1 / (2 * Real.log (4 * Y)))) = (4 * Y) ^ (-10 : ℝ) := by
    have h4Y_pos : 0 < 4 * Y := by linarith
    have hlog_pos : 0 < Real.log (4 * Y) := Real.log_pos (by linarith)
    dsimp only [Z]
    rw [← Real.exp_mul, Real.rpow_def_of_pos h4Y_pos]
    congr 1; field_simp [hlog_pos.ne']; ring
  have h4Y_bd : (4 * Y) ^ (4 : ℝ) * Z ^ (-(1 / (2 * Real.log (4 * Y)))) ≤ (Real.log (X : ℝ)) ^ (-(5 / 1000000 : ℝ)) := by
    rw [hZ_pow, ← Real.rpow_add (by linarith : 0 < 4 * Y)]
    have h1 : (4 * Y) ^ (4 + (-10 : ℝ)) ≤ Y ^ (-5 : ℝ) := by
      have h4Y_ge_Y : Y ≤ 4 * Y := by linarith
      calc (4 * Y) ^ (4 + (-10 : ℝ)) = (4 * Y) ^ (-6 : ℝ) := by norm_num
        _ ≤ Y ^ (-6 : ℝ) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) h4Y_ge_Y (by norm_num))
        _ ≤ Y ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : Y ^ (-5 : ℝ) = (Real.log (X : ℝ)) ^ (-(5 / 1000000 : ℝ)) := by
      dsimp only [Y, calY]; rw [← Real.rpow_mul hlogX_pos.le]; congr 1; norm_num
    exact h1.trans h2.le
  calc ‖∑ d ∈ S_hi, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
          (f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ))‖
      ≤ ∑ d ∈ S_hi, ‖∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
          (f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ S_hi, 2 * ((M : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
        calc ‖∑ a ∈ (Finset.Icc 1 (M / d)).filter _, _‖
            ≤ ∑ a ∈ (Finset.Icc 1 (M / d)).filter _, ‖(f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _a ∈ (Finset.Icc 1 (M / d)).filter _, (2 : ℝ) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
              have hda1 : 1 ≤ d * a := Nat.mul_pos hd1 haI.1
              have hdaM : d * a ≤ M := by
                have := (Nat.le_div_iff_mul_le hd1).mp haI.2; linarith [mul_comm a d]
              rw [norm_mul, show eC (α * ((d * a : ℕ) : ℝ)) = eC4 (α * ((d * a : ℕ) : ℝ)) from rfl,
                norm_eC4, mul_one]
              exact (norm_sub_le _ _).trans (by linarith [hf.1 (d * a) hda1, hg_bdd (d * a) hda1 (hdaM.trans hM_leX)])
          _ ≤ ((M / d : ℕ) : ℝ) * 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
              have hc := Finset.card_filter_le (Finset.Icc 1 (M / d)) (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ))
              rw [Nat.card_Icc] at hc; simp only [Nat.add_sub_cancel] at hc; exact_mod_cast hc
          _ ≤ 2 * ((M : ℝ) / (d : ℝ)) := by linarith [show ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) from Nat.cast_div_le]
    _ = 2 * (M : ℝ) * ∑ d ∈ S_hi, (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * (M : ℝ) * (4 * Real.exp 4 * (4 * Y) ^ (4 : ℝ) * Z ^ (-(1 / (2 * Real.log (4 * Y))))) := by
        rw [hhi_eq]; exact mul_le_mul_of_nonneg_left hrankin (by positivity)
    _ = (M : ℝ) * (8 * Real.exp 4) * ((4 * Y) ^ (4 : ℝ) * Z ^ (-(1 / (2 * Real.log (4 * Y))))) := by ring
    _ ≤ (M : ℝ) * (8 * Real.exp 4) * (Real.log (X : ℝ)) ^ (-(5 / 1000000 : ℝ)) :=
        mul_le_mul_of_nonneg_left h4Y_bd (by positivity)
    _ ≤ (M : ℝ) * (8 * Real.exp 4) * (Real.log (M : ℝ)) ^ (-(5 / 1000000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_pow_mono (by positivity)

/-- Unconditional proof of `CalNonsmallMajorHyp` from `HalaszMeanValueHyp` (zero GRH!). -/
theorem cal_nonsmall_major_arc_bound (hHal : HalaszMeanValueHyp) : CalNonsmallMajorHyp := by
  obtain ⟨X₁, hX1_16, hDR_bd⟩ := nonsmall_calDistRough_t_le hHal
  obtain ⟨X₂, hX2_16, hDiff_bd⟩ := periodic_rough_diff_bound
  let C₀ : ℝ := 10002 * Real.exp 2 + 8 * Real.exp 4
  let c₀ : ℝ := 5 / 1000000
  let X₀ : ℕ := max (max X₁ X₂) (⌈Real.exp (Real.exp 20000000)⌉₊ + 100)
  refine ⟨C₀, c₀, by positivity, by norm_num, X₀, by omega,
    fun X hX f g hf hf1 hnsmall hcal α a₀ q₀ hq0_1 hq0_lt _hcop happrox => ?_⟩
  have hXX1 : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXX2 : X₂ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX_big : Real.exp (Real.exp 20000000) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X by
      have := (le_max_right _ _).trans hX; omega))
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hlogX_ge : Real.exp 20000000 ≤ Real.log (X : ℝ) := (Real.le_log_iff_exp_le hX_pos).mpr hX_big
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  set Y : ℝ := calY X
  set M : ℕ := X / 2
  have hX100 : 100 ≤ X := by have := (le_max_right _ _).trans hX; omega
  have hM_ge_X3 : (X : ℝ) / 3 ≤ (M : ℝ) := by
    have : X ≤ 3 * M := by omega
    have hR : (X : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast this
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_leX : M ≤ X := Nat.div_le_self X 2
  have hlogM_le_logX : Real.log (M : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hM_pos (by exact_mod_cast hM_leX)
  have hlogM_pos : 0 < Real.log (M : ℝ) := by
    have h3 : (3 : ℝ) ≤ (M : ℝ) := by linarith [Real.add_one_le_exp 20000000, Real.add_one_le_exp (Real.exp 20000000)]
    exact lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 3)) (Real.log_le_log (by norm_num) h3)
  have hlog_pow_mono : (Real.log (X : ℝ)) ^ (-c₀) ≤ (Real.log (M : ℝ)) ^ (-c₀) := by
    rw [Real.rpow_neg hlogX_pos.le, Real.rpow_neg hlogM_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlogM_pos _)
      (Real.rpow_le_rpow hlogM_pos.le hlogM_le_logX (by positivity))
  -- Unpack ¬ calSmall branch of calModel X f g
  unfold calModel at hcal
  simp only [hnsmall, ↓reduceIte] at hcal
  obtain ⟨q, χ, s, t, hq_pos, hq_le, hs_le, hmin, ht_le, hmax, hg_eq⟩ := hcal
  have hDR : calDistRough X f q χ t ≤ 48 * Real.log Y :=
    hDR_bd X hXX1 f q χ s t hf hf1 hnsmall hq_pos hq_le hs_le hmin ht_le hmax
  obtain ⟨hY_ge_e20, hY_ge16, _h2Y2, h20log, _h4loglog, _hE_le, h12Y_le, _hD_ge_sqrt, _h13Y⟩ :=
    rough_scale_bounds hX_big
  have hY4 : 4 ≤ Y := by linarith
  -- Factor Icc 1 M into smooth d_s × rough a and split d_s at Z = exp(20 * (log(4Y))^2)
  set Z : ℝ := Real.exp (20 * (Real.log (4 * Y)) ^ 2)
  have hZ_ge1 : 1 ≤ Z := Real.one_le_exp (by positivity)
  have hZ_pos : 0 < Z := by linarith
  let S_sm : Finset ℕ := (Finset.Icc 1 M).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4 * Y)
  let S_lo : Finset ℕ := S_sm.filter (fun d : ℕ => (d : ℝ) ≤ Z)
  let S_hi : Finset ℕ := S_sm.filter (fun d : ℕ => Z < (d : ℝ))
  have hS_split : ∑ d ∈ S_sm, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
        (f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ)) =
      (∑ d ∈ S_lo, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
        (f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ))) +
      (∑ d ∈ S_hi, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
        (f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ))) := by
    rw [← Finset.sum_union]
    · congr 1; ext d; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        by_cases hle : (d : ℝ) ≤ Z
        · exact Or.inl ⟨hd, hle⟩
        · exact Or.inr ⟨hd, lt_of_not_ge hle⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rw [Finset.disjoint_left]; intro d h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  rw [sum_Icc_eq_sum_smooth_rough (4 * Y) M (fun n => (f n - g n) * eC (α * (n : ℝ))), hS_split]
  -- Part A: Tail d > Z via major_arc_smooth_tail_bound
  have htail_Z :
      ‖∑ d ∈ S_hi, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
        (f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ))‖ ≤
      (M : ℝ) * (8 * Real.exp 4) * (Real.log (M : ℝ)) ^ (-c₀) := by
    have hg_bdd : ∀ n : ℕ, 1 ≤ n → n ≤ X → ‖g n‖ ≤ 1 :=
      calModel_norm_le_one (by omega) hf (by unfold calModel; simp only [hnsmall, ↓reduceIte]; exact ⟨q, χ, s, t, hq_pos, hq_le, hs_le, hmin, ht_le, hmax, hg_eq⟩)
    exact major_arc_smooth_tail_bound hf hg_bdd hM_leX hlogX_pos hY4 hlog_pow_mono
  -- Part B: Small d ≤ Z via periodic_rough_diff_bound with Q = q * q₀
  have hmain_Z :
      ‖∑ d ∈ S_lo, ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
        (f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ))‖ ≤
      (M : ℝ) * (10002 * Real.exp 2) * (Real.log (M : ℝ)) ^ (-c₀) := by
    set Q : ℕ := q * q₀
    have hQ_pos : 0 < Q := Nat.mul_pos hq_pos hq0_1
    have hQ_le : (Q : ℝ) ≤ 2 * Y ^ 2 := by
      have hq0_leY : (q₀ : ℝ) ≤ Y := by
        have hY12 : Y ^ (1 / 2 : ℝ) ≤ Y := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y)
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
        linarith
      calc (Q : ℝ) = (q : ℝ) * (q₀ : ℝ) := by exact_mod_cast rfl
        _ ≤ (2 * Y) * Y := mul_le_mul hq_le hq0_leY (Nat.cast_nonneg q₀) (by linarith)
        _ = 2 * Y ^ 2 := by ring
    have hQ_sm : ∀ p ∈ Q.primeFactors, (p : ℝ) ≤ 4 * Y := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      rcases hpr.dvd_mul.mp hdvd with hpq | hpq0
      · exact (Nat.cast_le.mpr (Nat.le_of_dvd hq_pos hpq)).trans (by linarith)
      · have hq0_leY : (q₀ : ℝ) ≤ Y := by
          have hY12 : Y ^ (1 / 2 : ℝ) ≤ Y := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y)
              (by norm_num : (1 / 2 : ℝ) ≤ 1)
          linarith
        exact (Nat.cast_le.mpr (Nat.le_of_dvd hq0_1 hpq0)).trans (by linarith)
    set β : ℝ := α - (a₀ : ℝ) / (q₀ : ℝ)
    have hinner_d : ∀ d ∈ S_lo,
        ‖∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
          (f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ))‖ ≤
        10002 * Real.exp 2 * ((M : ℝ) / (d : ℝ)) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_sm, hd_leZ⟩
      rcases Finset.mem_filter.mp hd_sm with ⟨hdI, hds⟩
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hdI).1
      have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      let Wd : ℕ → ℂ := fun a =>
        χ (a : ZMod q) * eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ))
      have hWd_per : ∀ a, Wd (a + Q * primorial4Y X) = Wd a := fun a => by
        dsimp only [Wd]
        have hq_dvd : q ∣ Q * primorial4Y X := ⟨q₀ * primorial4Y X, by dsimp only [Q]; ring⟩
        have hZ : ((a + Q * primorial4Y X : ℕ) : ZMod q) = (a : ZMod q) := by
          rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd, add_zero]
        have hχ_eq : χ ((a + Q * primorial4Y X : ℕ) : ZMod q) = χ (a : ZMod q) := by rw [hZ]
        have hq0R : (q₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : q₀ ≠ 0)
        have harg : (((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * ((a + Q * primorial4Y X : ℕ) : ℝ) =
            (((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ) +
              ((a₀ * (d : ℤ) * ((q * primorial4Y X : ℕ) : ℤ) : ℤ) : ℝ) := by
          dsimp only [Q]; push_cast; field_simp [hq0R]
        have heC_eq : eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * ((a + Q * primorial4Y X : ℕ) : ℝ)) =
            eC4 ((((a₀ * (d : ℤ) : ℤ) : ℝ) / (q₀ : ℝ)) * (a : ℝ)) := by
          rw [harg, eC4_periodic_int]
        exact congrArg₂ (· * ·) hχ_eq heC_eq
      have hWd_bdd : ∀ a, ‖Wd a‖ ≤ 1 := fun a => by
        dsimp only [Wd]; rw [norm_mul, norm_eC4, mul_one]; exact norm_dirichletChar_le_one χ a
      have hu_lo : (X : ℝ) / (4 * Z) ≤ ((M / d : ℕ) : ℝ) := by
        have hfl : (M : ℝ) / (d : ℝ) - 1 ≤ ((M / d : ℕ) : ℝ) := by
          have h1 : M < (M / d + 1) * d := by
            have := Nat.lt_div_mul_add hd_pos (a := M); linarith
          have h2 : (M : ℝ) < (((M / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h1
          have h3 : (M : ℝ) / (d : ℝ) < ((M / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_posR).mpr h2
          linarith
        have hM_d : (X : ℝ) / (3 * Z) ≤ (M : ℝ) / (d : ℝ) := by
          calc (X : ℝ) / (3 * Z) = ((X : ℝ) / 3) / Z := by ring
            _ ≤ (M : ℝ) / Z := div_le_div_of_nonneg_right hM_ge_X3 hZ_pos.le
            _ ≤ (M : ℝ) / (d : ℝ) := div_le_div_of_nonneg_left hM_pos.le hd_posR hd_leZ
        have hgap : (1 : ℝ) ≤ (X : ℝ) / (12 * Z) := by
          rw [le_div_iff₀ (by positivity)]
          have h12Z : 12 * Z ≤ Real.exp (12 * Y) := by
            have h12 : (12 : ℝ) ≤ Real.exp (11 * Y) := (by linarith : (12 : ℝ) ≤ 11 * Y + 1).trans (Real.add_one_le_exp _)
            calc 12 * Z ≤ Real.exp (11 * Y) * Real.exp Y :=
                  mul_le_mul h12 (Real.exp_le_exp.mpr h20log) (Real.exp_pos _).le (Real.exp_pos _).le
              _ = Real.exp (12 * Y) := by rw [← Real.exp_add]; congr 1; ring
          have hX14_le : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
              (by linarith [Real.add_one_le_exp 20000000, Real.add_one_le_exp (Real.exp 20000000)])
              (by norm_num : (1 / 4 : ℝ) ≤ 1)
          rw [one_mul]
          exact h12Z.trans (h12Y_le.trans hX14_le)
        have hdiff : (X : ℝ) / (3 * Z) - (X : ℝ) / (4 * Z) = (X : ℝ) / (12 * Z) := by ring
        linarith
      have hγu : |β * (d : ℝ)| * ((M / d : ℕ) : ℝ) ≤ 2 * Y := by
        have h1 : |β * (d : ℝ)| * ((M / d : ℕ) : ℝ) ≤ |β| * (M : ℝ) := by
          rw [abs_mul, abs_of_pos hd_posR]
          have hdiv : (d : ℝ) * ((M / d : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.mul_div_le M d
          calc |β| * (d : ℝ) * ((M / d : ℕ) : ℝ) = |β| * ((d : ℝ) * ((M / d : ℕ) : ℝ)) := by ring
            _ ≤ |β| * (M : ℝ) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
        have h2 : |β| * (M : ℝ) ≤ 2 * Y / (q₀ : ℝ) := by
          have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_1
          have := mul_le_mul_of_nonneg_right happrox hM_pos.le
          have heq : 2 * Y / ((q₀ : ℝ) * (M : ℝ)) * (M : ℝ) = 2 * Y / (q₀ : ℝ) := by
            field_simp [hq0_pos.ne', hM_pos.ne']
          linarith
        have h3 : 2 * Y / (q₀ : ℝ) ≤ 2 * Y := div_le_self (by linarith) (by exact_mod_cast hq0_1)
        exact h1.trans (h2.trans h3)
      have hrew_sum :
          ∑ a ∈ (Finset.Icc 1 (M / d)).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, 4 * Y < (p : ℝ)),
            (f (d * a) - g (d * a)) * eC (α * ((d * a : ℕ) : ℝ)) =
          f d * ∑ a ∈ Finset.Icc 1 (M / d),
            (calH X f q χ t a - calB X f q χ t * roughInd X a) * Wd a * oscWeight t (β * (d : ℝ)) a :=
        major_arc_inner_d_rew hf hM_leX hq_pos hq_le (by linarith) hd_pos hds hg_eq
      rw [hrew_sum, norm_mul]
      have hbd := hDiff_bd X hXX2 f q χ t hf hf1 hDR Q hQ_pos hQ_le hQ_sm Wd hWd_per hWd_bdd
        (M / d) t (β * (d : ℝ)) hu_lo ((Nat.div_le_self M d).trans hM_leX) ht_le hγu
      calc ‖f d‖ * ‖∑ a ∈ Finset.Icc 1 (M / d), _‖
          ≤ 1 * (10002 * Real.exp 2 * ((M / d : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ))) :=
            mul_le_mul (hf.1 d hd_pos) hbd (norm_nonneg _) zero_le_one
        _ ≤ 10002 * Real.exp 2 * ((M : ℝ) / (d : ℝ)) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
            rw [one_mul]; gcongr; exact Nat.cast_div_le
    have hharm_lo : ∑ d ∈ S_lo, (1 : ℝ) / (d : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) := by
      have hsub : S_lo ⊆ Finset.Icc 1 ⌊Z⌋₊ := fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨hd_sm, hd_leZ⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd_sm).1).1, Nat.le_floor hd_leZ⟩
      have hfl1 : 1 ≤ ⌊Z⌋₊ := Nat.le_floor hZ_ge1
      have h1 : ∑ d ∈ S_lo, (1 : ℝ) / (d : ℝ) ≤ Real.log Z + 1 := by
        calc ∑ d ∈ S_lo, (1 : ℝ) / (d : ℝ)
            ≤ ∑ d ∈ Finset.Icc 1 ⌊Z⌋₊, (1 : ℝ) / (d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ Real.log (⌊Z⌋₊ : ℝ) + 1 := sum_inv_Icc_le_log_add_one hfl1
          _ ≤ Real.log Z + 1 := by
              have hfl_pos : (0 : ℝ) < (⌊Z⌋₊ : ℝ) := by exact_mod_cast hfl1
              linarith [Real.log_le_log hfl_pos (Nat.floor_le hZ_pos.le)]
      have h2 : Real.log Z + 1 ≤ 2 * Y := by
        dsimp only [Z]; rw [Real.log_exp]; linarith
      have h3 : 2 * Y ≤ (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) := by
        have hY2 : Y ^ (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) := by
          dsimp only [Y, calY]; rw [← Real.rpow_mul hlogX_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 20000000])
            (by norm_num : (1 / 1000000 : ℝ) * 2 ≤ 1 / 10)
        have hsq : Y ^ (2 : ℝ) = Y * Y := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
        rw [hsq] at hY2
        nlinarith
      linarith
    have hpow_drop : (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) ≤
        (Real.log (X : ℝ)) ^ (-c₀) := by
      rw [← Real.rpow_add hlogX_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 20000000])
        (by dsimp only [c₀]; norm_num)
    calc ‖∑ d ∈ S_lo, _‖
        ≤ ∑ d ∈ S_lo, ‖∑ a ∈ (Finset.Icc 1 (M / d)).filter _, _‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ S_lo, 10002 * Real.exp 2 * ((M : ℝ) / (d : ℝ)) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) :=
          Finset.sum_le_sum hinner_d
      _ = (M : ℝ) * (10002 * Real.exp 2) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) *
            ∑ d ∈ S_lo, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (M : ℝ) * (10002 * Real.exp 2) * (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) *
            (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hharm_lo (by positivity)
      _ = (M : ℝ) * (10002 * Real.exp 2) *
            ((Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 10 : ℝ)) := by ring
      _ ≤ (M : ℝ) * (10002 * Real.exp 2) * (Real.log (X : ℝ)) ^ (-c₀) :=
          mul_le_mul_of_nonneg_left hpow_drop (by positivity)
      _ ≤ (M : ℝ) * (10002 * Real.exp 2) * (Real.log (M : ℝ)) ^ (-c₀) :=
          mul_le_mul_of_nonneg_left hlog_pow_mono (by positivity)
  calc ‖(∑ d ∈ S_lo, _) + (∑ d ∈ S_hi, _)‖
      ≤ ‖∑ d ∈ S_lo, _‖ + ‖∑ d ∈ S_hi, _‖ := norm_add_le _ _
    _ ≤ (M : ℝ) * (10002 * Real.exp 2) * (Real.log (M : ℝ)) ^ (-c₀) +
          (M : ℝ) * (8 * Real.exp 4) * (Real.log (M : ℝ)) ^ (-c₀) := add_le_add hmain_Z htail_Z
    _ = (M : ℝ) * C₀ * (Real.log (M : ℝ)) ^ (-c₀) := by dsimp only [C₀]; ring

end

end Conjectures.Goldbach.Ogp07.L4
