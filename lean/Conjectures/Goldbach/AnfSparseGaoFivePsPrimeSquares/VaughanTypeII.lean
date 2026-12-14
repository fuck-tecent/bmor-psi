import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.WeylVaughan
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.Basic
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.VanDerCorput3
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.VaughanTypeI

open Finset Filter
open scoped BigOperators ComplexConjugate

namespace Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares

open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Unified Bilinear Type II Box Bound -/

private lemma bilinear_offdiag_vdc3 {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {X a r h K₁ K₂ L₁ L₂ l₁ l₂ : ℕ} (hX : 1 ≤ X) (hh : 1 ≤ h)
    (hK1 : 1 ≤ K₁) (hK12 : K₁ < K₂) (hK_rat : (K₂ : ℝ) ≤ 8 * (K₁ : ℝ))
    (hL1 : 1 ≤ L₁) (hL12 : L₁ < L₂) (hL_rat : (L₂ : ℝ) ≤ 8 * (L₁ : ℝ))
    (hKL_hi : (K₂ : ℝ) * (L₂ : ℝ) ≤ 2 * (X : ℝ))
    (hl1 : l₁ ∈ Ioc L₁ L₂) (hl2 : l₂ ∈ Ioc L₁ L₂) (hne : l₁ ≠ l₂) (α : ℝ) :
    let cγ : ℝ := γ * (1 - γ) * (2 - γ)
    ‖∑ k ∈ Ioc (max K₁ (max (a / l₁) (a / l₂))) (min K₂ (min (r / l₁) (r / l₂))),
      ePhase ((α * ((l₁ : ℝ) ^ 2 - (l₂ : ℝ) ^ 2)) * (k : ℝ) ^ 2 +
        ((h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)) * (k : ℝ) ^ γ)‖ ≤
    10260 * (6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) * (K₂ : ℝ) ^ ((1 : ℝ) / 2) +
      (γ * cγ) ^ (-(1 / 6 : ℝ)) * (K₂ : ℝ) ^ ((5 : ℝ) / 6) * (2 * (X : ℝ)) ^ ((1 - γ) / 6)) := by
  intro cγ
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX_ge1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hh_ge1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hK1_pos : (0 : ℝ) < K₁ := by exact_mod_cast (show 0 < K₁ by omega)
  have hK2_pos : (0 : ℝ) < K₂ := by exact_mod_cast (show 0 < K₂ by omega)
  have hL1_pos : (0 : ℝ) < L₁ := by exact_mod_cast (show 0 < L₁ by omega)
  have hL2_pos : (0 : ℝ) < L₂ := by exact_mod_cast (show 0 < L₂ by omega)
  have hcγ_pos : 0 < cγ := by
    dsimp only [cγ]
    have h1 : 0 < 1 - γ := by linarith
    have h2 : 0 < 2 - γ := by linarith
    positivity
  have hcγ_le2 : cγ ≤ 2 := by
    dsimp only [cγ]
    have h12 : γ * (1 - γ) ≤ 1 := by nlinarith only [hγ0, hγ1]
    nlinarith only [h12, hγ0, hγ1]
  have hγc_pos : 0 < γ * cγ := mul_pos hγ0 hcγ_pos
  set kLo : ℕ := max K₁ (max (a / l₁) (a / l₂))
  set kHi : ℕ := min K₂ (min (r / l₁) (r / l₂))
  by_cases hkl : kLo < kHi
  · have hkLo1 : 1 ≤ kLo := hK1.trans (le_max_left _ _)
    have hk_rat : (kHi : ℝ) ≤ 8 * (kLo : ℝ) := by
      have h1 : (kHi : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast min_le_left _ _
      have h2 : (K₁ : ℝ) ≤ (kLo : ℝ) := by exact_mod_cast le_max_left _ _
      linarith
    have hdiff_bds : γ * (L₂ : ℝ) ^ (γ - 1) ≤ |(l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ| ∧
        |(l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ| ≤ 8 * γ * (L₂ : ℝ) ^ γ := by
      have hl1_mem := mem_Ioc.mp hl1
      have hl2_mem := mem_Ioc.mp hl2
      have hcase : ∀ p q : ℕ, L₁ < q → q < p → p ≤ L₂ →
          γ * (L₂ : ℝ) ^ (γ - 1) ≤ (p : ℝ) ^ γ - (q : ℝ) ^ γ ∧
          (p : ℝ) ^ γ - (q : ℝ) ^ γ ≤ 8 * γ * (L₂ : ℝ) ^ γ := by
        intro p q hq hqp hp
        obtain ⟨hlo, hhi⟩ := rpow_sub_rpow_bounds hγ0 hγ1.le hL1 hq.le hqp hp
        have hd1 : (1 : ℝ) ≤ ((p - q : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p - q by omega)
        have hd_le : ((p - q : ℕ) : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast (show p - q ≤ L₂ by omega)
        constructor
        · calc γ * (L₂ : ℝ) ^ (γ - 1) = γ * 1 * (L₂ : ℝ) ^ (γ - 1) := by ring
            _ ≤ γ * ((p - q : ℕ) : ℝ) * (L₂ : ℝ) ^ (γ - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 hγ0.le) (by positivity)
            _ ≤ _ := hlo
        · have hL1_pow : (L₁ : ℝ) ^ (γ - 1) ≤ 8 * (L₂ : ℝ) ^ (γ - 1) := by
            have h2 : (L₁ : ℝ) ^ (γ - 1) ≤ ((L₂ : ℝ) / 8) ^ (γ - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
            have h3 : ((L₂ : ℝ) / 8) ^ (γ - 1) = (8 : ℝ) ^ (1 - γ) * (L₂ : ℝ) ^ (γ - 1) := by
              rw [Real.div_rpow hL2_pos.le (by norm_num), div_eq_mul_inv,
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), show -(γ - 1) = 1 - γ by ring]; ring
            have h8 : (8 : ℝ) ^ (1 - γ) ≤ 8 := by
              simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) (by linarith : 1 - γ ≤ 1)
            exact (h2.trans_eq h3).trans (mul_le_mul_of_nonneg_right h8 (by positivity))
          calc (p : ℝ) ^ γ - (q : ℝ) ^ γ ≤ γ * ((p - q : ℕ) : ℝ) * (L₁ : ℝ) ^ (γ - 1) := hhi
            _ ≤ γ * (L₂ : ℝ) * (8 * (L₂ : ℝ) ^ (γ - 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hd_le hγ0.le) hL1_pow (by positivity) (by positivity)
            _ = 8 * γ * ((L₂ : ℝ) ^ (1 : ℝ) * (L₂ : ℝ) ^ (γ - 1)) := by rw [Real.rpow_one]; ring
            _ = 8 * γ * (L₂ : ℝ) ^ γ := by rw [← Real.rpow_add hL2_pos, show (1 : ℝ) + (γ - 1) = γ by ring]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨hlo, hhi⟩ := hcase l₂ l₁ hl1_mem.1 hlt hl2_mem.2
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlt.le) hγ0.le))]
        exact ⟨hlo, hhi⟩
      · obtain ⟨hlo, hhi⟩ := hcase l₁ l₂ hl2_mem.1 hgt hl1_mem.2
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hgt.le) hγ0.le))]
        exact ⟨hlo, hhi⟩
    have hB_ne : (h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ) ≠ 0 := by
      refine mul_ne_zero hh_pos.ne' ?_
      intro hz
      have : |(l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ| = 0 := by rw [hz, abs_zero]
      have hpos : 0 < γ * (L₂ : ℝ) ^ (γ - 1) := by positivity
      linarith [hdiff_bds.1]
    have hvdc := quad_rpow_vdc3_std (A := α * ((l₁ : ℝ) ^ 2 - (l₂ : ℝ) ^ 2))
      (B := (h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)) (K := 8)
      hkLo1 hkl.le hγ0 hγ1 hB_ne (by norm_num) hk_rat
    dsimp only at hvdc
    set lam₃ : ℝ := |(h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)| * γ * (1 - γ) * (2 - γ) * (kHi : ℝ) ^ (γ - 3)
    have hlam_rew : lam₃ = |(h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)| * cγ * (kHi : ℝ) ^ (γ - 3) := by
      dsimp only [lam₃, cγ]; ring
    have hkHi_pos : (0 : ℝ) < kHi := by exact_mod_cast (show 0 < kHi by omega)
    have hlam_pos : 0 < lam₃ := by
      rw [hlam_rew]; have hB_pos : 0 < |(h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)| := abs_pos.mpr hB_ne
      positivity
    have hconst : (20 : ℝ) * (8 : ℝ) ^ 3 + 20 = 10260 := by norm_num
    rw [hconst] at hvdc
    have hlen_le : ((kHi - kLo : ℕ) : ℝ) ≤ (K₂ : ℝ) := by
      have : kHi - kLo ≤ K₂ := (Nat.sub_le kHi kLo).trans (min_le_left _ _)
      exact_mod_cast this
    have hkHi_ge : (K₂ : ℝ) / 8 ≤ (kHi : ℝ) := by
      have : (K₁ : ℝ) ≤ (kHi : ℝ) := by exact_mod_cast (le_max_left K₁ _).trans hkl.le
      linarith
    have hkHi_le : (kHi : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast min_le_left _ _
    have hlam_hi : lam₃ ≤ 16384 * (h : ℝ) * (X : ℝ) * (K₂ : ℝ) ^ (-(3 : ℝ)) := by
      have h1 : |(h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)| ≤ 8 * (h : ℝ) * (L₂ : ℝ) ^ γ := by
        rw [abs_mul, abs_of_pos hh_pos]
        have : 8 * γ * (L₂ : ℝ) ^ γ ≤ 8 * (L₂ : ℝ) ^ γ := by
          have := mul_le_mul_of_nonneg_right hγ1.le (by positivity : 0 ≤ (L₂ : ℝ) ^ γ)
          linarith
        exact (mul_le_mul_of_nonneg_left hdiff_bds.2 hh_pos.le).trans
          (by calc (h : ℝ) * (8 * γ * (L₂ : ℝ) ^ γ) ≤ (h : ℝ) * (8 * (L₂ : ℝ) ^ γ) :=
                    mul_le_mul_of_nonneg_left this hh_pos.le
                _ = _ := by ring)
      have h2 : (kHi : ℝ) ^ (γ - 3) ≤ 512 * (K₂ : ℝ) ^ (γ - 3) := by
        have ha : (kHi : ℝ) ^ (γ - 3) ≤ ((K₂ : ℝ) / 8) ^ (γ - 3) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hkHi_ge (by linarith)
        have hb : ((K₂ : ℝ) / 8) ^ (γ - 3) = (8 : ℝ) ^ (3 - γ) * (K₂ : ℝ) ^ (γ - 3) := by
          rw [Real.div_rpow hK2_pos.le (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), show -(γ - 3) = 3 - γ by ring]; ring
        have hc : (8 : ℝ) ^ (3 - γ) ≤ 512 := by
          calc (8 : ℝ) ^ (3 - γ) ≤ (8 : ℝ) ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 512 := by norm_num
        exact (ha.trans_eq hb).trans (mul_le_mul_of_nonneg_right hc (by positivity))
      have hKL_pow : (L₂ : ℝ) ^ γ * (K₂ : ℝ) ^ (γ - 3) ≤ 2 * (X : ℝ) * (K₂ : ℝ) ^ (-(3 : ℝ)) := by
        have heq : (L₂ : ℝ) ^ γ * (K₂ : ℝ) ^ (γ - 3) = ((K₂ : ℝ) * (L₂ : ℝ)) ^ γ * (K₂ : ℝ) ^ (-(3 : ℝ)) := by
          rw [Real.mul_rpow hK2_pos.le hL2_pos.le,
            show γ - 3 = γ + -(3 : ℝ) by ring, Real.rpow_add hK2_pos]; ring
        rw [heq]
        have hpow1 : ((K₂ : ℝ) * (L₂ : ℝ)) ^ γ ≤ 2 * (X : ℝ) := by
          calc ((K₂ : ℝ) * (L₂ : ℝ)) ^ γ ≤ (2 * (X : ℝ)) ^ γ :=
                Real.rpow_le_rpow (by positivity) hKL_hi hγ0.le
            _ ≤ (2 * (X : ℝ)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) hγ1.le
            _ = 2 * (X : ℝ) := Real.rpow_one _
        exact mul_le_mul_of_nonneg_right hpow1 (by positivity)
      rw [hlam_rew]
      calc _ ≤ (8 * (h : ℝ) * (L₂ : ℝ) ^ γ) * 2 * (512 * (K₂ : ℝ) ^ (γ - 3)) :=
            mul_le_mul (mul_le_mul h1 hcγ_le2 hcγ_pos.le (by positivity)) h2 (by positivity) (by positivity)
        _ = 8192 * (h : ℝ) * ((L₂ : ℝ) ^ γ * (K₂ : ℝ) ^ (γ - 3)) := by ring
        _ ≤ 8192 * (h : ℝ) * (2 * (X : ℝ) * (K₂ : ℝ) ^ (-(3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hKL_pow (by positivity)
        _ = 16384 * (h : ℝ) * (X : ℝ) * (K₂ : ℝ) ^ (-(3 : ℝ)) := by ring
    have hlam_lo : (γ * cγ) * (2 * (X : ℝ)) ^ (γ - 1) * (K₂ : ℝ) ^ (-(2 : ℝ)) ≤ lam₃ := by
      have h1 : γ * (L₂ : ℝ) ^ (γ - 1) ≤ |(h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)| := by
        rw [abs_mul, abs_of_pos hh_pos]
        calc γ * (L₂ : ℝ) ^ (γ - 1) = 1 * (γ * (L₂ : ℝ) ^ (γ - 1)) := (one_mul _).symm
          _ ≤ (h : ℝ) * |(l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ| :=
              mul_le_mul hh_ge1 hdiff_bds.1 (by positivity) hh_pos.le
      have h2 : (K₂ : ℝ) ^ (γ - 3) ≤ (kHi : ℝ) ^ (γ - 3) :=
        Real.rpow_le_rpow_of_nonpos hkHi_pos hkHi_le (by linarith)
      have hKL_lo : (2 * (X : ℝ)) ^ (γ - 1) * (K₂ : ℝ) ^ (-(2 : ℝ)) ≤
          (L₂ : ℝ) ^ (γ - 1) * (K₂ : ℝ) ^ (γ - 3) := by
        have heq : (L₂ : ℝ) ^ (γ - 1) * (K₂ : ℝ) ^ (γ - 3) =
            ((K₂ : ℝ) * (L₂ : ℝ)) ^ (γ - 1) * (K₂ : ℝ) ^ (-(2 : ℝ)) := by
          rw [Real.mul_rpow hK2_pos.le hL2_pos.le,
            show γ - 3 = (γ - 1) + -(2 : ℝ) by ring, Real.rpow_add hK2_pos]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by positivity) hKL_hi (by linarith)) (by positivity)
      rw [hlam_rew]
      calc (γ * cγ) * (2 * (X : ℝ)) ^ (γ - 1) * (K₂ : ℝ) ^ (-(2 : ℝ))
          = (γ * cγ) * ((2 * (X : ℝ)) ^ (γ - 1) * (K₂ : ℝ) ^ (-(2 : ℝ))) := by ring
        _ ≤ (γ * cγ) * ((L₂ : ℝ) ^ (γ - 1) * (K₂ : ℝ) ^ (γ - 3)) :=
            mul_le_mul_of_nonneg_left hKL_lo (by positivity)
        _ = (γ * (L₂ : ℝ) ^ (γ - 1)) * cγ * (K₂ : ℝ) ^ (γ - 3) := by ring
        _ ≤ |(h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)| * cγ * (kHi : ℝ) ^ (γ - 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hcγ_pos.le) h2 (by positivity) (by positivity)
    have htA : ((kHi - kLo : ℕ) : ℝ) * lam₃ ^ ((1 : ℝ) / 6) ≤
        6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) * (K₂ : ℝ) ^ ((1 : ℝ) / 2) := by
      have h16384 : (16384 : ℝ) ^ ((1 : ℝ) / 6) ≤ 6 := by
        have : (16384 : ℝ) ≤ (6 : ℝ) ^ (6 : ℕ) := by norm_num
        calc (16384 : ℝ) ^ ((1 : ℝ) / 6) ≤ ((6 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
              Real.rpow_le_rpow (by norm_num) this (by norm_num)
          _ = 6 := by rw [← Real.rpow_natCast (6 : ℝ) 6, ← Real.rpow_mul (by norm_num)]; norm_num
      have hlam16 : lam₃ ^ ((1 : ℝ) / 6) ≤
          6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) * (K₂ : ℝ) ^ (-(1 / 2 : ℝ)) := by
        calc lam₃ ^ ((1 : ℝ) / 6)
            ≤ (16384 * (h : ℝ) * (X : ℝ) * (K₂ : ℝ) ^ (-(3 : ℝ))) ^ ((1 : ℝ) / 6) :=
              Real.rpow_le_rpow hlam_pos.le hlam_hi (by norm_num)
          _ = (16384 : ℝ) ^ ((1 : ℝ) / 6) * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) *
                ((K₂ : ℝ) ^ (-(3 : ℝ))) ^ ((1 : ℝ) / 6) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) hX_pos.le,
                Real.mul_rpow (by norm_num) hh_pos.le]
          _ = (16384 : ℝ) ^ ((1 : ℝ) / 6) * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) *
                (K₂ : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_mul hK2_pos.le]; norm_num
          _ ≤ 6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) * (K₂ : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h16384 (by positivity)) (by positivity)) (by positivity)
      calc ((kHi - kLo : ℕ) : ℝ) * lam₃ ^ ((1 : ℝ) / 6)
          ≤ (K₂ : ℝ) * (6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) * (K₂ : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hlen_le hlam16 (by positivity) hK2_pos.le
        _ = 6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) *
              ((K₂ : ℝ) ^ (1 : ℝ) * (K₂ : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
        _ = 6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) * (K₂ : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hK2_pos]; norm_num
    have htB : ((kHi - kLo : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ)) ≤
        (γ * cγ) ^ (-(1 / 6 : ℝ)) * (K₂ : ℝ) ^ ((5 : ℝ) / 6) * (2 * (X : ℝ)) ^ ((1 - γ) / 6) := by
      have hlam_n16 : lam₃ ^ (-(1 / 6 : ℝ)) ≤
          (γ * cγ) ^ (-(1 / 6 : ℝ)) * (2 * (X : ℝ)) ^ ((1 - γ) / 6) * (K₂ : ℝ) ^ ((1 : ℝ) / 3) := by
        calc lam₃ ^ (-(1 / 6 : ℝ))
            ≤ ((γ * cγ) * (2 * (X : ℝ)) ^ (γ - 1) * (K₂ : ℝ) ^ (-(2 : ℝ))) ^ (-(1 / 6 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlam_lo (by norm_num)
          _ = (γ * cγ) ^ (-(1 / 6 : ℝ)) * ((2 * (X : ℝ)) ^ (γ - 1)) ^ (-(1 / 6 : ℝ)) *
                ((K₂ : ℝ) ^ (-(2 : ℝ))) ^ (-(1 / 6 : ℝ)) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow hγc_pos.le (by positivity)]
          _ = (γ * cγ) ^ (-(1 / 6 : ℝ)) * (2 * (X : ℝ)) ^ ((1 - γ) / 6) * (K₂ : ℝ) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hK2_pos.le,
                show (γ - 1) * (-(1 / 6 : ℝ)) = (1 - γ) / 6 by ring,
                show (-(2 : ℝ)) * (-(1 / 6 : ℝ)) = (1 : ℝ) / 3 by norm_num]
      calc ((kHi - kLo : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ))
          ≤ (K₂ : ℝ) ^ ((1 : ℝ) / 2) *
              ((γ * cγ) ^ (-(1 / 6 : ℝ)) * (2 * (X : ℝ)) ^ ((1 - γ) / 6) * (K₂ : ℝ) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hlen_le (by norm_num))
              hlam_n16 (by positivity) (by positivity)
        _ = (γ * cγ) ^ (-(1 / 6 : ℝ)) * ((K₂ : ℝ) ^ ((1 : ℝ) / 2) * (K₂ : ℝ) ^ ((1 : ℝ) / 3)) *
              (2 * (X : ℝ)) ^ ((1 - γ) / 6) := by ring
        _ = (γ * cγ) ^ (-(1 / 6 : ℝ)) * (K₂ : ℝ) ^ ((5 : ℝ) / 6) * (2 * (X : ℝ)) ^ ((1 - γ) / 6) := by
            rw [← Real.rpow_add hK2_pos]; norm_num
    exact hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add htA htB) (by norm_num))
  · rw [Ioc_eq_empty_of_le (by omega), sum_empty, norm_zero]
    positivity

/-- Unified bilinear Cauchy-Schwarz + 3rd-derivative van der Corput bound on a dyadic box
`k ∈ Ioc K₁ K₂`, `l ∈ Ioc L₁ L₂` with `a < k * l ≤ r`, where `l` is the smaller (paired) variable
(`X^(1/6)/2 ≤ L₁ < L₂ ≤ 2 X^(1/2)`) and `k` is the larger (differenced) variable. -/
private lemma bilinear_box_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {X a r h K₁ K₂ L₁ L₂ : ℕ} (hX : 1 ≤ X) (hh : 1 ≤ h)
    (hK1 : 1 ≤ K₁) (hK12 : K₁ < K₂) (hK_rat : (K₂ : ℝ) ≤ 8 * (K₁ : ℝ))
    (hL1 : 1 ≤ L₁) (hL12 : L₁ < L₂) (hL_rat : (L₂ : ℝ) ≤ 8 * (L₁ : ℝ))
    (hL_lo : (X : ℝ) ^ ((1 : ℝ) / 6) / 2 ≤ (L₁ : ℝ))
    (hL_hi : (L₂ : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2))
    (hKL_hi : (K₂ : ℝ) * (L₂ : ℝ) ≤ 2 * (X : ℝ))
    (u v : ℕ → ℝ) {A_max B_max : ℝ} (hA_nn : 0 ≤ A_max) (hB_nn : 0 ≤ B_max)
    (hu : ∀ k ∈ Ioc K₁ K₂, |u k| ≤ A_max) (hv : ∀ l ∈ Ioc L₁ L₂, |v l| ≤ B_max) (α : ℝ) :
    let cγ : ℝ := γ * (1 - γ) * (2 - γ)
    ‖∑ k ∈ Ioc K₁ K₂, (u k : ℂ) *
      ∑ l ∈ (Ioc L₁ L₂).filter (fun l => a < k * l ∧ k * l ≤ r),
        (v l : ℂ) * ePhase (α * ((k * l : ℕ) : ℝ) ^ 2 + (h : ℝ) * ((k * l : ℕ) : ℝ) ^ γ)‖ ≤
      1000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ))) * A_max * B_max *
        ((X : ℝ) ^ ((11 : ℝ) / 12) +
         (h : ℝ) ^ ((1 : ℝ) / 12) * (X : ℝ) ^ ((23 : ℝ) / 24) +
         (X : ℝ) ^ ((11 : ℝ) / 12 + (1 - γ) / 12 + (1 : ℝ) / 24)) := by
  intro cγ
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX_ge1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hh_ge1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hK1_pos : (0 : ℝ) < K₁ := by exact_mod_cast (show 0 < K₁ by omega)
  have hK2_pos : (0 : ℝ) < K₂ := by exact_mod_cast (show 0 < K₂ by omega)
  have hL1_pos : (0 : ℝ) < L₁ := by exact_mod_cast (show 0 < L₁ by omega)
  have hL2_pos : (0 : ℝ) < L₂ := by exact_mod_cast (show 0 < L₂ by omega)
  have hcγ_pos : 0 < cγ := by
    dsimp only [cγ]; have h1 : 0 < 1 - γ := by linarith
    have h2 : 0 < 2 - γ := by linarith
    positivity
  have hcγ_le2 : cγ ≤ 2 := by
    dsimp only [cγ]
    have h12 : γ * (1 - γ) ≤ 1 := by nlinarith only [hγ0, hγ1]
    nlinarith only [h12, hγ0, hγ1]
  have hγc_pos : 0 < γ * cγ := mul_pos hγ0 hcγ_pos
  -- Step 1: Cauchy-Schwarz in `k ∈ Ioc K₁ K₂`
  let inner : ℕ → ℂ := fun k =>
    ∑ l ∈ (Ioc L₁ L₂).filter (fun l => a < k * l ∧ k * l ≤ r),
      (v l : ℂ) * ePhase (α * ((k * l : ℕ) : ℝ) ^ 2 + (h : ℝ) * ((k * l : ℕ) : ℝ) ^ γ)
  have hCS : ‖∑ k ∈ Ioc K₁ K₂, (u k : ℂ) * inner k‖ ^ 2 ≤
      (∑ k ∈ Ioc K₁ K₂, |u k| ^ 2) * (∑ k ∈ Ioc K₁ K₂, ‖inner k‖ ^ 2) := by
    have htri : ‖∑ k ∈ Ioc K₁ K₂, (u k : ℂ) * inner k‖ ≤
        ∑ k ∈ Ioc K₁ K₂, |u k| * ‖inner k‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖∑ k ∈ Ioc K₁ K₂, (u k : ℂ) * inner k‖ ^ 2
        ≤ (∑ k ∈ Ioc K₁ K₂, |u k| * ‖inner k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ k ∈ Ioc K₁ K₂, |u k| ^ 2) * (∑ k ∈ Ioc K₁ K₂, ‖inner k‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hu_sq : ∑ k ∈ Ioc K₁ K₂, |u k| ^ 2 ≤ (K₂ : ℝ) * A_max ^ 2 := by
    calc ∑ k ∈ Ioc K₁ K₂, |u k| ^ 2
        ≤ ∑ _k ∈ Ioc K₁ K₂, A_max ^ 2 :=
          Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (abs_nonneg _) (hu k hk) 2
      _ = ((K₂ - K₁ : ℕ) : ℝ) * A_max ^ 2 := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (K₂ : ℝ) * A_max ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K₂ K₁) (sq_nonneg _)
  -- Step 2: Expand `∑ k, ‖inner k‖^2` and swap sums
  let J : ℕ → ℕ → Finset ℕ := fun l₁ l₂ =>
    Ioc (max K₁ (max (a / l₁) (a / l₂))) (min K₂ (min (r / l₁) (r / l₂)))
  have hexpand : ∑ k ∈ Ioc K₁ K₂, ‖inner k‖ ^ 2 ≤
      B_max ^ 2 * ∑ l₁ ∈ Ioc L₁ L₂, ∑ l₂ ∈ Ioc L₁ L₂,
        ‖∑ k ∈ J l₁ l₂,
          ePhase ((α * ((l₁ : ℝ) ^ 2 - (l₂ : ℝ) ^ 2)) * (k : ℝ) ^ 2 +
            ((h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)) * (k : ℝ) ^ γ)‖ := by
    have hC : ((∑ k ∈ Ioc K₁ K₂, ‖inner k‖ ^ 2 : ℝ) : ℂ) =
        ∑ l₁ ∈ Ioc L₁ L₂, ∑ l₂ ∈ Ioc L₁ L₂, ((v l₁ * v l₂ : ℝ) : ℂ) *
          ∑ k ∈ J l₁ l₂,
            ePhase ((α * ((l₁ : ℝ) ^ 2 - (l₂ : ℝ) ^ 2)) * (k : ℝ) ^ 2 +
              ((h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)) * (k : ℝ) ^ γ) := by
      have hterm : ∀ k ∈ Ioc K₁ K₂, ((‖inner k‖ ^ 2 : ℝ) : ℂ) =
          ∑ l₁ ∈ Ioc L₁ L₂, ∑ l₂ ∈ Ioc L₁ L₂,
            if (a < k * l₁ ∧ k * l₁ ≤ r) ∧ (a < k * l₂ ∧ k * l₂ ≤ r) then
              ((v l₁ * v l₂ : ℝ) : ℂ) *
                ePhase ((α * ((l₁ : ℝ) ^ 2 - (l₂ : ℝ) ^ 2)) * (k : ℝ) ^ 2 +
                  ((h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)) * (k : ℝ) ^ γ)
            else 0 := by
        intro k _
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        dsimp only [inner]
        rw [map_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun l₁ _ => ?_
        by_cases h1 : a < k * l₁ ∧ k * l₁ ≤ r
        · rw [if_pos h1, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun l₂ _ => ?_
          by_cases h2 : a < k * l₂ ∧ k * l₂ ≤ r
          · rw [if_pos h2, if_pos ⟨h1, h2⟩]
            simp only [map_mul, Complex.conj_ofReal, star_ePhase]
            have hph : ePhase (α * ((k * l₁ : ℕ) : ℝ) ^ 2 + (h : ℝ) * ((k * l₁ : ℕ) : ℝ) ^ γ) *
                ePhase (-(α * ((k * l₂ : ℕ) : ℝ) ^ 2 + (h : ℝ) * ((k * l₂ : ℕ) : ℝ) ^ γ)) =
                ePhase ((α * ((l₁ : ℝ) ^ 2 - (l₂ : ℝ) ^ 2)) * (k : ℝ) ^ 2 +
                  ((h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)) * (k : ℝ) ^ γ) := by
              rw [← ePhase_add]; congr 1
              rw [Nat.cast_mul, Nat.cast_mul,
                Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg l₁),
                Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg l₂)]
              ring
            rw [← hph, Complex.ofReal_mul]
            ring
          · rw [if_neg h2, if_neg (fun h => h2 h.2)]
        · rw [if_neg h1]
          symm
          exact Finset.sum_eq_zero fun l₂ _ => if_neg (fun h => h1 h.1)
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₁ hl1 => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₂ hl2 => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      have hl1_pos : 0 < l₁ := by have := (mem_Ioc.mp hl1).1; omega
      have hl2_pos : 0 < l₂ := by have := (mem_Ioc.mp hl2).1; omega
      ext k
      simp only [J, mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, ⟨h1a, h1r⟩, ⟨h2a, h2r⟩⟩
        exact ⟨⟨hk1, (Nat.div_lt_iff_lt_mul hl1_pos).mpr h1a, (Nat.div_lt_iff_lt_mul hl2_pos).mpr h2a⟩,
          hk2, (Nat.le_div_iff_mul_le hl1_pos).mpr h1r, (Nat.le_div_iff_mul_le hl2_pos).mpr h2r⟩
      · rintro ⟨⟨hk1, h1a, h2a⟩, hk2, h1r, h2r⟩
        exact ⟨⟨hk1, hk2⟩, ⟨(Nat.div_lt_iff_lt_mul hl1_pos).mp h1a, (Nat.le_div_iff_mul_le hl1_pos).mp h1r⟩,
          ⟨(Nat.div_lt_iff_lt_mul hl2_pos).mp h2a, (Nat.le_div_iff_mul_le hl2_pos).mp h2r⟩⟩
    have hnn : 0 ≤ ∑ k ∈ Ioc K₁ K₂, ‖inner k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm := congrArg norm hC
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm
    rw [hnorm]
    calc _ ≤ ∑ l₁ ∈ Ioc L₁ L₂, ∑ l₂ ∈ Ioc L₁ L₂,
            ‖((v l₁ * v l₂ : ℝ) : ℂ) * ∑ k ∈ J l₁ l₂, _‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ l₁ ∈ Ioc L₁ L₂, ∑ l₂ ∈ Ioc L₁ L₂,
            B_max ^ 2 * ‖∑ k ∈ J l₁ l₂, _‖ := by
          refine Finset.sum_le_sum fun l₁ hl1 => Finset.sum_le_sum fun l₂ hl2 => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul (hv l₁ hl1) (hv l₂ hl2) (abs_nonneg _) hB_nn).trans_eq (sq B_max).symm)
            (norm_nonneg _)
      _ = _ := by simp_rw [← Finset.mul_sum]
  -- Step 3: Bound each `(l₁, l₂)` inner `k`-sum (diagonal vs off-diagonal)
  have hoff_diag : ∀ l₁ ∈ Ioc L₁ L₂, ∀ l₂ ∈ Ioc L₁ L₂, l₁ ≠ l₂ →
      ‖∑ k ∈ J l₁ l₂,
        ePhase ((α * ((l₁ : ℝ) ^ 2 - (l₂ : ℝ) ^ 2)) * (k : ℝ) ^ 2 +
          ((h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)) * (k : ℝ) ^ γ)‖ ≤
      10260 * (6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) * (K₂ : ℝ) ^ ((1 : ℝ) / 2) +
        (γ * cγ) ^ (-(1 / 6 : ℝ)) * (K₂ : ℝ) ^ ((5 : ℝ) / 6) * (2 * (X : ℝ)) ^ ((1 - γ) / 6)) :=
    fun l₁ hl1 l₂ hl2 hne =>
      bilinear_offdiag_vdc3 hγ0 hγ1 hX hh hK1 hK12 hK_rat hL1 hL12 hL_rat hKL_hi hl1 hl2 hne α
  -- Step 4: Sum diagonal + off-diagonal over `(l₁, l₂)`
  have hdiag : ∀ l ∈ Ioc L₁ L₂,
      ‖∑ k ∈ J l l,
        ePhase ((α * ((l : ℝ) ^ 2 - (l : ℝ) ^ 2)) * (k : ℝ) ^ 2 +
          ((h : ℝ) * ((l : ℝ) ^ γ - (l : ℝ) ^ γ)) * (k : ℝ) ^ γ)‖ ≤ (K₂ : ℝ) := by
    intro l _
    calc _ ≤ ∑ _k ∈ J l l, (1 : ℝ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [norm_ePhase])
      _ = ((J l l).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (K₂ : ℝ) := by
          have : (J l l).card ≤ K₂ := by
            rw [Nat.card_Ioc]; exact (Nat.sub_le _ _).trans (min_le_left _ _)
          exact_mod_cast this
  set M_off : ℝ :=
    10260 * (6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) * (K₂ : ℝ) ^ ((1 : ℝ) / 2) +
      (γ * cγ) ^ (-(1 / 6 : ℝ)) * (K₂ : ℝ) ^ ((5 : ℝ) / 6) * (2 * (X : ℝ)) ^ ((1 - γ) / 6))
  have hMoff_nn : 0 ≤ M_off := by dsimp only [M_off]; positivity
  have hdouble_le : ∑ l₁ ∈ Ioc L₁ L₂, ∑ l₂ ∈ Ioc L₁ L₂,
      ‖∑ k ∈ J l₁ l₂,
        ePhase ((α * ((l₁ : ℝ) ^ 2 - (l₂ : ℝ) ^ 2)) * (k : ℝ) ^ 2 +
          ((h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)) * (k : ℝ) ^ γ)‖ ≤
      (L₂ : ℝ) * (K₂ : ℝ) + (L₂ : ℝ) ^ 2 * M_off := by
    have hcardL : ((Ioc L₁ L₂).card : ℝ) ≤ (L₂ : ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le L₂ L₁
    have hsplit : ∀ l₁ ∈ Ioc L₁ L₂,
        (∑ l₂ ∈ Ioc L₁ L₂,
          ‖∑ k ∈ J l₁ l₂,
            ePhase ((α * ((l₁ : ℝ) ^ 2 - (l₂ : ℝ) ^ 2)) * (k : ℝ) ^ 2 +
              ((h : ℝ) * ((l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ)) * (k : ℝ) ^ γ)‖) ≤
        (K₂ : ℝ) + (L₂ : ℝ) * M_off := by
      intro l₁ hl1
      rw [← Finset.add_sum_erase _ _ hl1]
      refine add_le_add (hdiag l₁ hl1) ?_
      calc _ ≤ ∑ _l₂ ∈ (Ioc L₁ L₂).erase l₁, M_off :=
            Finset.sum_le_sum fun l₂ hl2 =>
              hoff_diag l₁ hl1 l₂ (mem_of_mem_erase hl2) (ne_of_mem_erase hl2).symm
        _ = (((Ioc L₁ L₂).erase l₁).card : ℝ) * M_off := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L₂ : ℝ) * M_off :=
            mul_le_mul_of_nonneg_right
              ((Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans hcardL) hMoff_nn
    calc _ ≤ ∑ _l₁ ∈ Ioc L₁ L₂, ((K₂ : ℝ) + (L₂ : ℝ) * M_off) := Finset.sum_le_sum hsplit
      _ = ((Ioc L₁ L₂).card : ℝ) * ((K₂ : ℝ) + (L₂ : ℝ) * M_off) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L₂ : ℝ) * ((K₂ : ℝ) + (L₂ : ℝ) * M_off) :=
          mul_le_mul_of_nonneg_right hcardL (by positivity)
      _ = (L₂ : ℝ) * (K₂ : ℝ) + (L₂ : ℝ) ^ 2 * M_off := by ring
  -- Step 5: Combine with `hu_sq` and reduce to powers of `X`
  have hsq_le : ‖∑ k ∈ Ioc K₁ K₂, (u k : ℂ) * inner k‖ ^ 2 ≤
      A_max ^ 2 * B_max ^ 2 *
        ((K₂ : ℝ) ^ 2 * (L₂ : ℝ) + (K₂ : ℝ) * (L₂ : ℝ) ^ 2 * M_off) := by
    have h1 := hCS.trans (mul_le_mul hu_sq (hexpand.trans (mul_le_mul_of_nonneg_left hdouble_le (sq_nonneg _)))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    exact h1.trans_eq (by ring)
  -- Simplify each of the 3 terms inside the square
  have hT_diag : (K₂ : ℝ) ^ 2 * (L₂ : ℝ) ≤ 8 * (X : ℝ) ^ ((11 : ℝ) / 6) := by
    have hL2_ge : (X : ℝ) ^ ((1 : ℝ) / 6) / 2 ≤ (L₂ : ℝ) :=
      hL_lo.trans (by exact_mod_cast hL12.le)
    have hKL_sq : (K₂ : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hKL_hi 2
      linarith only [hsq, show ((K₂ : ℝ) * (L₂ : ℝ)) ^ 2 = (K₂ : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 by ring,
        show (2 * (X : ℝ)) ^ 2 = 4 * (X : ℝ) ^ 2 by ring]
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 4 * (X : ℝ) ^ 2)
      (by positivity : (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 6) / 2) hL2_ge
    have hle1 : (K₂ : ℝ) ^ 2 * (L₂ : ℝ) ≤ 4 * (X : ℝ) ^ 2 / (L₂ : ℝ) := by
      rw [le_div_iff₀ hL2_pos]
      linarith only [hKL_sq, show (K₂ : ℝ) ^ 2 * (L₂ : ℝ) * (L₂ : ℝ) = (K₂ : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 by ring]
    have heq : 4 * (X : ℝ) ^ 2 / ((X : ℝ) ^ ((1 : ℝ) / 6) / 2) = 8 * (X : ℝ) ^ ((11 : ℝ) / 6) := by
      rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hX_pos.le,
        ← Real.rpow_natCast (X : ℝ) 2]
      calc 4 * (X : ℝ) ^ ((2 : ℕ) : ℝ) * 2 * (X : ℝ) ^ (-(1 / 6 : ℝ))
          = 8 * ((X : ℝ) ^ ((2 : ℕ) : ℝ) * (X : ℝ) ^ (-(1 / 6 : ℝ))) := by ring
        _ = 8 * (X : ℝ) ^ ((11 : ℝ) / 6) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact hle1.trans (hdiv.trans_eq heq)
  have hT_offA : (K₂ : ℝ) * (L₂ : ℝ) ^ 2 *
      (10260 * (6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) * (K₂ : ℝ) ^ ((1 : ℝ) / 2))) ≤
      500000 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((23 : ℝ) / 12) := by
    have hKL32 : ((K₂ : ℝ) * (L₂ : ℝ)) ^ ((3 : ℝ) / 2) ≤ 4 * (X : ℝ) ^ ((3 : ℝ) / 2) := by
      calc ((K₂ : ℝ) * (L₂ : ℝ)) ^ ((3 : ℝ) / 2) ≤ (2 * (X : ℝ)) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hKL_hi (by norm_num)
        _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * (X : ℝ) ^ ((3 : ℝ) / 2) := Real.mul_rpow (by norm_num) hX_pos.le
        _ ≤ 4 * (X : ℝ) ^ ((3 : ℝ) / 2) := by
            have h232 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
              calc (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := by norm_num
            exact mul_le_mul_of_nonneg_right h232 (by positivity)
    have hL12 : (L₂ : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (L₂ : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hL2_pos.le hL_hi (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul hX_pos.le]; norm_num
        _ ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
            have h212 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
              simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
            exact mul_le_mul_of_nonneg_right h212 (by positivity)
    have hrew : (K₂ : ℝ) * (L₂ : ℝ) ^ 2 * (K₂ : ℝ) ^ ((1 : ℝ) / 2) =
        ((K₂ : ℝ) * (L₂ : ℝ)) ^ ((3 : ℝ) / 2) * (L₂ : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.mul_rpow hK2_pos.le hL2_pos.le]
      have hK : (K₂ : ℝ) * (K₂ : ℝ) ^ ((1 : ℝ) / 2) = (K₂ : ℝ) ^ ((3 : ℝ) / 2) := by
        conv_lhs => lhs; rw [← Real.rpow_one (K₂ : ℝ)]
        rw [← Real.rpow_add hK2_pos]; norm_num
      have hL : (L₂ : ℝ) ^ ((3 : ℝ) / 2) * (L₂ : ℝ) ^ ((1 : ℝ) / 2) = (L₂ : ℝ) ^ 2 := by
        rw [← Real.rpow_add hL2_pos, show ((3 : ℝ) / 2) + ((1 : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      calc (K₂ : ℝ) * (L₂ : ℝ) ^ 2 * (K₂ : ℝ) ^ ((1 : ℝ) / 2)
          = ((K₂ : ℝ) * (K₂ : ℝ) ^ ((1 : ℝ) / 2)) * (L₂ : ℝ) ^ 2 := by ring
        _ = (K₂ : ℝ) ^ ((3 : ℝ) / 2) * ((L₂ : ℝ) ^ ((3 : ℝ) / 2) * (L₂ : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [hK, hL]
        _ = _ := by ring
    have hprod : ((K₂ : ℝ) * (L₂ : ℝ)) ^ ((3 : ℝ) / 2) * (L₂ : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 6) ≤
        8 * (X : ℝ) ^ ((23 : ℝ) / 12) := by
      calc _ ≤ (4 * (X : ℝ) ^ ((3 : ℝ) / 2)) * (2 * (X : ℝ) ^ ((1 : ℝ) / 4)) * (X : ℝ) ^ ((1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hKL32 hL12 (by positivity) (by positivity)) (by positivity)
        _ = 8 * ((X : ℝ) ^ ((3 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 6)) := by ring
        _ = 8 * (X : ℝ) ^ ((23 : ℝ) / 12) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
    calc (K₂ : ℝ) * (L₂ : ℝ) ^ 2 *
          (10260 * (6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) * (K₂ : ℝ) ^ ((1 : ℝ) / 2)))
        = 61560 * (h : ℝ) ^ ((1 : ℝ) / 6) *
            (((K₂ : ℝ) * (L₂ : ℝ) ^ 2 * (K₂ : ℝ) ^ ((1 : ℝ) / 2)) * (X : ℝ) ^ ((1 : ℝ) / 6)) := by ring
      _ = 61560 * (h : ℝ) ^ ((1 : ℝ) / 6) *
            (((K₂ : ℝ) * (L₂ : ℝ)) ^ ((3 : ℝ) / 2) * (L₂ : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 6)) := by
          rw [hrew]
      _ ≤ 61560 * (h : ℝ) ^ ((1 : ℝ) / 6) * (8 * (X : ℝ) ^ ((23 : ℝ) / 12)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ 500000 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((23 : ℝ) / 12) := by
          have hpos : 0 ≤ (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((23 : ℝ) / 12) := by positivity
          linarith only [hpos]
  have hT_offB : (K₂ : ℝ) * (L₂ : ℝ) ^ 2 *
      (10260 * ((γ * cγ) ^ (-(1 / 6 : ℝ)) * (K₂ : ℝ) ^ ((5 : ℝ) / 6) * (2 * (X : ℝ)) ^ ((1 - γ) / 6))) ≤
      200000 * (γ * cγ) ^ (-(1 / 6 : ℝ)) * (X : ℝ) ^ ((11 : ℝ) / 6 + (1 - γ) / 6 + (1 : ℝ) / 12) := by
    have hKL116 : ((K₂ : ℝ) * (L₂ : ℝ)) ^ ((11 : ℝ) / 6) ≤ 4 * (X : ℝ) ^ ((11 : ℝ) / 6) := by
      calc ((K₂ : ℝ) * (L₂ : ℝ)) ^ ((11 : ℝ) / 6) ≤ (2 * (X : ℝ)) ^ ((11 : ℝ) / 6) :=
            Real.rpow_le_rpow (by positivity) hKL_hi (by norm_num)
        _ = (2 : ℝ) ^ ((11 : ℝ) / 6) * (X : ℝ) ^ ((11 : ℝ) / 6) := Real.mul_rpow (by norm_num) hX_pos.le
        _ ≤ 4 * (X : ℝ) ^ ((11 : ℝ) / 6) := by
            have h211 : (2 : ℝ) ^ ((11 : ℝ) / 6) ≤ 4 := by
              calc (2 : ℝ) ^ ((11 : ℝ) / 6) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := by norm_num
            exact mul_le_mul_of_nonneg_right h211 (by positivity)
    have hL16 : (L₂ : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 12) := by
      calc (L₂ : ℝ) ^ ((1 : ℝ) / 6) ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 6) :=
            Real.rpow_le_rpow hL2_pos.le hL_hi (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 6) * ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 6) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 12) := by
            rw [← Real.rpow_mul hX_pos.le]; norm_num
        _ ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 12) := by
            have h216 : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 := by
              simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 6 ≤ 1)
            exact mul_le_mul_of_nonneg_right h216 (by positivity)
    have h2X : (2 * (X : ℝ)) ^ ((1 - γ) / 6) ≤ 2 * (X : ℝ) ^ ((1 - γ) / 6) := by
      rw [Real.mul_rpow (by norm_num) hX_pos.le]
      have h2g : (2 : ℝ) ^ ((1 - γ) / 6) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (1 - γ) / 6 ≤ 1)
      exact mul_le_mul_of_nonneg_right h2g (by positivity)
    have hrew : (K₂ : ℝ) * (L₂ : ℝ) ^ 2 * (K₂ : ℝ) ^ ((5 : ℝ) / 6) =
        ((K₂ : ℝ) * (L₂ : ℝ)) ^ ((11 : ℝ) / 6) * (L₂ : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [Real.mul_rpow hK2_pos.le hL2_pos.le]
      have hK : (K₂ : ℝ) * (K₂ : ℝ) ^ ((5 : ℝ) / 6) = (K₂ : ℝ) ^ ((11 : ℝ) / 6) := by
        conv_lhs => lhs; rw [← Real.rpow_one (K₂ : ℝ)]
        rw [← Real.rpow_add hK2_pos]; norm_num
      have hL : (L₂ : ℝ) ^ ((11 : ℝ) / 6) * (L₂ : ℝ) ^ ((1 : ℝ) / 6) = (L₂ : ℝ) ^ 2 := by
        rw [← Real.rpow_add hL2_pos, show ((11 : ℝ) / 6) + ((1 : ℝ) / 6) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      calc (K₂ : ℝ) * (L₂ : ℝ) ^ 2 * (K₂ : ℝ) ^ ((5 : ℝ) / 6)
          = ((K₂ : ℝ) * (K₂ : ℝ) ^ ((5 : ℝ) / 6)) * (L₂ : ℝ) ^ 2 := by ring
        _ = (K₂ : ℝ) ^ ((11 : ℝ) / 6) * ((L₂ : ℝ) ^ ((11 : ℝ) / 6) * (L₂ : ℝ) ^ ((1 : ℝ) / 6)) := by
            rw [hK, hL]
        _ = _ := by ring
    have hprod : ((K₂ : ℝ) * (L₂ : ℝ)) ^ ((11 : ℝ) / 6) * (L₂ : ℝ) ^ ((1 : ℝ) / 6) *
        (2 * (X : ℝ)) ^ ((1 - γ) / 6) ≤
        16 * (X : ℝ) ^ ((11 : ℝ) / 6 + (1 - γ) / 6 + (1 : ℝ) / 12) := by
      calc _ ≤ (4 * (X : ℝ) ^ ((11 : ℝ) / 6)) * (2 * (X : ℝ) ^ ((1 : ℝ) / 12)) *
              (2 * (X : ℝ) ^ ((1 - γ) / 6)) :=
            mul_le_mul (mul_le_mul hKL116 hL16 (by positivity) (by positivity)) h2X
              (by positivity) (by positivity)
        _ = 16 * ((X : ℝ) ^ ((11 : ℝ) / 6) * (X : ℝ) ^ ((1 - γ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 12)) := by ring
        _ = 16 * (X : ℝ) ^ ((11 : ℝ) / 6 + (1 - γ) / 6 + (1 : ℝ) / 12) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    calc (K₂ : ℝ) * (L₂ : ℝ) ^ 2 *
          (10260 * ((γ * cγ) ^ (-(1 / 6 : ℝ)) * (K₂ : ℝ) ^ ((5 : ℝ) / 6) * (2 * (X : ℝ)) ^ ((1 - γ) / 6)))
        = 10260 * (γ * cγ) ^ (-(1 / 6 : ℝ)) *
            (((K₂ : ℝ) * (L₂ : ℝ) ^ 2 * (K₂ : ℝ) ^ ((5 : ℝ) / 6)) * (2 * (X : ℝ)) ^ ((1 - γ) / 6)) := by ring
      _ = 10260 * (γ * cγ) ^ (-(1 / 6 : ℝ)) *
            (((K₂ : ℝ) * (L₂ : ℝ)) ^ ((11 : ℝ) / 6) * (L₂ : ℝ) ^ ((1 : ℝ) / 6) * (2 * (X : ℝ)) ^ ((1 - γ) / 6)) := by
          rw [hrew]
      _ ≤ 10260 * (γ * cγ) ^ (-(1 / 6 : ℝ)) *
            (16 * (X : ℝ) ^ ((11 : ℝ) / 6 + (1 - γ) / 6 + (1 : ℝ) / 12)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ 200000 * (γ * cγ) ^ (-(1 / 6 : ℝ)) * (X : ℝ) ^ ((11 : ℝ) / 6 + (1 - γ) / 6 + (1 : ℝ) / 12) := by
          have hpos : 0 ≤ (γ * cγ) ^ (-(1 / 6 : ℝ)) * (X : ℝ) ^ ((11 : ℝ) / 6 + (1 - γ) / 6 + (1 : ℝ) / 12) := by
            positivity
          linarith only [hpos]
  -- Finish by taking square roots
  have hsum_sq : (K₂ : ℝ) ^ 2 * (L₂ : ℝ) + (K₂ : ℝ) * (L₂ : ℝ) ^ 2 * M_off ≤
      (1000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ)))) ^ 2 *
        ((X : ℝ) ^ ((11 : ℝ) / 12) +
         (h : ℝ) ^ ((1 : ℝ) / 12) * (X : ℝ) ^ ((23 : ℝ) / 24) +
         (X : ℝ) ^ ((11 : ℝ) / 12 + (1 - γ) / 12 + (1 : ℝ) / 24)) ^ 2 := by
    have hsplitM : (K₂ : ℝ) * (L₂ : ℝ) ^ 2 * M_off =
        (K₂ : ℝ) * (L₂ : ℝ) ^ 2 *
          (10260 * (6 * (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) * (K₂ : ℝ) ^ ((1 : ℝ) / 2))) +
        (K₂ : ℝ) * (L₂ : ℝ) ^ 2 *
          (10260 * ((γ * cγ) ^ (-(1 / 6 : ℝ)) * (K₂ : ℝ) ^ ((5 : ℝ) / 6) * (2 * (X : ℝ)) ^ ((1 - γ) / 6))) := by
      dsimp only [M_off]; ring
    set T₁ : ℝ := (X : ℝ) ^ ((11 : ℝ) / 12)
    set T₂ : ℝ := (h : ℝ) ^ ((1 : ℝ) / 12) * (X : ℝ) ^ ((23 : ℝ) / 24)
    set T₃ : ℝ := (X : ℝ) ^ ((11 : ℝ) / 12 + (1 - γ) / 12 + (1 : ℝ) / 24)
    have hT1_sq : T₁ ^ 2 = (X : ℝ) ^ ((11 : ℝ) / 6) := by
      dsimp only [T₁]; rw [← Real.rpow_natCast ((X : ℝ) ^ ((11 : ℝ) / 12)) 2, ← Real.rpow_mul hX_pos.le]; norm_num
    have hT2_sq : T₂ ^ 2 = (h : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((23 : ℝ) / 12) := by
      dsimp only [T₂]; rw [mul_pow, ← Real.rpow_natCast ((h : ℝ) ^ ((1 : ℝ) / 12)) 2,
        ← Real.rpow_mul hh_pos.le, ← Real.rpow_natCast ((X : ℝ) ^ ((23 : ℝ) / 24)) 2,
        ← Real.rpow_mul hX_pos.le]; norm_num
    have hT3_sq : T₃ ^ 2 = (X : ℝ) ^ ((11 : ℝ) / 6 + (1 - γ) / 6 + (1 : ℝ) / 12) := by
      dsimp only [T₃]; rw [← Real.rpow_natCast ((X : ℝ) ^ _) 2, ← Real.rpow_mul hX_pos.le]
      congr 1; push_cast; ring
    have hC_ge1 : (1 : ℝ) ≤ (1 + (γ * cγ) ^ (-(1 / 12 : ℝ))) ^ 2 := by
      have h0 : 0 ≤ (γ * cγ) ^ (-(1 / 12 : ℝ)) := by positivity
      nlinarith only [h0]
    have hC_ge_g : (γ * cγ) ^ (-(1 / 6 : ℝ)) ≤ (1 + (γ * cγ) ^ (-(1 / 12 : ℝ))) ^ 2 := by
      have hsqg : ((γ * cγ) ^ (-(1 / 12 : ℝ))) ^ 2 = (γ * cγ) ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_natCast ((γ * cγ) ^ (-(1 / 12 : ℝ))) 2, ← Real.rpow_mul hγc_pos.le]; norm_num
      have h0 : 0 ≤ (γ * cγ) ^ (-(1 / 12 : ℝ)) := by positivity
      nlinarith only [hsqg, h0]
    have hsum3 : T₁ ^ 2 + T₂ ^ 2 + T₃ ^ 2 ≤ (T₁ + T₂ + T₃) ^ 2 := by
      have h1 : 0 ≤ T₁ := by dsimp only [T₁]; positivity
      have h2 : 0 ≤ T₂ := by dsimp only [T₂]; positivity
      have h3 : 0 ≤ T₃ := by dsimp only [T₃]; positivity
      nlinarith only [h1, h2, h3]
    have hbound1 : (K₂ : ℝ) ^ 2 * (L₂ : ℝ) + (K₂ : ℝ) * (L₂ : ℝ) ^ 2 * M_off ≤
        8 * T₁ ^ 2 + 500000 * T₂ ^ 2 + 200000 * (γ * cγ) ^ (-(1 / 6 : ℝ)) * T₃ ^ 2 := by
      rw [hsplitM, hT1_sq, hT2_sq, hT3_sq]
      linarith only [hT_diag, hT_offA, hT_offB]
    have hbound2 : 8 * T₁ ^ 2 + 500000 * T₂ ^ 2 + 200000 * (γ * cγ) ^ (-(1 / 6 : ℝ)) * T₃ ^ 2 ≤
        1000000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ))) ^ 2 * (T₁ ^ 2 + T₂ ^ 2 + T₃ ^ 2) := by
      have h1 : 8 * T₁ ^ 2 ≤ 1000000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ))) ^ 2 * T₁ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hC_ge1]) (sq_nonneg _)
      have h2 : 500000 * T₂ ^ 2 ≤ 1000000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ))) ^ 2 * T₂ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hC_ge1]) (sq_nonneg _)
      have h3 : 200000 * (γ * cγ) ^ (-(1 / 6 : ℝ)) * T₃ ^ 2 ≤
          1000000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ))) ^ 2 * T₃ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hC_ge_g, hC_ge1]) (sq_nonneg _)
      linarith only [h1, h2, h3]
    have hbound3 : 1000000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ))) ^ 2 * (T₁ ^ 2 + T₂ ^ 2 + T₃ ^ 2) ≤
        (1000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ)))) ^ 2 * (T₁ + T₂ + T₃) ^ 2 := by
      have heq : 1000000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ))) ^ 2 =
          (1000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ)))) ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hsum3 (sq_nonneg _)
    exact (hbound1.trans hbound2).trans hbound3
  have hfinal_sq : ‖∑ k ∈ Ioc K₁ K₂, (u k : ℂ) * inner k‖ ^ 2 ≤
      (1000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ))) * A_max * B_max *
        ((X : ℝ) ^ ((11 : ℝ) / 12) +
         (h : ℝ) ^ ((1 : ℝ) / 12) * (X : ℝ) ^ ((23 : ℝ) / 24) +
         (X : ℝ) ^ ((11 : ℝ) / 12 + (1 - γ) / 12 + (1 : ℝ) / 24))) ^ 2 := by
    have h1 := hsq_le.trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
    exact h1.trans_eq (by ring)
  exact le_of_sq_le_sq hfinal_sq (by positivity)

/-! ## Dyadic Type II Decomposition and Full Vaughan Bound -/

private lemma sum_Ioc_dyadic_split (U R : ℕ) (f : ℕ → ℂ) :
    ∀ k : ℕ, ∑ m ∈ Ioc U (min (U * 2 ^ k) R), f m =
      ∑ j ∈ range k, ∑ m ∈ Ioc (U * 2 ^ j) (min (U * 2 ^ (j + 1)) R), f m := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, range_zero, sum_empty]
    exact Finset.sum_eq_zero fun m hm => by have := mem_Ioc.mp hm; omega
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases hle : R ≤ U * 2 ^ k
    · have h1 : min (U * 2 ^ k) R = R := min_eq_right hle
      have h2 : min (U * 2 ^ (k + 1)) R = R := by
        refine min_eq_right (hle.trans ?_)
        have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
        exact Nat.mul_le_mul_left U this
      rw [h1, h2, Ioc_eq_empty_of_le hle, sum_empty, add_zero]
    · push_neg at hle
      have h1 : min (U * 2 ^ k) R = U * 2 ^ k := min_eq_left hle.le
      have hU_le : U ≤ U * 2 ^ k := Nat.le_mul_of_pos_right U (by positivity)
      have hmid_le : U * 2 ^ k ≤ min (U * 2 ^ (k + 1)) R := by
        refine le_min ?_ hle.le
        exact Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
      rw [h1]
      have hunion : Ioc U (min (U * 2 ^ (k + 1)) R) =
          Ioc U (U * 2 ^ k) ∪ Ioc (U * 2 ^ k) (min (U * 2 ^ (k + 1)) R) := by
        ext m; simp only [mem_Ioc, mem_union]; omega
      have hdisj : Disjoint (Ioc U (U * 2 ^ k)) (Ioc (U * 2 ^ k) (min (U * 2 ^ (k + 1)) R)) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_Ioc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]

private lemma typeII_S3_bound {γ : ℝ} (hγ_lo : (28 : ℝ) / 29 < γ) (hγ_hi : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ^ 30 ≤ X → ∀ r ∈ Ioc (X / 2) X, ∀ α : ℝ,
      let U : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 6)⌋₊
      let H : ℕ := max 2 ⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊
      let F : ℕ → ℕ → ℂ := fun h n => ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ)
      ∑ h ∈ Icc 1 H,
        ‖∑ m ∈ Ioc U (r / U), (vaughanCoeffB U m : ℂ) *
          ∑ k ∈ Ioc (max U ((X / 2) / m)) (r / m),
            (ArithmeticFunction.vonMangoldt k : ℂ) * F h (m * k)‖ ≤
        C * (X : ℝ) ^ ((998 : ℝ) / 1000) := by
  have hγ0 : 0 < γ := by linarith
  let cγ : ℝ := γ * (1 - γ) * (2 - γ)
  have hcγ_pos : 0 < cγ := by
    dsimp only [cγ]; have h1 : 0 < 1 - γ := by linarith
    have h2 : 0 < 2 - γ := by linarith
    positivity
  obtain ⟨C_div, hCdiv_pos, hCdiv⟩ := card_divisors_le_rpow ((1 : ℝ) / 40000) (by norm_num)
  let C_bil : ℝ := 1000 * (1 + (γ * cγ) ^ (-(1 / 12 : ℝ)))
  have hCbil_pos : 0 < C_bil := by dsimp only [C_bil]; positivity
  let C_tot : ℝ := 3 * C_bil * C_div * (40001 : ℝ) * (80002 : ℝ)
  refine ⟨C_tot, by positivity, fun X hX r hr α => ?_⟩
  intro U H F
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX_ge1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hU_le : (U : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) := Nat.floor_le (by positivity)
  have hX16_ge32 : (32 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) := by
    have hge : (2 : ℝ) ^ (30 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hX
    calc (32 : ℝ) = ((2 : ℝ) ^ (30 : ℕ)) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_natCast (2 : ℝ) 30, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
  have hU_ge32 : 32 ≤ U := Nat.le_floor hX16_ge32
  have hU_ge_half : (X : ℝ) ^ ((1 : ℝ) / 6) / 2 ≤ (U : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 6))
    change (X : ℝ) ^ ((1 : ℝ) / 6) < (U : ℝ) + 1 at hlt
    linarith
  have hH_le : (H : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 55) := by
    have hge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 55) := by
      have hge : (2 : ℝ) ^ (30 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hX
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((30 : ℝ) * ((2 : ℝ) / 55)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (30 : ℕ)) ^ ((2 : ℝ) / 55) := by
            rw [← Real.rpow_natCast (2 : ℝ) 30, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (X : ℝ) ^ ((2 : ℝ) / 55) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
    have hfl : 2 ≤ ⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊ := Nat.le_floor hge2
    have hHeq : H = ⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊ := max_eq_right hfl
    rw [hHeq]; exact Nat.floor_le (by positivity)
  let A_b : ℝ := C_div * (X : ℝ) ^ ((1 : ℝ) / 40000)
  let A_lam : ℝ := 40001 * (X : ℝ) ^ ((1 : ℝ) / 40000)
  have hAb_nn : 0 ≤ A_b := by dsimp only [A_b]; positivity
  have hAlam_nn : 0 ≤ A_lam := by dsimp only [A_lam]; positivity
  have hb_bd : ∀ m : ℕ, 1 ≤ m → m ≤ X → |vaughanCoeffB U m| ≤ A_b := by
    intro m hm1 hmX
    calc |vaughanCoeffB U m| ≤ (m.divisors.card : ℝ) := abs_vaughanCoeffB_le U m
      _ ≤ C_div * (m : ℝ) ^ ((1 : ℝ) / 40000) := hCdiv m hm1
      _ ≤ C_div * (X : ℝ) ^ ((1 : ℝ) / 40000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmX) (by norm_num)) hCdiv_pos.le
  have hlam_bd : ∀ k : ℕ, 1 ≤ k → k ≤ X → |ArithmeticFunction.vonMangoldt k| ≤ A_lam := by
    intro k hk1 hkX
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : ArithmeticFunction.vonMangoldt k ≤ Real.log (X : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (show (0 : ℝ) < (k : ℝ) by exact_mod_cast (show 0 < k by omega))
          (show (k : ℝ) ≤ (X : ℝ) by exact_mod_cast hkX))
    have h2 := log_plus_one_le_rpow_eps (ε := (1 : ℝ) / 40000) (by norm_num) (show 1 ≤ X by omega)
    have h3 : (1 : ℝ) / ((1 : ℝ) / 40000) + 1 = 40001 := by norm_num
    rw [h3] at h2
    dsimp only [A_lam]; linarith
  let J : ℕ := Nat.log 2 X + 1
  have hJ_bd : (J : ℝ) ≤ 80002 * (X : ℝ) ^ ((1 : ℝ) / 40000) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num); linarith
    have hnat : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
    have h2 := log_plus_one_le_rpow_eps (ε := (1 : ℝ) / 40000) (by norm_num) (show 1 ≤ X by omega)
    have h3 : (1 : ℝ) / ((1 : ℝ) / 40000) + 1 = 40001 := by norm_num
    rw [h3] at h2
    have hJcast : (J : ℝ) = (Nat.log 2 X : ℝ) + 1 := by dsimp only [J]; push_cast; rfl
    linarith
  -- Bound a single `(h, j)` dyadic block
  have hblock : ∀ h ∈ Icc 1 H, ∀ j ∈ range J,
      ‖∑ m ∈ Ioc (U * 2 ^ j) (min (U * 2 ^ (j + 1)) (r / U)),
          (vaughanCoeffB U m : ℂ) *
          ∑ k ∈ Ioc (max U ((X / 2) / m)) (r / m),
            (ArithmeticFunction.vonMangoldt k : ℂ) * F h (m * k)‖ ≤
      C_bil * A_b * A_lam *
        ((X : ℝ) ^ ((11 : ℝ) / 12) +
         (h : ℝ) ^ ((1 : ℝ) / 12) * (X : ℝ) ^ ((23 : ℝ) / 24) +
         (X : ℝ) ^ ((11 : ℝ) / 12 + (1 - γ) / 12 + (1 : ℝ) / 24)) := by
    intro h hh j _
    have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
    set M₁ : ℕ := U * 2 ^ j
    set M₂ : ℕ := min (U * 2 ^ (j + 1)) (r / U)
    by_cases hM12 : M₁ < M₂
    · set K₁ : ℕ := max U ((X / 2) / M₂)
      set K₂ : ℕ := r / M₁
      by_cases hK12 : K₁ < K₂
      · -- Rewrite inner `k` set as `(Ioc K₁ K₂).filter (fun k => X / 2 < m * k ∧ m * k ≤ r)`
        have hinner_eq : ∀ m ∈ Ioc M₁ M₂,
            Ioc (max U ((X / 2) / m)) (r / m) =
            (Ioc K₁ K₂).filter (fun k => X / 2 < m * k ∧ m * k ≤ r) := by
          intro m hm
          have hm_mem := mem_Ioc.mp hm
          have hm_pos : 0 < m := by
            have hM1_ge : U ≤ M₁ := Nat.le_mul_of_pos_right U (by positivity)
            omega
          ext k
          simp only [mem_Ioc, mem_filter, max_lt_iff]
          constructor
          · rintro ⟨⟨hUk, hdiv⟩, hrm⟩
            have hlt_mk : X / 2 < m * k := by
              rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hm_pos).mp hdiv
            have hle_mk : m * k ≤ r := by
              rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm_pos).mp hrm
            have hM2_div : (X / 2) / M₂ ≤ (X / 2) / m := Nat.div_le_div_left hm_mem.2 hm_pos
            have hM1_div : r / m ≤ r / M₁ :=
              Nat.div_le_div_left hm_mem.1.le (by have := Nat.le_mul_of_pos_right U (show 0 < 2 ^ j by positivity); omega)
            exact ⟨⟨max_lt hUk (lt_of_le_of_lt hM2_div hdiv), hrm.trans hM1_div⟩, hlt_mk, hle_mk⟩
          · rintro ⟨⟨hK1k, _⟩, hlt_mk, hle_mk⟩
            have hUk : U < k := lt_of_le_of_lt (le_max_left _ _) hK1k
            exact ⟨⟨hUk, (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rwa [mul_comm])⟩,
              (Nat.le_div_iff_mul_le hm_pos).mpr (by rwa [mul_comm])⟩
        have hrew_sum :
            ∑ m ∈ Ioc M₁ M₂, (vaughanCoeffB U m : ℂ) *
              ∑ k ∈ Ioc (max U ((X / 2) / m)) (r / m),
                (ArithmeticFunction.vonMangoldt k : ℂ) * F h (m * k) =
            ∑ m ∈ Ioc M₁ M₂, (vaughanCoeffB U m : ℂ) *
              ∑ k ∈ (Ioc K₁ K₂).filter (fun k => X / 2 < m * k ∧ m * k ≤ r),
                (ArithmeticFunction.vonMangoldt k : ℂ) * F h (m * k) :=
          Finset.sum_congr rfl fun m hm => by rw [hinner_eq m hm]
        rw [hrew_sum]
        -- Common box inequalities
        have hM1_geU : U ≤ M₁ := Nat.le_mul_of_pos_right U (by positivity)
        have hM1_1 : 1 ≤ M₁ := by omega
        have hK1_geU : U ≤ K₁ := le_max_left _ _
        have hK1_1 : 1 ≤ K₁ := by omega
        have hM2_le2M1 : M₂ ≤ 2 * M₁ := by
          have : M₂ ≤ U * 2 ^ (j + 1) := min_le_left _ _
          have hpow : U * 2 ^ (j + 1) = 2 * M₁ := by dsimp only [M₁]; rw [pow_succ]; ring
          omega
        have hM_rat : (M₂ : ℝ) ≤ 8 * (M₁ : ℝ) := by exact_mod_cast (show M₂ ≤ 8 * M₁ by omega)
        have hM2_le_rU : M₂ ≤ r / U := min_le_right _ _
        have hM2_le_X32 : M₂ ≤ X / 32 := by
          calc M₂ ≤ r / U := hM2_le_rU
            _ ≤ X / U := Nat.div_le_div_right (mem_Ioc.mp hr).2
            _ ≤ X / 32 := Nat.div_le_div_left hU_ge32 (by norm_num)
        have hM2_le_X : M₂ ≤ X := hM2_le_X32.trans (Nat.div_le_self X 32)
        have hK2_le_X : K₂ ≤ X := (Nat.div_le_self r M₁).trans (mem_Ioc.mp hr).2
        have hK_rat : (K₂ : ℝ) ≤ 8 * (K₁ : ℝ) := by
          set q : ℕ := (X / 2) / M₂
          have hq_ge1 : 1 ≤ q := by
            dsimp only [q]
            rw [Nat.le_div_iff_mul_le (by omega : 0 < M₂)]
            omega
          have ha_lt : X / 2 < (q + 1) * M₂ := by
            have := Nat.lt_div_mul_add (a := X / 2) (by omega : 0 < M₂)
            dsimp only [q]; linarith
          have hr_lt : r < 8 * q * M₁ := by
            have hrX : r ≤ X := (mem_Ioc.mp hr).2
            have hX2 : X ≤ 2 * (X / 2) + 1 := by omega
            have hq2 : q + 1 ≤ 2 * q := by omega
            nlinarith
          have hK2_le : K₂ ≤ 8 * q := by
            dsimp only [K₂]
            have : r / M₁ * M₁ ≤ r := Nat.div_mul_le_self r M₁
            nlinarith [show 0 < M₁ by omega]
          have hq_le_K1 : q ≤ K₁ := le_max_right _ _
          exact_mod_cast (hK2_le.trans (Nat.mul_le_mul_left 8 hq_le_K1))
        have hMK_hi : (M₂ : ℝ) * (K₂ : ℝ) ≤ 2 * (X : ℝ) := by
          have h1 : M₁ * K₂ ≤ r := by rw [mul_comm]; exact Nat.div_mul_le_self r M₁
          have h2 : M₂ * K₂ ≤ 2 * X := by
            have hrX : r ≤ X := (mem_Ioc.mp hr).2
            nlinarith
          exact_mod_cast h2
        have hM1_lo : (X : ℝ) ^ ((1 : ℝ) / 6) / 2 ≤ (M₁ : ℝ) := hU_ge_half.trans (by exact_mod_cast hM1_geU)
        have hK1_lo : (X : ℝ) ^ ((1 : ℝ) / 6) / 2 ≤ (K₁ : ℝ) := hU_ge_half.trans (by exact_mod_cast hK1_geU)
        have hbu : ∀ m ∈ Ioc M₁ M₂, |vaughanCoeffB U m| ≤ A_b := fun m hm =>
          hb_bd m (by have := (mem_Ioc.mp hm).1; omega) ((mem_Ioc.mp hm).2.trans hM2_le_X)
        have hlv : ∀ k ∈ Ioc K₁ K₂, |ArithmeticFunction.vonMangoldt k| ≤ A_lam := fun k hk =>
          hlam_bd k (by have := (mem_Ioc.mp hk).1; omega) ((mem_Ioc.mp hk).2.trans hK2_le_X)
        by_cases hM2_small : (M₂ : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2)
        · -- Swap `m` (small/inner) and `k` (large/outer)
          have hswap :
              (∑ m ∈ Ioc M₁ M₂, (vaughanCoeffB U m : ℂ) *
                ∑ k ∈ (Ioc K₁ K₂).filter (fun k => X / 2 < m * k ∧ m * k ≤ r),
                  (ArithmeticFunction.vonMangoldt k : ℂ) * F h (m * k)) =
              ∑ k ∈ Ioc K₁ K₂, (ArithmeticFunction.vonMangoldt k : ℂ) *
                ∑ m ∈ (Ioc M₁ M₂).filter (fun m => X / 2 < k * m ∧ k * m ≤ r),
                  (vaughanCoeffB U m : ℂ) * F h (k * m) := by
            have h1 : ∀ m ∈ Ioc M₁ M₂,
                (vaughanCoeffB U m : ℂ) *
                  ∑ k ∈ (Ioc K₁ K₂).filter (fun k => X / 2 < m * k ∧ m * k ≤ r),
                    (ArithmeticFunction.vonMangoldt k : ℂ) * F h (m * k) =
                ∑ k ∈ Ioc K₁ K₂,
                  if X / 2 < m * k ∧ m * k ≤ r then
                    (vaughanCoeffB U m : ℂ) * ((ArithmeticFunction.vonMangoldt k : ℂ) * F h (m * k))
                  else 0 := by
              intro m _; rw [Finset.mul_sum, Finset.sum_filter]
            have h2 : ∀ k ∈ Ioc K₁ K₂,
                (ArithmeticFunction.vonMangoldt k : ℂ) *
                  ∑ m ∈ (Ioc M₁ M₂).filter (fun m => X / 2 < k * m ∧ k * m ≤ r),
                    (vaughanCoeffB U m : ℂ) * F h (k * m) =
                ∑ m ∈ Ioc M₁ M₂,
                  if X / 2 < k * m ∧ k * m ≤ r then
                    (ArithmeticFunction.vonMangoldt k : ℂ) * ((vaughanCoeffB U m : ℂ) * F h (k * m))
                  else 0 := by
              intro k _; rw [Finset.mul_sum, Finset.sum_filter]
            rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
            simp only [mul_comm m k]; split_ifs <;> ring
          rw [hswap]
          have hbox := bilinear_box_bound (a := X / 2) (r := r) hγ0 hγ_hi (show 1 ≤ X by omega) hh1
            hK1_1 hK12 hK_rat hM1_1 hM12 hM_rat hM1_lo hM2_small
            (by linarith only [hMK_hi, show (K₂ : ℝ) * (M₂ : ℝ) = (M₂ : ℝ) * (K₂ : ℝ) by ring])
            ArithmeticFunction.vonMangoldt (vaughanCoeffB U) hAlam_nn hAb_nn hlv hbu α
          exact hbox.trans_eq (by dsimp only [C_bil, cγ]; ring)
        · -- `M₂ > 2 * X^(1/2)`, so `K₂ ≤ X^(1/2) ≤ 2 * X^(1/2)`! Keep `m` outer, `k` inner!
          push_neg at hM2_small
          have hK2_small : (K₂ : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
            have hM2_pos : (0 : ℝ) < M₂ := by exact_mod_cast (show 0 < M₂ by omega)
            have hmul : (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) * (K₂ : ℝ) ≤ 2 * (X : ℝ) :=
              (mul_le_mul_of_nonneg_right hM2_small.le (Nat.cast_nonneg K₂)).trans hMK_hi
            have hX_eq : (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hX_pos]; norm_num
            have hK2_le_sqrt : (K₂ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
              apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * (X : ℝ) ^ ((1 : ℝ) / 2) by positivity)
              calc (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) * (K₂ : ℝ) ≤ 2 * (X : ℝ) := hmul
                _ = (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
                    conv_lhs => rw [hX_eq]
                    ring
            linarith [Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 2)]
          have hbox := bilinear_box_bound (a := X / 2) (r := r) hγ0 hγ_hi (show 1 ≤ X by omega) hh1
            hM1_1 hM12 hM_rat hK1_1 hK12 hK_rat hK1_lo hK2_small hMK_hi
            (vaughanCoeffB U) ArithmeticFunction.vonMangoldt hAb_nn hAlam_nn hbu hlv α
          exact hbox
      · have hemp : ∀ m ∈ Ioc M₁ M₂, Ioc (max U ((X / 2) / m)) (r / m) = ∅ := by
          intro m hm
          have hm_mem := mem_Ioc.mp hm
          have hm_pos : 0 < m := by have := Nat.le_mul_of_pos_right U (show 0 < 2 ^ j by positivity); omega
          have hM1_pos : 0 < M₁ := by have := Nat.le_mul_of_pos_right U (show 0 < 2 ^ j by positivity); omega
          have h1 : (X / 2) / M₂ ≤ (X / 2) / m := Nat.div_le_div_left hm_mem.2 hm_pos
          have h2 : r / m ≤ r / M₁ := Nat.div_le_div_left hm_mem.1.le hM1_pos
          exact Ioc_eq_empty_of_le (by dsimp only [K₁, K₂] at hK12; omega)
        have hzero : ∑ m ∈ Ioc M₁ M₂, (vaughanCoeffB U m : ℂ) *
            ∑ k ∈ Ioc (max U ((X / 2) / m)) (r / m),
              (ArithmeticFunction.vonMangoldt k : ℂ) * F h (m * k) = 0 :=
          Finset.sum_eq_zero fun m hm => by rw [hemp m hm, sum_empty, mul_zero]
        rw [hzero, norm_zero]; positivity
    · rw [Ioc_eq_empty_of_le (by omega), sum_empty, norm_zero]; positivity
  -- Sum over `j ∈ range J` and `h ∈ Icc 1 H`
  have hcover : min (U * 2 ^ J) (r / U) = r / U := by
    refine min_eq_right ?_
    have hlt : X < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) X
    calc r / U ≤ X := (Nat.div_le_self r U).trans (mem_Ioc.mp hr).2
      _ ≤ 2 ^ J := hlt.le
      _ ≤ U * 2 ^ J := Nat.le_mul_of_pos_left (2 ^ J) (by omega)
  have hper_h : ∀ h ∈ Icc 1 H,
      ‖∑ m ∈ Ioc U (r / U), (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Ioc (max U ((X / 2) / m)) (r / m),
          (ArithmeticFunction.vonMangoldt k : ℂ) * F h (m * k)‖ ≤
      (J : ℝ) * (C_bil * A_b * A_lam *
        ((X : ℝ) ^ ((11 : ℝ) / 12) +
         (h : ℝ) ^ ((1 : ℝ) / 12) * (X : ℝ) ^ ((23 : ℝ) / 24) +
         (X : ℝ) ^ ((11 : ℝ) / 12 + (1 - γ) / 12 + (1 : ℝ) / 24))) := by
    intro h hh
    rw [← hcover, sum_Ioc_dyadic_split]
    calc _ ≤ ∑ j ∈ range J, ‖∑ m ∈ Ioc (U * 2 ^ j) (min (U * 2 ^ (j + 1)) (r / U)), _‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ range J, (C_bil * A_b * A_lam * _) := Finset.sum_le_sum fun j hj => hblock h hh j hj
      _ = (J : ℝ) * (C_bil * A_b * A_lam * _) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
  -- Bound the `h`-sums and exponents
  have hh_1 : ∑ _h ∈ Icc 1 H, (1 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 55) := by
    rw [Finset.sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul, mul_one]
    exact hH_le
  have hh_112 : ∑ h ∈ Icc 1 H, (h : ℝ) ^ ((1 : ℝ) / 12) ≤ (X : ℝ) ^ ((13 : ℝ) / 330) := by
    calc ∑ h ∈ Icc 1 H, (h : ℝ) ^ ((1 : ℝ) / 12)
        ≤ ∑ _h ∈ Icc 1 H, (H : ℝ) ^ ((1 : ℝ) / 12) :=
          Finset.sum_le_sum fun h hh =>
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (mem_Icc.mp hh).2) (by norm_num)
      _ = (H : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 12) := by
          rw [Finset.sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul]
      _ ≤ (X : ℝ) ^ ((2 : ℝ) / 55) * ((X : ℝ) ^ ((2 : ℝ) / 55)) ^ ((1 : ℝ) / 12) :=
          mul_le_mul hH_le (Real.rpow_le_rpow (Nat.cast_nonneg _) hH_le (by norm_num))
            (by positivity) (by positivity)
      _ = (X : ℝ) ^ ((13 : ℝ) / 330) := by
          rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]; norm_num
  have hpref : (J : ℝ) * (C_bil * A_b * A_lam) ≤
      (C_bil * C_div * 40001 * 80002) * (X : ℝ) ^ ((3 : ℝ) / 40000) := by
    have hprod : (80002 * (X : ℝ) ^ ((1 : ℝ) / 40000)) *
        (C_bil * (C_div * (X : ℝ) ^ ((1 : ℝ) / 40000)) * (40001 * (X : ℝ) ^ ((1 : ℝ) / 40000))) =
        (C_bil * C_div * 40001 * 80002) * (X : ℝ) ^ ((3 : ℝ) / 40000) := by
      have hX3 : (X : ℝ) ^ ((1 : ℝ) / 40000) * (X : ℝ) ^ ((1 : ℝ) / 40000) * (X : ℝ) ^ ((1 : ℝ) / 40000) =
          (X : ℝ) ^ ((3 : ℝ) / 40000) := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
      calc _ = (C_bil * C_div * 40001 * 80002) *
            ((X : ℝ) ^ ((1 : ℝ) / 40000) * (X : ℝ) ^ ((1 : ℝ) / 40000) * (X : ℝ) ^ ((1 : ℝ) / 40000)) := by
            ring
        _ = _ := by rw [hX3]
    exact (mul_le_mul_of_nonneg_right hJ_bd (by positivity)).trans_eq hprod
  have he1 : (X : ℝ) ^ ((3 : ℝ) / 40000) * ((X : ℝ) ^ ((2 : ℝ) / 55) * (X : ℝ) ^ ((11 : ℝ) / 12)) ≤
      (X : ℝ) ^ ((998 : ℝ) / 1000) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have he2 : (X : ℝ) ^ ((3 : ℝ) / 40000) * ((X : ℝ) ^ ((13 : ℝ) / 330) * (X : ℝ) ^ ((23 : ℝ) / 24)) ≤
      (X : ℝ) ^ ((998 : ℝ) / 1000) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have he3 : (X : ℝ) ^ ((3 : ℝ) / 40000) *
      ((X : ℝ) ^ ((2 : ℝ) / 55) * (X : ℝ) ^ ((11 : ℝ) / 12 + (1 - γ) / 12 + (1 : ℝ) / 24)) ≤
      (X : ℝ) ^ ((998 : ℝ) / 1000) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  calc ∑ h ∈ Icc 1 H, ‖∑ m ∈ Ioc U (r / U), _‖
      ≤ ∑ h ∈ Icc 1 H, (J : ℝ) * (C_bil * A_b * A_lam *
          ((X : ℝ) ^ ((11 : ℝ) / 12) +
           (h : ℝ) ^ ((1 : ℝ) / 12) * (X : ℝ) ^ ((23 : ℝ) / 24) +
           (X : ℝ) ^ ((11 : ℝ) / 12 + (1 - γ) / 12 + (1 : ℝ) / 24))) :=
        Finset.sum_le_sum hper_h
    _ = ((J : ℝ) * (C_bil * A_b * A_lam)) *
          ((∑ _h ∈ Icc 1 H, (1 : ℝ)) * (X : ℝ) ^ ((11 : ℝ) / 12) +
           (∑ h ∈ Icc 1 H, (h : ℝ) ^ ((1 : ℝ) / 12)) * (X : ℝ) ^ ((23 : ℝ) / 24) +
           (∑ _h ∈ Icc 1 H, (1 : ℝ)) * (X : ℝ) ^ ((11 : ℝ) / 12 + (1 - γ) / 12 + (1 : ℝ) / 24)) := by
        simp_rw [← mul_assoc ((J : ℝ)), ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((C_bil * C_div * 40001 * 80002) * (X : ℝ) ^ ((3 : ℝ) / 40000)) *
          ((X : ℝ) ^ ((2 : ℝ) / 55) * (X : ℝ) ^ ((11 : ℝ) / 12) +
           (X : ℝ) ^ ((13 : ℝ) / 330) * (X : ℝ) ^ ((23 : ℝ) / 24) +
           (X : ℝ) ^ ((2 : ℝ) / 55) * (X : ℝ) ^ ((11 : ℝ) / 12 + (1 - γ) / 12 + (1 : ℝ) / 24)) := by
        apply mul_le_mul hpref _ (by positivity) (by positivity)
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_right hh_1 (by positivity)
        · exact mul_le_mul_of_nonneg_right hh_112 (by positivity)
        · exact mul_le_mul_of_nonneg_right hh_1 (by positivity)
    _ = (C_bil * C_div * 40001 * 80002) *
          ((X : ℝ) ^ ((3 : ℝ) / 40000) * ((X : ℝ) ^ ((2 : ℝ) / 55) * (X : ℝ) ^ ((11 : ℝ) / 12)) +
           (X : ℝ) ^ ((3 : ℝ) / 40000) * ((X : ℝ) ^ ((13 : ℝ) / 330) * (X : ℝ) ^ ((23 : ℝ) / 24)) +
           (X : ℝ) ^ ((3 : ℝ) / 40000) * ((X : ℝ) ^ ((2 : ℝ) / 55) * (X : ℝ) ^ ((11 : ℝ) / 12 + (1 - γ) / 12 + (1 : ℝ) / 24))) := by
        ring
    _ ≤ (C_bil * C_div * 40001 * 80002) *
          ((X : ℝ) ^ ((998 : ℝ) / 1000) + (X : ℝ) ^ ((998 : ℝ) / 1000) + (X : ℝ) ^ ((998 : ℝ) / 1000)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add he1 he2) he3) (by positivity)
    _ = C_tot * (X : ℝ) ^ ((998 : ℝ) / 1000) := by dsimp only [C_tot]; ring

/-- Main Vaughan + 3rd-derivative van der Corput bound on the `H`-sum of dyadic quadratic-rpow
von Mangoldt exponential sums, uniform in `α ∈ ℝ` and `r ∈ Ioc (X / 2) X`. -/
theorem vaughan_quad_rpow_sum_bound {γ : ℝ} (hγ_lo : (28 : ℝ) / 29 < γ) (hγ_hi : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ∀ r ∈ Ioc (X / 2) X, ∀ α : ℝ,
      let H : ℕ := max 2 ⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊
      ∑ h ∈ Icc 1 H,
        ‖∑ n ∈ Ioc (X / 2) r,
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ)‖ ≤
        C * (X : ℝ) ^ ((9985 : ℝ) / 10000) := by
  let cγ : ℝ := γ * (1 - γ) * (2 - γ)
  have hcγ_pos : 0 < cγ := by
    dsimp only [cγ]; have h1 : 0 < 1 - γ := by linarith
    have h2 : 0 < 2 - γ := by linarith
    positivity
  obtain ⟨C₂, hC2_pos, hS3_bd⟩ := typeII_S3_bound hγ_lo hγ_hi
  let C₁ : ℝ := 24000 * (1 + cγ ^ (-(1 / 6 : ℝ))) * (201 : ℝ) ^ 2
  let C_small : ℝ := 4 * ((2 ^ 30 : ℕ) : ℝ) ^ 2
  let C : ℝ := max (C₁ + C₂) C_small
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C_small) (le_max_right _ _), fun X hX r hr α => ?_⟩
  intro H
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX_ge1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  by_cases hbig : 2 ^ 30 ≤ X
  · let U : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 6)⌋₊
    let F : ℕ → ℕ → ℂ := fun h n => ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ)
    have hU_ge1 : 1 ≤ U := Nat.le_floor (Real.one_le_rpow hX_ge1 (by norm_num))
    have hU_le_half : U ≤ X / 2 := by
      have h1 : (U : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) := Nat.floor_le (by positivity)
      have h2 : (X : ℝ) ^ ((1 : ℝ) / 6) ≤ (X : ℝ) / 4 := by
        have hX56 : (4 : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / 6) := by
          have hge : (2 : ℝ) ^ (30 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hbig
          calc (4 : ℝ) ≤ ((2 : ℝ) ^ (30 : ℕ)) ^ ((5 : ℝ) / 6) := by
                rw [← Real.rpow_natCast (2 : ℝ) 30, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (X : ℝ) ^ ((5 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left hX56 (Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 6))
        rw [← Real.rpow_add hX_pos, show ((1 : ℝ) / 6) + ((5 : ℝ) / 6) = 1 by norm_num, Real.rpow_one] at hmul
        linarith
      have h3 : (4 * U : ℝ) ≤ (X : ℝ) := by linarith
      have h4 : 4 * U ≤ X := by exact_mod_cast h3
      omega
    have htri : ∀ h ∈ Icc 1 H,
        ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * F h n‖ ≤
        ‖∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ k ∈ Ioc ((X / 2) / d) (r / d), (Real.log (k : ℝ) : ℂ) * F h (d * k)‖ +
        ‖∑ m ∈ Icc 1 (U * U), (vaughanCoeffA U U m : ℂ) *
          ∑ k ∈ Ioc ((X / 2) / m) (r / m), F h (m * k)‖ +
        ‖∑ m ∈ Ioc U (r / U), (vaughanCoeffB U m : ℂ) *
          ∑ k ∈ Ioc (max U ((X / 2) / m)) (r / m),
            (ArithmeticFunction.vonMangoldt k : ℂ) * F h (m * k)‖ := by
      intro h _
      rw [vaughan_decomp_Ioc hU_ge1 hU_ge1 hU_le_half (mem_Ioc.mp hr).1.le (F h)]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hS12 := typeI_S1_S2_bound hγ_lo hγ_hi hbig hr α
    have hS3 := hS3_bd X hbig r hr α
    dsimp only at hS12 hS3
    have hlog2 : (Real.log (X : ℝ) + 1) ^ 2 * (X : ℝ) ^ ((9 : ℝ) / 10) ≤
        (201 : ℝ) ^ 2 * (X : ℝ) ^ ((9985 : ℝ) / 10000) := by
      have hl := log_plus_one_le_rpow_eps (ε := (1 : ℝ) / 200) (by norm_num) hX
      have h201 : (1 : ℝ) / ((1 : ℝ) / 200) + 1 = 201 := by norm_num
      rw [h201] at hl
      have hl2 : (Real.log (X : ℝ) + 1) ^ 2 ≤ (201 : ℝ) ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 100) := by
        calc (Real.log (X : ℝ) + 1) ^ 2 ≤ (201 * (X : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 :=
              pow_le_pow_left₀ (by linarith [Real.log_nonneg hX_ge1]) hl 2
          _ = (201 : ℝ) ^ 2 * ((X : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 := by ring
          _ = (201 : ℝ) ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 100) := by
              rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 200)) 2, ← Real.rpow_mul hX_pos.le]; norm_num
      calc (Real.log (X : ℝ) + 1) ^ 2 * (X : ℝ) ^ ((9 : ℝ) / 10)
          ≤ ((201 : ℝ) ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 100)) * (X : ℝ) ^ ((9 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_right hl2 (by positivity)
        _ = (201 : ℝ) ^ 2 * ((X : ℝ) ^ ((1 : ℝ) / 100) * (X : ℝ) ^ ((9 : ℝ) / 10)) := by ring
        _ ≤ (201 : ℝ) ^ 2 * (X : ℝ) ^ ((9985 : ℝ) / 10000) := by
            rw [← Real.rpow_add hX_pos]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) (by positivity)
    have hS12' := hS12.trans (by
      have hmul := mul_le_mul_of_nonneg_left hlog2
        (show 0 ≤ 24000 * (1 + cγ ^ (-(1 / 6 : ℝ))) by positivity)
      calc 24000 * (1 + cγ ^ (-(1 / 6 : ℝ))) * (Real.log (X : ℝ) + 1) ^ 2 * (X : ℝ) ^ ((9 : ℝ) / 10)
          = 24000 * (1 + cγ ^ (-(1 / 6 : ℝ))) * ((Real.log (X : ℝ) + 1) ^ 2 * (X : ℝ) ^ ((9 : ℝ) / 10)) := by ring
        _ ≤ 24000 * (1 + cγ ^ (-(1 / 6 : ℝ))) * ((201 : ℝ) ^ 2 * (X : ℝ) ^ ((9985 : ℝ) / 10000)) := hmul
        _ = C₁ * (X : ℝ) ^ ((9985 : ℝ) / 10000) := by dsimp only [C₁]; ring)
    have hS3' := hS3.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (998 : ℝ) / 1000 ≤ (9985 : ℝ) / 10000)) hC2_pos.le)
    have htot := (Finset.sum_le_sum htri).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib])
    have hleC : C₁ + C₂ ≤ C := le_max_left _ _
    calc ∑ h ∈ Icc 1 H, ‖∑ n ∈ Ioc (X / 2) r,
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ)‖
        ≤ (C₁ * (X : ℝ) ^ ((9985 : ℝ) / 10000)) + (C₂ * (X : ℝ) ^ ((9985 : ℝ) / 10000)) :=
          htot.trans (add_le_add hS12' hS3')
      _ = (C₁ + C₂) * (X : ℝ) ^ ((9985 : ℝ) / 10000) := by ring
      _ ≤ C * (X : ℝ) ^ ((9985 : ℝ) / 10000) := mul_le_mul_of_nonneg_right hleC (by positivity)
  · -- Small `X < 2^30`: trivial bound `≤ C_small ≤ C * X^(9985/10000)`
    push_neg at hbig
    have hX_le : (X : ℝ) ≤ ((2 ^ 30 : ℕ) : ℝ) := by exact_mod_cast hbig.le
    have hH_le4 : (H : ℝ) ≤ 4 := by
      have hpow : (X : ℝ) ^ ((2 : ℝ) / 55) ≤ 4 := by
        calc (X : ℝ) ^ ((2 : ℝ) / 55) ≤ ((2 : ℝ) ^ (30 : ℕ)) ^ ((2 : ℝ) / 55) :=
              Real.rpow_le_rpow hX_pos.le (by exact_mod_cast hbig.le) (by norm_num)
          _ = (2 : ℝ) ^ ((60 : ℝ) / 55) := by
              rw [← Real.rpow_natCast (2 : ℝ) 30, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      have hfl : ⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊ ≤ 4 := by
        have : (⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊ : ℝ) ≤ 4 :=
          (Nat.floor_le (by positivity)).trans hpow
        exact_mod_cast this
      exact_mod_cast (show H ≤ 4 by dsimp only [H]; omega)
    have hsingle : ∀ h ∈ Icc 1 H,
        ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) *
          ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ)‖ ≤ ((2 ^ 30 : ℕ) : ℝ) ^ 2 := by
      intro h _
      calc _ ≤ ∑ n ∈ Ioc (X / 2) r, ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
              ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Ioc (X / 2) r, ((2 ^ 30 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_ePhase, mul_one]
            have hn_le : (n : ℝ) ≤ ((2 ^ 30 : ℕ) : ℝ) := by
              have : n ≤ X := (mem_Ioc.mp hn).2.trans (mem_Ioc.mp hr).2
              exact_mod_cast this.trans hbig.le
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (mem_Ioc.mp hn).1; omega)
            have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
            exact (ArithmeticFunction.vonMangoldt_le_log.trans hlog_le).trans hn_le
        _ = ((Ioc (X / 2) r).card : ℝ) * ((2 ^ 30 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ 30 : ℕ) : ℝ) * ((2 ^ 30 : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [Nat.card_Ioc]
            have : r - X / 2 ≤ 2 ^ 30 := ((Nat.sub_le r (X / 2)).trans (mem_Ioc.mp hr).2).trans hbig.le
            exact_mod_cast this
        _ = ((2 ^ 30 : ℕ) : ℝ) ^ 2 := by ring
    have h1_le_Xpow : (1 : ℝ) ≤ (X : ℝ) ^ ((9985 : ℝ) / 10000) :=
      Real.one_le_rpow hX_ge1 (by norm_num)
    calc ∑ h ∈ Icc 1 H, ‖∑ n ∈ Ioc (X / 2) r, _‖
        ≤ ∑ _h ∈ Icc 1 H, ((2 ^ 30 : ℕ) : ℝ) ^ 2 := Finset.sum_le_sum hsingle
      _ = (H : ℝ) * ((2 ^ 30 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul]
      _ ≤ 4 * ((2 ^ 30 : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hH_le4 (by positivity)
      _ = C_small * 1 := by dsimp only [C_small]; ring
      _ ≤ C * (X : ℝ) ^ ((9985 : ℝ) / 10000) :=
          mul_le_mul (le_max_right _ _) h1_le_Xpow zero_le_one (by positivity)

end

end Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares
