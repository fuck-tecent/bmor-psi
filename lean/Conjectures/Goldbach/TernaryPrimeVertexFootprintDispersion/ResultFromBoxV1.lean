import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.FinalPowerV1
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.WeightedSumV1
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.ScaleBoundsV1

open scoped BigOperators

noncomputable section

namespace TernaryFootprint

lemma energy_control_of_box_control (h : BoxControl) : EnergyControl := by
  obtain ⟨B, Xb, hB, hXb, hbox⟩ := h
  obtain ⟨F, hF, hfactors⟩ := oddFactors_scale_bound
  obtain ⟨H₀, hlog⟩ := eventual_log_scale
  let C : ℝ := max F 1
  let D : ℝ := (2 * B + 4) * C
  let X₀ : ℕ := max Xb (max 16 ((H₀ + 1) ^ 30))
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D ^ 2 * (1 + B), X₀, by positivity, ?_, ?_⟩
  · exact (le_max_left 16 ((H₀ + 1) ^ 30)).trans (le_max_right Xb _)
  intro X H M hX hrange
  obtain ⟨hHX, hXH, hMlo, hMhi, hModd⟩ := hrange
  have hXbX : Xb ≤ X := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X :=
    ((le_max_left 16 ((H₀ + 1) ^ 30)).trans (le_max_right Xb _)).trans hX
  have hH1 : 1 ≤ H := by
    by_contra hn
    have hz : H = 0 := by omega
    simp only [hz, zero_add, one_pow] at hXH
    omega
  have hH₀ : H₀ ≤ H := by
    by_contra hn
    have ht : (H + 1) ^ 30 ≤ (H₀ + 1) ^ 30 :=
      Nat.pow_le_pow_left (by omega : H + 1 ≤ H₀ + 1) 30
    have hb : (H₀ + 1) ^ 30 ≤ X :=
      ((le_max_right 16 _).trans (le_max_right Xb _)).trans hX
    omega
  have hX1 : 1 ≤ X := by omega
  have hHr : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let u : ℝ := scaleU H
  let t : ℝ := theta H
  obtain ⟨hu1, ht0, hscaleGood, hscaleBad⟩ := scaleU_properties H hH1
  have hu0 : 0 ≤ u := (by change 0 ≤ scaleU H; linarith only [hu1])
  have ht : 0 ≤ t := ht0
  have hL0 : 0 ≤ Real.log (3 * (X : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * X by omega))
  have hLu : Real.log (3 * (X : ℝ)) ≤ u := hlog H X hH₀ hH1 hX1 hXH
  have hXt : 1 ≤ (X : ℝ) * t := one_le_X_theta X H hH1 hHX
  have hSp : ∀ p ∈ P H, 0 < M - p ∧ M - p ≤ 4 * X := by
    intro p hp
    have hh := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    constructor <;> omega
  have hfc : ∀ p ∈ P H, oddFactors (M - p) ≤ C * u := by
    intro p hp
    have hf := hfactors X H (M - p) hH1 hXH (hSp p hp).1 (hSp p hp).2
    exact hf.trans (mul_le_mul_of_nonneg_right (le_max_left F 1) hu0)
  have hHleX : H ≤ X := by
    have hh : H ≤ H ^ 30 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hH1 (by norm_num : 1 ≤ 30)
    exact hh.trans hHX
  have hw : ∀ p ∈ P H, 0 ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ u := by
    intro p hp
    have hh := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    refine ⟨Real.log_nonneg hp1, ?_⟩
    exact (Real.log_le_log (by positivity)
      (by exact_mod_cast (show p ≤ 3 * X by omega))).trans hLu
  have hu2 : u ≤ u ^ 2 := by nlinarith only [hu1]
  have hcoeffAll : 1 + 2 * C ≤ D := by
    dsimp [D]
    nlinarith only [hC1, mul_nonneg hB.le hC.le]
  have hall : ∀ p ∈ P H, |R X (M - p) - K X (M - p)| ≤ D * (X : ℝ) * u ^ 2 := by
    intro p hp
    have hr := R_bounds X (M - p) hX1
    have hk0 := K_nonneg X (M - p) (hSp p hp).1 (hSp p hp).2
    have hk := K_le_oddFactors X (M - p) (hSp p hp).1 (hSp p hp).2
    have he : |R X (M - p) - K X (M - p)| ≤
        (X : ℝ) * Real.log (3 * (X : ℝ)) ^ 2 + 2 * (X : ℝ) * oddFactors (M - p) := by
      apply abs_le.mpr
      constructor <;> linarith only [hr.1, hr.2, hk0, hk]
    have hlsq := pow_le_pow_left₀ hL0 hLu 2
    have hfu : oddFactors (M - p) ≤ C * u ^ 2 :=
      (hfc p hp).trans (mul_le_mul_of_nonneg_left hu2 hC.le)
    have hv : (X : ℝ) * Real.log (3 * (X : ℝ)) ^ 2 + 2 * (X : ℝ) * oddFactors (M - p) ≤
        (1 + 2 * C) * (X : ℝ) * u ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlsq hXr.le
      have h2 := mul_le_mul_of_nonneg_left hfu (show 0 ≤ 2 * (X : ℝ) by positivity)
      nlinarith only [h1, h2]
    calc
      |R X (M - p) - K X (M - p)| ≤ (1 + 2 * C) * (X : ℝ) * u ^ 2 := he.trans hv
      _ ≤ D * (X : ℝ) * u ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeffAll hXr.le) (sq_nonneg u)
  obtain ⟨bad, hbad, hgood⟩ := hbox X H M hXbX ⟨hHX, hXH, hMlo, hMhi, hModd⟩
  have hbadu : (bad.card : ℝ) ≤ B * (H : ℝ) ^ ((3 : ℝ) / 4) * u ^ 9 := by
    exact hbad.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLu 9) (by positivity))
  have hcoeffGood : (2 * B + 1) * C ≤ D := by dsimp [D]; nlinarith only [hC.le]
  have hgoodFinal : ∀ p ∈ P H, p ∉ bad →
      |R X (M - p) - K X (M - p)| ≤ D * (X : ℝ) * u * t := by
    intro p hp hpb
    have hs : series (M - p) ≤ 2 * C * u := by
      have hs0 := series_le_oddFactors (M - p)
      nlinarith only [hs0, hfc p hp]
    have hk := K_series_error X (M - p) hX1 (hSp p hp).1 (hSp p hp).2
    have hks : |((W X (M - p)).card : ℝ) * series (M - p) - K X (M - p)| ≤ oddFactors (M - p) := by
      simpa only [abs_sub_comm] using hk
    have he : |R X (M - p) - K X (M - p)| ≤
        B * (X : ℝ) * series (M - p) * t + oddFactors (M - p) :=
      (abs_sub_le (R X (M - p)) (((W X (M - p)).card : ℝ) * series (M - p))
        (K X (M - p))).trans (add_le_add (hgood p hp hpb) hks)
    have hsMul := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ B * (X : ℝ) * t by positivity)
    have hmul := mul_le_mul_of_nonneg_left hXt (mul_nonneg hC.le hu0)
    have hfa : oddFactors (M - p) ≤ C * (X : ℝ) * u * t := by
      nlinarith only [hfc p hp, hmul]
    have hv : |R X (M - p) - K X (M - p)| ≤ (2 * B + 1) * C * (X : ℝ) * u * t := by
      nlinarith only [he, hsMul, hfa]
    exact hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeffGood hXr.le) hu0) ht)
  have hcard : ((P H).card : ℝ) ≤ (H : ℝ) := by exact_mod_cast P_card_le H
  have hs := weighted_good_bad_bound (P H) bad
    (fun p => Real.log (p : ℝ)) (fun p => R X (M - p) - K X (M - p))
    (H : ℝ) (X : ℝ) u t B D hHr.le hXr.le hu0 ht hB.le hD.le
    hcard hbadu hw hall hgoodFinal hscaleGood hscaleBad
  simpa only [E, t, theta] using hs

theorem result_of_box_control (h : BoxControl) : Result :=
  result_of_energy_control (energy_control_of_box_control h)

end TernaryFootprint
