import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringDefs
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.StridedCentering

/-!
Unstrided short windows and arbitrary fixed shifts for a pair of bounded functions.
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0,
via DyadicChowlaOai007H1BaseBridge.StridedCentering.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge

open Finset Filter
open scoped Classical

private lemma fixed_high_term_bound (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (L U V K : ℝ) (hL : 1 ≤ L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hK : 0 ≤ K) :
    (((U * L ^ (-99 / 100 : ℝ)) * ((2 * (h : ℝ) + 1) * (D : ℝ)) *
      (K * (Y : ℝ) * (D : ℝ) * L ^ (-((31 : ℝ) / 100))) /
      (L ^ (-21 / 20 : ℝ)) ^ 4) * (V / (D : ℝ) * L ^ (-99 / 25 : ℝ))) /
      ((Y : ℝ) * (D : ℝ)) ≤
      ((2 * (h : ℝ) + 1) * U * V * K) * L ^ (-21 / 20 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have hε : L ^ (-21 / 20 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLp _).ne'
  have hpow : L ^ (-99 / 100 : ℝ) * L ^ (-((31 : ℝ) / 100)) * L ^ (-99 / 25 : ℝ) /
      (L ^ (-21 / 20 : ℝ)) ^ 4 = L ^ (-53 / 50 : ℝ) := by
    rw [← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_natCast,
      ← Real.rpow_mul hLp.le, ← Real.rpow_sub hLp]
    congr 1
    norm_num
  have hle : L ^ (-53 / 50 : ℝ) ≤ L ^ (-21 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have heq : (((U * L ^ (-99 / 100 : ℝ)) * ((2 * (h : ℝ) + 1) * (D : ℝ)) *
      (K * (Y : ℝ) * (D : ℝ) * L ^ (-((31 : ℝ) / 100))) /
      (L ^ (-21 / 20 : ℝ)) ^ 4) * (V / (D : ℝ) * L ^ (-99 / 25 : ℝ))) /
      ((Y : ℝ) * (D : ℝ)) =
      ((2 * (h : ℝ) + 1) * U * V * K) *
        (L ^ (-99 / 100 : ℝ) * L ^ (-((31 : ℝ) / 100)) * L ^ (-99 / 25 : ℝ) /
          (L ^ (-21 / 20 : ℝ)) ^ 4) := by
    field_simp
  rw [heq, hpow]
  exact mul_le_mul_of_nonneg_left hle (by positivity)


private lemma window_estimate (f : ℕ → ℂ) (X Y L B : ℝ) (D : ℕ)
    (hwin : WindowBound f B X L) (hB : 0 < B) (hL : 1 ≤ L)
    (hYlo : X / 2 ≤ Y) (hYhi : Y ≤ X * Real.exp (200 * L))
    (hDlo : Real.exp (L ^ ((199 : ℝ) / 200)) / 2 ≤ (D : ℝ))
    (hDhi : (D : ℝ) ≤ Real.exp (2 * L)) (hy : Y ≤ 2 * (⌊Y⌋₊ : ℝ))
    (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ range ⌊Y⌋₊, ‖forwardWindowPolynomial f D (v + 1) θ‖) ≤
      (2 * B) * (⌊Y⌋₊ : ℝ) * (D : ℝ) * L ^ (-((31 : ℝ) / 100)) := by
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [sum_range_succ_eq_sum_Icc_real
    (fun v => ‖forwardWindowPolynomial f D v (α : AddCircle (1 : ℝ))‖)]
  simp only [forwardWindowPolynomial, fourierPolynomial, fourier_nat_at_real, additiveCharacter]
  apply (hwin Y D hYlo hYhi hDlo hDhi α).trans
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hnn : 0 ≤ B * (D : ℝ) * L ^ (-((31 : ℝ) / 100)) := by positivity
  linarith only [mul_le_mul_of_nonneg_right hy hnn]

theorem rough_real_bin (hM : PrimeReciprocalInput) (h : ℕ) (hh : 0 < h)
    (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (X Y_real M τ : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ X →
      X / 2 ≤ Y_real → Y_real ≤ X * Real.exp (200 * L) →
      0 < τ → τ < 2 → ∀ f g : ℕ → ℂ, OneBounded f → OneBounded g →
      WindowBound f B X L →
      ∀ Z : Finset ℕ,
      (∀ z ∈ Z, M ≤ (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧ (z : ℝ) ≤ Real.exp (2 * L) ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖roughShiftAverage f g Z h ⌊Y_real⌋₊‖ ≤ C * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨U, V, hU, hV, hFourier⟩ := hM.rough_fourier
  let C := 1 + (2 * (h : ℝ) + 1) + (2 * (h : ℝ) + 1) * U * V * (2 * B)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hFourier, eventually_ge_atTop (105 : ℝ)] with L hFourierL hLmax
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  intro X Y_real M τ hXexp hYlo hYhi hτ hτtwo f g hf hg hwin Z hZ
  by_cases hz : Z.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hz
    have hzdata := hZ z₀ hz₀
    have hzm : 0 < τ * M := (Real.exp_pos _).trans_le (hzdata.2.2.1.trans hzdata.2.1)
    have hMpos : 0 < M := by
      rcases mul_pos_iff.mp hzm with hpos | hneg
      · exact hpos.2
      · linarith [hneg.1]
    let D := Nat.ceil M
    have hMceil : M ≤ (D : ℝ) := Nat.le_ceil M
    have hceil_z₀ : (D : ℝ) ≤ z₀ := by exact_mod_cast Nat.ceil_le.mpr hzdata.1
    have hDlo : (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D := by
      nlinarith [hzdata.2.1, hzdata.2.2.1]
    have hDlo' : Real.exp (L ^ ((199 : ℝ) / 200)) / 2 ≤ (D : ℝ) := by linarith
    have hDhi : (D : ℝ) ≤ Real.exp (2 * L) := hceil_z₀.trans hzdata.2.2.2.1
    have hDp : (0 : ℝ) < D := (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp _).trans_le hDlo
    have hDN : 0 < D := by exact_mod_cast hDp
    have hLA : 105 * L ≤ L ^ (1000 : ℝ) := by
      have hl2 := Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num : (2 : ℝ) ≤ 1000)
      rw [Real.rpow_ofNat] at hl2
      nlinarith
    have hX4 : 4 ≤ X := by
      linarith only [hXexp, hLA, hLmax, Real.add_one_le_exp (L ^ (1000 : ℝ))]
    have hXpos : 0 < X := by linarith
    have hY2 : 2 ≤ Y_real := by linarith
    have hYfloor_half : Y_real / 2 ≤ (⌊Y_real⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one Y_real
      linarith
    have hYfloor_pos_r : (0 : ℝ) < (⌊Y_real⌋₊ : ℝ) := by linarith
    have hYN : 0 < ⌊Y_real⌋₊ := by exact_mod_cast hYfloor_pos_r
    have hYreal_le : Y_real ≤ 2 * (⌊Y_real⌋₊ : ℝ) := by linarith
    have hZ_sieve : ∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z := by
      intro z hz'
      have hzD : D ≤ z := Nat.ceil_le.mpr (hZ z hz').1
      have hzupper : (z : ℝ) < 2 * (D : ℝ) := by nlinarith [(hZ z hz').2.1]
      have hzupperNat : z < D + D := by
        have ht : z < 2 * D := by exact_mod_cast hzupper
        omega
      exact ⟨hzD, hzupperNat, (hZ z hz').2.2.2.2⟩

    obtain ⟨hB', hFourth⟩ := hFourierL D h hDlo hh Z hZ_sieve
    have hF := window_estimate f X Y_real L B D hwin hB hL₁ hYlo hYhi hDlo' hDhi hYreal_le
    have hεpos : 0 < L ^ (-21 / 20 : ℝ) := Real.rpow_pos_of_pos hLp _
    have havg := rough_shift_average_bound f g hf hg Z D h ⌊Y_real⌋₊ hDN hYN
      (fun z hz' => by have := (hZ_sieve z hz').2.1; omega)
      (L ^ (-21 / 20 : ℝ)) (U * L ^ (-99 / 100 : ℝ))
      (V / (D : ℝ) * L ^ (-99 / 25 : ℝ))
      ((2 * B) * (⌊Y_real⌋₊ : ℝ) * (D : ℝ) * L ^ (-((31 : ℝ) / 100)))
      hεpos (by positivity) (by positivity) hB' hFourth hF
    have hend : 2 * (D : ℝ) / (⌊Y_real⌋₊ : ℝ) * (∑ z ∈ Z, (z : ℝ)⁻¹) ≤
        L ^ (-21 / 20 : ℝ) := by
      have hmass := rough_reciprocal_sum_le_one Z D hDN
        (fun z hz' => ⟨(hZ_sieve z hz').1, (hZ_sieve z hz').2.1⟩)
      have hnum : (D : ℝ) ≤ X * Real.exp (-103 * L) := by
        calc
          _ ≤ Real.exp (2 * L) := hDhi
          _ ≤ Real.exp (L ^ (1000 : ℝ) + -103 * L) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ X * Real.exp (-103 * L) := by
            rw [Real.exp_add]
            exact mul_le_mul_of_nonneg_right hXexp (Real.exp_pos _).le
      have hden : X / 4 ≤ (⌊Y_real⌋₊ : ℝ) := by linarith
      have hdiv : (D : ℝ) / (⌊Y_real⌋₊ : ℝ) ≤ 4 * Real.exp (-103 * L) := by
        calc
          (D : ℝ) / (⌊Y_real⌋₊ : ℝ) ≤ (X * Real.exp (-103 * L)) / (X / 4) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 4 * Real.exp (-103 * L) := by field_simp
      calc
        2 * (D : ℝ) / (⌊Y_real⌋₊ : ℝ) * (∑ z ∈ Z, (z : ℝ)⁻¹) =
            2 * ((D : ℝ) / (⌊Y_real⌋₊ : ℝ)) * (∑ z ∈ Z, (z : ℝ)⁻¹) := by ring
        _ ≤ 2 * (4 * Real.exp (-103 * L)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hmass
              (sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))) (by positivity)
        _ = 8 * Real.exp (-103 * L) := by ring
        _ ≤ L ^ (-21 / 20 : ℝ) := strided_endpoint_exp_le L hL₁
    have hlow := rough_low_term_bound D h ⌊Y_real⌋₊ hDN hYN _ hεpos.le
    have hhigh := fixed_high_term_bound D h ⌊Y_real⌋₊ hDN hYN L U V (2 * B) hL₁
      hU.le hV.le (by positivity)
    apply havg.trans
    rw [add_div]
    dsimp only [C]
    linarith
  · have he : Z = ∅ := not_nonempty_iff_eq_empty.mp hz
    subst Z
    simp only [roughShiftAverage, roughShiftProfile, sum_empty, positivePrefix, sum_const_zero,
      zero_div, norm_zero]
    exact mul_nonneg (by dsimp [C]; positivity) (Real.rpow_nonneg hLp.le _)

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
