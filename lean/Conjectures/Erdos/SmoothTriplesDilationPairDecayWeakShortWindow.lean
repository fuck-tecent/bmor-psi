import Mathlib
import Conjectures.Erdos.EpsModFiveTheta
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai32
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai39
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.StridedSpectral
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.StridedCentering
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.Deletion
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.RetainedSaving
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringRaw
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringTuple

namespace SmoothTriplesWeakShortWindow

open Finset Filter DyadicChowlaOai007.TwoPointCorrelations
open DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
open AnalyticNumberTheory.PrimeDistribution
open scoped Classical

private lemma primeReciprocalInput_uncond : PrimeReciprocalInput := by
  refine ⟨|meisselMertensConstant| + 4 * mertensOneBound + 1, fun y hy => ?_⟩
  have hset : sievePrimesUpTo y = Nat.primesLE ⌊y⌋₊ := by
    ext p
    simp [sievePrimesUpTo, Nat.mem_primesLE]
  have hsum : (∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹ := by
    rw [hset]
    simp only [one_div]
  rw [hsum]
  have hm := abs_mertens_two_sub_le hy
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hlogy : (1 / 2 : ℝ) ≤ Real.log y :=
    hlog2.trans (Real.log_le_log (by norm_num) hy)
  have hlog_pos : 0 < Real.log y := by linarith
  have hdiv : (2 * mertensOneBound) / Real.log y ≤ 4 * mertensOneBound := by
    rw [div_le_iff₀ hlog_pos]
    nlinarith [mertensOneBound_pos]
  have htri : |(∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log y)| ≤
      |(∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) -
        (Real.log (Real.log y) + meisselMertensConstant)| + |meisselMertensConstant| := by
    calc
      |(∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log y)| =
          |((∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) -
            (Real.log (Real.log y) + meisselMertensConstant)) + meisselMertensConstant| := by
        congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith

private lemma modFivePrimesUpTo_eq_primesLE (one : Bool) (x : ℝ) :
    modFivePrimesUpTo one x =
      (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => decide (p % 5 = 1) = one) := by
  cases one
  · ext p; simp [modFivePrimesUpTo, ModFivePrime, Nat.mem_primesLE, and_assoc]
  · ext p; simp [modFivePrimesUpTo, ModFivePrime, Nat.mem_primesLE, and_assoc]

private lemma modFiveThetaInput_uncond : ModFiveThetaInput := by
  obtain ⟨c, hc, B, hB, hev⟩ := Conjectures.Erdos.EpsModFiveTheta
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp hev
  let X₀ : ℝ := max 2 U
  have hX₀2 : 2 ≤ X₀ := le_max_left 2 U
  let K₀ : ℝ := (∑ p ∈ Finset.Icc 0 ⌊X₀⌋₊, |Real.log (p : ℝ)|) + X₀
  have hK₀ : 0 ≤ K₀ := by
    dsimp only [K₀]
    have hs : 0 ≤ ∑ p ∈ Finset.Icc 0 ⌊X₀⌋₊, |Real.log (p : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let C : ℝ := B + K₀ * Real.exp (c * Real.sqrt (Real.log X₀))
  refine ⟨c, C, hc, by dsimp only [C]; positivity, fun one x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  by_cases hlarge : X₀ ≤ x
  · have hUx : U ≤ x := (le_max_right 2 U).trans hlarge
    have hbound := hU x hUx one
    rw [modFiveTheta_eq_sum, modFivePrimesUpTo_eq_primesLE]
    have hdens : modFiveDensity one = (if one then (1 : ℝ) / 4 else (3 : ℝ) / 4) := rfl
    rw [hdens]
    refine hbound.trans ?_
    have hextra : 0 ≤ (K₀ * Real.exp (c * Real.sqrt (Real.log X₀))) *
        x * Real.exp (-c * Real.sqrt (Real.log x)) := by positivity
    dsimp only [C]
    linarith
  · have hxle : x ≤ X₀ := le_of_not_ge hlarge
    have hsub : modFivePrimesUpTo one x ⊆ Finset.Icc 0 ⌊X₀⌋₊ := by
      intro p hp
      have hp' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le p, hp'.trans (Nat.floor_mono hxle)⟩
    have htheta_abs : |modFiveTheta one x| ≤ ∑ p ∈ Finset.Icc 0 ⌊X₀⌋₊, |Real.log (p : ℝ)| := by
      rw [modFiveTheta_eq_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _)
    have hdens_le : modFiveDensity one ≤ 1 := by
      cases one
      · norm_num [modFiveDensity]
      · norm_num [modFiveDensity]
    have hdens_nn : 0 ≤ modFiveDensity one := by
      cases one
      · norm_num [modFiveDensity]
      · norm_num [modFiveDensity]
    have hmain_abs : |modFiveDensity one * x| ≤ X₀ := by
      rw [abs_of_nonneg (mul_nonneg hdens_nn hx0.le)]
      nlinarith
    have hdiff_le : |modFiveTheta one x - modFiveDensity one * x| ≤ K₀ := by
      calc
        |modFiveTheta one x - modFiveDensity one * x| ≤
            |modFiveTheta one x| + |modFiveDensity one * x| := abs_sub _ _
        _ ≤ (∑ p ∈ Finset.Icc 0 ⌊X₀⌋₊, |Real.log (p : ℝ)|) + X₀ := add_le_add htheta_abs hmain_abs
        _ = K₀ := rfl
    have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log X₀) :=
      Real.sqrt_le_sqrt (Real.log_le_log hx0 hxle)
    have hexp_ge : 1 ≤ Real.exp (c * Real.sqrt (Real.log X₀)) *
        Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    have hx1 : 1 ≤ x := by linarith
    have hprod_ge : K₀ ≤ (K₀ * Real.exp (c * Real.sqrt (Real.log X₀))) *
        x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      calc
        K₀ = K₀ * 1 * 1 := by ring
        _ ≤ K₀ * (Real.exp (c * Real.sqrt (Real.log X₀)) *
              Real.exp (-c * Real.sqrt (Real.log x))) * x := by
            have h1 : K₀ * 1 ≤ K₀ * (Real.exp (c * Real.sqrt (Real.log X₀)) *
                Real.exp (-c * Real.sqrt (Real.log x))) :=
              mul_le_mul_of_nonneg_left hexp_ge hK₀
            exact mul_le_mul h1 hx1 zero_le_one (by positivity)
        _ = (K₀ * Real.exp (c * Real.sqrt (Real.log X₀))) *
              x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
    have hB_nn : 0 ≤ B * x * Real.exp (-c * Real.sqrt (Real.log x)) := by positivity
    dsimp only [C]
    calc
      |modFiveTheta one x - modFiveDensity one * x| ≤ K₀ := hdiff_le
      _ ≤ (K₀ * Real.exp (c * Real.sqrt (Real.log X₀))) *
            x * Real.exp (-c * Real.sqrt (Real.log x)) := hprod_ge
      _ ≤ (B + K₀ * Real.exp (c * Real.sqrt (Real.log X₀))) *
            x * Real.exp (-c * Real.sqrt (Real.log x)) := by nlinarith

private def WeakWindowBound (f : ℕ → ℂ) (C X L : ℝ) : Prop :=
  ∀ (Y : ℝ) (D : ℕ), X / 2 ≤ Y → Y ≤ X * Real.exp (200 * L) →
    Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) → (D : ℝ) ≤ Real.exp (2 * L) →
    ∀ α : ℝ,
    (∑ v ∈ Finset.Icc 1 ⌊Y⌋₊, ‖∑ m ∈ Finset.Icc 1 D,
      f (v + m) * Complex.exp (((2 * Real.pi * α * (m : ℝ) : ℝ) : ℂ) * Complex.I)‖) ≤
      C * Y * (D : ℝ) * L ^ (-2 / 25 : ℝ)

private lemma fixed_high_term_bound_weak (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (L U V K : ℝ) (hL : 1 ≤ L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hK : 0 ≤ K) :
    (((U * L ^ (-99 / 100 : ℝ)) * ((2 * (h : ℝ) + 1) * (D : ℝ)) *
      (K * (Y : ℝ) * (D : ℝ) * L ^ (-2 / 25 : ℝ)) /
      (L ^ (-201 / 200 : ℝ)) ^ 4) * (V / (D : ℝ) * L ^ (-99 / 25 : ℝ))) /
      ((Y : ℝ) * (D : ℝ)) ≤
      ((2 * (h : ℝ) + 1) * U * V * K) * L ^ (-201 / 200 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have hε : L ^ (-201 / 200 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLp _).ne'
  have hpow : L ^ (-99 / 100 : ℝ) * L ^ (-2 / 25 : ℝ) * L ^ (-99 / 25 : ℝ) /
      (L ^ (-201 / 200 : ℝ)) ^ 4 = L ^ (-101 / 100 : ℝ) := by
    rw [← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_natCast,
      ← Real.rpow_mul hLp.le, ← Real.rpow_sub hLp]
    congr 1
    norm_num
  have hle : L ^ (-101 / 100 : ℝ) ≤ L ^ (-201 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have heq : (((U * L ^ (-99 / 100 : ℝ)) * ((2 * (h : ℝ) + 1) * (D : ℝ)) *
      (K * (Y : ℝ) * (D : ℝ) * L ^ (-2 / 25 : ℝ)) /
      (L ^ (-201 / 200 : ℝ)) ^ 4) * (V / (D : ℝ) * L ^ (-99 / 25 : ℝ))) /
      ((Y : ℝ) * (D : ℝ)) =
      ((2 * (h : ℝ) + 1) * U * V * K) *
        (L ^ (-99 / 100 : ℝ) * L ^ (-2 / 25 : ℝ) * L ^ (-99 / 25 : ℝ) /
          (L ^ (-201 / 200 : ℝ)) ^ 4) := by
    field_simp
  rw [heq, hpow]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

private lemma window_estimate_weak (f : ℕ → ℂ) (X Y L B : ℝ) (D : ℕ)
    (hwin : WeakWindowBound f B X L) (hB : 0 < B) (hL : 1 ≤ L)
    (hYlo : X / 2 ≤ Y) (hYhi : Y ≤ X * Real.exp (200 * L))
    (hDlo : Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ))
    (hDhi : (D : ℝ) ≤ Real.exp (2 * L)) (hy : Y ≤ 2 * (⌊Y⌋₊ : ℝ))
    (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ range ⌊Y⌋₊, ‖forwardWindowPolynomial f D (v + 1) θ‖) ≤
      (2 * B) * (⌊Y⌋₊ : ℝ) * (D : ℝ) * L ^ (-2 / 25 : ℝ) := by
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [sum_range_succ_eq_sum_Icc_real
    (fun v => ‖forwardWindowPolynomial f D v (α : AddCircle (1 : ℝ))‖)]
  simp only [forwardWindowPolynomial, fourierPolynomial, fourier_nat_at_real, additiveCharacter]
  apply (hwin Y D hYlo hYhi hDlo hDhi α).trans
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hnn : 0 ≤ B * (D : ℝ) * L ^ (-2 / 25 : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_right hy hnn]

private lemma rough_real_bin_weak (hM : PrimeReciprocalInput) (h : ℕ) (hh : 0 < h)
    (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (X Y_real M τ : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ X →
      X / 2 ≤ Y_real → Y_real ≤ X * Real.exp (200 * L) →
      0 < τ → τ < 2 → ∀ f g : ℕ → ℂ, OneBounded f → OneBounded g →
      WeakWindowBound f B X L →
      ∀ Z : Finset ℕ,
      (∀ z ∈ Z, M ≤ (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧ (z : ℝ) ≤ Real.exp (2 * L) ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖roughShiftAverage f g Z h ⌊Y_real⌋₊‖ ≤ C * L ^ (-201 / 200 : ℝ) := by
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
    have hDlo' : Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) := by linarith
    have hDhi : (D : ℝ) ≤ Real.exp (2 * L) := hceil_z₀.trans hzdata.2.2.2.1
    have hDp : (0 : ℝ) < D := (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp _).trans_le hDlo
    have hDN : 0 < D := by exact_mod_cast hDp
    have hLA : 105 * L ≤ L ^ (1000 : ℝ) := by
      have hl2 := Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num : (2 : ℝ) ≤ 1000)
      rw [Real.rpow_ofNat] at hl2
      nlinarith
    have hX4 : 4 ≤ X := by
      linarith only [hXexp, hLA, hLmax, Real.add_one_le_exp (L ^ (1000 : ℝ))]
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
    have hF := window_estimate_weak f X Y_real L B D hwin hB hL₁ hYlo hYhi hDlo' hDhi hYreal_le
    have hεpos : 0 < L ^ (-201 / 200 : ℝ) := Real.rpow_pos_of_pos hLp _
    have havg := rough_shift_average_bound f g hf hg Z D h ⌊Y_real⌋₊ hDN hYN
      (fun z hz' => by have := (hZ_sieve z hz').2.1; omega)
      (L ^ (-201 / 200 : ℝ)) (U * L ^ (-99 / 100 : ℝ))
      (V / (D : ℝ) * L ^ (-99 / 25 : ℝ))
      ((2 * B) * (⌊Y_real⌋₊ : ℝ) * (D : ℝ) * L ^ (-2 / 25 : ℝ))
      hεpos (by positivity) (by positivity) hB' hFourth hF
    have hend : 2 * (D : ℝ) / (⌊Y_real⌋₊ : ℝ) * (∑ z ∈ Z, (z : ℝ)⁻¹) ≤
        L ^ (-201 / 200 : ℝ) := by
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
        _ ≤ L ^ (-201 / 200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
    have hlow := rough_low_term_bound D h ⌊Y_real⌋₊ hDN hYN _ hεpos.le
    have hhigh := fixed_high_term_bound_weak D h ⌊Y_real⌋₊ hDN hYN L U V (2 * B) hL₁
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

private lemma partial_tuple_bin_weak (hM : PrimeReciprocalInput) (h : ℕ) (hh : 0 < h)
    (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : ℕ) (P : Fin J → Finset ℕ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j k, k ≠ j → Disjoint (P j) (P k)) →
      ∀ (I : Finset (Fin J)) (q : ℕ) (X T η : ℝ) (j : ℤ),
      0 < q →
      Real.exp (L ^ (1000 : ℝ)) ≤ X →
      0 < η → η < Real.log 2 →
      j ∈ paddingBinIndices L η →
      T = X * Real.exp ((j : ℝ) * η) →
      ∀ f g : ℕ → ℂ, OneBounded f → OneBounded g → Dilation f g L → WeakWindowBound f B X L →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → actualPaddingBin η (Real.log d) j q) →
      (∀ y : (i : {i // i ∉ I}) → P i, ∀ z ∈ primeTupleSlice P I,
        eligible ((∏ i, (y i).val) * z) q →
          Real.exp ((j : ℝ) * η) / (q * ∏ i, ((y i).val : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ Real.exp η * (Real.exp ((j : ℝ) * η) / (q * ∏ i, ((y i).val : ℝ))) ∧
          Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ Real.exp (2 * L) ∧
          avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖positivePrefix (tuplePartialProfile f g P I q eligible h) ⌊T⌋₊ /
          (⌊T⌋₊ : ℂ)‖ ≤
        (C * L ^ (-201 / 200 : ℝ)) *
          ((1 / (q : ℝ)) * ∏ i : {i // i ∉ I}, primeHarmonicMass (P i)) := by
  obtain ⟨C, hC, hb⟩ := rough_real_bin_weak hM h hh B hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (10 : ℝ)] with L hb hL10
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  intro J P hp hd I q X T η j hq hXexp hη hηlog hj hT f g hf hg hdil hwin eligible helig hZ
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hXexp
  have hXone : 1 ≤ X := (Real.one_le_exp (by positivity)).trans hXexp
  have hTge : X ≤ T := by
    rw [hT]
    exact bin_cutoff_ge L η X hη hXpos.le j hj
  have hTone : 1 ≤ T := hXone.trans hTge
  have hTN : 0 < ⌊T⌋₊ := Nat.floor_pos.mpr hTone
  have hu (y : (i : {i // i ∉ I}) → P i) : 0 < q * ∏ i, (y i).val :=
    Nat.mul_pos hq (prod_pos fun i _ => (hp i _ (y i).property).pos)
  have hτ : 0 < Real.exp η := Real.exp_pos η
  have hτtwo : Real.exp η < 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hηlog
  have hηone : η ≤ 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  have hcancel : ∀ y : (i : {i // i ∉ I}) → P i,
      ((primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)).Nonempty →
      ∀ m n : ℕ, 0 < m → 0 < n →
        f ((q * ∏ i, (y i).val) * m) * g ((q * ∏ i, (y i).val) * n) = f m * g n := by
    rintro y ⟨z, hz⟩
    obtain ⟨hz', he⟩ := mem_filter.mp hz
    have ht : 0 < ∏ i, (y i).val := prod_pos fun i _ => (hp i _ (y i).property).pos
    have hzpos := primeTupleSlice_pos P I hp hz'
    apply hdil _ (hu y)
    apply le_trans _ (bin_product_bound (Nat.mul_pos ht hzpos) hq hL₁ hη hηone hj (helig _ _ he))
    exact_mod_cast Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right _ hzpos)
  rw [tuplePartialProfile_prefix f g P hp hd I q hq eligible h ⌊T⌋₊ hcancel]
  have hYbound (y : (i : {i // i ∉ I}) → P i) :
      ‖positivePrefix (roughShiftProfile f g
          ((primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)) h)
          (⌊T⌋₊ / (q * ∏ i, (y i).val)) /
        ((⌊T⌋₊ / (q * ∏ i, (y i).val) : ℕ) : ℂ)‖ ≤ C * L ^ (-201 / 200 : ℝ) := by
    let u := q * ∏ i, (y i).val
    let Z := (primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)
    change ‖roughShiftAverage f g Z h (⌊T⌋₊ / u)‖ ≤ C * L ^ (-201 / 200 : ℝ)
    by_cases hZne : Z.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hZne
      have hz₀' := hZ y z₀ (mem_filter.mp hz₀).1 (mem_filter.mp hz₀).2
      let M := Real.exp ((j : ℝ) * η) / (q * ∏ i, ((y i).val : ℝ))
      have hu_eq : (u : ℝ) = (q : ℝ) * ∏ i, ((y i).val : ℝ) := by
        dsimp only [u]; push_cast; rfl
      have hMhalf : (1 / 2 : ℝ) ≤ M := by
        have he1 : (1 : ℝ) ≤ Real.exp (L ^ (199 / 200 : ℝ)) :=
          Real.one_le_exp (Real.rpow_nonneg hLp.le _)
        have hzle : (1 : ℝ) ≤ Real.exp η * M := he1.trans (hz₀'.2.2.1.trans hz₀'.2.1)
        nlinarith
      have hYeq : T / (u : ℝ) = X * M := by
        rw [hT, hu_eq]; dsimp only [M]; ring
      have hYlo : X / 2 ≤ T / (u : ℝ) := by
        rw [hYeq]
        nlinarith
      have hYhi : T / (u : ℝ) ≤ X * Real.exp (200 * L) := by
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu y
        have hjhi : (j : ℝ) * η ≤ 100 * L := ((mem_paddingBinIndices_iff L η j hη).mp hj).2
        calc
          T / (u : ℝ) ≤ T / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hu1
          _ = X * Real.exp ((j : ℝ) * η) := by rw [div_one, hT]
          _ ≤ X * Real.exp (200 * L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hXpos.le
      have hfloor_eq : ⌊T⌋₊ / u = ⌊T / (u : ℝ)⌋₊ := (Nat.floor_div_natCast T u).symm
      rw [hfloor_eq]
      exact hb X (T / (u : ℝ)) M (Real.exp η) hXexp hYlo hYhi hτ hτtwo f g hf hg hwin Z
        (fun z hz => hZ y z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
    · have he : Z = ∅ := not_nonempty_iff_eq_empty.mp hZne
      rw [he]
      simp only [roughShiftAverage, roughShiftProfile, sum_empty, positivePrefix, sum_const_zero,
        zero_div, norm_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg hLp.le _)
  have he := indexed_rescaled_prefix_bound
    (fun y : (i : {i // i ∉ I}) → P i => q * ∏ i, (y i).val)
    (fun y => roughShiftProfile f g
      ((primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)) h)
    ⌊T⌋₊ (C * L ^ (-201 / 200 : ℝ)) hTN (by positivity) hu hYbound
  simpa only [Nat.cast_mul, Nat.cast_prod, retained_tuple_reciprocal_sum] using he

private lemma bin_partial_error_sum_bound_weak (L η C S V : ℝ) (J : ℕ)
    (hL : 1 ≤ L) (hη : 0 < η) (hηone : η ≤ 1)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hV : 0 ≤ V)
    (F : ℤ → ℂ)
    (hF : ∀ j ∈ paddingBinIndices L η,
      ‖F j‖ ≤ C * L ^ (-201 / 200 : ℝ) * (2 : ℝ) ^ J * S * V) :
    ∑ j ∈ paddingBinIndices L η, ‖F j‖ ≤
      (101 * C) * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 200 : ℝ) * S * V := by
  have hLp : 0 < L := by linarith
  calc
    _ ≤ ∑ _j ∈ paddingBinIndices L η,
        C * L ^ (-201 / 200 : ℝ) * (2 : ℝ) ^ J * S * V :=
      sum_le_sum hF
    _ = ((paddingBinIndices L η).card : ℝ) *
        (C * L ^ (-201 / 200 : ℝ) * (2 : ℝ) ^ J * S * V) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (101 * L / η) *
        (C * L ^ (-201 / 200 : ℝ) * (2 : ℝ) ^ J * S * V) :=
      mul_le_mul_of_nonneg_right (paddingBinIndices_card_linear L η hL hη hηone)
        (by positivity)
    _ = _ := by
      have hp : L * L ^ (-201 / 200 : ℝ) = L ^ (-1 / 200 : ℝ) := by
        calc
          _ = L ^ (1 : ℝ) * L ^ (-201 / 200 : ℝ) := by rw [Real.rpow_one]
          _ = L ^ ((1 : ℝ) + (-201 / 200)) := (Real.rpow_add hLp _ _).symm
          _ = _ := by norm_num
      calc
        _ = (101 * C) * η⁻¹ * (2 : ℝ) ^ J *
            (L * L ^ (-201 / 200 : ℝ)) * S * V := by ring
        _ = _ := by rw [hp]

private lemma quantitative_canonical_nonraw_bin_weak (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (h : ℕ) (hh : 0 < h) (E : Finset ℕ)
    (W : ℝ) (hW : 1 ≤ W) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (X : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ X →
      ∀ (η : ℝ), 0 < η → η < Real.log 2 →
      ∀ (j : ℤ), j ∈ paddingBinIndices L η →
      ∀ f g : ℕ → ℂ, OneBounded f → OneBounded g → Dilation f g L → WeakWindowBound f B X L →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → actualPaddingBin η (Real.log d) j q) →
      ‖tupleNonrawBin f g P R actualPaddingCoefficient eligible h
          (X * Real.exp ((j : ℝ) * η))‖ ≤
        C * L ^ (-201 / 200 : ℝ) * (2 : ℝ) ^ J * paddingTiltNormalizer Q *
          ∏ i, primeHarmonicMass (P i) := by
  obtain ⟨C, hC, hquant⟩ := partial_tuple_bin_weak hM h hh B hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hquant, hP.eventually_canonical_tuple_slices E W hW,
    hP.eventually_actual_pool_masses E W hW,
    eventually_ge_atTop (1000 : ℝ)] with L hquant hs hm hL
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  have hLp : 0 < L := by linarith
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) :=
    centeredPrimeBands_disjoint _ _ _ _ (Real.rpow_nonneg hLp.le _) (by linarith)
  have hmass : ∀ i, 1 ≤ primeHarmonicMass (P i) := fun i => (hm.2.1 i).1
  intro X hX η hη hηlog j hj f g hf hg hdil hwindow eligible helig
  let T := X * Real.exp ((j : ℝ) * η)
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
  have hXone : 1 ≤ X := (Real.one_le_exp (by positivity)).trans hX
  have hTone : 1 ≤ T := hXone.trans (bin_cutoff_ge L η X hη hXpos.le j hj)
  have hqprime (q : ℕ) (hq : q ∈ R) : q ∈ retainedPrimeDivisors Q := (mem_filter.mp hq).1
  have hqb (q : ℕ) (hq : q ∈ R) : 0 < q :=
    retainedPrimeDivisor_pos Q (fun _ hp => paddingPrimeSupply_prime hp) (hqprime q hq)
  have hbound (q : ℕ) (hq : q ∈ R)
      (I : Finset (Fin J)) (hI : I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty) :
      ‖positivePrefix (tuplePartialProfile f g P I q eligible h) ⌊T⌋₊ /
          (⌊T⌋₊ : ℂ)‖ ≤
        (C * L ^ (-201 / 200 : ℝ)) *
          ((1 / (q : ℝ)) * ∏ i : {i // i ∉ I}, primeHarmonicMass (P i)) := by
    apply hquant J P hp hd I q X T η j (hqb q hq) hX hη hηlog hj rfl
      f g hf hg hdil hwindow eligible helig
    intro y z hz he
    have htp : 0 < ∏ i, (y i).val := prod_pos fun i _ => (hp i _ (y i).property).pos
    have hzp := primeTupleSlice_pos P I hp hz
    have hwin := partial_bin_window q _ z (hqb q hq) htp hzp η j (helig _ _ he)
    have hr := hs.2 I (mem_filter.mp hI).2 z hz
    exact ⟨by simpa only [Nat.cast_mul, Nat.cast_prod] using hwin.1,
      by simpa only [Nat.cast_mul, Nat.cast_prod] using hwin.2, hr.1, hr.2.1, hr.2.2⟩
  have hb := partial_centering_sum_bound f g P hp hd hmass R actualPaddingCoefficient
    (fun _ _ => by unfold actualPaddingCoefficient; positivity)
    (fun q hq i p hp => paddingPrimeDivisor_coprime_centered E _ W L J (hqprime q hq) i hp)
    eligible h ⌊T⌋₊ (C * L ^ (-201 / 200 : ℝ)) (by positivity) hbound
  have hS : (∑ q ∈ R, actualPaddingCoefficient q / (q : ℝ)) ≤ paddingTiltNormalizer Q := by
    rw [paddingTiltNormalizer_eq_divisor_sum Q (fun _ hp => paddingPrimeSupply_prime hp)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by
      unfold actualPaddingCoefficient; positivity)
  apply (tupleNonrawBin_real_denominator f g P R actualPaddingCoefficient eligible h T hTone).trans
  apply hb.trans
  gcongr
  exact prod_nonneg fun i _ => zero_le_one.trans (hmass i)

private lemma quantitative_canonical_centering_bins_weak (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (h : ℕ) (hh : 0 < h) (E : Finset ℕ)
    (W : ℝ) (hW : 1 ≤ W) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (X : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ X →
      ∀ (η : ℝ), 0 < η → η < Real.log 2 →
      ∀ f g : ℕ → ℂ, OneBounded f → OneBounded g →
        Dilation f g L → WeakWindowBound f B X L →
      ∑ j ∈ paddingBinIndices L η,
        ‖tupleNonrawBin f g P R actualPaddingCoefficient (numericalBinEligible L η j) h
          (X * Real.exp ((j : ℝ) * η))‖ ≤
        C * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 200 : ℝ) * paddingTiltNormalizer Q *
          ∏ i, primeHarmonicMass (P i) := by
  obtain ⟨C, hC, hb⟩ := quantitative_canonical_nonraw_bin_weak hP hM h hh E W hW B hB
  refine ⟨101 * C, mul_pos (by norm_num) hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  dsimp only
  intro X hX η hη hηlog f g hf hg hdil hwindow
  have hlog : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  have hηone : η ≤ 1 := hηlog.le.trans hlog.le
  apply bin_partial_error_sum_bound_weak L η C _ _ _ hL hη hηone hC.le
    (paddingTiltNormalizer_pos _).le (prod_nonneg fun i _ => by unfold primeHarmonicMass; positivity)
  intro j hj
  exact hb X hX η hη hηlog j hj f g hf hg hdil hwindow
    (numericalBinEligible L η j) (numericalBinEligible_bin L η j)

private lemma smooth_centering_assembly_weak (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (h : ℕ) (hh : 0 < h) (E : Finset ℕ)
    (W : ℝ) (hW : 1 ≤ W) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ _hL : 1 ≤ L,
      ∀ X : ℝ, Real.exp (L ^ (1000 : ℝ)) ≤ X →
      ∀ η : ℝ, 0 < η → η < Real.log 2 →
      ∀ f g : ℕ → ℂ, OneBounded f → OneBounded g →
      Dilation f g L → WeakWindowBound f B X L →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let S₀ := totalPaddingBinMass (primeTupleDivisors P) Q L η
      ‖(∑ j ∈ paddingBinIndices L η, canonicalRawBin f g h E W L η X j) -
          (S₀ : ℂ) * smoothMean f g h X‖ ≤
        C * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 200 : ℝ) * paddingTiltNormalizer Q *
          (∏ i, primeHarmonicMass (P i)) + S₀ * (2 * η + 1 / X) := by
  obtain ⟨C, hC, hb⟩ := quantitative_canonical_centering_bins_weak hP hM h hh E W hW B hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro hL X hX η hη hηlog f g hf hg hdil hwin
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let D := primeTupleDivisors P
  let S₀ := totalPaddingBinMass D Q L η
  let bins := paddingBinIndices L η
  let T := fun j : ℤ => X * Real.exp ((j : ℝ) * η)
  let F := smoothMean f g h X
  let raw := fun j => canonicalRawBin f g h E W L η X j
  let full := fun j => fullNumericalBin D R L η j f g h (T j)
  let err := fun j => tupleNonrawBin f g P R actualPaddingCoefficient
    (numericalBinEligible L η j) h (T j)
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) := centeredPrimeBands_disjoint _ _ _ _
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
  have hq : ∀ p ∈ Q, p.Prime := fun _ hp => paddingPrimeSupply_prime hp
  have hR : ∀ q ∈ R, 0 < q := fun q hq' =>
    retainedPrimeDivisor_pos Q hq (mem_filter.mp hq').1
  have hD : ∀ d ∈ D, 0 < d := by
    intro d hd'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd'
    exact prod_pos fun i _ => (hp i _ (x i).property).pos
  have hident (j : ℤ) : raw j - full j = err j :=
    weighted_uncut_sub_full_bin P hp hd R hR L η j h f g hh (T j)
  have hsum : (∑ j ∈ bins, raw j) - (∑ j ∈ bins, full j) = ∑ j ∈ bins, err j := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => hident j)
  have he := hb X hX η hη hηlog f g hf hg hdil hwin
  have hηone : η ≤ 1 :=
    hηlog.le.trans ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans
      (by norm_num))
  have hfull : ‖(∑ j ∈ bins, full j) - (S₀ : ℂ) * F‖ ≤ S₀ * (2 * η + 1 / X) :=
    fullNumericalBins_error D Q hD hq L η X hL
      ((Real.exp_pos _).trans_le hX) hη hηone f g h hf hg hdil
  change ‖(∑ j ∈ bins, raw j) - (S₀ : ℂ) * F‖ ≤ _
  have ht := norm_add_le ((∑ j ∈ bins, raw j) - (∑ j ∈ bins, full j))
    ((∑ j ∈ bins, full j) - (S₀ : ℂ) * F)
  rw [sub_add_sub_cancel, hsum] at ht
  exact ht.trans (add_le_add ((norm_sum_le _ _).trans he) hfull)

private lemma quantitative_small_term_weak (L W : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W) :
    let J := primeSupplyCount W L
    Real.exp (J : ℝ) * (2 : ℝ) ^ J * L ^ (-1 / 200 : ℝ) ≤ Real.exp (-(J : ℝ)) := by
  dsimp only
  let J := primeSupplyCount W L
  have hLp : 0 < L := by linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hj := primeSupplyCount_mul_bound W L (by linarith) hL
  have h6 : 6 * (J : ℝ) ≤ (J : ℝ) * (6 * W) := by nlinarith
  have hlogtwo : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have htwo : (J : ℝ) * Real.log 2 ≤ J := by nlinarith
  rw [two_pow_eq_exp, Real.rpow_def_of_pos hLp, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem smooth_fixed_scale_weak :
    ∃ (A : ℕ) (W : ℝ), 10000 ≤ A ∧ 10 ≤ W ∧
      ∀ (h : ℕ), 0 < h → ∀ B : ℝ, 0 < B →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ X : ℝ, Real.exp (L ^ A) ≤ X →
      ∀ f g : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
        Dilation f g L → WeakWindowBound f B X L →
        ‖smoothMean f g h X‖ ≤ C * Real.exp (-(primeSupplyCount W L : ℝ)) := by
  have hP := modFiveThetaInput_uncond
  have hBr := bravermanDepth22Input
  have hM := primeReciprocalInput_uncond
  obtain ⟨As, W, hAs, hW, hs⟩ := eventually_retained_weighted_saving hP hBr
  obtain ⟨Ad, hAd, hd⟩ := hBr.eventually_canonical_shifted_source_deletion_uniform hP
  let A := As + Ad + 10000
  have hA10000 : 10000 ≤ A := by dsimp only [A]; omega
  have hA1000 : 1000 ≤ A := by dsimp only [A]; omega
  have hWone : 1 ≤ W := by linarith
  refine ⟨A, W, hA10000, hW, ?_⟩
  intro h hh B hB
  let E := h.primeFactors
  have hE : ∀ p, p.Prime → p ∣ h → p ∈ E :=
    fun _ hp hdvd => Nat.mem_primeFactors.mpr ⟨hp, hdvd, hh.ne'⟩
  obtain ⟨Cd, hCd, hd⟩ := hd h E hE W 3 hW (by norm_num)
  obtain ⟨Cc, hCc, hc⟩ := smooth_centering_assembly_weak hP hM h hh E W hWone B hB
  let Cs : ℝ := 324 * (1212 * Real.exp 1 + 606)
  refine ⟨Cs + 4 * Cd + 2 * Cc + 19, by dsimp only [Cs]; positivity, ?_⟩
  filter_upwards [hs h hh E hE, hd, hc,
    hP.eventually_canonical_retained_mass E W hWone,
    eventually_quantitative_final_windows W (by linarith),
    eventually_rare_error_saving W hWone,
    eventually_ge_atTop (101 : ℝ)] with L hs hd hc hm hw hr hlarge
  intro X hX f g hf hg hdil hwin
  have hL : 1 ≤ L := by linarith
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let S := paddingTiltNormalizer Q
  let V := ∏ i, primeHarmonicMass (P i)
  let M := S * V
  let S₀ := totalPaddingBinMass (primeTupleDivisors P) Q L η
  let bins := paddingBinIndices L η
  let eligible := numericalBinEligible L η
  let T := fun j : ℤ => X * Real.exp ((j : ℝ) * η)
  let N := fun j : ℤ => ⌊T j⌋₊
  let v := fun j : ℤ => (N j : ℂ) / (T j : ℂ)
  let raw := ∑ j ∈ bins, v j * canonicalUncutPrefix f g h E W L (eligible j) (N j)
  let retained := ∑ j ∈ bins,
    v j * canonicalRetainedPrefix f g h E W L (eligible j) hL hWone
      hE (N j)
  let cost := fun site => canonicalShiftedSourceDeletion h E W L η (Real.exp (4 * J))
    hL hWone hE bins (fun d => Real.log d) eligible site (fun _ => 1) N
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg J))
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
  have hwindow := hw.2.2.2.2 A hA1000 X hX
  have hN (A' : ℕ) (hA' : A' ≤ A) (j : ℤ) (hj : j ∈ bins) :
      Real.exp (L ^ A' / 2) ≤ (N j : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL hA') (by norm_num))).trans (hwindow.2 j hj)
  have hv : ∀ j ∈ bins, ‖v j‖ ≤ 1 := by
    intro j _
    exact floor_cutoff_weight_norm_le (T j) (mul_pos hXpos (Real.exp_pos _))
  have he : ∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q := by
    intro j hj d q hdq
    exact numericalBinEligible_pair L η hη j hj d q hdq
  have hb : ∀ j ∈ bins, ∀ d q, eligible j d q →
      actualPaddingBin η (Real.log d) j q := by
    intro j _ d q hdq
    exact numericalBinEligible_bin L η j d q hdq
  have hbins : (bins.card : ℝ) ≤ Real.exp (3 * Real.log L) :=
    paddingBinIndices_card_polynomial L W hlarge hWone
  have hm' := hm hL η hη
  have hV : 1 ≤ V := (one_le_pow₀ hWone).trans hm'.1
  have hM' : 0 < M := mul_pos (paddingTiltNormalizer_pos Q) (by linarith)
  have hmass : M / 2 ≤ S₀ := hm'.2
  have hS₀ : 0 < S₀ := (half_pos hM').trans_le hmass
  have hret : ‖retained‖ / S₀ ≤ Cs * η :=
    hs hL N v (hN As (by dsimp only [A]; omega)) hv f g hf hg
  have hdelete : ‖raw - retained‖ ≤ cost (fun _ _ _ => 0) +
      cost (fun _ d q => (h * q * d : ℕ)) :=
    canonical_weighted_correlation_deletion f g hf hg h E W L η hL hWone
      hE bins (fun d => Real.log d) eligible N v hb hv
  have hd' (site : ℤ → ℕ → ℕ → ℤ) : cost site / M ≤ (Cd + 4) * η := by
    have hx := hd hL η (Real.exp (4 * J)) hη hηone (Real.exp_pos _) bins
      (fun d => Real.log d) eligible hbins he hb site (fun _ => 1) N
      (hN Ad (by dsimp only [A]; omega))
    exact hx.trans (quantitative_deletion_small L W Cd J hL hWone hCd.le
      (primeSupplyCount_final_budget L W hL hWone) hr)
  have hdel : ‖raw - retained‖ ≤ 2 * M * ((Cd + 4) * η) := by
    have h₁ := (div_le_iff₀ hM').mp (hd' (fun _ _ _ => 0))
    have h₂ := (div_le_iff₀ hM').mp (hd' (fun _ d q => (h * q * d : ℕ)))
    have h12 : ‖raw - retained‖ ≤ (Cd + 4) * η * M + (Cd + 4) * η * M :=
      hdelete.trans (add_le_add h₁ h₂)
    linarith only [h12]
  have hcenter : ‖raw - (S₀ : ℂ) * smoothMean f g h X‖ ≤
      Cc * η * M + S₀ * (2 * η + 1 / X) := by
    have hx := hc hL X hwindow.1 η hη hw.2.2.2.1 f g
      (fun n _ => hf n) (fun n _ => hg n) hdil hwin
    change ‖raw - (S₀ : ℂ) * smoothMean f g h X‖ ≤
      Cc * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 200 : ℝ) * S * V + S₀ * (2 * η + 1 / X) at hx
    have hsmall : Real.exp (J : ℝ) * (2 : ℝ) ^ J * L ^ (-1 / 200 : ℝ) ≤ η :=
      quantitative_small_term_weak L W hL hWone
    have hinv : η⁻¹ = Real.exp (J : ℝ) := by
      dsimp only [η]
      rw [Real.exp_neg, inv_inv]
    rw [← hinv] at hsmall
    have hcsmall := mul_le_mul_of_nonneg_left hsmall hCc.le
    have hcsmall' := mul_le_mul_of_nonneg_right hcsmall hM'.le
    have hprod_eq : Cc * (η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 200 : ℝ)) * M =
        Cc * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 200 : ℝ) * S * V := by
      dsimp only [M]
      ring
    rw [hprod_eq] at hcsmall'
    linarith only [hx, hcsmall']
  exact correlation_normalized_bound raw retained (smoothMean f g h X)
    S₀ M η Cs Cd Cc (1 / X) hS₀ hM'.le hη.le (by dsimp only [Cs]; positivity)
    hCd.le hCc.le hmass (reciprocal_cutoff_saving L W X A hL hWone (by omega) hX)
    hret hdel hcenter

end SmoothTriplesWeakShortWindow

theorem Conjectures.Erdos.SmoothTriplesDilationPairDecayWeakShortWindow : (by
  classical
  exact ∃ (A : ℕ) (ζ : ℝ), 10000 ≤ A ∧ 0 < ζ ∧
    ∀ h : ℕ, 0 < h → ∀ B : ℝ, 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ X : ℝ, Real.exp (L ^ A) ≤ X →
    ∀ f g : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
    (∀ k : ℕ, 0 < k → (k : ℝ) ≤ Real.exp (102 * L) →
      ∀ m n : ℕ, 0 < m → 0 < n → f (k*m) * g (k*n) = f m * g n) →
    (∀ (Y : ℝ) (D : ℕ), X/2 ≤ Y → Y ≤ X * Real.exp (200*L) →
      Real.exp (L ^ (199/200 : ℝ)) / 2 ≤ (D : ℝ) → (D : ℝ) ≤ Real.exp (2*L) →
      ∀ α : ℝ, (∑ v ∈ Finset.Icc 1 ⌊Y⌋₊, ‖∑ m ∈ Finset.Icc 1 D,
        f (v+m) * Complex.exp (((2*Real.pi*α*(m : ℝ) : ℝ) : ℂ)*Complex.I)‖) ≤
        B * Y * (D : ℝ) * L ^ (-2/25 : ℝ)) →
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * g (n+h)‖ ≤ C * X * L ^ (-ζ)) := by
  classical
  obtain ⟨A, W, hA, hW, hscale⟩ := SmoothTriplesWeakShortWindow.smooth_fixed_scale_weak
  have hWp : 0 < W := by linarith
  let ζ : ℝ := 1 / (1200 * W)
  refine ⟨A, ζ, hA, by dsimp only [ζ]; positivity, ?_⟩
  intro h hh B hB
  obtain ⟨C₀, hC₀, hmean⟩ := hscale h hh B hB
  refine ⟨C₀ * Real.exp 1, by positivity, ?_⟩
  filter_upwards [hmean, Filter.eventually_ge_atTop (1 : ℝ)] with L hmean hL
  intro X hX f g hf hg hdil hwin
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
  have hsm := hmean X hX f g hf hg hdil hwin
  have hsav := DyadicChowlaOai007.TwoPointCorrelations.primeSupplyCount_saving L W hL hWp
  have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * g (n + h)) =
      DyadicChowlaOai007.TwoPointCorrelations.positivePrefix (fun n => f n * g (n + h)) ⌊X⌋₊ := by
    unfold DyadicChowlaOai007.TwoPointCorrelations.positivePrefix
    rw [show Finset.Icc 1 ⌊X⌋₊ = Finset.Ico 1 (⌊X⌋₊ + 1) by ext; simp,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm 1 i]
  have hnorm_eq : ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * g (n + h)‖ =
      X * ‖DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge.smoothMean f g h X‖ := by
    rw [hsum_eq, DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge.smoothMean,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXpos,
      mul_div_cancel₀ _ hXpos.ne']
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * g (n + h)‖ =
        X * ‖DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge.smoothMean f g h X‖ := hnorm_eq
    _ ≤ X * (C₀ * (Real.exp 1 * L ^ (-(1 / (1200 * W)) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hsm.trans (mul_le_mul_of_nonneg_left hsav hC₀.le)) hXpos.le
    _ = (C₀ * Real.exp 1) * X * L ^ (-ζ) := by
        dsimp only [ζ]
        ring
