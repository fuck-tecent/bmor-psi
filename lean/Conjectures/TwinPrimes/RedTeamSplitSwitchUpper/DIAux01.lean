import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack40
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack42
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack53
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBasic00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIProbe00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ClassicalDI.Tests.LevelFourier
section
namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial

open scoped Topology ContDiff FourierTransform

set_option maxHeartbeats 1600000 in
lemma levelWeight_iteratedDeriv_compact (j : ℕ) : HasCompactSupport (iteratedDeriv j levelWeight) := by
  induction j with
  | zero => exact levelWeight_hasCompactSupport
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

set_option maxHeartbeats 1600000 in
lemma levelWeight_iteratedDeriv_integrable (j : ℕ) : Integrable (iteratedDeriv j levelWeight) :=
  (ContDiff.continuous_iteratedDeriv j levelWeight_contDiff (by simp)).integrable_of_hasCompactSupport
    (levelWeight_iteratedDeriv_compact j)

set_option maxHeartbeats 1600000 in
lemma levelWeight_integrable : Integrable levelWeight := levelWeight_iteratedDeriv_integrable 0

set_option maxHeartbeats 1600000 in
lemma levelWeight_fourier_integrable : Integrable (𝓕 levelWeight) := by
  let W := levelWeight_hasCompactSupport.toSchwartzMap levelWeight_contDiff
  simpa only [SchwartzMap.fourier_coe] using (𝓕 W).integrable

set_option maxHeartbeats 1600000 in
def levelFourierDensity (s : ℝ) : ℂ := angularFourierDensity levelWeight s

set_option maxHeartbeats 1600000 in
theorem levelFourierDensity_integrable : Integrable levelFourierDensity :=
  angularFourierDensity_integrable levelWeight_fourier_integrable

set_option maxHeartbeats 1600000 in
theorem levelFourierDensity_continuous : Continuous levelFourierDensity :=
  continuous_angularFourierDensity levelWeight_integrable

set_option maxHeartbeats 1600000 in
def levelFourierBudget (n : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 + (2 * Real.pi) ^ n) *
    ((∫ d : ℝ, ‖levelWeight d‖) + ((2 * Real.pi) ^ n)⁻¹ *
      ∫ d : ℝ, ‖iteratedDeriv n levelWeight d‖)

set_option maxHeartbeats 1600000 in
theorem levelFourierDensity_weighted_bound (n : ℕ) (s : ℝ) :
    (1 + |s| ^ n) * ‖levelFourierDensity s‖ ≤ levelFourierBudget n := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hfreq := Real.one_add_pow_mul_norm_fourier_le
    (levelWeight_contDiff.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞))
    (fun j _ => levelWeight_iteratedDeriv_integrable j) (s / c)
  have habs : |s| ^ n = c ^ n * |s / c| ^ n := by
    rw [abs_div, abs_of_pos hc, div_pow]
    field_simp
  have hpoly : 1 + |s| ^ n ≤ (1 + c ^ n) * (1 + |s / c| ^ n) := by
    rw [habs]
    nlinarith [pow_nonneg hc.le n, pow_nonneg (abs_nonneg (s / c)) n]
  change (1 + |s| ^ n) * ‖(1 / c : ℝ) • 𝓕 levelWeight (s / c)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hc)]
  calc
    _ ≤ ((1 + c ^ n) * (1 + |s / c| ^ n)) * ((1 / c) * ‖𝓕 levelWeight (s / c)‖) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = ((1 / c) * (1 + c ^ n)) * ((1 + |s / c| ^ n) * ‖𝓕 levelWeight (s / c)‖) := by ring
    _ ≤ ((1 / c) * (1 + c ^ n)) *
        ((∫ d : ℝ, ‖levelWeight d‖) + (c ^ n)⁻¹ * ∫ d : ℝ, ‖iteratedDeriv n levelWeight d‖) :=
      mul_le_mul_of_nonneg_left hfreq (by positivity)
    _ = _ := rfl

set_option maxHeartbeats 1600000 in
theorem levelFourierBudget_ten_le : levelFourierBudget 10 ≤ (10 : ℝ) ^ (30 : ℕ) := by
  have hc : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc0 : 0 < 2 * Real.pi := by positivity
  have hi : 1 / (2 * Real.pi) ≤ 1 := (div_le_one hc0).mpr hc
  have hp : (2 * Real.pi) ^ 10 ≤ (8 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
  have hinv : ((2 * Real.pi) ^ 10)⁻¹ ≤ 1 := by
    exact (inv_le_one₀ (pow_pos hc0 10)).mpr (one_le_pow₀ hc)
  have h0 := levelWeight_deriv_l1_bound 0 (by norm_num : 0 ≤ 12)
  have h8 := levelWeight_deriv_l1_bound 10 (by norm_num : 10 ≤ 12)
  norm_num only [pow_zero, mul_one, iteratedDeriv_zero] at h0
  unfold levelFourierBudget
  calc
    _ ≤ 1 * (1 + (8 : ℝ) ^ 10) * (2 + 1 * (2 * (100 : ℝ) ^ 10)) := by gcongr
    _ ≤ _ := by norm_num

set_option maxHeartbeats 1600000 in
theorem levelFourierDensity_eighth_integrable :
    Integrable (fun s : ℝ => (1 + |s|) ^ 8 * ‖levelFourierDensity s‖) := by
  have hm : Continuous (fun s : ℝ => (1 + |s|) ^ 8 * ‖levelFourierDensity s‖) :=
    ((continuous_const.add continuous_abs).pow 8).mul levelFourierDensity_continuous.norm
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 9 * levelFourierBudget 10)).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  have hpow : (1 + |s|) ^ 10 ≤ (2 : ℝ) ^ 9 * (1 + |s| ^ 10) := by
    simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 10
  calc
    _ ≤ (1 + |s|) ^ 10 * ‖levelFourierDensity s‖ := by
      rw [show (10 : ℕ) = 8 + 2 by norm_num, pow_add]
      nlinarith [mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 8) (norm_nonneg (levelFourierDensity s)))]
    _ ≤ ((2 : ℝ) ^ 9 * (1 + |s| ^ 10)) * ‖levelFourierDensity s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (levelFourierDensity_weighted_bound 10 s) (by positivity)

set_option maxHeartbeats 1600000 in
theorem levelFourierDensity_eighth_moment_le :
    (∫ s : ℝ, (1 + |s|) ^ 8 * ‖levelFourierDensity s‖) ≤ (10 : ℝ) ^ (35 : ℕ) := by
  have hpoint (s : ℝ) : (1 + |s|) ^ 8 * ‖levelFourierDensity s‖ ≤
      ((2 : ℝ) ^ 9 * (10 : ℝ) ^ (30 : ℕ)) * (1 + s ^ 2)⁻¹ := by
    apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
    have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    have hpow : (1 + |s|) ^ 10 ≤ (2 : ℝ) ^ 9 * (1 + |s| ^ 10) := by
      simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 10
    have hh := (levelFourierDensity_weighted_bound 10 s).trans levelFourierBudget_ten_le
    calc
      _ ≤ (1 + |s|) ^ 10 * ‖levelFourierDensity s‖ := by
        rw [show (10 : ℕ) = 8 + 2 by norm_num, pow_add]
        nlinarith [mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 8) (norm_nonneg (levelFourierDensity s)))]
      _ ≤ ((2 : ℝ) ^ 9 * (1 + |s| ^ 10)) * ‖levelFourierDensity s‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by positivity)
  calc
    _ ≤ ∫ s : ℝ, ((2 : ℝ) ^ 9 * (10 : ℝ) ^ (30 : ℕ)) * (1 + s ^ 2)⁻¹ :=
      integral_mono levelFourierDensity_eighth_integrable (integrable_inv_one_add_sq.const_mul _) hpoint
    _ = ((2 : ℝ) ^ 9 * (10 : ℝ) ^ (30 : ℕ)) * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ _ := by nlinarith [Real.pi_lt_four]

end

end Erdos287.ClassicalDI.Tests
end

-- Adapted from Erdos287.ClassicalDI.Tests.Support
section
namespace Erdos287.ClassicalDI.Tests

noncomputable section

open Set

set_option maxHeartbeats 2600000 in
theorem exp_density_radius_le : Real.exp (17 / 100 : ℝ) ≤ 5 / 4 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have hh : (17 / 100 : ℝ) ≤ Real.log (5 / 4) := by norm_num at h; linarith
  exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log (by norm_num))

set_option maxHeartbeats 2600000 in
theorem phi_support {Y x : ℝ} (hY : 1 ≤ Y) (hx : phi Y x ≠ 0) :
    1 / (1250 * Y) ≤ x ∧ x ≤ 1 / (800 * Y) := by
  have hx0 := (phi_support_bounds hY hx).1
  have hp : density (Real.log x + Real.log (1000 * Y)) ≠ 0 := by
    simpa only [phi, if_pos hx0] using hx
  have hs := density_support hp
  have hY0 : 0 < Y := by linarith
  have heq : Real.exp (Real.log x + Real.log (1000 * Y)) = 1000 * (Y * x) := by
    rw [Real.exp_add, Real.exp_log hx0, Real.exp_log (by positivity : 0 < 1000 * Y)]
    ring
  have hu : Real.exp (Real.log x + Real.log (1000 * Y)) ≤ 5 / 4 :=
    (Real.exp_le_exp.mpr hs.2).trans exp_density_radius_le
  have hl : (4 / 5 : ℝ) ≤ Real.exp (Real.log x + Real.log (1000 * Y)) := by
    have hi : (4 / 5 : ℝ) ≤ Real.exp (-(17 / 100 : ℝ)) := by
      rw [Real.exp_neg]
      have h := one_div_le_one_div_of_le (Real.exp_pos _) exp_density_radius_le
      norm_num at h
      exact h
    exact hi.trans (Real.exp_le_exp.mpr hs.1)
  rw [heq] at hl hu
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 1250 * Y)).mpr
    nlinarith
  · apply (le_div_iff₀ (by positivity : 0 < 800 * Y)).mpr
    nlinarith

set_option maxHeartbeats 2600000 in
theorem levelWeight_dyadic_one {L l : ℝ} (hL : 0 < L) (hl : L ≤ l) (hl' : l ≤ 2 * L) :
    levelWeight (Real.log (l / L)) = 1 := by
  have hl0 : 0 < l := hL.trans_le hl
  apply levelWeight_eq_one
  · exact Real.log_nonneg ((le_div_iff₀ hL).mpr (by simpa only [one_mul] using hl))
  · apply (Real.log_le_iff_le_exp (div_pos hl0 hL)).mpr
    exact ((div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hl')).trans Real.exp_one_gt_two.le

set_option maxHeartbeats 2600000 in
theorem levelWeight_level_support {L l : ℝ} (hL : 0 < L) (hl : 0 < l)
    (hw : levelWeight (Real.log (l / L)) ≠ 0) : L / 3 ≤ l ∧ l ≤ 9 * L := by
  obtain ⟨hlo, hhi⟩ := levelWeight_support hw
  have hp : 0 < l / L := div_pos hl hL
  have hlo' := Real.exp_le_exp.mpr hlo
  have hhi' := Real.exp_le_exp.mpr hhi
  rw [Real.exp_log hp] at hlo' hhi'
  have he2 : Real.exp (2 : ℝ) ≤ 9 := by
    have he : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 : ℝ)]
  have he1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos (1 : ℝ)) Real.exp_one_lt_three.le
  exact ⟨by have hh := (le_div_iff₀ hL).mp (he1.trans hlo'); linarith,
    by have hh := (div_le_iff₀ hL).mp (hhi'.trans he2); linarith⟩

set_option maxHeartbeats 2600000 in
theorem source_modulus_product {l c P Y n m : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hP : 0 < P) (hY : 1 ≤ Y) (hn : P ≤ n) (hn' : n ≤ 2 * P) (hm : P ≤ m) (hm' : m ≤ 2 * P)
    (hφ : phi Y (4 * Real.pi * Real.sqrt (n * m) / (l * c)) ≠ 0) :
    9000 * (P * Y) ≤ l * c ∧ l * c ≤ 32000 * (P * Y) := by
  have hY0 : 0 < Y := by linarith
  have hn0 : 0 < n := hP.trans_le hn
  have hm0 : 0 < m := hP.trans_le hm
  have hs : P ≤ Real.sqrt (n * m) ∧ Real.sqrt (n * m) ≤ 2 * P := by
    have he := Real.sq_sqrt (mul_pos hn0 hm0).le
    have hp : P * P ≤ n * m := mul_le_mul hn hm hP.le hn0.le
    have hp' : n * m ≤ (2 * P) * (2 * P) := mul_le_mul hn' hm' hm0.le (by positivity)
    constructor <;> nlinarith [Real.sqrt_nonneg (n * m)]
  have hb := phi_support hY hφ
  have hlo := (div_le_div_iff₀ (by positivity : 0 < 1250 * Y) (mul_pos hl hc)).mp hb.1
  have hhi := (div_le_div_iff₀ (mul_pos hl hc) (by positivity : 0 < 800 * Y)).mp hb.2
  have hπ : Real.pi ≤ (16 / 5 : ℝ) := by linarith [Real.pi_lt_d4]
  have hB0 : 12 * P ≤ 4 * Real.pi * Real.sqrt (n * m) := by
    have hh := mul_le_mul Real.pi_gt_three.le hs.1 hP.le Real.pi_pos.le
    nlinarith
  have hB1 : 4 * Real.pi * Real.sqrt (n * m) ≤ (128 / 5) * P := by
    have hh := mul_le_mul hπ hs.2 (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 16 / 5)
    nlinarith
  have hB0Y := mul_le_mul_of_nonneg_right hB0 hY0.le
  have hB1Y := mul_le_mul_of_nonneg_right hB1 hY0.le
  constructor <;> nlinarith

set_option maxHeartbeats 2600000 in
theorem source_geometric_modulus_window {L l c P Y n m : ℝ} (hL : 0 < L) (hl : 0 < l) (hc : 0 < c)
    (hP : 0 < P) (hY : 1 ≤ Y) (hn : P ≤ n) (hn' : n ≤ 2 * P) (hm : P ≤ m) (hm' : m ≤ 2 * P)
    (hw : levelWeight (Real.log (l / L)) ≠ 0)
    (hφ : phi Y (4 * Real.pi * Real.sqrt (n * m) / (l * c)) ≠ 0) :
    P * Y / L < c ∧ c ≤ 100000 * (P * Y / L) := by
  have hll := levelWeight_level_support hL hl hw
  have hprod := source_modulus_product hl hc hP hY hn hn' hm hm' hφ
  constructor
  · apply (div_lt_iff₀ hL).mpr
    have h := mul_le_mul_of_nonneg_right hll.2 hc.le
    have hPY : 0 < P * Y := mul_pos hP (by linarith)
    nlinarith [hprod.1]
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hL).mpr
    have h := mul_le_mul_of_nonneg_right hll.1 hc.le
    nlinarith [hprod.2]

end

end Erdos287.ClassicalDI.Tests
end

-- Adapted from Erdos287.ClassicalDI.Tests.DensityInversion
section
namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial

open scoped Topology FourierTransform

set_option maxHeartbeats 2600000 in
theorem densityFourierDensity_inversion (u : ℝ) :
    (∫ s : ℝ, densityFourierDensity s * Complex.exp (Complex.I * (s : ℂ) * (u : ℂ))) = densityComplex u := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  let F : ℝ → ℂ := fun s => densityFourierDensity s * Complex.exp (Complex.I * (s : ℂ) * (u : ℂ))
  have hs := congrArg (fun z : ℂ => (c : ℝ) • z) (Measure.integral_comp_mul_left F c)
  rw [abs_of_pos (inv_pos.mpr hc), smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hs
  have hpoint (t : ℝ) : (c : ℝ) • F (c * t) =
      Complex.exp ((((2 * Real.pi * (u * t) : ℝ) : ℂ)) * Complex.I) * (𝓕 densityComplex) t := by
    dsimp only [F, densityFourierDensity, angularFourierDensity]
    rw [mul_div_cancel_left₀ t hc.ne', ← smul_mul_assoc, smul_smul, mul_one_div_cancel hc.ne', one_smul]
    have he : Complex.I * ((c * t : ℝ) : ℂ) * (u : ℂ) =
        (((2 * Real.pi * (u * t) : ℝ) : ℂ)) * Complex.I := by
      dsimp only [c]
      push_cast
      ring
    rw [he, mul_comm]
  have h := densityComplex_integrable.fourierInv_fourier_eq densityComplex_fourier_integrable
    (densityComplex_contDiff.continuous.continuousAt (x := u))
  simp only [Real.fourierInv_eq', RCLike.inner_apply, conj_trivial, smul_eq_mul] at h
  change (∫ s : ℝ, F s) = _
  rw [← hs, ← integral_smul]
  simpa only [hpoint] using h

end

end Erdos287.ClassicalDI.Tests
end

-- Adapted from Erdos287.ClassicalDI.Tests.LevelInversion
section
namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial

open scoped Topology FourierTransform

set_option maxHeartbeats 2600000 in
theorem levelFourierDensity_inversion (u : ℝ) :
    (∫ s : ℝ, levelFourierDensity s * Complex.exp (Complex.I * (s : ℂ) * (u : ℂ))) = levelWeight u := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  let F : ℝ → ℂ := fun s => levelFourierDensity s * Complex.exp (Complex.I * (s : ℂ) * (u : ℂ))
  have hs := congrArg (fun z : ℂ => (c : ℝ) • z) (Measure.integral_comp_mul_left F c)
  rw [abs_of_pos (inv_pos.mpr hc), smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hs
  have hpoint (t : ℝ) : (c : ℝ) • F (c * t) =
      Complex.exp ((((2 * Real.pi * (u * t) : ℝ) : ℂ)) * Complex.I) * (𝓕 levelWeight) t := by
    dsimp only [F, levelFourierDensity, angularFourierDensity]
    rw [mul_div_cancel_left₀ t hc.ne', ← smul_mul_assoc, smul_smul, mul_one_div_cancel hc.ne', one_smul]
    have he : Complex.I * ((c * t : ℝ) : ℂ) * (u : ℂ) =
        (((2 * Real.pi * (u * t) : ℝ) : ℂ)) * Complex.I := by
      dsimp only [c]
      push_cast
      ring
    rw [he, mul_comm]
  have h := levelWeight_integrable.fourierInv_fourier_eq levelWeight_fourier_integrable
    (levelWeight_contDiff.continuous.continuousAt (x := u))
  simp only [Real.fourierInv_eq', RCLike.inner_apply, conj_trivial, smul_eq_mul] at h
  change (∫ s : ℝ, F s) = _
  rw [← hs, ← integral_smul]
  simpa only [hpoint] using h

end

end Erdos287.ClassicalDI.Tests
end

-- Adapted from Erdos287.ClassicalDI.Tests.LevelSixth
section
namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial

open scoped Topology

set_option maxHeartbeats 2600000 in
theorem levelFourierBudget_eight_le : levelFourierBudget 8 ≤ 1000000000000000000000000 := by
  have hc : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc0 : 0 < 2 * Real.pi := by positivity
  have hi : 1 / (2 * Real.pi) ≤ 1 := (div_le_one hc0).mpr hc
  have hp : (2 * Real.pi) ^ 8 ≤ (8 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
  have hinv : ((2 * Real.pi) ^ 8)⁻¹ ≤ 1 := by
    exact (inv_le_one₀ (pow_pos hc0 8)).mpr (one_le_pow₀ hc)
  have h0 := levelWeight_deriv_l1_bound 0 (by norm_num : 0 ≤ 12)
  have h8 := levelWeight_deriv_l1_bound 8 (by norm_num : 8 ≤ 12)
  norm_num only [pow_zero, mul_one, iteratedDeriv_zero] at h0
  unfold levelFourierBudget
  calc
    _ ≤ 1 * (1 + (8 : ℝ) ^ 8) * (2 + 1 * (2 * (100 : ℝ) ^ 8)) := by gcongr
    _ ≤ _ := by norm_num

set_option maxHeartbeats 2600000 in
theorem levelFourierDensity_sixth_integrable :
    Integrable (fun s : ℝ => (1 + |s|) ^ 6 * ‖levelFourierDensity s‖) := by
  have hm : Continuous (fun s : ℝ => (1 + |s|) ^ 6 * ‖levelFourierDensity s‖) :=
    ((continuous_const.add continuous_abs).pow 6).mul levelFourierDensity_continuous.norm
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 7 * levelFourierBudget 8)).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  have hpow : (1 + |s|) ^ 8 ≤ (2 : ℝ) ^ 7 * (1 + |s| ^ 8) := by
    simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 8
  calc
    _ ≤ (1 + |s|) ^ 8 * ‖levelFourierDensity s‖ := by
      rw [show (8 : ℕ) = 6 + 2 by norm_num, pow_add]
      nlinarith [mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 6) (norm_nonneg (levelFourierDensity s)))]
    _ ≤ ((2 : ℝ) ^ 7 * (1 + |s| ^ 8)) * ‖levelFourierDensity s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (levelFourierDensity_weighted_bound 8 s) (by positivity)

set_option maxHeartbeats 2600000 in
theorem levelFourierDensity_sixth_moment_le :
    (∫ s : ℝ, (1 + |s|) ^ 6 * ‖levelFourierDensity s‖) ≤ 1000000000000000000000000000000 := by
  have hpoint (s : ℝ) : (1 + |s|) ^ 6 * ‖levelFourierDensity s‖ ≤
      ((2 : ℝ) ^ 7 * 1000000000000000000000000) * (1 + s ^ 2)⁻¹ := by
    apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
    have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    have hpow : (1 + |s|) ^ 8 ≤ (2 : ℝ) ^ 7 * (1 + |s| ^ 8) := by
      simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 8
    have hh := (levelFourierDensity_weighted_bound 8 s).trans levelFourierBudget_eight_le
    calc
      _ ≤ (1 + |s|) ^ 8 * ‖levelFourierDensity s‖ := by
        rw [show (8 : ℕ) = 6 + 2 by norm_num, pow_add]
        nlinarith [mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 6) (norm_nonneg (levelFourierDensity s)))]
      _ ≤ ((2 : ℝ) ^ 7 * (1 + |s| ^ 8)) * ‖levelFourierDensity s‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by positivity)
  calc
    _ ≤ ∫ s : ℝ, ((2 : ℝ) ^ 7 * 1000000000000000000000000) * (1 + s ^ 2)⁻¹ :=
      integral_mono levelFourierDensity_sixth_integrable (integrable_inv_one_add_sq.const_mul _) hpoint
    _ = ((2 : ℝ) ^ 7 * 1000000000000000000000000) * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ _ := by nlinarith [Real.pi_lt_four]

end

end Erdos287.ClassicalDI.Tests
end

-- Adapted from Erdos287.ClassicalDI.Bessel.GenericCoercive
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open MeasureTheory Set Filter Erdos287.BesselTransform Erdos287.BesselOrder

open scoped Topology

set_option maxHeartbeats 2600000 in
lemma sameSignKernel_scaled_lower {Y x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1/100)
    (hY : 1 ≤ Y) (hYx : Y*x ≤ 2) (hr : 0 < r) (hr' : r ≤ 1/4) :
    Y^(2*r)/16 ≤ -(sameSignKernel ((r : ℂ)*Complex.I) x).re := by
  rw [sameSignKernel_exceptional hx hr hr', Complex.ofReal_re]
  have hd := nAtive_besselJ_order_difference_lower_scale hx hx' hr.le hr' (by linarith : 0 ≤ Y) hYx
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1/2 : ℝ)≤ -2*r),
    besselJ_eq_ofReal hx.le (by linarith : -(1/2 : ℝ) ≤ 2*r)] at hd
  simp only [Complex.sub_re, Complex.ofReal_re] at hd
  have hs := sin_exceptional_pos hr hr'
  have hcoef : 0 < Real.pi/(2*Real.sin (Real.pi*r)) := by positivity
  have hc : (1/2 : ℝ) ≤ Real.pi/(2*Real.sin (Real.pi*r))*r := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 2*Real.sin (Real.pi*r))).mpr
    nlinarith [Real.sin_le (show 0 ≤ Real.pi*r by positivity)]
  have hm := mul_le_mul_of_nonneg_left hd hcoef.le
  have hp := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (show 0 ≤ Y by linarith) (2*r))
  have hYp : 0 ≤ Y^(2*r) := Real.rpow_nonneg (by linarith) _
  nlinarith

set_option maxHeartbeats 2600000 in
lemma transform_lower_of_kernel {Y r C : ℝ} (g : LogTest Y) (hr : r≠0)
    (hg : ∀ u, 0 ≤ (g.profile u).re ∧ (g.profile u).im=0)
    (hmass : (∫ u : ℝ, (g.profile u).re)=1)
    (hk : ∀ u, g.profile u≠0 → C ≤ -(sameSignKernel ((r : ℂ)*Complex.I) (Real.exp u)).re) :
    C ≤ -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I)).re := by
  have hi := integrable_sameSignKernel_nonzero g
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)
  calc
    C = ∫ u : ℝ, C*(g.profile u).re := by rw [integral_const_mul, hmass, mul_one]
    _ ≤ ∫ u : ℝ, -(sameSignKernel ((r : ℂ)*Complex.I) (Real.exp u)*g.profile u).re := by
      apply integral_mono (g.integrable.re.const_mul C) hi.re.neg
      intro u
      change C*(g.profile u).re ≤ -(sameSignKernel ((r : ℂ)*Complex.I) (Real.exp u)*g.profile u).re
      by_cases hu : g.profile u=0
      · simp only [hu, Complex.zero_re, mul_zero, neg_zero, le_refl]
      · have h := mul_le_mul_of_nonneg_right (hk u hu) (hg u).1
        simpa only [Complex.mul_re, (hg u).2, mul_zero, sub_zero, neg_mul] using h
    _ = _ := by
      rw [integral_neg, sameSignTransform_eq_logIntegral]
      exact congrArg Neg.neg (integral_re hi)

set_option maxHeartbeats 2600000 in
theorem sameSignTransform_exceptional_coercive {Y r : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ u, 0 ≤ (g.profile u).re ∧ (g.profile u).im=0)
    (hmass : (∫ u : ℝ, (g.profile u).re)=1)
    (hscale : ∀ u, g.profile u≠0 → Y*Real.exp u ≤ 2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/4) :
    Y^(2*r)/16 ≤
      -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I) /
        (Real.cos (Real.pi*r) : ℂ)).re := by
  have hpositive {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) :
      Y^(2*r)/16 ≤
        -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I) /
          (Real.cos (Real.pi*r) : ℂ)).re := by
    have hlo := transform_lower_of_kernel g hr.ne' hg hmass (fun u hu =>
      sameSignKernel_scaled_lower (Real.exp_pos u) (g.window u hu).2.2 hY (hscale u hu) hr hr')
    have hc := cos_exceptional_pos hr.le hr'
    rw [Complex.div_ofReal_re, ← neg_div]
    apply hlo.trans
    apply (le_div_iff₀ hc).mpr
    have hT : 0 ≤ -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I)).re :=
      (by positivity : 0 ≤ Y^(2*r)/16).trans hlo
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi*r)) hT
  have hc : Continuous (fun r : Icc (0 : ℝ) (1/4) =>
      -(Erdos287.BesselTransform.sameSignTransform g.physical ((r.val : ℂ)*Complex.I) /
        (Real.cos (Real.pi*r.val) : ℂ)).re) := by
    exact Complex.continuous_re.comp (((continuous_sameSignTransform_exceptional g hY).div
      (by fun_prop) (fun r => Complex.ofReal_ne_zero.mpr (cos_exceptional_pos r.property.1 r.property.2).ne')).neg)
  let F : ℝ → ℝ := fun s =>
    -(Erdos287.BesselTransform.sameSignTransform g.physical
      (((clippedExceptionalOrder s).val : ℂ)*Complex.I) /
      (Real.cos (Real.pi*(clippedExceptionalOrder s).val) : ℂ)).re
  have hF : Continuous F := hc.comp clippedExceptionalOrder_continuous
  have hL : Continuous (fun s : ℝ => Y^(2*s)/16) := by
    exact ((Real.continuous_const_rpow (by linarith : Y≠0)).comp
      (continuous_const.mul continuous_id)).div_const 16
  have h : ∀ s ∈ closure (Ioc (0 : ℝ) (1/4)), Y^(2*s)/16 ≤ F s := by
    apply le_on_closure (s:=Ioc (0 : ℝ) (1/4)) _ hL.continuousOn hF.continuousOn
    intro s hs
    dsimp only [F]
    rw [clippedExceptionalOrder_coe hs.1.le hs.2]
    exact hpositive hs.1 hs.2
  rw [closure_Ioc (by norm_num : (0 : ℝ)≠1/4)] at h
  simpa only [F, clippedExceptionalOrder_coe hr hr'] using h r ⟨hr,hr'⟩

end

end Erdos287.ClassicalDI.Bessel
end

-- Adapted from Erdos287.ClassicalDI.Tests.Coercivity
section
namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set BesselTransform

set_option maxHeartbeats 2600000 in
theorem logTest_exceptional_coercive {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    Y ^ (2 * r) / 16 ≤
      -(sameSignTransform (logTest Y hY).physical ((r : ℂ) * Complex.I) /
        (Real.cos (Real.pi * r) : ℂ)).re := by
  apply Bessel.sameSignTransform_exceptional_coercive (logTest Y hY) hY
  · intro u
    exact ⟨density_nonneg _, rfl⟩
  · change (∫ u : ℝ, density (u + Real.log (1000 * Y))) = 1
    rw [integral_add_right_eq_self, integral_density]
  · intro u hu
    have hphi : phi Y (Real.exp u) ≠ 0 := by
      simp only [phi, Real.exp_pos, ite_true, Real.log_exp]
      intro hz
      exact hu (by simp only [logTest, hz, Complex.ofReal_zero])
    have hs := (phi_support hY hphi).2
    have h := (le_div_iff₀ (by positivity : 0 < 800 * Y)).mp hs
    nlinarith
  · exact hr
  · exact hr'

end

end Erdos287.ClassicalDI.Tests
end

-- Adapted from Erdos287.MaassPoincare.Conjugation.Spectral
section
namespace Erdos287.MaassPoincare.Conjugation

open MeasureTheory Set SpectralResolution

open scoped ComplexConjugate

noncomputable section

variable {N : ℕ}

set_option maxHeartbeats 2600000 in
lemma surfaceSpectralMeasure_conjugate (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralMeasure hN (conjugate u) = surfaceSpectralMeasure hN u := by
  apply Measure.ext
  intro B hB
  have hp := surfaceSpectralProjection_inner hN B hB (conjugate u)
  rw [surfaceSpectralProjection_conjugate, conjugate_inner, surfaceSpectralProjection_inner] at hp
  simp only [Complex.conj_ofReal] at hp
  have he := Complex.ofReal_injective hp
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he.symm

end

end Erdos287.MaassPoincare.Conjugation
end

-- Adapted from Erdos287.KuznetsovRadial.SameSignGeometricSymmetry
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set DoubleHeight MaassPoincare

open scoped Topology ComplexConjugate

set_option maxHeartbeats 700000 in
theorem kloostermanSum_neg_neg (q : ℕ) [NeZero q] (n m : ℤ) :
    kloostermanSum q (-n) (-m) = kloostermanSum q n m := by
  classical
  rw [← star_kloostermanSum q n m]
  simp only [kloostermanSum]
  change (∑ a : (ZMod q)ˣ, ZMod.stdAddChar (((-n : ℤ) : ZMod q) * (a : ZMod q) +
    ((-m : ℤ) : ZMod q) * (↑a⁻¹ : ZMod q))) =
      (starRingEnd ℂ) (∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q) +
        (m : ZMod q) * (↑a⁻¹ : ZMod q)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  change ZMod.stdAddChar (((-n : ℤ) : ZMod q) * (a : ZMod q) +
    ((-m : ℤ) : ZMod q) * (↑a⁻¹ : ZMod q)) =
      star (ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q) + (m : ZMod q) * (↑a⁻¹ : ZMod q)))
  rw [star_stdAddChar]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 700000 in
theorem mixedKloostermanSum_neg_neg {u v : ℕ} (q : MixedModulus u v) (n m : ℤ) :
    mixedKloostermanSum q (-n) (-m) = mixedKloostermanSum q n m := by
  simp only [mixedKloostermanSum, neg_mul, kloostermanSum_neg_neg]

end

end Erdos287.KuznetsovRadial
end

-- Adapted from Erdos287.PairPrimeMoment.Scales
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Real SinglePrimeMoment

set_option maxHeartbeats 2600000 in
theorem log_scale_lower_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 60 ≤ Real.log N :=
  (by norm_num : (10 : ℝ) ^ 60 ≤ 2 ^ 200).trans
    (two_pow_le_log_of_M26_quarter_le (e := 200) (by have := threshold_exponent_ge_1024; omega) hN)

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.DoubleHeight.MixedBilinearTrace
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial MaassPoincare SpectralResolution SpectralProbe BesselTransform

open scoped Topology

set_option maxHeartbeats 1800000 in
def mixedOppositeBilinearGeometry {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) * ((2 / Real.pi : ℝ) •
    mixedPhysicalGeometricSum hu hv (ne_of_gt (hn n n.property)) (ne_of_lt (hm m m.property))
      (div_pos (Real.exp_pos (-10)) hY) g.physical)

set_option maxHeartbeats 1800000 in
theorem band_opposite_mixed_bilinear_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandCoefficientVector (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) I a (fun m hmI => ne_of_lt (hm m hmI))))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (oppositeRegularProfile (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) g)
        (bandCoefficientVector (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) J b (fun n hnJ => ne_of_gt (hn n hnJ))))) atTop
      (𝓝 (mixedOppositeBilinearGeometry (by omega : 0 < u) hv I J a b hm hn g hY)) := by
  let hu0 : 0 < u := by omega
  let hN := Nat.mul_pos hu0 hv
  let f : ℕ → I → J → ℂ := fun j m n => (star (a m) * b n) *
    inner ℂ (CuspTransport.unitary w hu0
      (bandRadialCoefficient hN (j : ℝ) m (ne_of_lt (hm m m.property))))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt (hn n n.property))))
  have ht : Tendsto (fun j => ∑ m : I, ∑ n : J, f j m n) atTop
      (𝓝 (mixedOppositeBilinearGeometry hu0 hv I J a b hm hn g hY)) := by
    apply tendsto_finsetSum
    intro m hmI
    apply tendsto_finsetSum
    intro n hnJ
    exact (nAtive_opposite_mixed_trace w hu hv (hn n n.property) (hm m m.property) g hY).const_mul _
  have he (j : ℕ) : inner ℂ
      (CuspTransport.unitary w hu0 (bandCoefficientVector hN (j : ℝ) I a (fun m hmI => ne_of_lt (hm m hmI))))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandCoefficientVector hN (j : ℝ) J b (fun n hnJ => ne_of_gt (hn n hnJ)))) =
      ∑ m : I, ∑ n : J, f j m n := by
    simp only [bandCoefficientVector, map_sum, map_smul, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, f]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hmI
    apply Finset.sum_congr rfl
    intro n hnJ
    simp only [starRingEnd_apply]
    ac_rfl
  simpa only [← he] using ht

end

end Erdos287.DoubleHeight
end

-- Adapted from Erdos287.KuznetsovRadial.SameSignMatrixColumns
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform

open scoped Topology ComplexConjugate

set_option maxHeartbeats 1600000 in
theorem sameSignPositiveMultiplier_band_columns_eq_sum {N : ℕ} (hN : 0 < N) {U : ℝ}
    (hU : 0 ≤ U) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) :
    spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (fun t => sameSignPositiveMultiplier g (t : ℝ))
      (bandCoefficientVector hN U I a hn0) (bandCoefficientVector hN U J b hm0) =
      ∑ m : I, ∑ n : J, (star (a m) * b n) *
        spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
          (fun t => sameSignPositiveMultiplier g (t : ℝ))
          (bandRadialCoefficient hN U m (hn0 m m.property))
          (bandRadialCoefficient hN U n (hm0 n n.property)) := by
  classical
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let hYp := zero_lt_one.trans_le hY
  let F : spectrum ℝ M → ℂ := fun t => sameSignPositiveMultiplier g (t : ℝ)
  let z := bandCoefficientVector hN U I a hn0
  let z' := bandCoefficientVector hN U J b hm0
  have h₁ := bandCoefficientVector_inverseMoment_positive hN hU I a hn0
  have h₂ := bandCoefficientVector_inverseMoment_positive hN hU J b hm0
  have hpair (u v : Lp ℂ 2 (quotientArea N))
      (hu : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM u, 0 < (t : ℝ))
      (hv : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM v, 0 < (t : ℝ)) :
      spectrumMatrixSpectralIntegral M hM
        (fun t => 2 * sameSignVolterraKTransform g hYp (2 * spectralOrder (t : ℝ))) u v =
          -spectrumMatrixSpectralIntegral M hM F u v :=
    (sameSignSource_matrix_eq_negativeDI M hM g hY u v hu hv).trans
      (spectrumMatrixSpectralIntegral_neg M hM F u v)
  let f (R : ℝ) (m : I) (n : J) : ℂ := (star (a m) * b n) *
    inner ℂ (bandRadialCoefficient hN U m (hn0 m m.property))
      (complexContinuousCalculus M hM
        (diTestProfile (operatorCoordinate M) (cutoffVolterraSource g hYp R))
          (bandRadialCoefficient hN U n (hm0 n n.property)))
  have hc := sameSignSource_band_columns_tendsto hN hU g hYp I J a b hn0 hm0
  rw [hpair z z' h₁.2 h₂.2] at hc
  have hs : Tendsto (fun R : ℝ => ∑ m : I, ∑ n : J, f R m n) atTop
      (𝓝 (-∑ m : I, ∑ n : J, (star (a m) * b n) *
        spectrumMatrixSpectralIntegral M hM F
          (bandRadialCoefficient hN U m (hn0 m m.property))
          (bandRadialCoefficient hN U n (hm0 n n.property)))) := by
    have hs' : Tendsto (fun R : ℝ => ∑ m : I, ∑ n : J, f R m n) atTop
        (𝓝 (∑ m : I, ∑ n : J, (star (a m) * b n) *
          (-spectrumMatrixSpectralIntegral M hM F
            (bandRadialCoefficient hN U m (hn0 m m.property))
            (bandRadialCoefficient hN U n (hm0 n n.property))))) := by
      apply tendsto_finsetSum
      intro m hmI
      apply tendsto_finsetSum
      intro n hnJ
      have ht := sameSignSource_cutoff_matrix_tendsto M hM g hYp
        (bandRadialCoefficient hN U m (hn0 m m.property))
        (bandRadialCoefficient hN U n (hm0 n n.property))
        (bandRadialCoefficient_scalar_inverse_moment hN hU _ _)
        (bandRadialCoefficient_scalar_inverse_moment hN hU _ _)
        (bandRadialCoefficient_scalar_positive hN U _ _)
        (bandRadialCoefficient_scalar_positive hN U _ _)
      rw [hpair _ _ (bandRadialCoefficient_scalar_positive hN U _ _)
        (bandRadialCoefficient_scalar_positive hN U _ _)] at ht
      exact ht.const_mul _
    simpa only [mul_neg, Finset.sum_neg_distrib] using hs'
  have he (R : ℝ) : inner ℂ z (complexContinuousCalculus M hM
      (diTestProfile (operatorCoordinate M) (cutoffVolterraSource g hYp R)) z') =
        ∑ m : I, ∑ n : J, f R m n := by
    simp only [z, z', bandCoefficientVector, map_sum, map_smul, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, f]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hmI
    apply Finset.sum_congr rfl
    intro n hnJ
    simp only [starRingEnd_apply]
    ac_rfl
  have hc' : Tendsto (fun R : ℝ => ∑ m : I, ∑ n : J, f R m n) atTop
      (𝓝 (-spectrumMatrixSpectralIntegral M hM F z z')) := by
    change Tendsto (fun R : ℝ => inner ℂ z (complexContinuousCalculus M hM
      (diTestProfile (operatorCoordinate M) (cutoffVolterraSource g hYp R)) z')) atTop
        (𝓝 (-spectrumMatrixSpectralIntegral M hM F z z')) at hc
    simpa only [he] using hc
  exact neg_injective (tendsto_nhds_unique hc' hs)

end

end Erdos287.KuznetsovRadial
end

-- Adapted from Erdos287.KuznetsovRadial.SameSignOrdinaryBilinearTrace
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform

open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000 in
lemma band_sameSign_ordinary_trace_integer {N : ℕ} [NeZero N] (hN : 0 < N)
    {n m : ℤ} (hn : 0 < n) (hm : 0 < m) (hn0 : n ≠ 0) (hm0 : m ≠ 0)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => neumannHolomorphicSpectrum g N n.natAbs m.natAbs -
      spectrumMatrixSpectralIntegral (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (fun t => sameSignPositiveMultiplier g (t : ℝ))
        (bandRadialCoefficient hN (j : ℝ) m hm0) (bandRadialCoefficient hN (j : ℝ) n hn0)) atTop
      (𝓝 (ordinaryPhysicalGeometricSum N hn0 hm0
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical)) := by
  lift n to ℕ using hn.le
  lift m to ℕ using hm.le
  have hnN : 0 < n := by exact_mod_cast hn
  have hmN : 0 < m := by exact_mod_cast hm
  simpa only [Int.natAbs_natCast, sameSignOrdinaryMaassBandPairing] using
    nAtive_sameSign_ordinary_trace hN hnN hmN g hY

set_option maxHeartbeats 1800000 in
theorem band_sameSign_ordinary_bilinear_trace {N : ℕ} [NeZero N] (hN : 0 < N)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hn0 : ∀ n ∈ I, n ≠ 0) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => ExchangeBudget.holomorphicPairing g N I a b -
      spectrumMatrixSpectralIntegral (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (fun t => sameSignPositiveMultiplier g (t : ℝ))
        (bandCoefficientVector hN (j : ℝ) I a hn0) (bandCoefficientVector hN (j : ℝ) I b hn0)) atTop
      (𝓝 (∑ n : I, ∑ m : I, (star (a m) * b n) * ordinaryPhysicalGeometricSum N
        (hn0 n n.property) (hn0 m m.property)
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical)) := by
  classical
  let f (j : ℕ) (n m : I) : ℂ := (star (a m) * b n) *
    (neumannHolomorphicSpectrum g N (n : ℤ).natAbs (m : ℤ).natAbs -
      spectrumMatrixSpectralIntegral (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (fun t => sameSignPositiveMultiplier g (t : ℝ))
        (bandRadialCoefficient hN (j : ℝ) m (hn0 m m.property))
        (bandRadialCoefficient hN (j : ℝ) n (hn0 n n.property)))
  have ht : Tendsto (fun j : ℕ => ∑ n : I, ∑ m : I, f j n m) atTop
      (𝓝 (∑ n : I, ∑ m : I, (star (a m) * b n) * ordinaryPhysicalGeometricSum N
        (hn0 n n.property) (hn0 m m.property)
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical)) := by
    apply tendsto_finsetSum
    intro n hnI
    apply tendsto_finsetSum
    intro m hmI
    exact (band_sameSign_ordinary_trace_integer hN (hn n n.property) (hn m m.property)
      (hn0 n n.property) (hn0 m m.property) g hY).const_mul _
  have hH : ExchangeBudget.holomorphicPairing g N I a b =
      ∑ n : I, ∑ m : I, (star (a m) * b n) *
        neumannHolomorphicSpectrum g N (n : ℤ).natAbs (m : ℤ).natAbs := by
    unfold ExchangeBudget.holomorphicPairing
    rw [← Finset.sum_coe_sort I (fun n : ℤ => ∑ m ∈ I, (b n * conj (a m)) *
      neumannHolomorphicSpectrum g N n.natAbs m.natAbs)]
    apply Finset.sum_congr rfl
    intro n hnI
    rw [← Finset.sum_coe_sort I (fun m : ℤ => (b n * conj (a m)) *
      neumannHolomorphicSpectrum g N (n : ℤ).natAbs m.natAbs)]
    apply Finset.sum_congr rfl
    intro m hmI
    simp only [starRingEnd_apply]
    ring
  have he (j : ℕ) : ExchangeBudget.holomorphicPairing g N I a b -
      spectrumMatrixSpectralIntegral (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (fun t => sameSignPositiveMultiplier g (t : ℝ))
        (bandCoefficientVector hN (j : ℝ) I a hn0) (bandCoefficientVector hN (j : ℝ) I b hn0) =
      ∑ n : I, ∑ m : I, f j n m := by
    have hM := sameSignPositiveMultiplier_band_columns_eq_sum hN (by positivity : (0 : ℝ) ≤ j)
      g hY I I a b hn0 hn0
    rw [Finset.sum_comm] at hM
    rw [hH, hM]
    simp only [f, mul_sub, Finset.sum_sub_distrib]
  simpa only [← he] using ht

end

end Erdos287.KuznetsovRadial
end
