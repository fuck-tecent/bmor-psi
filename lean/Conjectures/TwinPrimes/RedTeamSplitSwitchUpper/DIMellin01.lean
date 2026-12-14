import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DICProfile00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMellin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIProbe00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ClassicalDI.MellinBudget.Fourier8
section
namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open MeasureTheory PairPrimeMoment

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem fourier_weighted8_envelope (f : 𝓢(ℝ, ℂ)) {A : ℝ}
    (hb : ∀ t, ‖(𝓕 f) t‖ ≤ A) (hw : ∀ t, |t| ^ 10 * ‖(𝓕 f) t‖ ≤ A) (t : ℝ) :
    (1 + |t|) ^ 8 * ‖(𝓕 f) t‖ ≤ (2 : ℝ) ^ 9 * A / (1 + t ^ 2) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hb 0)
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  by_cases ht : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht, abs_nonneg t, sq_abs t]
    calc
      _ ≤ (2 : ℝ) ^ 8 * A * 2 := by gcongr <;> linarith only [ht, ht2, hb t, hA]
      _ = _ := by ring
  · have ht1 : 1 ≤ |t| := (lt_of_not_ge ht).le
    have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1, sq_abs t]
    calc
      _ ≤ (2 * |t|) ^ 8 * ‖(𝓕 f) t‖ * (2 * t ^ 2) := by
        gcongr <;> linarith only [ht1, ht2]
      _ = (2 : ℝ) ^ 9 * (|t| ^ 10 * ‖(𝓕 f) t‖) := by
        rw [mul_pow, show (10 : ℕ) = 8 + 2 by norm_num, pow_add, sq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw t) (by positivity)

set_option maxHeartbeats 2600000 in
theorem firstDensity_weighted8_envelope (τ a t : ℝ) :
    (1 + |t|) ^ 8 * ‖typeIFirstMellinDensity DICutoff.order τ a t‖ ≤
      (2 : ℝ) ^ 9 * (fixedSourceConstant ^ 6 * (1 + |τ|) ^ 12 / (1 + |a|) ^ 2) /
        (1 + t ^ 2) := by
  apply fourier_weighted8_envelope
  · intro s
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [iteratedDeriv_zero] using
      typeIFirstFourierSchwartz_derivative_l1_fixed τ a (j := 0) (by norm_num)
  · intro s
    exact (schwartz_fourier_weighted_bound _ 10 s).trans
      (typeIFirstFourierSchwartz_derivative_l1_fixed τ a (j := 10) (by norm_num))

end

end Erdos287.ClassicalDI.MellinBudget
end

-- Adapted from Erdos287.ClassicalDI.MellinBudget.LogPhi10
section
namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open Set MeasureTheory PairPrimeMoment

open scoped SchwartzMap FourierTransform ContDiff

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem logPhi_derivative_fixed {j : ℕ} (hj : j ≤ 10) (u : ℝ) :
    ‖iteratedDeriv j (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖ ≤
      fixedSourceConstant := by
  by_cases hu : u ∈ Icc (-1 : ℝ) 4
  · let F := Real.exp
    let G := (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ)
    have hF : ContDiff ℝ ∞ F := Real.contDiff_exp
    have hG : ContDiff ℝ ∞ G := (DICutoff.schwartzPhi DICutoff.order).smooth ⊤
    have he : Real.exp u ≤ 81 := by
      apply (Real.exp_le_exp.mpr hu.2).trans
      have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 4
      norm_num [Real.exp_one_pow] at hh ⊢
      exact hh
    have hc (i : ℕ) (hi : i ≤ j) :
        ‖iteratedFDeriv ℝ i G (F u)‖ ≤
          (16 * (DICutoff.order + 1 : ℝ)) ^ j := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (DICutoff.schwartzPhi_derivative_bound DICutoff.order i
        (hi.trans (hj.trans (by norm_num [DICutoff.order]))) _).trans
          (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hi)
    have hd (i : ℕ) (hi : 1 ≤ i) (_hij : i ≤ j) :
        ‖iteratedFDeriv ℝ i F u‖ ≤ (82 : ℝ) ^ i := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      change ‖iteratedDeriv i Real.exp u‖ ≤ _
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos u)]
      exact he.trans ((by norm_num : (81 : ℝ) ≤ 82).trans
        (le_self_pow₀ (by norm_num) (by omega)))
    have hh := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) hG hF
      (by simp : (j : ℕ∞ω) ≤ ∞) u hc hd
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
    apply hh.trans
    calc
      _ ≤ ((10).factorial : ℝ) *
          (16 * (DICutoff.order + 1 : ℝ)) ^ (10 : ℕ) * 82 ^ (10 : ℕ) := by
        apply mul_le_mul
        · exact mul_le_mul (by exact_mod_cast Nat.factorial_le hj)
            (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj)
            (by positivity) (by positivity)
        · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 82) hj
        · positivity
        · positivity
      _ ≤ fixedSourceConstant := by norm_num [DICutoff.order, fixedSourceConstant]
  · rw [typeISecondLogPhi_derivative_zero DICutoff.order j hu, norm_zero]
    exact zero_le_one.trans fixedSourceConstant_one_le

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem logPhi_derivative_l1_fixed {j : ℕ} (hj : j ≤ 10) :
    (∫ u : ℝ, ‖iteratedDeriv j
      (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖) ≤
        fixedSourceConstant ^ 2 := by
  have hz (u : ℝ) (hu : u ∉ Icc (-1 : ℝ) 4) :
      ‖iteratedDeriv j
        (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖ = 0 := by
    rw [typeISecondLogPhi_derivative_zero DICutoff.order j hu, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _u in Icc (-1 : ℝ) 4, fixedSourceConstant :=
      setIntegral_mono_on (schwartz_iteratedDeriv_integrable _ j).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
        (fun u _ ↦ logPhi_derivative_fixed hj u)
    _ = 5 * fixedSourceConstant := by norm_num
    _ ≤ fixedSourceConstant ^ 2 := by
      have hC : (5 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
      nlinarith [fixedSourceConstant_one_le]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem logPhiDensity_weighted8_envelope (t : ℝ) :
    (1 + |t|) ^ 8 * ‖typeISecondLogPhiDensity DICutoff.order t‖ ≤
      (2 : ℝ) ^ 9 * fixedSourceConstant ^ 2 / (1 + t ^ 2) := by
  apply fourier_weighted8_envelope
  · intro s
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [iteratedDeriv_zero] using
      logPhi_derivative_l1_fixed (j := 0) (by norm_num)
  · intro s
    exact (schwartz_fourier_weighted_bound _ 10 s).trans
      (logPhi_derivative_l1_fixed (j := 10) (by norm_num))

end

end Erdos287.ClassicalDI.MellinBudget
end

-- Adapted from Erdos287.ClassicalDI.MellinBudget.SourceAbel
section
namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open Set MeasureTheory PairPrimeMoment BesselTransform

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem sourceTest_weighted_derivativeBudget (a : ℝ) {Y : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (s t : ℝ) :
    (1 + |s|) ^ 2 * (1 + |t|) ^ 2 *
      derivativeBudget (typeISecondCSourceTest a Y hY s t) ≤
        fixedSourceConstant ^ 11 /
          ((1 + |a|) ^ 2 * ((1 + s ^ 2) * (1 + t ^ 2))) := by
  have hC0 : 0 < fixedSourceConstant := zero_lt_one.trans_le fixedSourceConstant_one_le
  have hp : 1 + |-2 * Real.pi * (s - t)| ≤ 8 * (1 + |s|) * (1 + |t|) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg Real.pi_nonneg]
    norm_num only [show |(2 : ℝ)| = 2 by norm_num]
    have hsub := abs_sub s t
    have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (s - t))
    nlinarith [abs_nonneg s, abs_nonneg t, mul_nonneg (abs_nonneg s) (abs_nonneg t)]
  have htw := derivativeBudget_mellinTwist
    (typeISecondWideBump DICutoff.order Y hY) (-2 * Real.pi * (s - t))
  have htw' : derivativeBudget
      ((typeISecondWideBump DICutoff.order Y hY).mellinTwist
        (-2 * Real.pi * (s - t))) ≤
      448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2 *
        (1 + |s|) ^ 6 * (1 + |t|) ^ 6 := by
    apply htw.trans
    calc
      _ ≤ 448 * (8 * (1 + |s|) * (1 + |t|)) ^ (6 : ℕ) *
          fixedSourceConstant ^ 2 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 6)
            (by norm_num)
        · exact typeISecondWideBump_budget hY
        · exact derivativeBudget_nonneg _
        · positivity
      _ = _ := by ring
  have hμ := firstDensity_weighted8_envelope 0 a s
  simp only [abs_zero, add_zero, one_pow, mul_one] at hμ
  have hν := logPhiDensity_weighted8_envelope t
  rw [typeISecondCSourceTest, scaledSourceLogTest_derivativeBudget]
  simp only [norm_mul, geometricMellinPhase_norm, mul_one]
  calc
    _ ≤ (1 + |s|) ^ 2 * (1 + |t|) ^ 2 *
        ((‖typeIFirstMellinDensity DICutoff.order 0 a s‖ *
          ‖typeISecondLogPhiDensity DICutoff.order t‖) *
        (448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2 *
          (1 + |s|) ^ 6 * (1 + |t|) ^ 6)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htw' (by positivity))
        (by positivity)
    _ = (448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2) *
        (((1 + |s|) ^ 8 * ‖typeIFirstMellinDensity DICutoff.order 0 a s‖) *
          ((1 + |t|) ^ 8 * ‖typeISecondLogPhiDensity DICutoff.order t‖)) := by ring
    _ ≤ (448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2) *
        (((2 : ℝ) ^ 9 * (fixedSourceConstant ^ 6 / (1 + |a|) ^ 2) /
          (1 + s ^ 2)) *
        ((2 : ℝ) ^ 9 * fixedSourceConstant ^ 2 / (1 + t ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hμ hν (by positivity) (by positivity)) (by positivity)
    _ = (448 * 8 ^ (6 : ℕ) * (2 : ℝ) ^ 18) * fixedSourceConstant ^ 10 /
        ((1 + |a|) ^ 2 * ((1 + s ^ 2) * (1 + t ^ 2))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hc : 448 * 8 ^ (6 : ℕ) * (2 : ℝ) ^ 18 ≤ fixedSourceConstant := by
        norm_num [fixedSourceConstant]
      convert mul_le_mul_of_nonneg_right hc (pow_nonneg hC0.le 10) using 1
      ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
def abelCost (ξ : ℂ) : ℝ :=
  (1 + |Real.pi * (ξ.re + ξ.im)| * Real.log 2) ^ 2

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem abelCost_nonneg (ξ : ℂ) : 0 ≤ abelCost ξ := sq_nonneg _

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem abelCost_le (ξ : ℂ) :
    abelCost ξ ≤ 16 * ((1 + |ξ.re|) ^ 2 * (1 + |ξ.im|) ^ 2) := by
  have hlog : Real.log (2 : ℝ) ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlog0 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hab : |Real.pi * (ξ.re + ξ.im)| ≤ 4 * (|ξ.re| + |ξ.im|) := by
    rw [abs_mul, abs_of_nonneg Real.pi_nonneg]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) Real.pi_nonneg).trans
      (mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity))
  have hbase : 1 + |Real.pi * (ξ.re + ξ.im)| * Real.log 2 ≤
      4 * ((1 + |ξ.re|) * (1 + |ξ.im|)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog
      (abs_nonneg (Real.pi * (ξ.re + ξ.im)))
    nlinarith [abs_nonneg ξ.re, abs_nonneg ξ.im,
      mul_nonneg (abs_nonneg ξ.re) (abs_nonneg ξ.im)]
  have hh := pow_le_pow_left₀
    (show 0 ≤ 1 + |Real.pi * (ξ.re + ξ.im)| * Real.log 2 by positivity) hbase 2
  simpa only [abelCost, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] using hh

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem sourceTest_abel_derivativeBudget (a : ℝ) {Y : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (ξ : ℂ) :
    abelCost ξ * derivativeBudget (typeISecondCSourceTest a Y hY ξ.re ξ.im) ≤
      fixedSourceConstant ^ 12 /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
  have hC : (16 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
  calc
    _ ≤ (16 * ((1 + |ξ.re|) ^ 2 * (1 + |ξ.im|) ^ 2)) *
        derivativeBudget (typeISecondCSourceTest a Y hY ξ.re ξ.im) :=
      mul_le_mul_of_nonneg_right (abelCost_le ξ) (derivativeBudget_nonneg _)
    _ = 16 * ((1 + |ξ.re|) ^ 2 * (1 + |ξ.im|) ^ 2 *
        derivativeBudget (typeISecondCSourceTest a Y hY ξ.re ξ.im)) := by ring
    _ ≤ 16 * (fixedSourceConstant ^ 11 /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)))) :=
      mul_le_mul_of_nonneg_left (sourceTest_weighted_derivativeBudget a hY ξ.re ξ.im)
        (by norm_num)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      convert mul_le_mul_of_nonneg_right hC
        (pow_nonneg (zero_le_one.trans fixedSourceConstant_one_le) 11) using 1
      ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem sourceTest_abel_fixed_budget {P P₀ Y : ℝ}
    (hP : 0 < P) (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (ξ : ℂ) :
    abelCost ξ * derivativeBudget
      (typeISecondCSourceTest (DIMellin.signedSourceFrequency negative P P₀)
        Y hY ξ.re ξ.im) ≤
      DIMellin.fixedSourceCost 0 P₀ P * planeCauchyKernel ξ := by
  have hC : fixedSourceConstant ^ (12 : ℕ) ≤ Real.exp 1000000 :=
    (pow_le_pow_right₀ fixedSourceConstant_one_le
      (by norm_num : (12 : ℕ) ≤ 15)).trans fixedSourceConstant_pow_fifteen
  have hkernel : 0 ≤ planeCauchyKernel ξ := by unfold planeCauchyKernel; positivity
  apply (sourceTest_abel_derivativeBudget _ hY ξ).trans
  rw [DIMellin.signedSourceFrequency_abs hP hP₀ negative]
  have hg := natural_frequency_gain_le hP₀ hP
  rw [abs_of_pos (div_pos hP hP₀)] at hg
  calc
    _ = fixedSourceConstant ^ 12 * ((1 + P / P₀) ^ 2)⁻¹ *
        planeCauchyKernel ξ := by
      simp only [planeCauchyKernel, div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ Real.exp 1000000 * min 1 ((P₀ / P) ^ 2) * planeCauchyKernel ξ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hC hg (by positivity)
        (Real.exp_pos _).le) hkernel
    _ = _ := by
      simp only [DIMellin.fixedSourceCost, DIMellin.naturalSourceGain,
        abs_zero, add_zero, one_pow, one_mul]

end

end Erdos287.ClassicalDI.MellinBudget
end

-- Adapted from Erdos287.ClassicalDI.MellinBudget.IntervalColumn
section
namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open MeasureTheory Finset SpectralProbe PairPrimeMoment

open scoped ComplexConjugate

set_option maxHeartbeats 600000 in
theorem phase_interval_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (t : ℝ) :
    IntervalMean.mean L Y I
      (fun n => geometricMellinPhase t ((n.natAbs : ℝ) / P)) hn0 ≤
        (1 + |2 * Real.pi * t| * Real.log 2) ^ 2 *
          IntervalMean.intervalSup L Y P hY := by
  rw [mean_phase_eq_twist L hP hY I hn0 t]
  exact IntervalMean.interval_twist_bound L Y hY hP hI hIP (2 * Real.pi * t) hn0

set_option maxHeartbeats 600000 in
theorem source_firstColumn_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (ξ : ℂ) :
    IntervalMean.mean L Y I
      (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)) hn0 ≤
        abelCost ξ * IntervalMean.intervalSup L Y P hY := by
  have hh := phase_interval_mean_bound L Y hY hP hI hIP hn0 ((ξ.re + ξ.im) / 2)
  simpa only [abelCost,
    show 2 * Real.pi * ((ξ.re + ξ.im) / 2) = Real.pi * (ξ.re + ξ.im) by ring] using hh

set_option maxHeartbeats 600000 in
theorem geometricMellinPhase_star (t x : ℝ) :
    star (geometricMellinPhase t x) = geometricMellinPhase (-t) x := by
  simp only [geometricMellinPhase, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem negative_phase_interval_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (t : ℝ) :
    IntervalMean.mean L Y (I.image (fun n => -n))
      (fun n => geometricMellinPhase t ((n.natAbs : ℝ) / P))
      (SpectralProbe.Conjugation.negate_nonzero I hn0) ≤
        (1 + |2 * Real.pi * t| * Real.log 2) ^ 2 *
          IntervalMean.intervalSup L Y P hY := by
  have he := mean_negate L Y I
    (fun n => geometricMellinPhase (-t) ((n.natAbs : ℝ) / P)) hn0
  simp only [Int.natAbs_neg, geometricMellinPhase_star, neg_neg] at he
  rw [← he]
  have hh := phase_interval_mean_bound L Y hY hP hI hIP hn0 (-t)
  simpa only [mul_neg, abs_neg] using hh

set_option maxHeartbeats 600000 in
theorem source_negative_firstColumn_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (ξ : ℂ) :
    IntervalMean.mean L Y (I.image (fun n => -n))
      (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
      (SpectralProbe.Conjugation.negate_nonzero I hn0) ≤
        abelCost ξ * IntervalMean.intervalSup L Y P hY := by
  have hh := negative_phase_interval_mean_bound L Y hY hP hI hIP hn0
    ((ξ.re + ξ.im) / 2)
  simpa only [abelCost,
    show 2 * Real.pi * ((ξ.re + ξ.im) / 2) = Real.pi * (ξ.re + ξ.im) by ring] using hh

end

end Erdos287.ClassicalDI.MellinBudget
end
