import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack16

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 17 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/BesselTransform/Exceptional.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder MeasureTheory Set
open scoped Topology

lemma log_argument_support_upper {x Y : ℝ} (hx : 0 < x) (hY : 0 < Y)
    (hlo : Real.exp (-10) ≤ Y * x) :
    Real.log (2 / x) + 4 ≤ Real.log (2 * Y) + 14 := by
  have h := Real.log_le_log (Real.exp_pos (-10)) hlo
  rw [Real.log_exp, Real.log_mul hY.ne' hx.ne'] at h
  rw [Real.log_div (by norm_num) hx.ne', Real.log_mul (by norm_num) hY.ne']
  linarith

lemma power_argument_support_upper {x Y r : ℝ} (hx : 0 < x) (hY : 0 < Y)
    (hlo : Real.exp (-10) ≤ Y * x) (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    (2 / x) ^ (2 * r) ≤ Real.exp 12 * Y ^ (2 * r) := by
  have hm := mul_le_mul_of_nonneg_right hlo (Real.exp_pos 10).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero 10)] at hm
  have he : 2 * Real.exp 10 ≤ Real.exp 12 := by
    rw [show (12 : ℝ) = 2 + 10 by norm_num, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hb : 2 / x ≤ Real.exp 12 * Y := by
    apply (div_le_iff₀ hx).mpr
    have hp := mul_le_mul_of_nonneg_right he (show 0 ≤ Y * x by positivity)
    nlinarith
  calc
    (2 / x) ^ (2 * r) ≤ (Real.exp 12 * Y) ^ (2 * r) :=
      Real.rpow_le_rpow (by positivity) hb (by positivity)
    _ = Real.exp (12 * (2 * r)) * Y ^ (2 * r) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hY.le, ← Real.exp_mul]
    _ ≤ _ := by
      gcongr
      linarith

lemma exceptional_numeric_constant : (336 : ℝ) * Real.exp 12 ≤ Real.exp 200 := by
  have he : (336 : ℝ) ≤ Real.exp 100 := by
    have h := Real.add_one_le_exp (50 : ℝ)
    rw [show (100 : ℝ) = 50 + 50 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp 100 * Real.exp 12 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp 112 := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

theorem norm_sameSignKernel_exceptional_support_le {x Y r : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    ‖sameSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hYlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL' : Real.log (2 / x) + 4 ≤ 14 * (1 + Real.log (2 * Y)) := by linarith
  have hp := power_argument_support_upper hx (by linarith) hlo hr.le hr'
  calc
    _ ≤ 24 * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) :=
      norm_sameSignKernel_exceptional_le hx hx' hr hr'
    _ ≤ 24 * (Real.exp 12 * Y ^ (2 * r)) * (14 * (1 + Real.log (2 * Y))) := by
      have hLn : 0 ≤ Real.log (2 / x) + 4 := by
        rw [Real.log_div (by norm_num) hx.ne']
        have h := log_argument_le_neg_four hx hx'
        rw [Real.log_div hx.ne' (by norm_num)] at h
        linarith
      gcongr
    _ = (336 * Real.exp 12) * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by ring
    _ ≤ _ := by gcongr; exact exceptional_numeric_constant

theorem sameSignTransform_exceptional_upper {Y r : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    ‖sameSignTransform g.physical ((r : ℂ) * Complex.I)‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g * Y ^ (2 * r) := by
  let C := Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r)
  have hC : 0 ≤ C := by
    have h := Real.log_nonneg (show 1 ≤ 2 * Y by linarith)
    dsimp [C]
    positivity
  rw [sameSignTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · have hw := g.window u hu
        have hk := norm_sameSignKernel_exceptional_support_le (Real.exp_pos u) hw.2.2 hY hw.1 hr hr'
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * derivativeBudget g :=
      mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC
    _ = _ := by dsimp [C]; ring

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/KUpper.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder MeasureTheory Set
open scoped Topology

lemma integrable_exp_tail {c : ℝ} (hc : 0 < c) (L : ℝ) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-c * (v - L))) (Ici L) := by
  have he : (fun v : ℝ ↦ Real.exp (-c * (v - L))) =
      (fun v : ℝ ↦ Real.exp (c * L) * Real.exp (-c * v)) := by
    funext v
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_Ioi (show -c < 0 by linarith) L).const_mul _

lemma integral_exp_tail {c : ℝ} (hc : 0 < c) (L : ℝ) :
    (∫ v in Ici L, Real.exp (-c * (v - L))) = 1 / c := by
  have he : (fun v : ℝ ↦ Real.exp (-c * (v - L))) =
      (fun v : ℝ ↦ Real.exp (c * L) * Real.exp (-c * v)) := by
    funext v
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (show -c < 0 by linarith) L]
  rw [show -c * L = -(c * L) by ring, Real.exp_neg]
  field_simp

theorem realK_small_upper {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    SpectralKernel.K r x ≤ (Real.log (2 / x) + 2) * (2 / x) ^ r := by
  let L := Real.log (2 / x)
  let P := Real.exp (r * L)
  let c := 1 - r
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  have hP : 0 < P := Real.exp_pos _
  have hc : 0 < c := by dsimp [c]; linarith
  have hfull := SpectralKernel.integrable_integrand r hx
  have htail := hfull.mono_set (Ici_subset_Ici.mpr hL)
  have hsplit := intervalIntegral.integral_Ici_sub_Ici' hfull htail
  have hfinite : (∫ v in (0 : ℝ)..L, SpectralKernel.integrand r x v) ≤ P * L := by
    calc
      _ ≤ ∫ _v in (0 : ℝ)..L, P := by
        apply intervalIntegral.integral_mono_on hL ((SpectralKernel.continuous_integrand r x).intervalIntegrable _ _)
          intervalIntegrable_const
        intro v hv
        have hv0 : 0 ≤ v := hv.1
        have hcosh := SpectralKernel.cosh_le_exp_of_nonneg (show 0 ≤ r * v by positivity)
        have hp : Real.exp (-x * Real.cosh v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos v])
        have ho : Real.exp (r * v) ≤ P := Real.exp_le_exp.mpr (by nlinarith [hv.2])
        simpa only [SpectralKernel.integrand, one_mul] using
          mul_le_mul hp (hcosh.trans ho) (Real.cosh_pos _).le (by positivity)
      _ = P * L := by simp; ring
  have hpoint : ∀ v ∈ Ici L, SpectralKernel.integrand r x v ≤ P * Real.exp (-c * (v - L)) := by
    intro v hv
    have hv0 : 0 ≤ v := hL.trans hv
    have hcosh := SpectralKernel.cosh_le_exp_of_nonneg (show 0 ≤ r * v by positivity)
    have heL : Real.exp L = 2 / x := Real.exp_log (by positivity)
    have he : Real.exp (v - L) = x * (Real.exp v / 2) := by
      rw [Real.exp_sub, heL]
      field_simp
    have harg : v - L ≤ x * Real.cosh v := by
      have hlin : v - L ≤ Real.exp (v - L) := by linarith [Real.add_one_le_exp (v - L)]
      have hhalf : Real.exp v / 2 ≤ Real.cosh v := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-v)]
      rw [he] at hlin
      exact hlin.trans (mul_le_mul_of_nonneg_left hhalf hx.le)
    calc
      _ ≤ Real.exp (-x * Real.cosh v) * Real.exp (r * v) :=
        mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
      _ = Real.exp (-x * Real.cosh v + r * v) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (r * L - c * (v - L)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = P * Real.exp (-c * (v - L)) := by rw [← Real.exp_add]; congr 1; ring
  have htailUpper : (∫ v in Ici L, SpectralKernel.integrand r x v) ≤ 2 * P := by
    calc
      _ ≤ ∫ v in Ici L, P * Real.exp (-c * (v - L)) :=
        setIntegral_mono_on htail ((integrable_exp_tail hc L).const_mul P) measurableSet_Ici hpoint
      _ = P * (1 / c) := by rw [integral_const_mul, integral_exp_tail hc L]
      _ ≤ P * 2 := by
        apply mul_le_mul_of_nonneg_left _ hP.le
        have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
          (show (1 / 2 : ℝ) ≤ c by dsimp [c]; linarith)
        norm_num at hi ⊢
        exact hi
      _ = _ := by ring
  have hpow : (2 / x) ^ r = P := by rw [Real.rpow_def_of_pos (by positivity)]; dsimp [P, L]; congr 1; ring
  rw [hpow]
  change (∫ v in Ici (0 : ℝ), SpectralKernel.integrand r x v) ≤ _
  nlinarith

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/SpectralProbe/Exceptional.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory MaassPoincare
open scoped InnerProductSpace

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/SmallFrequency.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set BesselTransform

lemma cosh_quadratic_lower (v : ℝ) : 1 + v ^ 2 / 2 ≤ Real.cosh v := by
  have h := (Real.hasSum_cosh v).summable.sum_le_tsum (Finset.range 2)
    (fun i _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  rw [(Real.hasSum_cosh v).tsum_eq] at h
  norm_num [Finset.sum_range_succ] at h
  exact h

lemma cosh_small_upper {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (1 / 1000)) :
    Real.cosh v ≤ 1 + 1 / 1000000 := by
  have hsq : 0 ≤ v ^ 2 / 2 ∧ v ^ 2 / 2 ≤ 1 / 2000000 := by
    constructor
    · positivity
    · nlinarith [hv.1, hv.2]
  have he := Real.abs_exp_sub_one_le (x := v ^ 2 / 2)
    (by rw [abs_of_nonneg hsq.1]; linarith)
  have hexp : Real.exp (v ^ 2 / 2) ≤ 1 + 1 / 1000000 := by
    rw [abs_of_nonneg hsq.1] at he
    linarith [(abs_le.mp he).2]
  exact (Real.cosh_le_exp_half_sq v).trans hexp

lemma cosine_small_lower {t v : ℝ} (ht : |t| ≤ 10) (hv : v ∈ Icc (0 : ℝ) (1 / 10)) :
    (1 / 2 : ℝ) ≤ Real.cos (t * v) := by
  have ha : |t * v| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hv.1]
    nlinarith [abs_nonneg t, ht, hv.2]
  have hs : (t * v) ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha, sq_abs (t * v)]
  linarith [Real.one_sub_sq_div_two_le_cos (x := t * v)]

lemma lowFrequency_central_lower {t w : ℝ} (ht : |t| ≤ 10)
    (hw : 60000 ≤ w) (hw' : w ≤ 126000) :
    Real.exp (-w - 1) / 2000 ≤ ∫ v in (0 : ℝ)..(1 / 1000), kCosine0 t w v := by
  have hp : 0 < w := by linarith
  calc
    _ = ∫ _v in (0 : ℝ)..(1 / 1000), Real.exp (-w - 1) / 2 := by simp; ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const ((continuous_kCosine0 t w).intervalIntegrable _ _)
      intro v hv
      have hc := cosh_small_upper hv
      have harg : -w - 1 ≤ -w * Real.cosh v := by
        have hh := mul_le_mul_of_nonneg_left hc hp.le
        nlinarith
      have hcos := cosine_small_lower ht (show v ∈ Icc (0 : ℝ) (1 / 10) by
        exact ⟨hv.1, hv.2.trans (by norm_num)⟩)
      dsimp [kCosine0]
      have hm := mul_le_mul (Real.exp_le_exp.mpr harg) hcos
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.exp_pos _).le
      simpa only [div_eq_mul_inv, one_mul] using hm

lemma lowFrequency_finite_lower {t w : ℝ} (ht : |t| ≤ 10)
    (hw : 60000 ≤ w) (hw' : w ≤ 126000) :
    Real.exp (-w - 1) / 2000 ≤ ∫ v in (0 : ℝ)..(1 / 10), kCosine0 t w v := by
  apply (lowFrequency_central_lower ht hw hw').trans
  apply intervalIntegral.integral_mono_interval (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact mul_nonneg (Real.exp_pos _).le
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (cosine_small_lower ht ⟨hv.1.le, hv.2⟩))
  · exact (continuous_kCosine0 t w).intervalIntegrable _ _

lemma lowFrequency_tail_bound {t w : ℝ} (hw : 60000 ≤ w) :
    |∫ v in Ici (1 / 10 : ℝ), kCosine0 t w v| ≤ Real.exp (-w - 1) / 6000 := by
  have hw0 : 0 < w := by linarith
  have hc : 0 < w / 10 := by positivity
  have hint := (integrable_exp_tail hc (1 / 10)).const_mul (Real.exp (-w - 1))
  have hpoint (v : ℝ) (hv : 1 / 10 ≤ v) :
      |kCosine0 t w v| ≤ Real.exp (-w - 1) * Real.exp (-(w / 10) * (v - 1 / 10)) := by
    have hq := cosh_quadratic_lower v
    have ha : 1 + 1 / 200 + (v - 1 / 10) / 10 ≤ Real.cosh v := by
      nlinarith [sq_nonneg (v - 1 / 10)]
    have he : -w * Real.cosh v ≤ (-w - 1) + -(w / 10) * (v - 1 / 10) := by
      have hh := mul_le_mul_of_nonneg_left ha hw0.le
      nlinarith
    calc
      _ ≤ Real.exp (-w * Real.cosh v) := abs_kCosine0_le le_rfl t v
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr he
  have hn : ‖∫ v in Ici (1 / 10 : ℝ), kCosine0 t w v‖ ≤
      ∫ v in Ici (1 / 10 : ℝ), Real.exp (-w - 1) * Real.exp (-(w / 10) * (v - 1 / 10)) := by
    apply norm_integral_le_of_norm_le hint
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    simpa only [Real.norm_eq_abs] using hpoint v hv
  rw [Real.norm_eq_abs, integral_const_mul, integral_exp_tail hc] at hn
  apply hn.trans
  rw [div_eq_mul_inv (Real.exp (-w - 1)) 6000]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6000)
    (show (6000 : ℝ) ≤ w / 10 by linarith)
  simpa only [one_div] using hh

theorem kCosine_smallFrequency_lower {t w : ℝ} (ht : |t| ≤ 10)
    (hw : 60000 ≤ w) (hw' : w ≤ 126000) :
    Real.exp (-130000) ≤ kCosine t w := by
  have hw0 : 0 < w := by linarith
  have hf := integrable_kCosine0 t hw0
  have htail := hf.mono_set (Ici_subset_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 10))
  have hsplit := intervalIntegral.integral_Ici_sub_Ici' hf htail
  have hfinite := lowFrequency_finite_lower ht hw hw'
  have htailLower := (abs_le.mp (lowFrequency_tail_bound (t := t) hw)).1
  have hlarge : (3000 : ℝ) ≤ Real.exp (129999 - w) := by
    have hh := Real.add_one_le_exp (129999 - w)
    linarith
  have hexp : Real.exp (-w - 1) = Real.exp (-130000) * Real.exp (129999 - w) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmass := mul_le_mul_of_nonneg_left hlarge (Real.exp_pos (-130000)).le
  rw [← hexp] at hmass
  dsimp [kCosine]
  nlinarith only [hsplit, hfinite, htailLower, hmass]

theorem kCosine_scaled_smallFrequency_lower {t s : ℝ} (ht : |t| ≤ 10)
    (hs : s ∈ Icc (10000 : ℝ) 20000) :
    Real.exp (-130000) ≤ kCosine t (2 * Real.pi * s) := by
  apply kCosine_smallFrequency_lower ht
  · have hh := mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (show 0 ≤ s by linarith [hs.1])
    nlinarith [hs.1]
  · have hh := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le
      (show 0 ≤ s by linarith [hs.1])
    nlinarith [hs.2]

def regularAverage (t u : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), probeR (s / u) * kCosine t (2 * Real.pi * s) / s

lemma continuousOn_scaled_kCosine (t : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun s => kCosine t (2 * Real.pi * s)) (Icc u (2 * u)) := by
  intro s hs
  have hs0 : 0 < s := hu.trans_le hs.1
  have hc := (hasDerivAt_kCosine t (show 0 < 2 * Real.pi * s by positivity)).continuousAt
  exact (hc.comp (by fun_prop : ContinuousAt (fun s : ℝ => 2 * Real.pi * s) s)).continuousWithinAt

lemma integrable_regularAverage (t : ℝ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s => probeR (s / u) * kCosine t (2 * Real.pi * s) / s) (Ioi (0 : ℝ)) :=
  integrable_probe_times hu (continuousOn_scaled_kCosine t hu)

theorem regularAverage_smallFrequency_lower {t : ℝ} (ht : |t| ≤ 10) :
    Real.exp (-130000) ≤ regularAverage t 10000 := by
  have hmass : (∫ s in Ioi (0 : ℝ), probeR (s / 10000) * Real.exp (-130000) / s) =
      Real.exp (-130000) := by
    have heq (s : ℝ) : probeR (s / 10000) * Real.exp (-130000) / s =
        Real.exp (-130000) * (probeR (s / 10000) / s) := by ring
    simp_rw [heq]
    rw [integral_const_mul, scaledProbe_mass (by norm_num : (0 : ℝ) < 10000), mul_one]
  rw [← hmass]
  apply integral_mono_ae (integrable_probe_times (by norm_num) continuousOn_const)
    (integrable_regularAverage t (by norm_num))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  by_cases hz : probeR (s / 10000) = 0
  · simp only [hz, zero_mul, zero_div, le_refl]
  · have hcut := probeR_scaled_support (by norm_num : (0 : ℝ) < 10000) hz
    norm_num at hcut
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (kCosine_scaled_smallFrequency_lower ht hcut) (probeR_nonneg _)) hs.le

def lowVector {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ) (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    Lp ℂ 2 (MaassPoincare.quotientArea N) :=
  PoincareBound.scaledCombinationL2 hN I a (scaledProbe 10000) (scaledProbe_continuous _)
    (by norm_num) hP (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 10000) hs) hn0 hnP

theorem lowVector_norm_sq_le {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ)
    (hP : 0 < P) (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖lowVector hN I a P hP hn0 hnP‖ ^ 2 ≤
      2 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have h := PoincareBound.scaledCombinationL2_norm_sq_le hN I a (scaledProbe 10000)
    (scaledProbe_continuous _) (by norm_num : (0 : ℝ) < 10000) hP
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 10000) hs) hn0 hnP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0 : 0 ≤ 1 + 2 * Real.pi * P / ((N : ℝ) * 10000) := by positivity
  have hprod := mul_le_mul_of_nonneg_left
    (scaledProbe_logMass_le (by norm_num : (0 : ℝ) < 10000)) hk0
  have hsmall : (1 + 2 * Real.pi * P / ((N : ℝ) * 10000)) * (5 / 3) ≤ 2 * (1 + P / N) := by
    have hpi := mul_le_mul_of_nonneg_right Real.pi_le_four (div_pos hP hN0).le
    have heq : 2 * Real.pi * P / ((N : ℝ) * 10000) = 2 * Real.pi * (P / N) / 10000 := by
      field_simp
    rw [heq]
    nlinarith [div_pos hP hN0]
  exact h.trans (mul_le_mul_of_nonneg_right (hprod.trans hsmall)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/BesselTransform/KExceptional.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder MeasureTheory Set
open scoped Topology

lemma realK_abs_order (r x : ℝ) : SpectralKernel.K |r| x = SpectralKernel.K r x := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr]
    simp [SpectralKernel.K, SpectralKernel.integrand, neg_mul, Real.cosh_neg]

lemma norm_K_small_upper {ν : ℂ} {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hν : |ν.re| ≤ 1 / 4) :
    ‖K ν x‖ ≤ (Real.log (2 / x) + 2) * (2 / x) ^ |ν.re| := by
  calc
    _ ≤ SpectralKernel.K ν.re x := norm_K_le_realK ν hx
    _ = SpectralKernel.K |ν.re| x := (realK_abs_order _ _).symm
    _ ≤ _ := realK_small_upper hx hx' (abs_nonneg _) hν

lemma norm_four_div_pi : ‖(4 / Real.pi : ℂ)‖ ≤ 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num only [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
  apply (div_le_iff₀ Real.pi_pos).mpr
  nlinarith [Real.pi_gt_three]

lemma norm_oppositeSignKernel_exceptional_le {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    ‖oppositeSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      2 * (Real.log (2 / x) + 2) * (2 / x) ^ (2 * r) := by
  have hν : |(2 * Complex.I * ((r : ℂ) * Complex.I)).re| = 2 * r := by
    simp [Complex.mul_re, Complex.mul_im, abs_mul, abs_of_nonneg hr]
  have hK := norm_K_small_upper hx hx' (ν := 2 * Complex.I * ((r : ℂ) * Complex.I))
    (by rw [hν]; linarith)
  rw [hν] at hK
  have hcosh : ‖Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I))‖ ≤ 1 := by
    have h := norm_cosh_le_real_cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I))
    simpa [Complex.mul_re, Complex.mul_im] using h
  rw [oppositeSignKernel, norm_mul, norm_mul]
  calc
    _ ≤ (2 : ℝ) * 1 * ((Real.log (2 / x) + 2) * (2 / x) ^ (2 * r)) :=
      mul_le_mul (mul_le_mul norm_four_div_pi hcosh (norm_nonneg _) (by norm_num)) hK
        (norm_nonneg _) (by norm_num)
    _ = _ := by ring

lemma norm_oppositeSignKernel_exceptional_support_le {x Y r : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    ‖oppositeSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hL' : Real.log (2 / x) + 2 ≤ 12 * (1 + Real.log (2 * Y)) := by linarith
  have hp := power_argument_support_upper hx (by linarith) hlo hr.le hr'
  have hLn : 0 ≤ Real.log (2 / x) + 2 := by
    have h : 0 ≤ Real.log (2 / x) := Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
    linarith
  calc
    _ ≤ 2 * (Real.log (2 / x) + 2) * (2 / x) ^ (2 * r) := norm_oppositeSignKernel_exceptional_le hx hx' hr.le hr'
    _ ≤ 2 * (12 * (1 + Real.log (2 * Y))) * (Real.exp 12 * Y ^ (2 * r)) := by gcongr
    _ = (24 * Real.exp 12) * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by ring
    _ ≤ _ := by
      have hc : (24 : ℝ) * Real.exp 12 ≤ Real.exp 200 := by
        nlinarith [exceptional_numeric_constant, Real.exp_pos 12]
      gcongr

lemma oppositeSignTransform_norm_le {Y : ℝ} (g : LogTest Y) (t : ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ u ∈ Function.support g.profile,
      ‖oppositeSignKernel t (Real.exp u)‖ ≤ C) :
    ‖oppositeSignTransform g.physical t‖ ≤ C * derivativeBudget g := by
  rw [oppositeSignTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * derivativeBudget g := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC

theorem oppositeSignTransform_exceptional_upper {Y r : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    ‖oppositeSignTransform g.physical ((r : ℂ) * Complex.I)‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g * Y ^ (2 * r) := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have h := oppositeSignTransform_norm_le g ((r : ℂ) * Complex.I)
    (C := Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r)) (by positivity) (fun u hu ↦ ?_)
  · convert h using 1 <;> ring
  · have hw := g.window u hu
    exact norm_oppositeSignKernel_exceptional_support_le (Real.exp_pos u) hw.2.2 hY hw.1 hr hr'

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/LogSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder BesselSeries MeasureTheory Set
open scoped Topology BigOperators

def laplaceCoefficient (z : ℂ) (m : ℕ) : ℂ :=
  (-1 / 4 : ℂ) ^ m / ((m.factorial : ℂ) * orderProduct z m)

def exponentialTerm (z : ℂ) (m : ℕ) (u : ℝ) : ℂ :=
  laplaceCoefficient z m * Complex.exp (((2 * m : ℕ) : ℂ) * (u : ℂ) + z * (u : ℂ))

lemma term_exp_argument (z : ℂ) (m : ℕ) (u : ℝ) :
    term (-((Real.exp u : ℂ) / 2) ^ 2) z m =
      laplaceCoefficient z m * Complex.exp (((2 * m : ℕ) : ℂ) * (u : ℂ)) := by
  have hw : -((Real.exp u : ℂ) / 2) ^ 2 = (-1 / 4 : ℂ) * (Real.exp u : ℂ) ^ 2 := by ring
  rw [term, hw, mul_pow, ← pow_mul, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  unfold laplaceCoefficient
  ring

lemma cpow_exp_div_two (z : ℂ) (u : ℝ) :
    ((Real.exp u : ℂ) / 2) ^ z =
      Complex.exp (-z * (Real.log 2 : ℂ)) * Complex.exp (z * (u : ℂ)) := by
  have hp : 0 < Real.exp u / 2 := by positivity
  rw [show (Real.exp u : ℂ) / 2 = ((Real.exp u / 2 : ℝ) : ℂ) by push_cast; rfl]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le,
    Real.log_div (Real.exp_ne_zero u) (by norm_num), Real.log_exp]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

lemma exponentialTerm_eq_phase_mul_term (z : ℂ) (m : ℕ) (u : ℝ) :
    exponentialTerm z m u = Complex.exp (z * (u : ℂ)) *
      term (-((Real.exp u : ℂ) / 2) ^ 2) z m := by
  rw [exponentialTerm, term_exp_argument, Complex.exp_add]
  ring

theorem besselJ_log_series {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (u : ℝ) :
    Complex.besselJ z (Real.exp u) =
      Complex.exp (-z * (Real.log 2 : ℂ)) / Complex.Gamma (z + 1) *
        ∑' m : ℕ, exponentialTerm z m u := by
  rw [Complex.besselJ, regularized_eq_tsum hz, cpow_exp_div_two]
  simp_rw [exponentialTerm_eq_phase_mul_term]
  rw [tsum_mul_left]
  ring

lemma LogTest.tsupport_iteratedDeriv_subset {Y : ℝ} (g : LogTest Y) (j : ℕ) :
    tsupport (iteratedDeriv j g.profile) ⊆ tsupport g.profile := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

lemma LogTest.small_on_tsupport {Y : ℝ} (g : LogTest Y) {u : ℝ}
    (hu : u ∈ tsupport g.profile) : Real.exp u ≤ 1 / 100 := by
  have hs : IsClosed {u : ℝ | Real.exp u ≤ 1 / 100} := isClosed_le Real.continuous_exp continuous_const
  exact closure_minimal (fun u hu ↦ (g.window u hu).2.2) hs hu

lemma norm_exponentialTerm_le_geometric {z : ℂ} (hz : z.re = 0)
    {u : ℝ} (hu : Real.exp u ≤ 1 / 100) (m : ℕ) :
    ‖exponentialTerm z m u‖ ≤ (1 / 2 : ℝ) ^ m := by
  rw [exponentialTerm_eq_phase_mul_term, norm_mul, Complex.norm_exp]
  have he : (z * (u : ℂ)).re = 0 := by simp [Complex.mul_re, hz]
  rw [he, Real.exp_zero, one_mul]
  have h := norm_term_le_geometric (show -(1 / 2 : ℝ) ≤ z.re by rw [hz]; norm_num)
    (-((Real.exp u : ℂ) / 2) ^ 2) m
  apply h.trans
  apply pow_le_pow_left₀ (by positivity)
  rw [norm_neg, norm_square_argument (Real.exp_pos _).le]
  have hs := small_argument_sq (Real.exp_pos u).le hu
  nlinarith

lemma exponentialTerm_mul_integrable {Y : ℝ} (g : LogTest Y) (z : ℂ) (m j : ℕ) :
    Integrable (fun u : ℝ ↦ exponentialTerm z m u * iteratedDeriv j g.profile u) := by
  have hc : Continuous (exponentialTerm z m) := by unfold exponentialTerm; fun_prop
  exact (hc.mul (ContDiff.continuous_iteratedDeriv j g.smooth (by simp))).integrable_of_hasCompactSupport
    (g.iteratedDeriv_compact j).mul_left

lemma norm_exponentialTerm_mul_le {Y : ℝ} (g : LogTest Y) {z : ℂ} (hz : z.re = 0)
    (m j : ℕ) (u : ℝ) :
    ‖exponentialTerm z m u * iteratedDeriv j g.profile u‖ ≤
      (1 / 2 : ℝ) ^ m * ‖iteratedDeriv j g.profile u‖ := by
  by_cases hu : iteratedDeriv j g.profile u = 0
  · simp [hu]
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact norm_exponentialTerm_le_geometric hz
      (g.small_on_tsupport (g.tsupport_iteratedDeriv_subset j (subset_tsupport _ hu))) m

lemma summable_integral_norm_exponentialTerm_mul {Y : ℝ} (g : LogTest Y)
    {z : ℂ} (hz : z.re = 0) (j : ℕ) :
    Summable (fun m : ℕ ↦ ∫ u : ℝ, ‖exponentialTerm z m u * iteratedDeriv j g.profile u‖) := by
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m *
      (∫ u : ℝ, ‖iteratedDeriv j g.profile u‖)) := summable_geometric_two.mul_right _
  apply Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) _ hgeom
  intro m
  calc
    _ ≤ ∫ u : ℝ, (1 / 2 : ℝ) ^ m * ‖iteratedDeriv j g.profile u‖ :=
      integral_mono (exponentialTerm_mul_integrable g z m j).norm
        ((g.iteratedDeriv_integrable j).norm.const_mul _)
        (norm_exponentialTerm_mul_le g hz m j)
    _ = _ := integral_const_mul _ _

theorem integral_tsum_exponentialTerm_mul {Y : ℝ} (g : LogTest Y)
    {z : ℂ} (hz : z.re = 0) (j : ℕ) :
    (∫ u : ℝ, ∑' m : ℕ, exponentialTerm z m u * iteratedDeriv j g.profile u) =
      ∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * iteratedDeriv j g.profile u := by
  exact (integral_tsum_of_summable_integral_norm
    (fun m ↦ exponentialTerm_mul_integrable g z m j)
    (summable_integral_norm_exponentialTerm_mul g hz j)).symm

lemma integral_exponentialTerm_eq_laplaceMoment {Y : ℝ} (g : LogTest Y)
    (z : ℂ) (m j : ℕ) :
    (∫ u : ℝ, exponentialTerm z m u * iteratedDeriv j g.profile u) =
      laplaceCoefficient z m * laplaceMoment g j (((2 * m : ℕ) : ℂ) + z) := by
  unfold exponentialTerm laplaceMoment
  simp_rw [add_mul, mul_assoc]
  rw [integral_const_mul]

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/SpectralProbe/LpFourierBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/BesselTransform/ComplexOrder.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder BesselSeries
open scoped Topology

def orderJ (x : ℝ) (z : ℂ) : ℂ :=
  ((x : ℂ) / 2) ^ z * (Complex.Gamma (z + 1))⁻¹ * (1 + R x z)

def gammaInverseDeriv (z : ℂ) : ℂ :=
  -deriv Complex.Gamma (z + 1) / Complex.Gamma (z + 1) ^ 2

def orderJDeriv (x : ℝ) (z : ℂ) : ℂ :=
  (Complex.log ((x : ℂ) / 2) * ((x : ℂ) / 2) ^ z * (Complex.Gamma (z + 1))⁻¹ +
    ((x : ℂ) / 2) ^ z * gammaInverseDeriv z) * (1 + R x z) +
      (((x : ℂ) / 2) ^ z * (Complex.Gamma (z + 1))⁻¹) * deriv (R x) z

set_option maxHeartbeats 1000000 in
lemma hasDerivAt_orderJ {x : ℝ} {z : ℂ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : z.re = 0) : HasDerivAt (orderJ x) (orderJDeriv x z) z := by
  have hbase : (x : ℂ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast hx.ne') (by norm_num)
  have hp := (Complex.hasStrictDerivAt_const_cpow (x := (x : ℂ) / 2) (y := z)
    (Or.inl hbase)).hasDerivAt
  have hΓ := (Complex.hasDerivAt_Gamma_of_re_pos (s := z + 1) (by simp [hz])).differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).add_const 1)
  have hΓ0 : Complex.Gamma (z + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hz])
  have hR := (hasDerivAt_R hx.le hx' (by rw [hz]; norm_num)).differentiableAt.hasDerivAt
  have hd := ((hp.mul (hΓ.inv hΓ0)).mul (hR.const_add 1))
  change HasDerivAt (fun w : ℂ ↦ ((x : ℂ) / 2) ^ w * (Complex.Gamma (w + 1))⁻¹ * (1 + R x w)) _ z
  convert! hd using 1
  simp only [orderJDeriv, gammaInverseDeriv, mul_one, Function.comp_apply, id_eq,
    Pi.mul_apply, Pi.inv_apply]
  ring

lemma besselJ_eq_orderJ {x : ℝ} {z : ℂ} (hz : -(1 / 4 : ℝ) ≤ z.re) :
    Complex.besselJ z x = orderJ x z := by
  rw [besselJ_eq hz]
  rfl

lemma hasDerivAt_nAtive_besselJ_order {x : ℝ} {z : ℂ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : z.re = 0) : HasDerivAt (fun z : ℂ ↦ Complex.besselJ z x) (orderJDeriv x z) z := by
  apply (hasDerivAt_orderJ hx hx' hz).congr_of_eventuallyEq
  have hs : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hs.mem_nhds (show -(1 / 4 : ℝ) < z.re by rw [hz]; norm_num)] with w hw
  exact besselJ_eq_orderJ hw.le

lemma norm_gammaInverseDeriv_le {z : ℂ} (hz : z.re = 0) (hzi : |z.im| ≤ 2) :
    ‖gammaInverseDeriv z‖ ≤ 8 * Real.exp 8 := by
  have hez : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
  have hg : ‖deriv Complex.Gamma (z + 1)‖ ≤ 8 := by
    rw [hez, add_comm _ 1]
    exact norm_deriv_Gamma_one_add_imag_le_eight _
  have hi : ‖Complex.Gamma (z + 1)‖⁻¹ ≤ Real.exp 4 := by
    rw [hez, add_comm _ 1]
    exact inv_norm_Gamma_one_add_imag_le_exp_four hzi
  rw [gammaInverseDeriv, norm_div, norm_neg, norm_pow, div_eq_mul_inv, ← inv_pow]
  calc
    _ ≤ 8 * (Real.exp 4) ^ 2 :=
      mul_le_mul hg (pow_le_pow_left₀ (by positivity) hi 2) (by positivity) (by norm_num)
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

lemma norm_log_argument {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    ‖Complex.log ((x : ℂ) / 2)‖ = Real.log (2 / x) := by
  rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by positivity), Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (lt_of_le_of_lt (log_argument_le_neg_four hx hx') (by norm_num))]
  rw [Real.log_div hx.ne' (by norm_num), Real.log_div (by norm_num) hx.ne']
  ring

lemma nineteen_exp_eight_le_exp_twenty : (19 : ℝ) * Real.exp 8 ≤ Real.exp 20 := by
  have he : (19 : ℝ) ≤ Real.exp 12 := by
    have h := Real.add_one_le_exp (6 : ℝ)
    rw [show (12 : ℝ) = 6 + 6 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp 12 * Real.exp 8 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; norm_num

theorem norm_orderJDeriv_le {x : ℝ} {z : ℂ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : z.re = 0) (hzi : |z.im| ≤ 2) :
    ‖orderJDeriv x z‖ ≤ Real.exp 20 * (Real.log (2 / x) + 1) := by
  let L := Real.log (2 / x)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  have hp : ‖((x : ℂ) / 2) ^ z‖ = 1 := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz, Real.rpow_zero]
  have hi : ‖(Complex.Gamma (z + 1))⁻¹‖ ≤ Real.exp 4 := by
    have hez : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
    rw [norm_inv, hez, add_comm _ 1]
    exact inv_norm_Gamma_one_add_imag_le_exp_four hzi
  have hg := norm_gammaInverseDeriv_le hz hzi
  have hR : ‖1 + R x z‖ ≤ 2 := by
    have h := (norm_add_le (1 : ℂ) (R x z)).trans
      (add_le_add le_rfl (norm_R_le hx.le hx' (by rw [hz]; norm_num)))
    norm_num only [norm_one] at h
    have hsq := small_argument_sq hx.le hx'
    linarith
  have hDR : ‖deriv (R x) z‖ ≤ 3 := by
    have h := norm_deriv_R_le hx.le hx' (z := z) (by rw [hz]; norm_num)
    have hsq := small_argument_sq hx.le hx'
    linarith
  have hA : ‖Complex.log ((x : ℂ) / 2) * ((x : ℂ) / 2) ^ z *
      (Complex.Gamma (z + 1))⁻¹ + ((x : ℂ) / 2) ^ z * gammaInverseDeriv z‖ ≤
      L * Real.exp 4 + 8 * Real.exp 8 := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, hp, mul_one, one_mul]
    rw [norm_log_argument hx hx']
    exact add_le_add (mul_le_mul_of_nonneg_left hi hL) hg
  have hd : ‖orderJDeriv x z‖ ≤ (L * Real.exp 4 + 8 * Real.exp 8) * 2 + Real.exp 4 * 3 := by
    unfold orderJDeriv
    apply (norm_add_le _ _).trans
    simp only [norm_mul, hp, one_mul]
    exact add_le_add (mul_le_mul hA hR (norm_nonneg _) (by positivity))
      (mul_le_mul hi hDR (norm_nonneg _) (Real.exp_pos _).le)
  have he : Real.exp 4 ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
  calc
    _ ≤ (L * Real.exp 4 + 8 * Real.exp 8) * 2 + Real.exp 4 * 3 := hd
    _ ≤ (2 * L + 19) * Real.exp 8 := by nlinarith [mul_le_mul_of_nonneg_left he hL]
    _ ≤ (19 * Real.exp 8) * (L + 1) := by nlinarith [Real.exp_pos 8]
    _ ≤ _ := mul_le_mul_of_nonneg_right nineteen_exp_eight_le_exp_twenty (by linarith)

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/Removable.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open Filter
open scoped Topology

theorem continuousAt_sameSignKernel_zero {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    ContinuousAt (fun t : ℂ ↦ sameSignKernel t x) 0 := by
  let F : ℂ → ℂ := fun z ↦ Complex.besselJ z x
  let D : ℂ := deriv F 0
  let N : ℂ → ℂ := fun t ↦ F (2 * Complex.I * t) - F (-2 * Complex.I * t)
  have hF : HasDerivAt F D 0 :=
    (hasDerivAt_nAtive_besselJ_order hx hx' (z := 0) (by simp)).differentiableAt.hasDerivAt
  have hp : HasDerivAt (fun t : ℂ ↦ F (2 * Complex.I * t)) (D * (2 * Complex.I)) 0 := by
    convert! hF.comp_of_eq 0 ((hasDerivAt_id (0 : ℂ)).const_mul (2 * Complex.I)) (by simp) using 1
    simp
  have hm : HasDerivAt (fun t : ℂ ↦ F (-2 * Complex.I * t)) (D * (-2 * Complex.I)) 0 := by
    convert! hF.comp_of_eq 0 ((hasDerivAt_id (0 : ℂ)).const_mul (-2 * Complex.I)) (by simp) using 1
    simp
  have hN : HasDerivAt N (4 * Complex.I * D) 0 := by
    convert! hp.sub hm using 1
    ring
  have hS : HasDerivAt (fun t : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * t)) (Real.pi : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).csinh
  have hn : Tendsto (fun t : ℂ ↦ N t / t) (𝓝[≠] 0) (𝓝 (4 * Complex.I * D)) := by
    simpa [slope_fun_def_field, N] using hN.tendsto_slope
  have hs : Tendsto (fun t : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * t) / t) (𝓝[≠] 0)
      (𝓝 (Real.pi : ℂ)) := by
    simpa [slope_fun_def_field] using hS.tendsto_slope
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlim := (tendsto_const_nhds (x := (Real.pi : ℂ) / (2 * Complex.I))).mul (hn.div hs hπ)
  have hval : (Real.pi : ℂ) / (2 * Complex.I) * ((4 * Complex.I * D) / (Real.pi : ℂ)) = 2 * D := by
    field_simp
    ring
  rw [hval] at hlim
  rw [continuousAt_iff_punctured_nhds]
  have hzero : sameSignKernel 0 x = 2 * D := by simp [sameSignKernel, D, F]
  rw [hzero]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  rw [sameSignKernel, ite_eq_right ht0]
  dsimp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ ht0]
  dsimp [N, F]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/LargeFrequency.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder BesselSeries MeasureTheory Set
open scoped Topology BigOperators

def diCoefficient (t : ℝ) : ℂ :=
  (Real.pi : ℂ) / (2 * Complex.I * Complex.sinh ((Real.pi : ℂ) * (t : ℂ)))

lemma norm_diCoefficient_div_Gamma_le_two {t : ℝ} {z : ℂ}
    (ht : 1 ≤ |t|) (hz : z.re = 0) (hzi : |z.im| = 2 * |t|) :
    ‖diCoefficient t / Complex.Gamma (z + 1)‖ ≤ 2 := by
  have hez : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
  have hΓ : ‖Complex.Gamma (z + 1)‖ =
      ‖Complex.Gamma (1 + ((2 * |t| : ℝ) : ℂ) * Complex.I)‖ := by
    rw [hez, add_comm _ 1, ← norm_Gamma_one_add_imag_abs, hzi]
  have hs : ‖Complex.sinh ((Real.pi : ℂ) * (t : ℂ))‖ = Real.sinh (Real.pi * |t|) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
  have hn : ‖diCoefficient t / Complex.Gamma (z + 1)‖ = gammaFactorNorm |t| := by
    rw [norm_div, diCoefficient, norm_div, norm_mul, norm_mul, hs, hΓ]
    norm_num only [Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    unfold gammaFactorNorm
    rw [div_div]
  rw [hn]
  exact gammaFactorNorm_le_two ht

lemma integral_exponentialTerm_four_parts {Y : ℝ} (g : LogTest Y) {z : ℂ}
    (m : ℕ) (hz : ((2 * m : ℕ) : ℂ) + z ≠ 0) :
    (∫ u : ℝ, exponentialTerm z m u * g.profile u) =
      ((((2 * m : ℕ) : ℂ) + z)⁻¹ ^ 4) *
        ∫ u : ℝ, exponentialTerm z m u * iteratedDeriv 4 g.profile u := by
  have h₀ := integral_exponentialTerm_eq_laplaceMoment g z m 0
  simp only [iteratedDeriv_zero] at h₀
  rw [h₀, laplaceMoment_four g hz, integral_exponentialTerm_eq_laplaceMoment g z m 4]
  ring

lemma norm_integral_exponentialTerm_decay {Y : ℝ} (g : LogTest Y) {z : ℂ}
    (hz : z.re = 0) (hzi : 0 < |z.im|) (m : ℕ) :
    ‖∫ u : ℝ, exponentialTerm z m u * g.profile u‖ ≤
      |z.im|⁻¹ ^ 4 * ((1 / 2 : ℝ) ^ m * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) := by
  let freq : ℂ := ((2 * m : ℕ) : ℂ) + z
  have hfreq : |z.im| ≤ ‖freq‖ := by
    simpa only [freq, Complex.add_im, Complex.natCast_im, zero_add] using Complex.abs_im_le_norm freq
  have hfreqp : 0 < ‖freq‖ := hzi.trans_le hfreq
  have hfreq0 : freq ≠ 0 := norm_ne_zero_iff.mp hfreqp.ne'
  have hi : ‖freq‖⁻¹ ≤ |z.im|⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hzi hfreq
  have hint : ‖∫ u : ℝ, exponentialTerm z m u * iteratedDeriv 4 g.profile u‖ ≤
      (1 / 2 : ℝ) ^ m * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
    calc
      _ ≤ ∫ u : ℝ, (1 / 2 : ℝ) ^ m * ‖iteratedDeriv 4 g.profile u‖ :=
        norm_integral_le_of_norm_le ((g.iteratedDeriv_integrable 4).norm.const_mul _)
          (Filter.Eventually.of_forall (norm_exponentialTerm_mul_le g hz m 4))
      _ = _ := integral_const_mul _ _
  rw [integral_exponentialTerm_four_parts g m hfreq0, norm_mul, norm_pow, norm_inv]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi 4) hint (norm_nonneg _) (by positivity)

lemma norm_tsum_integral_exponentialTerm_decay {Y : ℝ} (g : LogTest Y) {z : ℂ}
    (hz : z.re = 0) (hzi : 0 < |z.im|) :
    ‖∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * g.profile u‖ ≤
      2 * |z.im|⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
  have hs₀ := summable_integral_norm_exponentialTerm_mul g hz 0
  simp only [iteratedDeriv_zero] at hs₀
  have hs : Summable (fun m : ℕ ↦ ‖∫ u : ℝ, exponentialTerm z m u * g.profile u‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_integral_le_integral_norm _) hs₀
  have hgeom : Summable (fun m : ℕ ↦ |z.im|⁻¹ ^ 4 * ((1 / 2 : ℝ) ^ m *
      (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖))) :=
    (summable_geometric_two.mul_right _).mul_left _
  calc
    _ ≤ ∑' m : ℕ, ‖∫ u : ℝ, exponentialTerm z m u * g.profile u‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' m : ℕ, |z.im|⁻¹ ^ 4 * ((1 / 2 : ℝ) ^ m *
        (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) :=
      hs.tsum_le_tsum (norm_integral_exponentialTerm_decay g hz hzi) hgeom
    _ = _ := by rw [tsum_mul_left, tsum_mul_right, tsum_geometric_two]; ring

def besselIntegral {Y : ℝ} (g : LogTest Y) (z : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.besselJ z (Real.exp u) * g.profile u

lemma besselIntegral_eq_series {Y : ℝ} (g : LogTest Y) {z : ℂ} (hz : z.re = 0) :
    besselIntegral g z = Complex.exp (-z * (Real.log 2 : ℂ)) / Complex.Gamma (z + 1) *
      ∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * g.profile u := by
  unfold besselIntegral
  simp_rw [besselJ_log_series (show -(1 / 2 : ℝ) ≤ z.re by rw [hz]; norm_num),
    mul_assoc, ← tsum_mul_right]
  rw [integral_const_mul]
  have h := integral_tsum_exponentialTerm_mul g hz 0
  simp only [iteratedDeriv_zero] at h
  rw [h]

lemma norm_diCoefficient_mul_besselIntegral {Y t : ℝ} (g : LogTest Y) {z : ℂ}
    (ht : 1 ≤ |t|) (hz : z.re = 0) (hzi : |z.im| = 2 * |t|) :
    ‖diCoefficient t * besselIntegral g z‖ ≤
      4 * (2 * |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
  have hzimp : 0 < |z.im| := by rw [hzi]; linarith
  have hphase : ‖Complex.exp (-z * (Real.log 2 : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, hz, Complex.neg_im, Complex.ofReal_im]
    simp only [neg_zero, zero_mul, mul_zero, sub_self, Real.exp_zero]
  have hconst : ‖diCoefficient t * (Complex.exp (-z * (Real.log 2 : ℂ)) / Complex.Gamma (z + 1))‖ ≤ 2 := by
    have he : diCoefficient t * (Complex.exp (-z * (Real.log 2 : ℂ)) / Complex.Gamma (z + 1)) =
        (diCoefficient t / Complex.Gamma (z + 1)) * Complex.exp (-z * (Real.log 2 : ℂ)) := by ring
    rw [he, norm_mul, hphase, mul_one]
    exact norm_diCoefficient_div_Gamma_le_two ht hz hzi
  rw [besselIntegral_eq_series g hz, ← mul_assoc, norm_mul]
  have hs := norm_tsum_integral_exponentialTerm_decay g hz hzimp
  rw [hzi] at hs
  calc
    _ ≤ 2 * (2 * (2 * |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) :=
      mul_le_mul hconst hs (norm_nonneg _) (by norm_num)
    _ = _ := by ring

lemma continuous_besselJ_exp (z : ℂ) : Continuous (fun u : ℝ ↦ Complex.besselJ z (Real.exp u)) := by
  have hc : Continuous (fun u : ℝ ↦ (Real.exp u : ℂ)) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro u
  exact ContinuousAt.comp (f := fun u : ℝ ↦ (Real.exp u : ℂ)) (x := u)
    (Complex.analyticAt_besselJ z (Complex.ofReal_mem_slitPlane.mpr (Real.exp_pos u))).continuousAt
    hc.continuousAt

lemma besselIntegral_integrable {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    Integrable (fun u : ℝ ↦ Complex.besselJ z (Real.exp u) * g.profile u) :=
  ((continuous_besselJ_exp z).mul g.smooth.continuous).integrable_of_hasCompactSupport g.compact.mul_left

lemma sameSignTransform_eq_besselIntegral {Y : ℝ} (g : LogTest Y) (t : ℝ) (ht : t ≠ 0) :
    sameSignTransform g.physical t = diCoefficient t *
      (besselIntegral g (2 * Complex.I * (t : ℂ)) - besselIntegral g (-2 * Complex.I * (t : ℂ))) := by
  rw [sameSignTransform_eq_logIntegral]
  calc
    _ = ∫ u : ℝ, diCoefficient t *
        (Complex.besselJ (2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u -
          Complex.besselJ (-2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u) := by
      congr 1
      funext u
      unfold sameSignKernel diCoefficient
      rw [ite_eq_right (show (t : ℂ) ≠ 0 by exact_mod_cast ht)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sub (besselIntegral_integrable g _) (besselIntegral_integrable g _)]
      rfl

lemma integral_four_norm_le_budget {Y : ℝ} (g : LogTest Y) :
    (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) ≤ derivativeBudget g := by
  exact Finset.single_le_sum
    (s := Finset.range 7) (f := fun j : ℕ ↦ ∫ u : ℝ, ‖iteratedDeriv j g.profile u‖)
    (fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (by norm_num : 4 ∈ Finset.range 7)

theorem sameSignTransform_largeFrequency_decay {Y t : ℝ} (g : LogTest Y) (ht : 1 ≤ |t|) :
    ‖sameSignTransform g.physical t‖ ≤
      8 * (1 + |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
  have hz₁ : (2 * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hz₂ : (-2 * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hi₁ : |(2 * Complex.I * (t : ℂ)).im| = 2 * |t| := by simp [Complex.mul_im, Complex.mul_re, abs_mul]
  have hi₂ : |(-2 * Complex.I * (t : ℂ)).im| = 2 * |t| := by simp [Complex.mul_im, Complex.mul_re, abs_mul]
  have h₁ := norm_diCoefficient_mul_besselIntegral g ht hz₁ hi₁
  have h₂ := norm_diCoefficient_mul_besselIntegral g ht hz₂ hi₂
  have hinv : (2 * |t|)⁻¹ ^ 4 ≤ (1 + |t|)⁻¹ ^ 4 := by
    apply pow_le_pow_left₀ (by positivity) _ 4
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0 < 1 + |t| by positivity) (show 1 + |t| ≤ 2 * |t| by linarith)
  rw [sameSignTransform_eq_besselIntegral g t (by intro h; norm_num [h] at ht), mul_sub]
  calc
    _ ≤ ‖diCoefficient t * besselIntegral g (2 * Complex.I * (t : ℂ))‖ +
        ‖diCoefficient t * besselIntegral g (-2 * Complex.I * (t : ℂ))‖ := norm_sub_le _ _
    _ ≤ 8 * (2 * |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by linarith
    _ ≤ _ := by gcongr

theorem sameSignTransform_largeFrequency_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (ht : 1 ≤ |t|) :
    ‖sameSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hc : (8 : ℝ) ≤ Real.exp 200 * (1 + Real.log (2 * Y)) := by
    nlinarith [Real.add_one_le_exp (200 : ℝ), Real.exp_pos 200]
  have hb := integral_four_norm_le_budget g
  have hnonneg : 0 ≤ ∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖ := integral_nonneg fun _ ↦ norm_nonneg _
  calc
    _ ≤ 8 * (1 + |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) :=
      sameSignTransform_largeFrequency_decay g ht
    _ = (8 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) * (1 + |t|)⁻¹ ^ 4 := by ring
    _ ≤ (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * (1 + |t|)⁻¹ ^ 4 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hc hb hnonneg (by positivity)) (by positivity)
    _ = _ := by rw [div_eq_mul_inv, ← inv_pow]

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/SmallFrequency.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder MeasureTheory Set
open scoped Topology

def smallOrderStrip : Set ℂ := {z | z.re = 0 ∧ -2 ≤ z.im ∧ z.im ≤ 2}

lemma convex_smallOrderStrip : Convex ℝ smallOrderStrip :=
  (convex_hyperplane Complex.reLm.isLinear (0 : ℝ)).inter
    ((convex_halfSpace_ge Complex.imLm.isLinear (-2 : ℝ)).inter
      (convex_halfSpace_le Complex.imLm.isLinear (2 : ℝ)))

lemma norm_besselJ_imag_difference_le {x t : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (ht : |t| ≤ 1) :
    ‖Complex.besselJ (((2 * t : ℝ) : ℂ) * Complex.I) x -
      Complex.besselJ (((-2 * t : ℝ) : ℂ) * Complex.I) x‖ ≤
      4 * |t| * Real.exp 20 * (Real.log (2 / x) + 1) := by
  have hminus : (((-2 * t : ℝ) : ℂ) * Complex.I) ∈ smallOrderStrip := by
    norm_num [smallOrderStrip, Complex.mul_re, Complex.mul_im]
    constructor <;> linarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2]
  have hplus : (((2 * t : ℝ) : ℂ) * Complex.I) ∈ smallOrderStrip := by
    norm_num [smallOrderStrip, Complex.mul_re, Complex.mul_im]
    constructor <;> linarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun z : ℂ ↦ Complex.besselJ z x)
    (C := Real.exp 20 * (Real.log (2 / x) + 1)) (s := smallOrderStrip)
    (fun z hz ↦ (hasDerivAt_nAtive_besselJ_order hx hx' hz.1).differentiableAt)
    (fun z hz ↦ by
      rw [(hasDerivAt_nAtive_besselJ_order hx hx' hz.1).deriv]
      exact norm_orderJDeriv_le hx hx' hz.1 (abs_le.mpr hz.2))
    convex_smallOrderStrip hminus hplus
  have he : (((2 * t : ℝ) : ℂ) * Complex.I) - (((-2 * t : ℝ) : ℂ) * Complex.I) =
      (4 : ℂ) * (t : ℂ) * Complex.I := by push_cast; ring
  rw [he, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  norm_num only [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num] at h
  nlinarith

lemma norm_diCoefficient (t : ℝ) :
    ‖diCoefficient t‖ = Real.pi / (2 * Real.sinh (Real.pi * |t|)) := by
  have hs : ‖Complex.sinh ((Real.pi : ℂ) * (t : ℂ))‖ = Real.sinh (Real.pi * |t|) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
  rw [diCoefficient, norm_div, norm_mul, norm_mul, hs]
  norm_num only [Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

lemma norm_diCoefficient_mul_frequency_le_half {t : ℝ} (ht : t ≠ 0) :
    ‖diCoefficient t‖ * |t| ≤ 1 / 2 := by
  have htp : 0 < |t| := abs_pos.mpr ht
  have hs : 0 < Real.sinh (Real.pi * |t|) := Real.sinh_pos_iff.mpr (by positivity)
  have hlo : Real.pi * |t| ≤ Real.sinh (Real.pi * |t|) := Real.self_le_sinh_iff.mpr (by positivity)
  rw [norm_diCoefficient, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sinh (Real.pi * |t|))).mpr
  nlinarith

lemma sameSignKernel_eq_diCoefficient (t x : ℝ) (ht : t ≠ 0) :
    sameSignKernel t x = diCoefficient t *
      (Complex.besselJ (2 * Complex.I * (t : ℂ)) x - Complex.besselJ (-2 * Complex.I * (t : ℂ)) x) := by
  unfold sameSignKernel diCoefficient
  rw [ite_eq_right (show (t : ℂ) ≠ 0 by exact_mod_cast ht)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem norm_sameSignKernel_smallFrequency_le {x t : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (ht : |t| ≤ 1) :
    ‖sameSignKernel t x‖ ≤ 2 * Real.exp 20 * (Real.log (2 / x) + 1) := by
  have hL : 0 ≤ Real.log (2 / x) := Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  by_cases ht0 : t = 0
  · subst t
    simp only [sameSignKernel, Complex.ofReal_zero, ite_true, norm_mul]
    norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have hd := norm_orderJDeriv_le hx hx' (z := 0) (by simp) (by simp)
    rw [← (hasDerivAt_nAtive_besselJ_order hx hx' (z := 0) (by simp)).deriv] at hd
    calc
      _ ≤ 2 * (Real.exp 20 * (Real.log (2 / x) + 1)) :=
        mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = _ := by ring
  have hJ := norm_besselJ_imag_difference_le hx hx' ht
  have hord₁ : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hord₂ : -2 * Complex.I * (t : ℂ) = ((-2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [sameSignKernel_eq_diCoefficient t x ht0, hord₁, hord₂, norm_mul]
  calc
    _ ≤ ‖diCoefficient t‖ * (4 * |t| * Real.exp 20 * (Real.log (2 / x) + 1)) :=
      mul_le_mul_of_nonneg_left hJ (norm_nonneg _)
    _ = 4 * (‖diCoefficient t‖ * |t|) * Real.exp 20 * (Real.log (2 / x) + 1) := by ring
    _ ≤ _ := by
      have hcoef := norm_diCoefficient_mul_frequency_le_half ht0
      have h := mul_le_mul_of_nonneg_right hcoef
        (show 0 ≤ Real.exp 20 * (Real.log (2 / x) + 1) by positivity)
      nlinarith

lemma smallFrequency_numeric_constant : (352 : ℝ) * Real.exp 20 ≤ Real.exp 200 := by
  have he : (352 : ℝ) ≤ Real.exp 180 := by
    have h := Real.add_one_le_exp (90 : ℝ)
    rw [show (180 : ℝ) = 90 + 90 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp 180 * Real.exp 20 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; norm_num

lemma norm_sameSignKernel_smallFrequency_support_le {x Y t : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (ht : |t| ≤ 1) :
    ‖sameSignKernel t x‖ ≤ Real.exp 200 * (1 + Real.log (2 * Y)) / (1 + |t|) ^ 4 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hL' : Real.log (2 / x) + 1 ≤ 11 * (1 + Real.log (2 * Y)) := by linarith
  have hK := norm_sameSignKernel_smallFrequency_le hx hx' ht
  have hK' : ‖sameSignKernel t x‖ ≤ 22 * Real.exp 20 * (1 + Real.log (2 * Y)) := by
    have hm := mul_le_mul_of_nonneg_left hL' (show 0 ≤ 2 * Real.exp 20 by positivity)
    nlinarith
  have hden : (1 + |t|) ^ 4 ≤ (16 : ℝ) := by
    convert pow_le_pow_left₀ (show 0 ≤ 1 + |t| by positivity) (show 1 + |t| ≤ 2 by linarith) 4 using 1 <;> norm_num
  apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 4)).mpr
  have hprod := mul_le_mul hK' hden (by positivity) (show 0 ≤ 22 * Real.exp 20 * (1 + Real.log (2 * Y)) by positivity)
  have hc := mul_le_mul_of_nonneg_right smallFrequency_numeric_constant (show 0 ≤ 1 + Real.log (2 * Y) by positivity)
  nlinarith

theorem sameSignTransform_smallFrequency_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (ht : |t| ≤ 1) :
    ‖sameSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have h := sameSignTransform_norm_le g t
    (C := Real.exp 200 * (1 + Real.log (2 * Y)) / (1 + |t|) ^ 4) (by positivity) (fun u hu ↦ ?_)
  · convert h using 1 <;> ring
  · have hw := g.window u hu
    exact norm_sameSignKernel_smallFrequency_support_le (Real.exp_pos u) hw.2.2 hY hw.1 ht

theorem sameSignTransform_real_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    ‖sameSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  rcases le_total |t| 1 with ht | ht
  · exact sameSignTransform_smallFrequency_upper g hY ht
  · exact sameSignTransform_largeFrequency_upper g hY ht

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/RealContinuity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set Filter BesselSeries
open scoped Topology

lemma norm_besselJ_small_imag {x : ℝ} {z : ℂ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : z.re = 0) : ‖Complex.besselJ z x‖ ≤ 2 * ‖Complex.Gamma (z + 1)‖⁻¹ := by
  have hp : ‖((x : ℂ) / 2) ^ z‖ = 1 := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz, Real.rpow_zero]
  have hR : ‖1 + R x z‖ ≤ 2 := by
    have hh := (norm_add_le (1 : ℂ) (R x z)).trans
      (add_le_add le_rfl (norm_R_le hx.le hx' (by rw [hz]; norm_num)))
    norm_num only [norm_one] at hh
    have hs := small_argument_sq hx.le hx'
    linarith
  rw [besselJ_eq_orderJ (by rw [hz]; norm_num), orderJ, norm_mul, norm_mul, hp, one_mul, norm_inv]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr (norm_nonneg _))

lemma continuous_besselIntegral_imag {Y : ℝ} (g : LogTest Y) (z : ℝ → ℂ)
    (hz : Continuous z) (hzre : ∀ t, (z t).re = 0) : Continuous (fun t => besselIntegral g (z t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  have hΓnAtive : ContinuousAt Complex.Gamma (z t₀ + 1) :=
    (Complex.hasDerivAt_Gamma_of_re_pos (s := z t₀ + 1) (by simp [hzre])).continuousAt
  have hΓ : ContinuousAt (fun t => Complex.Gamma (z t + 1)) t₀ :=
    ContinuousAt.comp (f := fun t : ℝ => z t + 1) (x := t₀) hΓnAtive (hz.continuousAt.add_const 1)
  have hΓ0 : Complex.Gamma (z t₀ + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hzre])
  have hi := hΓ.norm.inv₀ (norm_ne_zero_iff.mpr hΓ0)
  have hb : ∀ᶠ t in 𝓝 t₀, ‖Complex.Gamma (z t + 1)‖⁻¹ < ‖Complex.Gamma (z t₀ + 1)‖⁻¹ + 1 :=
    hi.eventually (gt_mem_nhds (lt_add_one _))
  unfold besselIntegral
  apply continuousAt_of_dominated
    (bound := fun u => (2 * (‖Complex.Gamma (z t₀ + 1)‖⁻¹ + 1)) * ‖g.profile u‖)
  · exact Eventually.of_forall (fun t => (besselIntegral_integrable g (z t)).aestronglyMeasurable)
  · filter_upwards [hb] with t ht
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_besselJ_small_imag (Real.exp_pos u) (g.window u hu).2.2 (hzre t)).trans
        (mul_le_mul_of_nonneg_left ht.le (by norm_num))
  · exact g.integrable.norm.const_mul _
  · apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero]
      exact continuousAt_const
    · exact ((hasDerivAt_nAtive_besselJ_order (Real.exp_pos u) (g.window u hu).2.2
        (hzre t₀)).continuousAt.comp (f := z) (x := t₀) hz.continuousAt).mul continuousAt_const

theorem continuous_sameSignTransform_real {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (fun t : ℝ => sameSignTransform g.physical (t : ℂ)) := by
  have hcpos := continuous_besselIntegral_imag g (fun t => 2 * Complex.I * (t : ℂ))
    (by fun_prop) (by intro t; simp [Complex.mul_re])
  have hcneg := continuous_besselIntegral_imag g (fun t => -2 * Complex.I * (t : ℂ))
    (by fun_prop) (by intro t; simp [Complex.mul_re])
  apply continuous_iff_continuousAt.mpr
  intro t₀
  by_cases ht₀ : t₀ = 0
  · subst t₀
    rw [continuousAt_iff_punctured_nhds]
    have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    let C := Real.exp 200 * (1 + Real.log (2 * Y))
    have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (by linarith)
    have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 := by
      filter_upwards [nhdsWithin_le_nhds (show ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 from
        (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by norm_num)))] with t ht
      exact ht.le
    have hm : ∀ᶠ t : ℝ in 𝓝[≠] 0, AEStronglyMeasurable
        (fun u => sameSignKernel (t : ℂ) (Real.exp u) * g.profile u) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      have he : (fun u => sameSignKernel (t : ℂ) (Real.exp u) * g.profile u) =
          (fun u => diCoefficient t * (Complex.besselJ (2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u -
            Complex.besselJ (-2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u)) := by
        funext u
        rw [sameSignKernel_eq_diCoefficient t _ ht0]
        ring
      rw [he]
      exact (((besselIntegral_integrable g _).sub (besselIntegral_integrable g _)).const_mul _).aestronglyMeasurable
    have hd : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ u : ℝ, ‖sameSignKernel (t : ℂ) (Real.exp u) * g.profile u‖ ≤ C * ‖g.profile u‖ := by
      filter_upwards [hnear] with t ht
      apply Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp only [hu, mul_zero, norm_zero, le_refl]
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hw := g.window u hu
        have hh := norm_sameSignKernel_smallFrequency_support_le (Real.exp_pos u) hw.2.2 hY hw.1 ht
        exact hh.trans (div_le_self hC (one_le_pow₀ (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|)))
    have hl : ∀ᵐ u : ℝ, Tendsto (fun t : ℝ => sameSignKernel (t : ℂ) (Real.exp u) * g.profile u)
        (𝓝[≠] 0) (𝓝 (sameSignKernel 0 (Real.exp u) * g.profile u)) := by
      apply Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp only [hu, mul_zero]
        exact tendsto_const_nhds
      · have hh := (continuousAt_sameSignKernel_zero (Real.exp_pos u) (g.window u hu).2.2).comp (f := fun t : ℝ => (t : ℂ)) (x := 0)
          (Complex.continuous_ofReal.continuousAt : ContinuousAt (fun t : ℝ => (t : ℂ)) 0)
        exact (hh.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have hh := tendsto_integral_filter_of_dominated_convergence (fun u => C * ‖g.profile u‖)
      hm hd (g.integrable.norm.const_mul C) hl
    simpa only [← sameSignTransform_eq_logIntegral, Complex.ofReal_zero] using hh
  · have hs0 : Complex.sinh ((Real.pi : ℂ) * (t₀ : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
      exact Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero ht₀))
    have hc : ContinuousAt diCoefficient t₀ := by
      unfold diCoefficient
      have hd : Continuous (fun t : ℝ => (2 : ℂ) * Complex.I * Complex.sinh ((Real.pi : ℂ) * (t : ℂ))) := by fun_prop
      exact ContinuousAt.div (f := fun _ : ℝ => (Real.pi : ℂ))
        (g := fun t : ℝ => (2 : ℂ) * Complex.I * Complex.sinh ((Real.pi : ℂ) * (t : ℂ)))
        continuousAt_const hd.continuousAt
        (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero) hs0)
    apply (hc.mul (hcpos.continuousAt.sub hcneg.continuousAt)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht₀] with t ht
    exact sameSignTransform_eq_besselIntegral g t ht

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/ExceptionalContinuity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set Filter BesselSeries BesselOrder
open scoped Topology

lemma hasDerivAt_nAtive_besselJ_order_strip {x : ℝ} {z : ℂ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) < z.re) :
    HasDerivAt (fun w : ℂ => Complex.besselJ w x) (orderJDeriv x z) z := by
  have hbase : (x : ℂ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast hx.ne') (by norm_num)
  have hp := (Complex.hasStrictDerivAt_const_cpow (x := (x : ℂ) / 2) (y := z) (Or.inl hbase)).hasDerivAt
  have hre : 0 < (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hΓ := (Complex.hasDerivAt_Gamma_of_re_pos hre).differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).add_const 1)
  have hΓ0 := Complex.Gamma_ne_zero_of_re_pos hre
  have hR := (hasDerivAt_R hx.le hx' hz.le).differentiableAt.hasDerivAt
  have hd : HasDerivAt (orderJ x) (orderJDeriv x z) z := by
    convert! ((hp.mul (hΓ.inv hΓ0)).mul (hR.const_add 1)) using 1
    simp only [orderJDeriv, gammaInverseDeriv, mul_one, Function.comp_apply, id_eq, Pi.mul_apply, Pi.inv_apply]
    ring
  apply hd.congr_of_eventuallyEq
  have hs : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hs.mem_nhds hz] with w hw
  exact besselJ_eq_orderJ hw.le

lemma integrable_sameSignKernel_nonzero {Y : ℝ} (g : LogTest Y) {t : ℂ} (ht : t ≠ 0) :
    Integrable (fun u : ℝ => sameSignKernel t (Real.exp u) * g.profile u) := by
  have he : (fun u : ℝ => sameSignKernel t (Real.exp u) * g.profile u) =
      (fun u => ((Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * t) / (2 * Complex.I)) *
        (Complex.besselJ (2 * Complex.I * t) (Real.exp u) * g.profile u -
          Complex.besselJ (-2 * Complex.I * t) (Real.exp u) * g.profile u)) := by
    funext u
    rw [sameSignKernel, ite_eq_right ht]
    ring
  rw [he]
  exact ((besselIntegral_integrable g _).sub (besselIntegral_integrable g _)).const_mul _

lemma aestronglyMeasurable_sameSignKernel_zero {Y : ℝ} (g : LogTest Y) :
    AEStronglyMeasurable (fun u : ℝ => sameSignKernel 0 (Real.exp u) * g.profile u) := by
  let F : ℝ → ℝ → ℂ := fun t u => if t = 0 then 0 else sameSignKernel (t : ℂ) (Real.exp u) * g.profile u
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ)) (f := F)
  · intro t
    by_cases ht : t = 0
    · simpa only [F, ht, ite_true] using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0 : ℂ)))
    · simpa only [F, ite_eq_right ht] using (integrable_sameSignKernel_nonzero g (Complex.ofReal_ne_zero.mpr ht)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [F, hu, mul_zero, ite_self]
      exact tendsto_const_nhds
    · have hc := (continuousAt_sameSignKernel_zero (Real.exp_pos u) (g.window u hu).2.2).comp
        (f := fun t : ℝ => (t : ℂ)) (x := 0) Complex.continuous_ofReal.continuousAt
      apply ((hc.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [F, ite_eq_right (show t ≠ 0 from ht), Function.comp_apply, Pi.mul_apply]

lemma continuousAt_sameSignKernel_strip {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) {t : ℂ}
    (ht : t ≠ 0) (hp : -(1 / 4 : ℝ) < (2 * Complex.I * t).re)
    (hm : -(1 / 4 : ℝ) < (-2 * Complex.I * t).re)
    (hs : Complex.sinh ((Real.pi : ℂ) * t) ≠ 0) : ContinuousAt (fun w => sameSignKernel w x) t := by
  have hpos := (hasDerivAt_nAtive_besselJ_order_strip hx hx' hp).continuousAt.comp
    (f := fun w : ℂ => 2 * Complex.I * w) (x := t) (by fun_prop)
  have hneg := (hasDerivAt_nAtive_besselJ_order_strip hx hx' hm).continuousAt.comp
    (f := fun w : ℂ => -2 * Complex.I * w) (x := t) (by fun_prop)
  have hsin : Continuous (fun w : ℂ => Complex.sinh ((Real.pi : ℂ) * w)) := by fun_prop
  have hc := (continuousAt_const.div (f := fun _ : ℂ => (Real.pi : ℂ)) hsin.continuousAt hs).mul
    ((hpos.sub hneg).div_const (2 * Complex.I))
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ht] with w hw
  simp only [sameSignKernel, ite_eq_right hw, Function.comp_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply]

lemma continuous_sameSignKernel_exceptional {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    Continuous (fun r : Icc (0 : ℝ) (7 / 64) => sameSignKernel ((r.val : ℂ) * Complex.I) x) := by
  have hi : Continuous (fun r : Icc (0 : ℝ) (7 / 64) => (r.val : ℂ) * Complex.I) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r.val = 0
  · have hh := continuousAt_sameSignKernel_zero hx hx'
    exact ContinuousAt.comp_of_eq hh hi.continuousAt (by simp [hr])
  · have hrpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    have hs : Complex.sinh ((Real.pi : ℂ) * ((r.val : ℂ) * Complex.I)) ≠ 0 := by
      rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sin_exceptional_pos hrpos r.property.2).ne') Complex.I_ne_zero
    have hp : -(1 / 4 : ℝ) < (2 * Complex.I * ((r.val : ℂ) * Complex.I)).re := by
      norm_num [Complex.mul_re, Complex.mul_im]
      nlinarith [r.property.2]
    have hm : -(1 / 4 : ℝ) < (-2 * Complex.I * ((r.val : ℂ) * Complex.I)).re := by
      norm_num [Complex.mul_re, Complex.mul_im]
      nlinarith [r.property.1]
    exact (continuousAt_sameSignKernel_strip hx hx'
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero) hp hm hs).comp
        (f := fun s : Icc (0 : ℝ) (7 / 64) => (s.val : ℂ) * Complex.I) (x := r) hi.continuousAt

theorem continuous_sameSignTransform_exceptional {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (fun r : Icc (0 : ℝ) (7 / 64) => sameSignTransform g.physical ((r.val : ℂ) * Complex.I)) := by
  simp_rw [sameSignTransform_eq_logIntegral]
  let C := Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (7 / 32 : ℝ)
  have hbase : 0 ≤ Real.exp 200 * (1 + Real.log (2 * Y)) := by
    have hh := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    positivity
  apply continuous_of_dominated (bound := fun u => C * ‖g.profile u‖)
  · intro r
    by_cases hr : r.val = 0
    · simpa only [hr, Complex.ofReal_zero, zero_mul] using aestronglyMeasurable_sameSignKernel_zero g
    · exact (integrable_sameSignKernel_nonzero g
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)).aestronglyMeasurable
  · intro r
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hw := g.window u hu
      by_cases hr : r.val = 0
      · simp only [hr, Complex.ofReal_zero, zero_mul]
        have hh := norm_sameSignKernel_smallFrequency_support_le (Real.exp_pos u) hw.2.2 hY hw.1
          (t := 0) (by norm_num)
        norm_num only [abs_zero, add_zero, one_pow, div_one, Complex.ofReal_zero] at hh
        exact hh.trans (le_mul_of_one_le_right hbase (Real.one_le_rpow hY (by norm_num)))
      · have hpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
        have hh := norm_sameSignKernel_exceptional_support_le (Real.exp_pos u) hw.2.2 hY hw.1 hpos r.property.2
        exact hh.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hY (by linarith [r.property.2])) hbase)
  · exact g.integrable.norm.const_mul C
  · apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero]
      exact continuous_const
    · exact (continuous_sameSignKernel_exceptional (Real.exp_pos u) (g.window u hu).2.2).mul continuous_const

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/ClassicalDI/Bessel/SameSignKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section
open Erdos287.BesselTransform Erdos287.BesselSeries MeasureTheory Set
open scoped Topology

lemma sameSignKernel_exceptional {x r : ℝ} (hx : 0 < x)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    sameSignKernel ((r : ℂ) * Complex.I) x =
      (-(Real.pi / (2 * Real.sin (Real.pi * r))) * (J x (-2 * r) - J x (2 * r)) : ℝ) := by
  have hord₁ : 2 * Complex.I * ((r : ℂ) * Complex.I) = ((-2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hord₂ : -2 * Complex.I * ((r : ℂ) * Complex.I) = ((2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hsinh : Complex.sinh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) =
      (Real.sin (Real.pi * r) : ℂ) * Complex.I := by
    rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have hsin : (Real.sin (Real.pi * r) : ℂ) ≠ 0 := by
    exact_mod_cast (sin_exceptional_pos hr hr').ne'
  have ht0 : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') Complex.I_ne_zero
  rw [sameSignKernel, ite_eq_right ht0, hord₁, hord₂, hsinh,
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  push_cast
  field_simp [hsin, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma exceptional_coefficient_mul_order_le_one {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    Real.pi / (2 * Real.sin (Real.pi * r)) * r ≤ 1 := by
  have hs := sin_exceptional_pos hr hr'
  have hlo : 2 * r ≤ Real.sin (Real.pi * r) := by
    have h := Real.mul_le_sin (show 0 ≤ Real.pi * r by positivity)
      (show Real.pi * r ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * r) = 2 * r := by field_simp
    rwa [he] at h
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sin (Real.pi * r))).mpr
  nlinarith [Real.pi_lt_four]

theorem norm_sameSignKernel_exceptional_le {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖sameSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      72 * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) := by
  have hs := sin_exceptional_pos hr hr'
  have hc : 0 < Real.pi / (2 * Real.sin (Real.pi * r)) := by positivity
  rw [sameSignKernel_exceptional hx hr hr', Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_pos hc]
  have hd := abs_J_order_difference_upper hx hx' hr.le hr'
  have hL : 0 ≤ Real.log (2 / x) + 4 := by
    have h := log_argument_le_neg_four hx hx'
    rw [Real.log_div hx.ne' (by norm_num)] at h
    rw [Real.log_div (by norm_num) hx.ne']
    linarith
  calc
    _ ≤ (Real.pi / (2 * Real.sin (Real.pi * r))) *
        (72 * r * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4)) :=
      mul_le_mul_of_nonneg_left hd hc.le
    _ = 72 * (Real.pi / (2 * Real.sin (Real.pi * r)) * r) *
        (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) := by ring
    _ ≤ _ := by
      have h := exceptional_coefficient_mul_order_le_one hr hr'
      gcongr
      nlinarith

theorem sameSignTransform_norm_le {Y : ℝ} (g : LogTest Y) (t : ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ u ∈ Function.support g.profile,
      ‖sameSignKernel t (Real.exp u)‖ ≤ C) :
    ‖sameSignTransform g.physical t‖ ≤ C * derivativeBudget g := by
  rw [sameSignTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * derivativeBudget g := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC

end
end Erdos287.ClassicalDI.Bessel
end

-- Source: Erdos287/ClassicalDI/Bessel/GenericSameSign.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselOrder Erdos287.BesselTransform MeasureTheory Set
open scoped Topology

lemma log_argument_support_upper {x Y : ℝ} (hx : 0 < x) (hY : 0 < Y)
    (hlo : Real.exp (-10) ≤ Y * x) :
    Real.log (2 / x) + 4 ≤ Real.log (2 * Y) + 14 := by
  have h := Real.log_le_log (Real.exp_pos (-10)) hlo
  rw [Real.log_exp, Real.log_mul hY.ne' hx.ne'] at h
  rw [Real.log_div (by norm_num) hx.ne', Real.log_mul (by norm_num) hY.ne']
  linarith

lemma power_argument_support_upper {x Y r : ℝ} (hx : 0 < x) (hY : 0 < Y)
    (hlo : Real.exp (-10) ≤ Y * x) (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (2 / x) ^ (2 * r) ≤ Real.exp 12 * Y ^ (2 * r) := by
  have hm := mul_le_mul_of_nonneg_right hlo (Real.exp_pos 10).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero 10)] at hm
  have he : 2 * Real.exp 10 ≤ Real.exp 12 := by
    rw [show (12 : ℝ) = 2 + 10 by norm_num, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hb : 2 / x ≤ Real.exp 12 * Y := by
    apply (div_le_iff₀ hx).mpr
    have hp := mul_le_mul_of_nonneg_right he (show 0 ≤ Y * x by positivity)
    nlinarith
  calc
    (2 / x) ^ (2 * r) ≤ (Real.exp 12 * Y) ^ (2 * r) :=
      Real.rpow_le_rpow (by positivity) hb (by positivity)
    _ = Real.exp (12 * (2 * r)) * Y ^ (2 * r) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hY.le, ← Real.exp_mul]
    _ ≤ _ := by
      gcongr
      linarith

lemma exceptional_numeric_constant : (1008 : ℝ) * Real.exp 12 ≤ Real.exp 200 := by
  have he : (1008 : ℝ) ≤ Real.exp 100 := by
    have h := Real.add_one_le_exp (50 : ℝ)
    rw [show (100 : ℝ) = 50 + 50 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp 100 * Real.exp 12 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp 112 := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

theorem norm_sameSignKernel_exceptional_support_le {x Y r : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖sameSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hYlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL' : Real.log (2 / x) + 4 ≤ 14 * (1 + Real.log (2 * Y)) := by linarith
  have hp := power_argument_support_upper hx (by linarith) hlo hr.le hr'
  calc
    _ ≤ 72 * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) :=
      norm_sameSignKernel_exceptional_le hx hx' hr hr'
    _ ≤ 72 * (Real.exp 12 * Y ^ (2 * r)) * (14 * (1 + Real.log (2 * Y))) := by
      have hLn : 0 ≤ Real.log (2 / x) + 4 := by
        rw [Real.log_div (by norm_num) hx.ne']
        have h := log_argument_le_neg_four hx hx'
        rw [Real.log_div hx.ne' (by norm_num)] at h
        linarith
      gcongr
    _ = (1008 * Real.exp 12) * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by ring
    _ ≤ _ := by gcongr; exact exceptional_numeric_constant

theorem sameSignTransform_exceptional_upper {Y r : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖sameSignTransform g.physical ((r : ℂ) * Complex.I)‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g * Y ^ (2 * r) := by
  let C := Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r)
  have hC : 0 ≤ C := by
    have h := Real.log_nonneg (show 1 ≤ 2 * Y by linarith)
    dsimp [C]
    positivity
  rw [sameSignTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · have hw := g.window u hu
        have hk := norm_sameSignKernel_exceptional_support_le (Real.exp_pos u) hw.2.2 hY hw.1 hr hr'
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * derivativeBudget g :=
      mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC
    _ = _ := by dsimp [C]; ring

end
end Erdos287.ClassicalDI.Bessel
end

-- Source: Erdos287/ClassicalDI/Bessel/KUpper.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open Erdos287.BesselOrder Erdos287.BesselTransform MeasureTheory Set
open scoped Topology

theorem realK_small_upper {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    SpectralKernel.K r x ≤ (Real.log (2 / x) + 2) * (2 / x) ^ r := by
  let L := Real.log (2 / x)
  let P := Real.exp (r * L)
  let c := 1 - r
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  have hP : 0 < P := Real.exp_pos _
  have hc : 0 < c := by dsimp [c]; linarith
  have hfull := SpectralKernel.integrable_integrand r hx
  have htail := hfull.mono_set (Ici_subset_Ici.mpr hL)
  have hsplit := intervalIntegral.integral_Ici_sub_Ici' hfull htail
  have hfinite : (∫ v in (0 : ℝ)..L, SpectralKernel.integrand r x v) ≤ P * L := by
    calc
      _ ≤ ∫ _v in (0 : ℝ)..L, P := by
        apply intervalIntegral.integral_mono_on hL ((SpectralKernel.continuous_integrand r x).intervalIntegrable _ _)
          intervalIntegrable_const
        intro v hv
        have hv0 : 0 ≤ v := hv.1
        have hcosh := SpectralKernel.cosh_le_exp_of_nonneg (show 0 ≤ r * v by positivity)
        have hp : Real.exp (-x * Real.cosh v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos v])
        have ho : Real.exp (r * v) ≤ P := Real.exp_le_exp.mpr (by nlinarith [hv.2])
        simpa only [SpectralKernel.integrand, one_mul] using
          mul_le_mul hp (hcosh.trans ho) (Real.cosh_pos _).le (by positivity)
      _ = P * L := by simp; ring
  have hpoint : ∀ v ∈ Ici L, SpectralKernel.integrand r x v ≤ P * Real.exp (-c * (v - L)) := by
    intro v hv
    have hv0 : 0 ≤ v := hL.trans hv
    have hcosh := SpectralKernel.cosh_le_exp_of_nonneg (show 0 ≤ r * v by positivity)
    have heL : Real.exp L = 2 / x := Real.exp_log (by positivity)
    have he : Real.exp (v - L) = x * (Real.exp v / 2) := by
      rw [Real.exp_sub, heL]
      field_simp
    have harg : v - L ≤ x * Real.cosh v := by
      have hlin : v - L ≤ Real.exp (v - L) := by linarith [Real.add_one_le_exp (v - L)]
      have hhalf : Real.exp v / 2 ≤ Real.cosh v := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-v)]
      rw [he] at hlin
      exact hlin.trans (mul_le_mul_of_nonneg_left hhalf hx.le)
    calc
      _ ≤ Real.exp (-x * Real.cosh v) * Real.exp (r * v) :=
        mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
      _ = Real.exp (-x * Real.cosh v + r * v) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (r * L - c * (v - L)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = P * Real.exp (-c * (v - L)) := by rw [← Real.exp_add]; congr 1; ring
  have htailUpper : (∫ v in Ici L, SpectralKernel.integrand r x v) ≤ 2 * P := by
    calc
      _ ≤ ∫ v in Ici L, P * Real.exp (-c * (v - L)) :=
        setIntegral_mono_on htail ((integrable_exp_tail hc L).const_mul P) measurableSet_Ici hpoint
      _ = P * (1 / c) := by rw [integral_const_mul, integral_exp_tail hc L]
      _ ≤ P * 2 := by
        apply mul_le_mul_of_nonneg_left _ hP.le
        have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
          (show (1 / 2 : ℝ) ≤ c by dsimp [c]; linarith)
        norm_num at hi ⊢
        exact hi
      _ = _ := by ring
  have hpow : (2 / x) ^ r = P := by rw [Real.rpow_def_of_pos (by positivity)]; dsimp [P, L]; congr 1; ring
  rw [hpow]
  change (∫ v in Ici (0 : ℝ), SpectralKernel.integrand r x v) ≤ _
  nlinarith

end
end Erdos287.ClassicalDI.Bessel
end

-- Source: Erdos287/ClassicalDI/Bessel/OppositeQuarter.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselOrder Erdos287.BesselTransform MeasureTheory Set
open scoped Topology

lemma realK_abs_order (r x : ℝ) : SpectralKernel.K |r| x = SpectralKernel.K r x := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr]
    simp [SpectralKernel.K, SpectralKernel.integrand, neg_mul, Real.cosh_neg]

lemma norm_K_small_upper {ν : ℂ} {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hν : |ν.re| ≤ 1 / 2) :
    ‖K ν x‖ ≤ (Real.log (2 / x) + 2) * (2 / x) ^ |ν.re| := by
  calc
    _ ≤ SpectralKernel.K ν.re x := norm_K_le_realK ν hx
    _ = SpectralKernel.K |ν.re| x := (realK_abs_order _ _).symm
    _ ≤ _ := realK_small_upper hx hx' (abs_nonneg _) hν

lemma norm_four_div_pi : ‖(4 / Real.pi : ℂ)‖ ≤ 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num only [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
  apply (div_le_iff₀ Real.pi_pos).mpr
  nlinarith [Real.pi_gt_three]

lemma norm_oppositeSignKernel_exceptional_le {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    ‖oppositeSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      2 * (Real.log (2 / x) + 2) * (2 / x) ^ (2 * r) := by
  have hν : |(2 * Complex.I * ((r : ℂ) * Complex.I)).re| = 2 * r := by
    simp [Complex.mul_re, Complex.mul_im, abs_mul, abs_of_nonneg hr]
  have hK := norm_K_small_upper hx hx' (ν := 2 * Complex.I * ((r : ℂ) * Complex.I))
    (by rw [hν]; linarith)
  rw [hν] at hK
  have hcosh : ‖Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I))‖ ≤ 1 := by
    have h := norm_cosh_le_real_cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I))
    simpa [Complex.mul_re, Complex.mul_im] using h
  rw [oppositeSignKernel, norm_mul, norm_mul]
  calc
    _ ≤ (2 : ℝ) * 1 * ((Real.log (2 / x) + 2) * (2 / x) ^ (2 * r)) :=
      mul_le_mul (mul_le_mul norm_four_div_pi hcosh (norm_nonneg _) (by norm_num)) hK
        (norm_nonneg _) (by norm_num)
    _ = _ := by ring

lemma norm_oppositeSignKernel_exceptional_support_le {x Y r : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖oppositeSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hL' : Real.log (2 / x) + 2 ≤ 12 * (1 + Real.log (2 * Y)) := by linarith
  have hp := power_argument_support_upper hx (by linarith) hlo hr.le hr'
  have hLn : 0 ≤ Real.log (2 / x) + 2 := by
    have h : 0 ≤ Real.log (2 / x) := Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
    linarith
  calc
    _ ≤ 2 * (Real.log (2 / x) + 2) * (2 / x) ^ (2 * r) := norm_oppositeSignKernel_exceptional_le hx hx' hr.le hr'
    _ ≤ 2 * (12 * (1 + Real.log (2 * Y))) * (Real.exp 12 * Y ^ (2 * r)) := by gcongr
    _ = (24 * Real.exp 12) * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by ring
    _ ≤ _ := by
      have hc : (24 : ℝ) * Real.exp 12 ≤ Real.exp 200 := by
        nlinarith [exceptional_numeric_constant, Real.exp_pos 12]
      gcongr

lemma oppositeSignTransform_norm_le {Y : ℝ} (g : LogTest Y) (t : ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ u ∈ Function.support g.profile,
      ‖oppositeSignKernel t (Real.exp u)‖ ≤ C) :
    ‖oppositeSignTransform g.physical t‖ ≤ C * derivativeBudget g := by
  rw [oppositeSignTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * derivativeBudget g := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC

theorem oppositeSignTransform_exceptional_upper {Y r : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖oppositeSignTransform g.physical ((r : ℂ) * Complex.I)‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g * Y ^ (2 * r) := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have h := oppositeSignTransform_norm_le g ((r : ℂ) * Complex.I)
    (C := Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r)) (by positivity) (fun u hu ↦ ?_)
  · convert h using 1 <;> ring
  · have hw := g.window u hu
    exact norm_oppositeSignKernel_exceptional_support_le (Real.exp_pos u) hw.2.2 hY hw.1 hr hr'

end
end Erdos287.ClassicalDI.Bessel
end

