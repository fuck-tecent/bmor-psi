import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues
import Conjectures.QuantumProblems.SicAllDimensions.P021
import Conjectures.QuantumProblems.SicAllDimensions.P025

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Real MeasureTheory Set
open scoped Filter Topology Pointwise
namespace SIC
private def hyperbolicSubAntiderivative (a y : ℝ) : ℝ :=
  -a * (Real.cosh (a * y) / Real.sinh (a * y)) + 1 / y
private lemma hyperbolicSubAntiderivative_hasDerivAt {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (hyperbolicSubAntiderivative a)
      (a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) y := by
  have hs : Real.sinh (a * y) ≠ 0 := (Real.sinh_ne_zero).mpr (mul_pos ha hy).ne'
  have hmul : HasDerivAt (fun x : ℝ => a * x) a y := by
    simpa using (hasDerivAt_id y).const_mul a
  have hcosh : HasDerivAt (fun x : ℝ => Real.cosh (a * x))
      (Real.sinh (a * y) * a) y := (Real.hasDerivAt_cosh (a * y)).comp y hmul
  have hsinh : HasDerivAt (fun x : ℝ => Real.sinh (a * x))
      (Real.cosh (a * y) * a) y := (Real.hasDerivAt_sinh (a * y)).comp y hmul
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-1 / y ^ 2) y := by
    convert (hasDerivAt_inv hy.ne') using 1
    · funext x
      simp [one_div]
    · ring
  have h := ((hcosh.div hsinh hs).const_mul (-a)).add hinv
  convert h using 1
  · ext x
    simp [hyperbolicSubAntiderivative]
  · apply Eq.symm
    calc
      -a * ((Real.sinh (a * y) * a * Real.sinh (a * y) -
          Real.cosh (a * y) * (Real.cosh (a * y) * a)) /
          Real.sinh (a * y) ^ 2) + -1 / y ^ 2 =
          a ^ 2 * ((Real.cosh (a * y) ^ 2 - Real.sinh (a * y) ^ 2) /
            Real.sinh (a * y) ^ 2) - 1 / y ^ 2 := by ring
      _ = a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2 := by
        rw [Real.cosh_sq_sub_sinh_sq]
        ring
private lemma subtractedSinhKernel_nonpos {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2 ≤ 0 := by
  have hshpos : 0 < Real.sinh (a * y) := Real.sinh_pos_iff.mpr (mul_pos ha hy)
  have hsq := sq_le_sinh_sq (a * y)
  have hdiv : a ^ 2 / Real.sinh (a * y) ^ 2 ≤ 1 / y ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hshpos) (sq_pos_of_pos hy)).2
    nlinarith [hsq]
  linarith
private lemma cosh_div_sinh_eq_exp_quotient {x : ℝ} (hx : 0 < x) :
    Real.cosh x / Real.sinh x =
      (1 + Real.exp (-(2 * x))) / (1 - Real.exp (-(2 * x))) := by
  have hs : Real.sinh x ≠ 0 := (Real.sinh_ne_zero).mpr hx.ne'
  have hq : Real.exp (-(2 * x)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 1 - Real.exp (-(2 * x)) ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hplus : 1 + Real.exp (-(2 * x)) = 2 * Real.exp (-x) * Real.cosh x := by
    have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    rw [Real.cosh_eq, show -(2 * x) = -x + -x by ring, Real.exp_add]
    nlinarith [he]
  apply (div_eq_div_iff hs hd).2
  rw [hplus, SIC.one_sub_exp_neg_two_mul]
  ring
private lemma cosh_div_sinh_tendsto_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun y : ℝ => Real.cosh (a * y) / Real.sinh (a * y))
      Filter.atTop (nhds 1) := by
  have hlin : Filter.Tendsto (fun y : ℝ => -(2 * a) * y) Filter.atTop Filter.atBot :=
    (Filter.tendsto_const_mul_atBot_of_neg (by linarith : -(2 * a) < 0)).2 Filter.tendsto_id
  have hq : Filter.Tendsto (fun y : ℝ => Real.exp (-(2 * (a * y)))) Filter.atTop (nhds 0) := by
    have heq : (fun y : ℝ => Real.exp (-(2 * (a * y)))) =
        (fun y : ℝ => Real.exp (-(2 * a) * y)) := by
      funext y
      congr 1
      ring
    rw [heq]
    simpa only [Function.comp_def] using Real.tendsto_exp_atBot.comp hlin
  have hconst : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have hnum : Filter.Tendsto
      (fun y : ℝ => 1 + Real.exp (-(2 * (a * y)))) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using hconst.add hq
  have hden : Filter.Tendsto
      (fun y : ℝ => 1 - Real.exp (-(2 * (a * y)))) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using hconst.sub hq
  have htop : Filter.Tendsto
      (fun y : ℝ => (1 + Real.exp (-(2 * (a * y)))) /
        (1 - Real.exp (-(2 * (a * y))))) Filter.atTop (nhds 1) := by
    have h := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    convert h using 1 with y
    simp
  apply htop.congr'
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with y hy
  exact (cosh_div_sinh_eq_exp_quotient (mul_pos ha hy)).symm
private lemma hyperbolicSubAntiderivative_tendsto_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (hyperbolicSubAntiderivative a) Filter.atTop (nhds (-a)) := by
  have hinv : Filter.Tendsto (fun y : ℝ => 1 / y) Filter.atTop (nhds 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero :
      Filter.Tendsto (fun y : ℝ => y⁻¹) Filter.atTop (nhds 0))
  have h := ((cosh_div_sinh_tendsto_atTop ha).const_mul (-a)).add hinv
  convert h using 1
  · ext y
    simp [hyperbolicSubAntiderivative]
  · ring_nf
private lemma subtractedSinh_deriv_ratio_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun y : ℝ => -(a ^ 2 * y * Real.sinh (a * y)) /
        (Real.sinh (a * y) + a * y * Real.cosh (a * y)))
      (𝓝[>] (0 : ℝ)) (nhds 0) := by
  have hleft : Filter.Tendsto (fun y : ℝ => -(a ^ 2) * y)
      (𝓝[>] (0 : ℝ)) (nhds 0) := by
    have hright : Filter.Tendsto (fun y : ℝ => y) (𝓝[>] (0 : ℝ)) (nhds 0) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hright.const_mul (-(a ^ 2))
  apply Filter.Tendsto.squeeze' hleft tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hp : 0 < a * y := mul_pos ha hy
    have hs : 0 < Real.sinh (a * y) := Real.sinh_pos_iff.mpr hp
    have hc : 0 < Real.cosh (a * y) := Real.cosh_pos _
    have hden : 0 < Real.sinh (a * y) + a * y * Real.cosh (a * y) := add_pos_of_pos_of_nonneg hs (mul_nonneg hp.le hc.le)
    have hle : Real.sinh (a * y) ≤
        Real.sinh (a * y) + a * y * Real.cosh (a * y) :=
      le_add_of_nonneg_right (mul_nonneg hp.le hc.le)
    have hcoeff : 0 ≤ a ^ 2 * y := mul_nonneg (sq_nonneg a) hy.le
    have hm := mul_le_mul_of_nonneg_left hle hcoeff
    apply (le_div_iff₀ hden).2
    nlinarith [hm]
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hp : 0 < a * y := mul_pos ha hy
    have hs : 0 < Real.sinh (a * y) := Real.sinh_pos_iff.mpr hp
    have hc : 0 < Real.cosh (a * y) := Real.cosh_pos _
    have hden : 0 < Real.sinh (a * y) + a * y * Real.cosh (a * y) := add_pos_of_pos_of_nonneg hs (mul_nonneg hp.le hc.le)
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg (sq_nonneg a) hy.le) hs.le)) hden.le
private lemma subtractedSinh_num_hasDerivAt (a y : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sinh (a * x) - a * x * Real.cosh (a * x))
      (-(a ^ 2 * y * Real.sinh (a * y))) y := by
  have hmul : HasDerivAt (fun x : ℝ => a * x) a y := by
    simpa using (hasDerivAt_id y).const_mul a
  have hs := (Real.hasDerivAt_sinh (a * y)).comp y hmul
  have hc := (Real.hasDerivAt_cosh (a * y)).comp y hmul
  convert hs.sub (hmul.mul hc) using 1
  · funext x
    dsimp
  · dsimp
    ring
private lemma subtractedSinh_den_hasDerivAt (a y : ℝ) :
    HasDerivAt (fun x : ℝ => x * Real.sinh (a * x))
      (Real.sinh (a * y) + a * y * Real.cosh (a * y)) y := by
  have hmul : HasDerivAt (fun x : ℝ => a * x) a y := by
    simpa using (hasDerivAt_id y).const_mul a
  have hs := (Real.hasDerivAt_sinh (a * y)).comp y hmul
  convert (hasDerivAt_id y).mul hs using 1
  · funext x
    dsimp
  · dsimp
    ring
private lemma subtractedSinhQuotient_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun y : ℝ =>
      (Real.sinh (a * y) - a * y * Real.cosh (a * y)) / (y * Real.sinh (a * y)))
      (𝓝[>] (0 : ℝ)) (nhds 0) := by
  let f : ℝ → ℝ := fun y => Real.sinh (a * y) - a * y * Real.cosh (a * y)
  let g : ℝ → ℝ := fun y => y * Real.sinh (a * y)
  have hf0 : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (nhds 0) := by
    have hc : ContinuousAt f 0 := by fun_prop
    simpa [f] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hg0 : Filter.Tendsto g (𝓝[>] (0 : ℝ)) (nhds 0) := by
    have hc : ContinuousAt g 0 := by fun_prop
    simpa [g] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hf' : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      HasDerivAt f (-(a ^ 2 * y * Real.sinh (a * y))) y :=
    Filter.Eventually.of_forall (fun y => subtractedSinh_num_hasDerivAt a y)
  have hg' : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      HasDerivAt g (Real.sinh (a * y) + a * y * Real.cosh (a * y)) y :=
    Filter.Eventually.of_forall (fun y => subtractedSinh_den_hasDerivAt a y)
  have hg'ne : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      Real.sinh (a * y) + a * y * Real.cosh (a * y) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hp : 0 < a * y := mul_pos ha hy
    have hs : 0 < Real.sinh (a * y) := Real.sinh_pos_iff.mpr hp
    have hc : 0 < Real.cosh (a * y) := Real.cosh_pos _
    exact (add_pos_of_pos_of_nonneg hs (mul_nonneg hp.le hc.le)).ne'
  have hquot : Filter.Tendsto (fun y => f y / g y) (𝓝[>] (0 : ℝ)) (nhds 0) :=
    HasDerivAt.lhopital_zero_nhdsGT hf' hg' hg'ne hf0 hg0
      (subtractedSinh_deriv_ratio_tendsto_zero ha)
  simpa only [f, g] using hquot
private lemma hyperbolicSubAntiderivative_continuousWithinAt {a : ℝ} (ha : 0 < a) :
    ContinuousWithinAt (hyperbolicSubAntiderivative a) (Ici 0) 0 := by
  have hF : Filter.Tendsto (hyperbolicSubAntiderivative a) (𝓝[>] (0 : ℝ)) (nhds 0) := by
    apply (subtractedSinhQuotient_tendsto_zero ha).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hys : y ≠ 0 := hy.ne'
    have hs : Real.sinh (a * y) ≠ 0 := (Real.sinh_ne_zero).mpr (mul_pos ha hy).ne'
    dsimp [hyperbolicSubAntiderivative]
    field_simp
    ring
  apply continuousWithinAt_Ioi_iff_Ici.mp
  change Filter.Tendsto (hyperbolicSubAntiderivative a) (𝓝[>] (0 : ℝ))
    (nhds (hyperbolicSubAntiderivative a 0))
  simpa [hyperbolicSubAntiderivative] using hF
theorem integrableOn_sq_div_sinh_sq_sub_inv_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) (Ioi 0) := by
  exact integrableOn_Ioi_deriv_of_nonpos
    (hyperbolicSubAntiderivative_continuousWithinAt ha)
    (fun y hy => hyperbolicSubAntiderivative_hasDerivAt ha hy)
    (fun y hy => subtractedSinhKernel_nonpos ha hy)
    (hyperbolicSubAntiderivative_tendsto_atTop ha)
theorem integral_sq_div_sinh_sq_sub_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫ y in Ioi (0 : ℝ), (a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) = -a := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (hyperbolicSubAntiderivative_continuousWithinAt ha)
    (fun y hy => hyperbolicSubAntiderivative_hasDerivAt ha hy)
    (integrableOn_sq_div_sinh_sq_sub_inv_sq ha)
    (hyperbolicSubAntiderivative_tendsto_atTop ha)
  simpa [hyperbolicSubAntiderivative] using h
private lemma sq_div_sinh_sq_le_exp {a y : ℝ} (hay : 1 ≤ a * y) :
    y ^ 2 / Real.sinh (a * y) ^ 2 ≤ 16 * y ^ 2 * Real.exp (-2 * a * y) := by
  have hs : Real.exp (a * y) / 4 ≤ Real.sinh (a * y) := exp_div_four_le_sinh hay
  have hden : (Real.exp (a * y) / 4) ^ 2 ≤ Real.sinh (a * y) ^ 2 := by gcongr
  have hdenpos : 0 < (Real.exp (a * y) / 4) ^ 2 := by positivity
  calc
    y ^ 2 / Real.sinh (a * y) ^ 2 ≤ y ^ 2 / (Real.exp (a * y) / 4) ^ 2 :=
      div_le_div₀ (by positivity) le_rfl hdenpos hden
    _ = 16 * y ^ 2 * Real.exp (-2 * a * y) := by
      rw [show -2 * a * y = -((a * y) + (a * y)) by ring,
        Real.exp_neg, Real.exp_add]
      field_simp [Real.exp_ne_zero]
      ring
private lemma integrableOn_sq_div_sinh_sq_far {a T : ℝ} (ha : 0 < a)
    (hT0 : 0 ≤ T) (hTinv : 1 / a ≤ T) :
    IntegrableOn (fun y : ℝ => y ^ 2 / Real.sinh (a * y) ^ 2) (Ioi T) := by
  have hq : IntegrableOn (fun y : ℝ => 16 * y ^ 2 * Real.exp (-2 * a * y))
      (Ioi T) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := 2) (b := 2 * a) (by norm_num) (by norm_num) (by positivity)
    have h : IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-2 * a * y))
        (Ioi 0) := by
      apply h0.congr
      filter_upwards with y
      simp only [Real.rpow_two, Real.rpow_one]
      congr 2
      ring
    have h' : IntegrableOn (fun y : ℝ => 16 * y ^ 2 * Real.exp (-2 * a * y))
        (Ioi 0) := by
      apply (h.const_mul 16).congr
      filter_upwards with y
      ring
    exact h'.mono_set (Ioi_subset_Ioi hT0)
  apply hq.mono'
  · exact (by measurability : Measurable (fun y : ℝ =>
      y ^ 2 / Real.sinh (a * y) ^ 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hay : 1 ≤ a * y := by
      calc
        1 = a * (1 / a) := by field_simp
        _ ≤ a * y := mul_le_mul_of_nonneg_left (hTinv.trans hy.le) ha.le
    exact sq_div_sinh_sq_le_exp hay
private lemma sq_div_sinh_sq_le {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    y ^ 2 / Real.sinh (a * y) ^ 2 ≤ 1 / a ^ 2 := by
  have hsy : 0 < Real.sinh (a * y) := Real.sinh_pos_iff.mpr (mul_pos ha hy)
  have hsq := sq_le_sinh_sq (a * y)
  exact (div_le_div_iff₀ (sq_pos_of_pos hsy) (sq_pos_of_pos ha)).mpr
    (by nlinarith [hsq])
theorem integrableOn_sq_div_sinh_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => y ^ 2 / Real.sinh (a * y) ^ 2) (Ioi 0) := by
  let T := max 1 (1 / a)
  have hT0 : 0 ≤ T := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hTinv : 1 / a ≤ T := le_max_right _ _
  have hnear : IntegrableOn (fun y : ℝ => y ^ 2 / Real.sinh (a * y) ^ 2)
      (Ioc 0 T) := by
    apply (integrableOn_const (C := 1 / a ^ 2) (s := Ioc 0 T) (by simp)).mono'
    · exact (by measurability : Measurable (fun y : ℝ =>
        y ^ 2 / Real.sinh (a * y) ^ 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact sq_div_sinh_sq_le ha hy.1
  rw [← Ioc_union_Ioi_eq_Ioi hT0]
  exact hnear.union (integrableOn_sq_div_sinh_sq_far ha hT0 hTinv)
lemma integrableOn_add_mul_exp_neg_mul (A : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => (A + y) * Real.exp (-(b * y))) (Ioi 0) := by
  have h0 : IntegrableOn (fun y : ℝ => Real.exp (-(b * y))) (Ioi 0) := by
    simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0)
  have h1 : IntegrableOn (fun y : ℝ => y * Real.exp (-(b * y))) (Ioi 0) := by
    simpa only [Real.rpow_one, pow_one, one_mul, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := b)
        (by norm_num) (by norm_num) hb)
  exact ((h0.const_mul A).add h1).congr
    (Filter.Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring)
lemma integral_add_mul_exp_neg_mul (A : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ y in Ioi (0 : ℝ), (A + y) * Real.exp (-(b * y))) = A / b + 1 / b ^ 2 := by
  have h0 : IntegrableOn (fun y : ℝ => Real.exp (-(b * y))) (Ioi 0) := by
    simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0)
  have h1 : IntegrableOn (fun y : ℝ => y * Real.exp (-(b * y))) (Ioi 0) := by
    simpa only [Real.rpow_one, pow_one, one_mul, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := b)
        (by norm_num) (by norm_num) hb)
  have hExp : (∫ y in Ioi (0 : ℝ), Real.exp (-(b * y))) = 1 / b := by
    simpa [neg_mul] using (integral_exp_mul_Ioi (a := -b) (by linarith) 0)
  have hMul : (∫ y in Ioi (0 : ℝ), y * Real.exp (-(b * y))) = 1 / b ^ 2 := by
    have hgamma : Real.Gamma (2 : ℝ) = 1 := by
      simpa only [Nat.cast_one, one_add_one_eq_two, Nat.factorial_one] using
        (Real.Gamma_nat_eq_factorial 1)
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := b) (by norm_num) hb
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      hgamma, mul_one] at h
    simpa [div_eq_mul_inv, inv_pow, neg_mul] using h
  calc
    (∫ y in Ioi (0 : ℝ), (A + y) * Real.exp (-(b * y))) =
        ∫ y in Ioi (0 : ℝ), A * Real.exp (-(b * y)) + y * Real.exp (-(b * y)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro y hy
          ring
    _ = A / b + 1 / b ^ 2 := by
      rw [integral_add (h0.const_mul A) h1, integral_const_mul, hExp, hMul]
      ring
private lemma cosineKernel_nonneg (a y z : ℝ) :
    0 ≤ (1 - Real.cos (2 * y * z)) / Real.sinh (a * y) ^ 2 := by
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
lemma one_sub_cos_div_sinh_sq_le (a y z : ℝ) :
    (1 - Real.cos (2 * y * z)) / Real.sinh (a * y) ^ 2 ≤
      2 * z ^ 2 * (y ^ 2 / Real.sinh (a * y) ^ 2) := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2 * y * z)
  have hnum : 1 - Real.cos (2 * y * z) ≤ 2 * z ^ 2 * y ^ 2 := by nlinarith [hc]
  calc
    _ ≤ (2 * z ^ 2 * y ^ 2) / Real.sinh (a * y) ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 2 * z ^ 2 * (y ^ 2 / Real.sinh (a * y) ^ 2) := by ring
theorem integrableOn_one_sub_cos_div_sinh_sq {a : ℝ} (ha : 0 < a) (z : ℝ) :
    IntegrableOn (fun y : ℝ => (1 - Real.cos (2 * y * z)) / Real.sinh (a * y) ^ 2)
      (Ioi 0) := by
  let f : ℝ → ℝ := fun y => (1 - Real.cos (2 * y * z)) / Real.sinh (a * y) ^ 2
  have hmeas : Measurable f := by
    dsimp [f]
    exact (measurable_const.sub (Real.measurable_cos.comp
      ((measurable_const.mul measurable_id).mul measurable_const))).div
      (Real.measurable_sinh.comp (measurable_const.mul measurable_id) |>.pow_const 2)
  apply Integrable.mono' ((integrableOn_sq_div_sinh_sq ha).const_mul (2 * z ^ 2))
    hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (cosineKernel_nonneg a y z)]
  exact one_sub_cos_div_sinh_sq_le a y z
private lemma integrableOn_exp_mul_cos {b : ℝ} (hb : 0 < b) (c : ℝ) :
    IntegrableOn (fun y : ℝ => Real.exp (-(b * y)) * Real.cos (c * y)) (Ioi 0) := by
  have hbase : IntegrableOn (fun y : ℝ => Real.exp (-(b * y))) (Ioi 0) := by
    simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0)
  apply Integrable.mono' hbase (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
private lemma integral_exp_mul_cos {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-(b * y)) * Real.cos (c * y) =
      b / (b ^ 2 + c ^ 2) := by
  let A : ℂ := -(b : ℂ) + (c : ℂ) * Complex.I
  have hA : A.re < 0 := by simp [A]; linarith
  have hcomplex : IntegrableOn (fun y : ℝ => Complex.exp (A * y)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hA 0
  have hre : ∀ y : ℝ, (Complex.exp (A * y)).re =
      Real.exp (-(b * y)) * Real.cos (c * y) := by
    intro y
    rw [Complex.exp_re]
    simp [A, Complex.mul_re, Complex.mul_im]
  calc
    ∫ y in Ioi (0 : ℝ), Real.exp (-(b * y)) * Real.cos (c * y) =
        ∫ y in Ioi (0 : ℝ), (Complex.exp (A * y)).re := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact (hre y).symm
    _ = (∫ y in Ioi (0 : ℝ), Complex.exp (A * y)).re := integral_re hcomplex
    _ = b / (b ^ 2 + c ^ 2) := by
      rw [integral_exp_mul_complex_Ioi hA 0]
      simp only [neg_div]
      simp [A, Complex.normSq_apply]
      ring
private lemma integrableOn_exp_mul_one_sub_cos {b : ℝ} (hb : 0 < b) (c : ℝ) :
    IntegrableOn (fun y : ℝ => Real.exp (-(b * y)) * (1 - Real.cos (c * y)))
      (Ioi 0) := by
  have hExp : IntegrableOn (fun y : ℝ => Real.exp (-(b * y))) (Ioi 0) := by
    simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0)
  have h := hExp.sub (integrableOn_exp_mul_cos hb c)
  have heq : (fun y : ℝ => Real.exp (-(b * y)) * (1 - Real.cos (c * y))) =
      (fun y : ℝ => Real.exp (-(b * y)) -
        Real.exp (-(b * y)) * Real.cos (c * y)) := by
    funext y
    ring
  rw [heq]
  exact h
private lemma integral_exp_mul_one_sub_cos {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-(b * y)) * (1 - Real.cos (c * y)) =
      1 / b - b / (b ^ 2 + c ^ 2) := by
  have hExp : IntegrableOn (fun y : ℝ => Real.exp (-(b * y))) (Ioi 0) := by
    simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0)
  have hExpVal : (∫ y in Ioi (0 : ℝ), Real.exp (-(b * y))) = 1 / b := by
    simpa [neg_mul] using (integral_exp_mul_Ioi (a := -b) (by linarith) 0)
  calc
    _ = ∫ y in Ioi (0 : ℝ),
        (Real.exp (-(b * y)) - Real.exp (-(b * y)) * Real.cos (c * y)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      ring
    _ = (∫ y in Ioi (0 : ℝ), Real.exp (-(b * y))) -
        (∫ y in Ioi (0 : ℝ), Real.exp (-(b * y)) * Real.cos (c * y)) := by
      rw [integral_sub hExp (integrableOn_exp_mul_cos hb c)]
    _ = _ := by rw [hExpVal, integral_exp_mul_cos hb c]
private lemma tsum_succ_coe_mul_geometric {q : ℝ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((n : ℝ) + 1) * q ^ (n + 1)) = q / (1 - q) ^ 2 := by
  have hgeom := tsum_coe_mul_geometric_of_norm_lt_one (r := q) hq
  have hshift := (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable.sum_add_tsum_nat_add 1
  simpa [hgeom] using hshift
private lemma inv_sinh_sq_eq_tsum (y : ℝ) (hy : 0 < y) :
    1 / Real.sinh y ^ 2 =
      ∑' n : ℕ, 4 * ((n : ℝ) + 1) * Real.exp (-(2 * ((n : ℝ) + 1) * y)) := by
  let q := Real.exp (-(2 * y))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hs : Real.sinh y ≠ 0 := (Real.sinh_ne_zero).mpr hy.ne'
  have he : Real.exp (-y) ≠ 0 := (Real.exp_pos _).ne'
  have hqden : 1 - q = 2 * Real.exp (-y) * Real.sinh y := SIC.one_sub_exp_neg_two_mul y
  calc
    1 / Real.sinh y ^ 2 = 4 * (q / (1 - q) ^ 2) := by
      rw [hqden]
      field_simp
      dsimp [q]
      rw [show -(2 * y) = -y + -y by ring, Real.exp_add]
      ring
    _ = 4 * (∑' n : ℕ, ((n : ℝ) + 1) * q ^ (n + 1)) := by
      rw [tsum_succ_coe_mul_geometric hqnorm]
    _ = ∑' n : ℕ, 4 * ((n : ℝ) + 1) * Real.exp (-(2 * ((n : ℝ) + 1) * y)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [show -(2 * ((n : ℝ) + 1) * y) = -(2 * y) * (n + 1 : ℕ) by push_cast; ring,
        mul_comm (-(2 * y)) (n + 1 : ℕ), Real.exp_nat_mul]
      dsimp [q]
      ring
private def cosineSeriesTerm (v : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  4 * ((n : ℝ) + 1) * Real.exp (-(2 * ((n : ℝ) + 1) * y)) *
    (1 - Real.cos (2 * y * v))
private lemma cosineSeriesTerm_integrableOn (v : ℝ) (n : ℕ) :
    IntegrableOn (cosineSeriesTerm v n) (Ioi 0) := by
  let m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hb : 0 < 2 * m := by positivity
  have h := (integrableOn_exp_mul_one_sub_cos hb (2 * v)).const_mul (4 * m)
  have heq : cosineSeriesTerm v n =
      (fun y : ℝ => (4 * m) *
        (Real.exp (-(2 * m * y)) * (1 - Real.cos ((2 * v) * y)))) := by
    funext y
    dsimp [cosineSeriesTerm, m]
    rw [show (2 * v) * y = 2 * y * v by ring]
    ring
  rw [heq]
  exact h
private lemma cosineSeriesTerm_integral (v : ℝ) (n : ℕ) :
    ∫ y in Ioi (0 : ℝ), cosineSeriesTerm v n y =
      2 * v ^ 2 / (((n : ℝ) + 1) ^ 2 + v ^ 2) := by
  let m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hb : 0 < 2 * m := by positivity
  calc
    ∫ y in Ioi (0 : ℝ), cosineSeriesTerm v n y =
        (4 * m) * ∫ y in Ioi (0 : ℝ),
          Real.exp (-(2 * m * y)) * (1 - Real.cos ((2 * v) * y)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp [cosineSeriesTerm, m]
      rw [show (2 * v) * y = 2 * y * v by ring]
      ring
    _ = (4 * m) * (1 / (2 * m) -
        (2 * m) / ((2 * m) ^ 2 + (2 * v) ^ 2)) := by
      rw [integral_exp_mul_one_sub_cos hb (2 * v)]
    _ = 2 * v ^ 2 / (((n : ℝ) + 1) ^ 2 + v ^ 2) := by
      dsimp [m]
      have hm' : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
private lemma mul_I_mem_integerComplement {v : ℝ} (hv : v ≠ 0) :
    (v : ℂ) * Complex.I ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have him := congrArg Complex.im hn
  have : v = 0 := by simpa [Complex.mul_im] using him.symm
  exact hv this
private lemma mul_I_cot_summand {v : ℝ} (hv : v ≠ 0) (n : ℕ) :
    ((v : ℂ) * Complex.I) *
      (1 / ((v : ℂ) * Complex.I - ((n : ℂ) + 1)) +
        1 / ((v : ℂ) * Complex.I + ((n : ℂ) + 1))) =
      (2 * v ^ 2 / (((n : ℝ) + 1) ^ 2 + v ^ 2) : ℝ) := by
  let x : ℂ := (v : ℂ) * Complex.I
  have hx : x ∈ Complex.integerComplement := mul_I_mem_integerComplement hv
  have hterm := cotTerm_identity hx n
  have hx2 : x ^ 2 = -((v : ℂ) ^ 2) := by
    dsimp [x]
    rw [mul_pow, Complex.I_sq]
    ring
  have hd2 : (x + ((n : ℂ) + 1)) * (x - ((n : ℂ) + 1)) =
      -(((n : ℂ) + 1) ^ 2 + (v : ℂ) ^ 2) := by
    calc
      _ = x ^ 2 - ((n : ℂ) + 1) ^ 2 := by ring
      _ = _ := by rw [hx2]; ring
  change x * (1 / (x - ((n : ℂ) + 1)) + 1 / (x + ((n : ℂ) + 1))) = _
  rw [← cotTerm, hterm]
  calc
    x * (2 * x * (1 / ((x + ((n : ℂ) + 1)) * (x - ((n : ℂ) + 1))))) =
        2 * x ^ 2 / ((x + ((n : ℂ) + 1)) * (x - ((n : ℂ) + 1))) := by ring
    _ = (2 * v ^ 2 / (((n : ℝ) + 1) ^ 2 + v ^ 2) : ℝ) := by
      rw [hx2, hd2]
      push_cast
      rw [show (2 : ℂ) * -(v : ℂ) ^ 2 = -(2 * (v : ℂ) ^ 2) by ring, neg_div_neg_eq]
private lemma mul_I_cot_eq_hyperbolic {v : ℝ} (hv : v ≠ 0) :
    ((v : ℂ) * Complex.I) *
      Complex.cot ((π : ℂ) * ((v : ℂ) * Complex.I)) =
        (v * (Real.cosh (π * v) / Real.sinh (π * v)) : ℝ) := by
  have hsh : Real.sinh (π * v) ≠ 0 :=
    (Real.sinh_ne_zero).mpr (mul_ne_zero Real.pi_ne_zero hv)
  have harg : (π : ℂ) * ((v : ℂ) * Complex.I) =
      ((π * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.cot, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast
  field_simp
private lemma mul_I_cot_lhs {v : ℝ} (hv : v ≠ 0) :
    ((v : ℂ) * Complex.I) *
      ((π : ℂ) * Complex.cot ((π : ℂ) * ((v : ℂ) * Complex.I)) -
        1 / ((v : ℂ) * Complex.I)) =
      (π * v * (Real.cosh (π * v) / Real.sinh (π * v)) - 1 : ℝ) := by
  have hx : ((v : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by simpa using hv) Complex.I_ne_zero
  have hc := mul_I_cot_eq_hyperbolic hv
  calc
    ((v : ℂ) * Complex.I) *
        ((π : ℂ) * Complex.cot ((π : ℂ) * ((v : ℂ) * Complex.I)) -
          1 / ((v : ℂ) * Complex.I)) =
        (π : ℂ) * (((v : ℂ) * Complex.I) *
          Complex.cot ((π : ℂ) * ((v : ℂ) * Complex.I))) - 1 := by
      have hcancel : ((v : ℂ) * Complex.I) * (1 / ((v : ℂ) * Complex.I)) = 1 := by
        simpa only [one_div] using (mul_inv_cancel₀ hx)
      rw [mul_sub, hcancel]
      ring
    _ = (π * v * (Real.cosh (π * v) / Real.sinh (π * v)) - 1 : ℝ) := by
      rw [hc]
      push_cast
      ring
private lemma tsum_cosineSeriesTerm_integral {v : ℝ} (hv : v ≠ 0) :
    (∑' n : ℕ, 2 * v ^ 2 / (((n : ℝ) + 1) ^ 2 + v ^ 2)) =
      π * v * (Real.cosh (π * v) / Real.sinh (π * v)) - 1 := by
  let x : ℂ := (v : ℂ) * Complex.I
  have hx : x ∈ Complex.integerComplement := mul_I_mem_integerComplement hv
  have hcomplex :
      ((π * v * (Real.cosh (π * v) / Real.sinh (π * v)) - 1 : ℝ) : ℂ) =
      ∑' n : ℕ, (2 * v ^ 2 / (((n : ℝ) + 1) ^ 2 + v ^ 2) : ℝ) := by
    rw [← mul_I_cot_lhs hv]
    change x * ((π : ℂ) * Complex.cot ((π : ℂ) * x) - 1 / x) = _
    rw [cot_series_rep' hx, ← tsum_mul_left, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    exact mul_I_cot_summand hv n
  apply Complex.ofReal_injective
  exact hcomplex.symm
private lemma shifted_zeta_two_summable :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  convert (summable_nat_add_iff 1).2 hasSum_zeta_two.summable using 1 with n
  push_cast
  ring
private lemma summable_cosineSeriesTerm_integral (v : ℝ) :
    Summable (fun n : ℕ => 2 * v ^ 2 / (((n : ℝ) + 1) ^ 2 + v ^ 2)) := by
  have hbase : Summable (fun n : ℕ => 2 * v ^ 2 / ((n : ℝ) + 1) ^ 2) := by
    convert shifted_zeta_two_summable.mul_left (2 * v ^ 2) using 1 with n
    ring_nf
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_add_of_nonneg_right (sq_nonneg v))
private lemma integral_norm_cosineSeriesTerm (v : ℝ) (n : ℕ) :
    ∫ y in Ioi (0 : ℝ), ‖cosineSeriesTerm v n y‖ =
      2 * v ^ 2 / (((n : ℝ) + 1) ^ 2 + v ^ 2) := by
  rw [← cosineSeriesTerm_integral]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change ‖cosineSeriesTerm v n y‖ = cosineSeriesTerm v n y
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    dsimp [cosineSeriesTerm]
    exact mul_nonneg
      (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (sub_nonneg.mpr (Real.cos_le_one _)))]
private lemma cosineKernel_eq_tsum (v : ℝ) {y : ℝ} (hy : 0 < y) :
    (1 - Real.cos (2 * y * v)) / Real.sinh y ^ 2 =
      ∑' n, cosineSeriesTerm v n y := by
  calc
    (1 - Real.cos (2 * y * v)) / Real.sinh y ^ 2 =
        (1 - Real.cos (2 * y * v)) * (1 / Real.sinh y ^ 2) := by ring
    _ = (1 - Real.cos (2 * y * v)) *
        (∑' n : ℕ, 4 * ((n : ℝ) + 1) * Real.exp (-(2 * ((n : ℝ) + 1) * y))) := by
      rw [inv_sinh_sq_eq_tsum y hy]
    _ = ∑' n, cosineSeriesTerm v n y := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp [cosineSeriesTerm]
      ring
private lemma integral_cosineKernel_one_eq_tsum (v : ℝ) :
    ∫ y in Ioi (0 : ℝ), (1 - Real.cos (2 * y * v)) / Real.sinh y ^ 2 =
      ∑' n : ℕ, 2 * v ^ 2 / (((n : ℝ) + 1) ^ 2 + v ^ 2) := by
  let F : ℕ → ℝ → ℝ := cosineSeriesTerm v
  have hterm : ∀ n, IntegrableOn (F n) (Ioi 0) := cosineSeriesTerm_integrableOn v
  have hsum : Summable (fun n => ∫ y in Ioi (0 : ℝ), ‖F n y‖) := by
    simp_rw [show ∀ n, (∫ y in Ioi (0 : ℝ), ‖F n y‖) =
      2 * v ^ 2 / (((n : ℝ) + 1) ^ 2 + v ^ 2) from integral_norm_cosineSeriesTerm v]
    exact summable_cosineSeriesTerm_integral v
  calc
    ∫ y in Ioi (0 : ℝ), (1 - Real.cos (2 * y * v)) / Real.sinh y ^ 2 =
        ∫ y in Ioi (0 : ℝ), ∑' n, F n y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact cosineKernel_eq_tsum v hy
    _ = ∑' n, ∫ y in Ioi (0 : ℝ), F n y :=
      (integral_tsum_of_summable_integral_norm hterm hsum).symm
    _ = ∑' n : ℕ, 2 * v ^ 2 / (((n : ℝ) + 1) ^ 2 + v ^ 2) := by
      apply tsum_congr
      intro n
      exact cosineSeriesTerm_integral v n
theorem mul_coth_eq_add_integral_one_sub_cos_div_sinh_sq {a : ℝ} (ha : 0 < a) {z : ℝ}
    (hz : z ≠ 0) :
    π * z * (Real.cosh (π * z / a) / Real.sinh (π * z / a)) =
      a + a ^ 2 * ∫ y in Ioi (0 : ℝ), (1 - Real.cos (2 * y * z)) / Real.sinh (a * y) ^ 2 := by
  have ha0 : a ≠ 0 := ha.ne'
  have hv : z / a ≠ 0 := div_ne_zero hz ha0
  let g : ℝ → ℝ := fun x => (1 - Real.cos (2 * x * (z / a))) / Real.sinh x ^ 2
  have hscale :
      (∫ y in Ioi (0 : ℝ), (1 - Real.cos (2 * y * z)) / Real.sinh (a * y) ^ 2) =
        a⁻¹ * ∫ x in Ioi (0 : ℝ), g x := by
    calc
      _ = ∫ y in Ioi (0 : ℝ), g (a * y) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        dsimp [g]
        rw [show 2 * (a * y) * (z / a) = 2 * y * z by field_simp]
      _ = a⁻¹ • ∫ x in Ioi (a * 0), g x := integral_comp_mul_left_Ioi g 0 ha
      _ = a⁻¹ * ∫ x in Ioi (0 : ℝ), g x := by simp [smul_eq_mul]
  have hunit : (∫ x in Ioi (0 : ℝ), g x) =
      π * (z / a) * (Real.cosh (π * (z / a)) / Real.sinh (π * (z / a))) - 1 := by
    dsimp [g]
    rw [integral_cosineKernel_one_eq_tsum, tsum_cosineSeriesTerm_integral hv]
  rw [hscale, hunit]
  have harg : π * (z / a) = π * z / a := by ring
  rw [harg]
  field_simp
  ring
private lemma exp_neg_div_sinh_eq_tsum (t : ℝ) (ht : 0 < t) :
    Real.exp (-t) / Real.sinh t =
      ∑' n : ℕ, 2 * Real.exp (-(2 * ((n : ℝ) + 1) * t)) := by
  let q := Real.exp (-(2 * t))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Real.sinh t ≠ 0 := (Real.sinh_ne_zero).mpr ht.ne'
  have he : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
  have hq : 1 - q = 2 * Real.exp (-t) * Real.sinh t := SIC.one_sub_exp_neg_two_mul t
  have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (2 * q)
  calc
    Real.exp (-t) / Real.sinh t = 2 * q / (1 - q) := by
      rw [hq]
      field_simp
      change Real.exp (-t) ^ 2 = Real.exp (-(2 * t))
      rw [show -(2 * t) = -t + -t by ring, Real.exp_add]
      ring
    _ = ∑' n : ℕ, (2 * q) * q ^ n := by
      simpa [div_eq_mul_inv] using hg.tsum_eq.symm
    _ = ∑' n : ℕ, 2 * Real.exp (-(2 * ((n : ℝ) + 1) * t)) := by
      apply tsum_congr
      intro n
      rw [show -(2 * ((n : ℝ) + 1) * t) = -(2 * t) * (n + 1 : ℕ) by push_cast; ring,
        mul_comm (-(2 * t)) (n + 1 : ℕ), Real.exp_nat_mul, pow_succ]
      dsimp only [q]
      ring
private lemma shifted_zeta_two :
    (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) = π ^ 2 / 6 := by
  have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add 1
  simp only [one_div] at h
  have heval : (∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹) = π ^ 2 / 6 := by
    simpa only [one_div] using hasSum_zeta_two.tsum_eq
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
    inv_zero, zero_add, Nat.cast_add, Nat.cast_one, one_div] using h.trans heval
private lemma integral_exp_series_term (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), 2 * t * Real.exp (-(2 * ((n : ℝ) + 1) * t)) =
      1 / (2 * ((n : ℝ) + 1) ^ 2) := by
  have hb : 0 < 2 * ((n : ℝ) + 1) := by positivity
  have hlin := integral_add_mul_exp_neg_mul 0 hb
  have heq : (∫ t in Ioi (0 : ℝ), 2 * t * Real.exp (-(2 * ((n : ℝ) + 1) * t))) =
      2 * ∫ t in Ioi (0 : ℝ), ((0 : ℝ) + t) * Real.exp (-(2 * ((n : ℝ) + 1) * t)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    ring
  rw [heq, hlin]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring
private lemma integrableOn_exp_series_term (n : ℕ) :
    IntegrableOn (fun t : ℝ => 2 * t * Real.exp (-(2 * ((n : ℝ) + 1) * t))) (Ioi 0) :=
  by
    have h := (integrableOn_add_mul_exp_neg_mul 0
      (show 0 < 2 * ((n : ℝ) + 1) by positivity)).const_mul 2
    apply h.congr
    filter_upwards with t
    ring
private lemma integral_norm_exp_series_term (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), ‖2 * t * Real.exp (-(2 * ((n : ℝ) + 1) * t))‖) =
      1 / (2 * ((n : ℝ) + 1) ^ 2) := by
  rw [← integral_exp_series_term n]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change ‖2 * t * Real.exp (-(2 * ((n : ℝ) + 1) * t))‖ =
    2 * t * Real.exp (-(2 * ((n : ℝ) + 1) * t))
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    exact mul_nonneg (mul_nonneg (by norm_num) ht.le) (Real.exp_pos _).le)]
private lemma mul_exp_neg_div_sinh_eq_tsum (t : ℝ) (ht : 0 < t) :
    t * Real.exp (-t) / Real.sinh t =
      ∑' n : ℕ, 2 * t * Real.exp (-(2 * ((n : ℝ) + 1) * t)) := by
  calc
    t * Real.exp (-t) / Real.sinh t = t * (Real.exp (-t) / Real.sinh t) := by ring
    _ = t * (∑' n : ℕ, 2 * Real.exp (-(2 * ((n : ℝ) + 1) * t))) := by
      rw [exp_neg_div_sinh_eq_tsum t ht]
    _ = ∑' n : ℕ, 2 * t * Real.exp (-(2 * ((n : ℝ) + 1) * t)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      ring
theorem integrableOn_mul_exp_neg_div_sinh :
    IntegrableOn (fun t : ℝ => t * Real.exp (-t) / Real.sinh t) (Ioi 0) := by
  apply Integrable.mono' (integrableOn_exp_neg_Ioi 0) (by
    exact ((measurable_id.mul (Real.measurable_exp.comp measurable_neg)).div
      Real.measurable_sinh).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    exact div_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)
      (Real.sinh_nonneg_iff.mpr ht.le))]
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hle : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht.le
  exact (div_le_iff₀ hs).2 (by nlinarith [mul_le_mul_of_nonneg_right hle (Real.exp_pos (-t)).le])
theorem integral_mul_exp_neg_div_sinh :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / Real.sinh t = π ^ 2 / 12 := by
  let F : ℕ → ℝ → ℝ := fun n t => 2 * t * Real.exp (-(2 * ((n : ℝ) + 1) * t))
  have hterm : ∀ n, IntegrableOn (F n) (Ioi 0) := integrableOn_exp_series_term
  have hsum : Summable (fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [show ∀ n, (∫ t in Ioi (0 : ℝ), ‖F n t‖) =
      1 / (2 * ((n : ℝ) + 1) ^ 2) from integral_norm_exp_series_term]
    convert shifted_zeta_two_summable.mul_left (1 / 2) using 1 with n
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm]
  calc
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / Real.sinh t =
        ∫ t in Ioi (0 : ℝ), ∑' n, F n t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact mul_exp_neg_div_sinh_eq_tsum t ht
    _ = ∑' n, ∫ t in Ioi (0 : ℝ), F n t :=
      (integral_tsum_of_summable_integral_norm hterm hsum).symm
    _ = π ^ 2 / 12 := by
      simp_rw [show ∀ n, (∫ t in Ioi (0 : ℝ), F n t) =
        1 / (2 * ((n : ℝ) + 1) ^ 2) from integral_exp_series_term]
      simp_rw [one_div, mul_inv_rev, tsum_mul_right]
      rw [show (∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹) = π ^ 2 / 6 by
        simpa only [one_div] using shifted_zeta_two]
      ring
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped Real
namespace SIC
noncomputable def hyperbolicGammaTail (w : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (w + s) * Complex.exp (-(w + s)) / Complex.sinh (w + s)
private lemma norm_mul_exp_neg_div_sinh_le {u : ℂ} (hu : (1 : ℝ) / 2 ≤ u.re) :
    ‖u * Complex.exp (-u) / Complex.sinh u‖ ≤
      4 * ‖u‖ * Real.exp (-2 * u.re) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hneg : Real.exp (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num) he)
  have hd : 0 < 1 - Real.exp (-(1 : ℝ)) := by linarith
  have hc : 2 / (1 - Real.exp (-(1 : ℝ))) ≤ 4 :=
    (div_le_iff₀ hd).2 (by linarith)
  have hsm : Real.exp u.re ≤
      2 / (1 - Real.exp (-(1 : ℝ))) * Real.sinh u.re :=
    by simpa only [show (-(2 : ℝ)) * ((1 : ℝ) / 2) = -(1 : ℝ) by norm_num] using
      (exp_le_mul_sinh (by norm_num : (0 : ℝ) < 1 / 2) hu)
  have hspos : 0 ≤ Real.sinh u.re :=
    (Real.sinh_pos_iff.mpr (by linarith : 0 < u.re)).le
  have hden : Real.exp u.re / 4 ≤ ‖Complex.sinh u‖ := by
    apply le_trans (b := Real.sinh u.re)
    · nlinarith [hsm, mul_le_mul_of_nonneg_right hc hspos]
    · exact (le_abs_self _).trans (abs_sinh_re_le_norm_sinh u)
  have hdenpos : 0 < Real.exp u.re / 4 := by positivity
  have hnum : 0 ≤ ‖u‖ * Real.exp (-u.re) := by positivity
  calc
    ‖u * Complex.exp (-u) / Complex.sinh u‖ =
        ‖u‖ * Real.exp (-u.re) / ‖Complex.sinh u‖ := by
      rw [norm_div, norm_mul, Complex.norm_exp, Complex.neg_re]
    _ ≤ (‖u‖ * Real.exp (-u.re)) / (Real.exp u.re / 4) :=
      div_le_div₀ hnum le_rfl hdenpos hden
    _ = 4 * ‖u‖ * Real.exp (-2 * u.re) := by
      rw [show -2 * u.re = -u.re - u.re by ring, Real.exp_sub]
      field_simp
private lemma norm_mul_exp_neg_div_sinh_le_of_re {u : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hu : δ ≤ u.re) :
    ‖u * Complex.exp (-u) / Complex.sinh u‖ ≤
      ‖u‖ * Real.exp (-u.re) / Real.sinh δ := by
  have hden : Real.sinh δ ≤ ‖Complex.sinh u‖ :=
    (Real.sinh_le_sinh.mpr hu).trans
      ((le_abs_self _).trans (abs_sinh_re_le_norm_sinh u))
  have hδs : 0 < Real.sinh δ := Real.sinh_pos_iff.mpr hδ
  calc
    ‖u * Complex.exp (-u) / Complex.sinh u‖ =
        ‖u‖ * Real.exp (-u.re) / ‖Complex.sinh u‖ := by
      rw [norm_div, norm_mul, Complex.norm_exp, Complex.neg_re]
    _ ≤ ‖u‖ * Real.exp (-u.re) / Real.sinh δ :=
      div_le_div₀ (by positivity) le_rfl hδs hden
private lemma norm_tail_shift_le {w : ℂ} (hw : (1 : ℝ) / 2 ≤ w.re)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖(w + s) * Complex.exp (-(w + s)) / Complex.sinh (w + s)‖ ≤
      4 * Real.exp (-2 * w.re) * ((‖w‖ + s) * Real.exp (-2 * s)) := by
  have hu : (1 : ℝ) / 2 ≤ (w + (s : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hnorm : ‖w + (s : ℂ)‖ ≤ ‖w‖ + s := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] using
      (norm_add_le w (s : ℂ))
  calc
    ‖(w + s) * Complex.exp (-(w + s)) / Complex.sinh (w + s)‖ ≤
        4 * ‖w + (s : ℂ)‖ * Real.exp (-2 * (w + (s : ℂ)).re) :=
      norm_mul_exp_neg_div_sinh_le hu
    _ = 4 * Real.exp (-2 * w.re) *
        (‖w + (s : ℂ)‖ * Real.exp (-2 * s)) := by
      rw [Complex.add_re, Complex.ofReal_re,
        show -2 * (w.re + s) = -2 * w.re + -2 * s by ring, Real.exp_add]
      ring
    _ ≤ _ := by gcongr
private lemma norm_tail_shift_local_le {z₀ z : ℂ} {r s : ℝ}
    (hr : 0 < r) (hcenter : z₀.re = 2 * r)
    (hz : z ∈ Metric.closedBall z₀ r) (hs : 0 ≤ s) :
    ‖(z + s) * Complex.exp (-(z + s)) / Complex.sinh (z + s)‖ ≤
      (‖z₀‖ + r + s) * Real.exp (-s) / Real.sinh r := by
  have hzre : r ≤ z.re := by
    have h := abs_re_sub_le_of_mem_closedBall hz
    have := neg_le_of_abs_le h
    linarith
  have huz : r ≤ (z + (s : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hznorm : ‖z‖ ≤ ‖z₀‖ + r := by
    have hd : ‖z - z₀‖ ≤ r := mem_closedBall_iff_norm.mp hz
    calc
      ‖z‖ = ‖(z - z₀) + z₀‖ := by congr 1; abel
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + r := by linarith
  have hunorm : ‖z + (s : ℂ)‖ ≤ ‖z₀‖ + r + s := by
    calc
      ‖z + (s : ℂ)‖ ≤ ‖z‖ + ‖(s : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + r + s := by
        simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] using
          (add_le_add_right hznorm s)
  have hexp : Real.exp (-(z + (s : ℂ)).re) ≤ Real.exp (-s) :=
    Real.exp_le_exp.mpr (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)
  calc
    ‖(z + s) * Complex.exp (-(z + s)) / Complex.sinh (z + s)‖ ≤
        ‖z + (s : ℂ)‖ * Real.exp (-(z + (s : ℂ)).re) / Real.sinh r :=
      norm_mul_exp_neg_div_sinh_le_of_re hr huz
    _ ≤ _ := by gcongr
private lemma differentiableAt_tailIntegrand {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : 0 < z.re) :
    DifferentiableAt ℂ
      (fun w : ℂ => (w + s) * Complex.exp (-(w + s)) / Complex.sinh (w + s)) z := by
  have hnon : Complex.sinh (z + (s : ℂ)) ≠ 0 := by
    intro h
    have hpos : 0 < Real.sinh (z + (s : ℂ)).re :=
      Real.sinh_pos_iff.mpr (by simpa using add_pos hz hs)
    have hbound := abs_sinh_re_le_norm_sinh (z + (s : ℂ))
    rw [h, norm_zero] at hbound
    linarith [le_abs_self (Real.sinh (z + (s : ℂ)).re)]
  fun_prop (disch := assumption)
theorem differentiableOn_hyperbolicGammaTail :
    DifferentiableOn ℂ hyperbolicGammaTail {w : ℂ | 0 < w.re} := by
  change DifferentiableOn ℂ
    (fun w : ℂ => ∫ s in Ioi (0 : ℝ),
      (w + s) * Complex.exp (-(w + s)) / Complex.sinh (w + s))
    {w : ℂ | 0 < w.re}
  apply differentiableOn_integral_of_locally_bounded
  · intro z hz
    exact (by measurability : Measurable (fun s : ℝ =>
      (z + s) * Complex.exp (-(z + s)) / Complex.sinh (z + s))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro z hz
    exact differentiableAt_tailIntegrand hs hz
  · intro z₀ hz₀
    change 0 < z₀.re at hz₀
    let r := z₀.re / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hrU : Metric.closedBall z₀ r ⊆ {w : ℂ | 0 < w.re} := by
      intro z hz
      have h := abs_re_sub_le_of_mem_closedBall hz
      change 0 < z.re
      dsimp [r] at h
      linarith [neg_le_of_abs_le h]
    let A : ℝ := ‖z₀‖ + r
    let g : ℝ → ℝ := fun s => (A + s) * Real.exp (-s) / Real.sinh r
    refine ⟨r, hr, hrU, g, ?_, ?_⟩
    · have h := integrableOn_add_mul_exp_neg_mul A (b := 1) (by norm_num)
      simpa only [one_mul] using h.div_const (Real.sinh r)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      intro z hz
      exact norm_tail_shift_local_le hr (by dsimp [r]; ring) hz hs.le
theorem norm_hyperbolicGammaTail_le {w : ℂ} (hw : 1 / 2 ≤ w.re) :
    ‖hyperbolicGammaTail w‖ ≤ (1 + 2 * ‖w‖) * Real.exp (-2 * w.re) := by
  let g : ℝ → ℝ := fun s =>
    4 * Real.exp (-2 * w.re) * ((‖w‖ + s) * Real.exp (-2 * s))
  have hform (s : ℝ) : Real.exp (-2 * s) = Real.exp (-(2 * s)) := by
    congr 1
    ring
  have hg : IntegrableOn g (Ioi 0) := by
    apply ((integrableOn_add_mul_exp_neg_mul ‖w‖ (b := 2) (by norm_num)).const_mul
      (4 * Real.exp (-2 * w.re))).congr
    filter_upwards with s
    simp only [g, hform]
  have hbound : ∀ᵐ (s : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖(w + s) * Complex.exp (-(w + s)) / Complex.sinh (w + s)‖ ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact norm_tail_shift_le hw hs.le
  have h := norm_integral_le_of_norm_le hg hbound
  change ‖hyperbolicGammaTail w‖ ≤ _ at h
  have hlin : (∫ s in Ioi (0 : ℝ), (‖w‖ + s) * Real.exp (-2 * s)) =
      ‖w‖ / 2 + 1 / 4 := by
    simpa only [hform, show (1 : ℝ) / 2 ^ 2 = 1 / 4 by norm_num] using
      integral_add_mul_exp_neg_mul ‖w‖ (b := 2) (by norm_num)
  calc
    ‖hyperbolicGammaTail w‖ ≤ ∫ s in Ioi (0 : ℝ), g s := h
    _ = (1 + 2 * ‖w‖) * Real.exp (-2 * w.re) := by
      rw [show (∫ s in Ioi (0 : ℝ), g s) =
        4 * Real.exp (-2 * w.re) *
          ∫ s in Ioi (0 : ℝ), (‖w‖ + s) * Real.exp (-2 * s) by
            exact integral_const_mul _ _, hlin]
      ring
private def equalPeriodRealKernel (a x y : ℝ) : ℝ :=
  (Real.sin (2 * y * x) / (2 * Real.sinh (a * y) ^ 2) - x / (a ^ 2 * y)) / y
private def equalPeriodDerivativeKernel (a x y : ℝ) : ℝ :=
  Real.cos (2 * y * x) / Real.sinh (a * y) ^ 2 - 1 / (a ^ 2 * y ^ 2)
private lemma equalPeriodRealKernel_ofReal (a x y : ℝ) :
    hyperbolicGammaLogIntegrand a a (x : ℂ) y =
      (equalPeriodRealKernel a x y : ℂ) := by
  simp [hyperbolicGammaLogIntegrand, equalPeriodRealKernel]
  ring
private lemma hasDerivAt_equalPeriodRealKernel {a x y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun s : ℝ => equalPeriodRealKernel a s y)
      (equalPeriodDerivativeKernel a x y) x := by
  have hmul : HasDerivAt (fun s : ℝ => 2 * y * s) (2 * y) x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (2 * y)
  have hsin := (Real.hasDerivAt_sin (2 * y * x)).comp x hmul
  have h := ((hsin.div_const (2 * Real.sinh (a * y) ^ 2)).sub
    ((hasDerivAt_id x).div_const (a ^ 2 * y))).div_const y
  have heq : equalPeriodDerivativeKernel a x y =
      (Real.cos (2 * y * x) * (2 * y) / (2 * Real.sinh (a * y) ^ 2) -
        1 / (a ^ 2 * y)) / y := by
    dsimp [equalPeriodDerivativeKernel]
    field_simp [hy]
  rw [heq]
  simpa only [equalPeriodRealKernel, Function.comp_apply, id_eq, Pi.sub_apply] using h
private lemma norm_equalPeriodDerivativeKernel_le {a M s y : ℝ} (ha : 0 < a)
    (hy : 0 < y) (hM : |s| ≤ M) :
    |equalPeriodDerivativeKernel a s y| ≤
      |(a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) / a ^ 2| +
        2 * M ^ 2 * (y ^ 2 / Real.sinh (a * y) ^ 2) := by
  have hsy : 0 < Real.sinh (a * y) := Real.sinh_pos_iff.mpr (mul_pos ha hy)
  have hdecomp : equalPeriodDerivativeKernel a s y =
      (a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) / a ^ 2 -
        (1 - Real.cos (2 * y * s)) / Real.sinh (a * y) ^ 2 := by
    dsimp [equalPeriodDerivativeKernel]
    field_simp [ha.ne', hy.ne', hsy.ne']
    ring
  have hc0 : 0 ≤ 1 - Real.cos (2 * y * s) := sub_nonneg.mpr (Real.cos_le_one _)
  have hM0 : 0 ≤ M := (abs_nonneg s).trans hM
  have hs2 : s ^ 2 ≤ M ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (add_nonneg (abs_nonneg s) hM0), sq_abs s]
  have hterm : (1 - Real.cos (2 * y * s)) / Real.sinh (a * y) ^ 2 ≤
      2 * M ^ 2 * (y ^ 2 / Real.sinh (a * y) ^ 2) :=
    (one_sub_cos_div_sinh_sq_le a y s).trans (by gcongr)
  calc
    |equalPeriodDerivativeKernel a s y| =
        |(a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) / a ^ 2 -
          (1 - Real.cos (2 * y * s)) / Real.sinh (a * y) ^ 2| := by rw [hdecomp]
    _ ≤ |(a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) / a ^ 2| +
          |(1 - Real.cos (2 * y * s)) / Real.sinh (a * y) ^ 2| := abs_sub _ _
    _ = |(a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) / a ^ 2| +
          (1 - Real.cos (2 * y * s)) / Real.sinh (a * y) ^ 2 := by
      rw [abs_of_nonneg (div_nonneg hc0 (sq_nonneg _))]
    _ ≤ |(a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) / a ^ 2| +
          2 * M ^ 2 * (y ^ 2 / Real.sinh (a * y) ^ 2) := add_le_add le_rfl hterm
private def equalPeriodDerivativeMajorant (a M y : ℝ) : ℝ :=
  |(a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) / a ^ 2| +
    2 * M ^ 2 * (y ^ 2 / Real.sinh (a * y) ^ 2)
private lemma integrableOn_equalPeriodDerivativeMajorant {a M : ℝ} (ha : 0 < a) :
    IntegrableOn (equalPeriodDerivativeMajorant a M) (Ioi 0) := by
  have hbase : IntegrableOn (fun y : ℝ =>
      |(a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) / a ^ 2|) (Ioi 0) := by
    have h := (integrableOn_sq_div_sinh_sq_sub_inv_sq ha).div_const (a ^ 2)
    exact h.norm
  have htail : IntegrableOn (fun y : ℝ =>
      2 * M ^ 2 * (y ^ 2 / Real.sinh (a * y) ^ 2)) (Ioi 0) :=
    (integrableOn_sq_div_sinh_sq ha).const_mul _
  exact hbase.add htail
private lemma equalPeriodDerivativeKernel_bound_ae {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ Metric.ball x 1,
      ‖equalPeriodDerivativeKernel a s y‖ ≤
        equalPeriodDerivativeMajorant a (|x| + 1) y := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  intro s hs
  have hsx : |s - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  have hsM : |s| ≤ |x| + 1 := by
    have h := abs_add_le (s - x) x
    rw [sub_add_cancel] at h
    linarith
  change |equalPeriodDerivativeKernel a s y| ≤
    equalPeriodDerivativeMajorant a (|x| + 1) y
  exact norm_equalPeriodDerivativeKernel_le ha hy hsM
private lemma integrableOn_equalPeriodRealKernel {a : ℝ} (ha : 0 < a) (x : ℝ) :
    IntegrableOn (equalPeriodRealKernel a x) (Ioi 0) := by
  apply (IntegrableOn.iff_ofReal (𝕜 := ℂ)).2
  have h := integrableOn_hyperbolicGammaLogIntegrand ha ha
    (z := (x : ℂ)) (by simp [ha])
  exact h.congr (Filter.Eventually.of_forall fun y =>
    equalPeriodRealKernel_ofReal a x y)
private lemma hasDerivAt_equalPeriodRealIntegral {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∫ y in Ioi (0 : ℝ), equalPeriodRealKernel a s y)
      (∫ y in Ioi (0 : ℝ), equalPeriodDerivativeKernel a x y) x := by
  let F : ℝ → ℝ → ℝ := fun s y => equalPeriodRealKernel a s y
  let F' : ℝ → ℝ → ℝ := fun s y => equalPeriodDerivativeKernel a s y
  let M : ℝ := |x| + 1
  let B : ℝ → ℝ := equalPeriodDerivativeMajorant a M
  have hmeas : ∀ᶠ s in 𝓝 x,
      AEStronglyMeasurable (F s) (volume.restrict (Ioi (0 : ℝ))) :=
    Filter.Eventually.of_forall fun s =>
      (by dsimp [F, equalPeriodRealKernel]; measurability :
        Measurable (F s)).aestronglyMeasurable
  have hFint : IntegrableOn (F x) (Ioi 0) :=
    integrableOn_equalPeriodRealKernel ha x
  have hF'meas : AEStronglyMeasurable (F' x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (by dsimp [F', equalPeriodDerivativeKernel]; measurability :
      Measurable (F' x)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ s ∈ Metric.ball x 1, ‖F' s y‖ ≤ B y :=
    equalPeriodDerivativeKernel_bound_ae ha x
  have hdiff : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ s ∈ Metric.ball x 1, HasDerivAt (F · y) (F' s y) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro s hs
    exact hasDerivAt_equalPeriodRealKernel hy.ne'
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := B) (s := Metric.ball x 1)
    (Metric.ball_mem_nhds x (by norm_num)) hmeas hFint hF'meas hbound
    (integrableOn_equalPeriodDerivativeMajorant ha) hdiff).2
  exact h
private lemma integral_add_left_Ioi (f : ℝ → ℝ) (w : ℝ) :
    ∫ s in Ioi (0 : ℝ), f (w + s) = ∫ t in Ioi w, f t := by
  have h := integral_add_right_eq_self (μ := volume)
    ((Ioi (0 : ℝ)).indicator (fun s => f (w + s))) (-w)
  rw [integral_indicator measurableSet_Ioi] at h
  have heq : (fun t : ℝ => (Ioi (0 : ℝ)).indicator
      (fun s => f (w + s)) (t - w)) = (Ioi w).indicator f := by
    funext t
    simp only [indicator_apply, mem_Ioi, sub_pos]
    split_ifs
    · congr 1; ring
    · rfl
  have hh : ∫ t : ℝ, (Ioi (0 : ℝ)).indicator (fun s => f (w + s)) (t - w) =
      ∫ s in Ioi (0 : ℝ), f (w + s) := by simpa only [sub_eq_add_neg] using h
  rw [heq, integral_indicator measurableSet_Ioi] at hh
  exact hh.symm
private lemma hyperbolicGammaTail_ofReal (w : ℝ) :
    hyperbolicGammaTail (w : ℂ) =
      ((∫ t in Ioi w, t * Real.exp (-t) / Real.sinh t : ℝ) : ℂ) := by
  have hcast : hyperbolicGammaTail (w : ℂ) =
      ((∫ s in Ioi (0 : ℝ),
        (w + s) * Real.exp (-(w + s)) / Real.sinh (w + s) : ℝ) : ℂ) := by
    unfold hyperbolicGammaTail
    have heq (s : ℝ) :
        ((w : ℂ) + s) * Complex.exp (-((w : ℂ) + s)) /
            Complex.sinh ((w : ℂ) + s) =
          (((w + s) * Real.exp (-(w + s)) / Real.sinh (w + s) : ℝ) : ℂ) := by
      norm_cast
    simp_rw [heq]
    exact integral_ofReal
  rw [hcast]
  exact congrArg (fun r : ℝ => (r : ℂ))
    (integral_add_left_Ioi (fun t => t * Real.exp (-t) / Real.sinh t) w)
private lemma hyperbolicGammaTail_real_eq_const_sub_integral {w : ℝ} (hw : 0 ≤ w) :
    (∫ t in Ioi w, t * Real.exp (-t) / Real.sinh t) =
      Real.pi ^ 2 / 12 - ∫ t in (0 : ℝ)..w, t * Real.exp (-t) / Real.sinh t := by
  have h0 := integrableOn_mul_exp_neg_div_sinh
  have hwint := h0.mono_set (Ioi_subset_Ioi hw)
  have h := intervalIntegral.integral_interval_add_Ioi h0 hwint
  rw [integral_mul_exp_neg_div_sinh] at h
  linarith
private lemma integral_equalPeriodDerivativeKernel_decomp {a : ℝ} (ha : 0 < a)
    (x : ℝ) :
    (∫ y in Ioi (0 : ℝ), equalPeriodDerivativeKernel a x y) =
      (∫ y in Ioi (0 : ℝ),
        (a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) / a ^ 2) -
      (∫ y in Ioi (0 : ℝ),
        (1 - Real.cos (2 * y * x)) / Real.sinh (a * y) ^ 2) := by
  have hbase := (integrableOn_sq_div_sinh_sq_sub_inv_sq ha).div_const (a ^ 2)
  have hcos := integrableOn_one_sub_cos_div_sinh_sq ha x
  calc
    (∫ y in Ioi (0 : ℝ), equalPeriodDerivativeKernel a x y) =
        ∫ y in Ioi (0 : ℝ),
          (a ^ 2 / Real.sinh (a * y) ^ 2 - 1 / y ^ 2) / a ^ 2 -
            (1 - Real.cos (2 * y * x)) / Real.sinh (a * y) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      simp only [mem_Ioi] at hy
      have hsy : Real.sinh (a * y) ≠ 0 :=
        (Real.sinh_pos_iff.mpr (mul_pos ha hy)).ne'
      dsimp [equalPeriodDerivativeKernel]
      field_simp [ha.ne', hy.ne', hsy]
      ring
    _ = _ := integral_sub hbase hcos
private lemma integral_equalPeriodDerivativeKernel {a : ℝ} (ha : 0 < a)
    {x : ℝ} (hx : x ≠ 0) :
    ∫ y in Ioi (0 : ℝ), equalPeriodDerivativeKernel a x y =
      -π * x / a ^ 2 *
        (Real.cosh (π * x / a) / Real.sinh (π * x / a)) := by
  let J : ℝ := ∫ y in Ioi (0 : ℝ),
    (1 - Real.cos (2 * y * x)) / Real.sinh (a * y) ^ 2
  have h66 := mul_coth_eq_add_integral_one_sub_cos_div_sinh_sq ha hx
  have h69 := integral_sq_div_sinh_sq_sub_inv_sq ha
  rw [integral_equalPeriodDerivativeKernel_decomp ha x, integral_div, h69]
  change -a / a ^ 2 - J = _
  calc
    -a / a ^ 2 - J = -(a + a ^ 2 * J) / a ^ 2 := by
      field_simp [ha.ne']
      ring
    _ = -(π * x * (Real.cosh (π * x / a) / Real.sinh (π * x / a))) / a ^ 2 := by
      rw [h66]
    _ = _ := by ring
private def equalPeriodCumulative (a x : ℝ) : ℝ :=
  -π * x ^ 2 / (2 * a ^ 2) -
    (1 / π) * ∫ t in (0 : ℝ)..(π * x / a),
      t * Real.exp (-t) / Real.sinh t
private lemma hasDerivAt_equalPeriodCumulative {a x : ℝ} (ha : 0 < a)
    (hx : 0 < x) :
    HasDerivAt (equalPeriodCumulative a)
      (-π * x / a ^ 2 -
        (1 / π) * ((π * x / a) * Real.exp (-(π * x / a)) /
          Real.sinh (π * x / a) * (π / a))) x := by
  let f : ℝ → ℝ := fun t => t * Real.exp (-t) / Real.sinh t
  let b : ℝ := π * x / a
  have hb : 0 < b := by dsimp [b]; positivity
  have hInt : IntervalIntegrable f volume 0 b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
    exact integrableOn_mul_exp_neg_div_sinh.mono_set
      (Ioc_subset_Ioi_self)
  have hcont : ContinuousAt f b := by
    have hnon : Real.sinh b ≠ 0 := (Real.sinh_pos_iff.mpr hb).ne'
    dsimp [f]
    fun_prop (disch := assumption)
  have hFTC := intervalIntegral.integral_hasDerivAt_right hInt
    ((by measurability : Measurable f).stronglyMeasurable.stronglyMeasurableAtFilter)
    hcont
  have hmul : HasDerivAt (fun s : ℝ => π * s / a) (π / a) x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul π).div_const a
  have hI := hFTC.comp x hmul
  have hpoly : HasDerivAt (fun s : ℝ => -π * s ^ 2 / (2 * a ^ 2))
      (-π * x / a ^ 2) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul (-π / (2 * a ^ 2))) using 1
    · funext s
      simp only [Pi.pow_apply, id_eq]
      ring
    · simp only [id_eq]
      ring
  have h := hpoly.sub (hI.const_mul (1 / π))
  convert h using 1
  funext s
  dsimp [equalPeriodCumulative]
private lemma hyperbolicGammaLog_ofReal_eq_realIntegral (a x : ℝ) :
    hyperbolicGammaLog a a (x : ℂ) =
      ((∫ y in Ioi (0 : ℝ), equalPeriodRealKernel a x y : ℝ) : ℂ) := by
  unfold hyperbolicGammaLog
  simp_rw [equalPeriodRealKernel_ofReal]
  exact integral_ofReal
private lemma equalPeriod_derivatives_eq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    -π * x / a ^ 2 * (Real.cosh (π * x / a) / Real.sinh (π * x / a)) =
      -π * x / a ^ 2 - (1 / π) *
        ((π * x / a) * Real.exp (-(π * x / a)) /
          Real.sinh (π * x / a) * (π / a)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsin : Real.sinh (π * x / a) ≠ 0 := by
    apply (Real.sinh_pos_iff.mpr ?_).ne'
    positivity
  have hc := Real.cosh_sub_sinh (π * x / a)
  field_simp [ha.ne', hpi, hsin]
  nlinarith [hc]
private lemma equalPeriod_real_difference_const {a : ℝ} (ha : 0 < a)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ t in Ioi (0 : ℝ), equalPeriodRealKernel a x t) - equalPeriodCumulative a x =
      (∫ t in Ioi (0 : ℝ), equalPeriodRealKernel a y t) - equalPeriodCumulative a y := by
  let G : ℝ → ℝ := fun s => ∫ t in Ioi (0 : ℝ), equalPeriodRealKernel a s t
  let H : ℝ → ℝ := equalPeriodCumulative a
  have hderiv (s : ℝ) (hs : 0 < s) : HasDerivAt (fun t => G t - H t) 0 s := by
    have hG := hasDerivAt_equalPeriodRealIntegral ha s
    rw [integral_equalPeriodDerivativeKernel ha hs.ne'] at hG
    have hH := hasDerivAt_equalPeriodCumulative ha hs
    have heq := equalPeriod_derivatives_eq ha hs
    convert hG.sub hH using 1
    rw [heq]
    ring
  have hdiff : DifferentiableOn ℝ (fun s => G s - H s) (Ioi (0 : ℝ)) := by
    intro s hs
    exact (hderiv s hs).differentiableAt.differentiableWithinAt
  have hzero : EqOn (deriv (fun s => G s - H s)) 0 (Ioi (0 : ℝ)) := by
    intro s hs
    exact (hderiv s hs).deriv
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hzero hx hy
private lemma continuousWithinAt_equalPeriodCumulative_zero {a : ℝ} (ha : 0 < a) :
    ContinuousWithinAt (equalPeriodCumulative a) (Icc (0 : ℝ) 1) 0 := by
  let f : ℝ → ℝ := fun t => t * Real.exp (-t) / Real.sinh t
  let b : ℝ := π / a
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hInt : IntegrableOn f (Icc 0 b) := by
    apply (integrableOn_Icc_iff_integrableOn_Ioc).2
    exact integrableOn_mul_exp_neg_div_sinh.mono_set Ioc_subset_Ioi_self
  have hPrim : ContinuousOn (fun u => ∫ t in (0 : ℝ)..u, f t) (Icc 0 b) := by
    have hInt' : IntegrableOn f (uIcc (0 : ℝ) b) := by
      simpa only [uIcc_of_le hb] using hInt
    have h := intervalIntegral.continuousOn_primitive_interval hInt'
    simpa only [uIcc_of_le hb] using h
  have hB : ContinuousOn (fun s : ℝ => π * s / a) (Icc (0 : ℝ) 1) := by fun_prop
  have hmap : MapsTo (fun s : ℝ => π * s / a) (Icc (0 : ℝ) 1) (Icc 0 b) := by
    intro s hs
    rcases hs with ⟨hs0, hs1⟩
    constructor
    · positivity
    · dsimp [b]
      exact div_le_div_of_nonneg_right
        (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hs1 Real.pi_pos.le) ha.le
  have hH : ContinuousOn (equalPeriodCumulative a) (Icc (0 : ℝ) 1) := by
    have hpoly : ContinuousOn (fun s : ℝ => -π * s ^ 2 / (2 * a ^ 2))
        (Icc (0 : ℝ) 1) := by fun_prop
    exact hpoly.sub ((hPrim.comp hB hmap).const_mul (1 / π))
  exact hH.continuousWithinAt (by simp)
private lemma equalPeriod_real_eq_cumulative {a x : ℝ} (ha : 0 < a)
    (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), equalPeriodRealKernel a x t) =
      equalPeriodCumulative a x := by
  let G : ℝ → ℝ := fun s => ∫ t in Ioi (0 : ℝ), equalPeriodRealKernel a s t
  let H : ℝ → ℝ := equalPeriodCumulative a
  have hG0 : G 0 = 0 := by simp [G, equalPeriodRealKernel]
  have hH0 : H 0 = 0 := by simp [H, equalPeriodCumulative]
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Iio 1 by norm_num)]
      with s hs1 hs0
    exact ⟨hs0.le, hs1.le⟩
  have hGtend : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) :=
    (hasDerivAt_equalPeriodRealIntegral ha 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hHtend : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 (H 0)) :=
    (continuousWithinAt_equalPeriodCumulative_zero ha).tendsto.mono_left
      (nhdsWithin_le_of_mem hmem)
  have hDtend : Tendsto (fun s => G s - H s) (𝓝[>] (0 : ℝ))
      (𝓝 (G 0 - H 0)) := hGtend.sub hHtend
  have hevent : (fun s => G s - H s) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun _ => G 1 - H 1) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact equalPeriod_real_difference_const ha hs (by norm_num)
  have hCtend : Tendsto (fun s => G s - H s) (𝓝[>] (0 : ℝ))
      (𝓝 (G 1 - H 1)) := tendsto_const_nhds.congr' hevent.symm
  have hval : G 0 - H 0 = G 1 - H 1 := tendsto_nhds_unique hDtend hCtend
  have hconst := equalPeriod_real_difference_const ha hx (by norm_num : (0 : ℝ) < 1)
  rw [hG0, hH0] at hval
  linarith
private lemma equalPeriod_real_identity {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (∫ y in Ioi (0 : ℝ), equalPeriodRealKernel a x y) =
      -π * x ^ 2 / (2 * a ^ 2) - π / 12 +
        (∫ t in Ioi (π * x / a), t * Real.exp (-t) / Real.sinh t) / π := by
  have hb : 0 ≤ π * x / a := by positivity
  have htail := hyperbolicGammaTail_real_eq_const_sub_integral hb
  rw [equalPeriod_real_eq_cumulative ha hx, equalPeriodCumulative, htail]
  field_simp [Real.pi_ne_zero]
  ring
private lemma hyperbolicGammaLog_self_eq_ofReal {a x : ℝ} (ha : 0 < a)
    (hx : 0 < x) :
    hyperbolicGammaLog a a (x : ℂ) =
      -π * (x : ℂ) ^ 2 / (2 * a ^ 2) - π / 12 +
        hyperbolicGammaTail (π * (x : ℂ) / a) / π := by
  have hreal := equalPeriod_real_identity ha hx
  have htail := hyperbolicGammaTail_ofReal (π * x / a)
  have harg : π * (x : ℂ) / a = ((π * x / a : ℝ) : ℂ) := by norm_cast
  rw [hyperbolicGammaLog_ofReal_eq_realIntegral, harg, htail]
  norm_cast
private def equalPeriodHalfStrip (a : ℝ) : Set ℂ :=
  ({w : ℂ | 0 < w.re} ∩ {w : ℂ | -a < w.im}) ∩ {w : ℂ | w.im < a}
private lemma isOpen_equalPeriodHalfStrip (a : ℝ) :
    IsOpen (equalPeriodHalfStrip a) := by
  dsimp [equalPeriodHalfStrip]
  exact ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)).inter
    (isOpen_lt Complex.continuous_im continuous_const)
private lemma convex_equalPeriodHalfStrip (a : ℝ) :
    Convex ℝ (equalPeriodHalfStrip a) := by
  dsimp [equalPeriodHalfStrip]
  exact ((convex_halfSpace_re_gt 0).inter
    (convex_halfSpace_im_gt (-a))).inter (convex_halfSpace_im_lt a)
private lemma equalPeriodHalfStrip_subset_strip (a : ℝ) :
    equalPeriodHalfStrip a ⊆ {w : ℂ | |w.im| < (a + a) / 2} := by
  intro w hw
  rcases hw with ⟨⟨hwr, hwl⟩, hwu⟩
  change |w.im| < (a + a) / 2
  have him : |w.im| < a := abs_lt.mpr ⟨hwl, hwu⟩
  linarith
private lemma differentiableOn_equalPeriodClosedForm {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ
      (fun w : ℂ => -π * w ^ 2 / (2 * a ^ 2) - π / 12 +
        hyperbolicGammaTail (π * w / a) / π) (equalPeriodHalfStrip a) := by
  have hlin : DifferentiableOn ℂ (fun w : ℂ => π * w / a)
      (equalPeriodHalfStrip a) := by fun_prop
  have hmaps : MapsTo (fun w : ℂ => π * w / a)
      (equalPeriodHalfStrip a) {w : ℂ | 0 < w.re} := by
    intro w hw
    change 0 < (π * w / a).re
    have hre : (π * w / a).re = Real.pi * w.re / a := by simp
    rw [hre]
    exact div_pos (mul_pos Real.pi_pos hw.1.1) ha
  have htail : DifferentiableOn ℂ
      (fun w : ℂ => hyperbolicGammaTail (π * w / a))
      (equalPeriodHalfStrip a) := by
    simpa only [Function.comp_def] using
      differentiableOn_hyperbolicGammaTail.comp hlin hmaps
  have hpoly : DifferentiableOn ℂ
      (fun w : ℂ => -π * w ^ 2 / (2 * a ^ 2) - π / 12)
      (equalPeriodHalfStrip a) := by fun_prop
  exact hpoly.add (htail.div_const π)
theorem hyperbolicGammaLog_self_eq {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re)
    (hzim : |z.im| < a) :
    hyperbolicGammaLog a a z =
      -π * z ^ 2 / (2 * a ^ 2) - π / 12 + hyperbolicGammaTail (π * z / a) / π := by
  let U : Set ℂ := equalPeriodHalfStrip a
  have hUopen : IsOpen U := isOpen_equalPeriodHalfStrip a
  have hUconvex : Convex ℝ U := convex_equalPeriodHalfStrip a
  have hUstrip : U ⊆ {w : ℂ | |w.im| < (a + a) / 2} :=
    equalPeriodHalfStrip_subset_strip a
  have hF : DifferentiableOn ℂ (hyperbolicGammaLog a a) U :=
    (differentiableOn_hyperbolicGammaLog ha ha).mono hUstrip
  have hR : DifferentiableOn ℂ
      (fun w : ℂ => -π * w ^ 2 / (2 * a ^ 2) - π / 12 +
        hyperbolicGammaTail (π * w / a) / π) U :=
    differentiableOn_equalPeriodClosedForm ha
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ U →
      hyperbolicGammaLog a a x =
        -π * (x : ℂ) ^ 2 / (2 * a ^ 2) - π / 12 +
          hyperbolicGammaTail (π * x / a) / π := by
    intro x hx
    exact hyperbolicGammaLog_self_eq_ofReal ha (by simpa [U] using hx.1.1)
  have hpoint : (z : ℂ) ∈ U := by
    dsimp [U, equalPeriodHalfStrip]
    exact ⟨⟨hz, (abs_lt.mp hzim).1⟩,
      (abs_lt.mp hzim).2⟩
  have hseed : ((1 : ℝ) : ℂ) ∈ U := by
    dsimp [U, equalPeriodHalfStrip]
    simp [ha]
  exact (eqOn_of_differentiableOn_of_eqOn_real hUopen hUconvex.isPreconnected
    hF hR hseed hreal) hpoint
private lemma continuousOn_equalPeriodRemainder_rectangle {a c : ℝ}
    (ha : 0 < a) (hc : c < a) :
    ContinuousOn
      (fun z : ℂ => hyperbolicGammaLog a a z + π * z ^ 2 / (2 * a ^ 2) + π / 12)
      (Icc (0 : ℝ) (a / (2 * Real.pi)) ×ℂ Icc (-c) c) := by
  have hsub : (Icc (0 : ℝ) (a / (2 * Real.pi)) ×ℂ Icc (-c) c) ⊆
      {z : ℂ | |z.im| < (a + a) / 2} := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    change |z.im| < (a + a) / 2
    have him : |z.im| ≤ c := abs_le.mpr hz.2
    linarith
  have hg : ContinuousOn (hyperbolicGammaLog a a)
      (Icc (0 : ℝ) (a / (2 * Real.pi)) ×ℂ Icc (-c) c) :=
    (differentiableOn_hyperbolicGammaLog ha ha).continuousOn.mono hsub
  exact (hg.add (by fun_prop)).add (by fun_prop)
private lemma norm_hyperbolicGammaLog_self_add_le_small {a ε c : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hc : c < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ a / (2 * Real.pi) →
      |z.im| ≤ c →
      ‖hyperbolicGammaLog a a z + π * z ^ 2 / (2 * a ^ 2) + π / 12‖ ≤
        M * Real.exp ((ε - 2 * Real.pi / a) * z.re) := by
  let R := a / (2 * Real.pi)
  let S : Set ℂ := Icc (0 : ℝ) R ×ℂ Icc (-c) c
  have hcompact : IsCompact S := IsCompact.reProdIm isCompact_Icc isCompact_Icc
  have hcont : ContinuousOn
      (fun z : ℂ => hyperbolicGammaLog a a z + π * z ^ 2 / (2 * a ^ 2) + π / 12)
      S := continuousOn_equalPeriodRemainder_rectangle ha hc
  obtain ⟨M₀, hM₀⟩ := hcompact.exists_bound_of_continuousOn hcont
  let M : ℝ := max M₀ 0 * Real.exp 1
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro z hz hzR hzim
  have hzS : z ∈ S := by
    rw [Complex.mem_reProdIm]
    exact ⟨⟨hz, hzR⟩, abs_le.mp hzim⟩
  have hbound := hM₀ z hzS
  have hKR : (2 * Real.pi / a) * R = 1 := by dsimp [R]; field_simp
  have he : 1 ≤ Real.exp (1 + (ε - 2 * Real.pi / a) * z.re) := by
    apply Real.one_le_exp
    have hKpos : 0 ≤ 2 * Real.pi / a := by positivity
    have hprod := mul_le_mul_of_nonneg_left hzR hKpos
    nlinarith [mul_nonneg hε.le hz]
  calc
    ‖hyperbolicGammaLog a a z + π * z ^ 2 / (2 * a ^ 2) + π / 12‖ ≤ M₀ := hbound
    _ ≤ max M₀ 0 := le_max_left _ _
    _ ≤ max M₀ 0 * Real.exp (1 + (ε - 2 * Real.pi / a) * z.re) :=
      le_mul_of_one_le_right (le_max_right _ _) he
    _ = M * Real.exp ((ε - 2 * Real.pi / a) * z.re) := by
      dsimp [M]
      rw [Real.exp_add]
      ring
private lemma norm_equalPeriodRemainder_le_tail {a c : ℝ}
    (ha : 0 < a) (hc : c < a) {z : ℂ}
    (hz : a / (2 * Real.pi) ≤ z.re) (hzim : |z.im| ≤ c) :
    ‖hyperbolicGammaLog a a z + π * z ^ 2 / (2 * a ^ 2) + π / 12‖ ≤
      ((1 + (2 * Real.pi / a) * ‖z‖) / Real.pi) *
        Real.exp (-(2 * Real.pi / a) * z.re) := by
  let w : ℂ := π * z / a
  have hR : 0 < a / (2 * Real.pi) := by positivity
  have hzpos : 0 < z.re := hR.trans_le hz
  have him : |z.im| < a := hzim.trans_lt hc
  have heq := hyperbolicGammaLog_self_eq ha hzpos him
  have hF : hyperbolicGammaLog a a z + π * z ^ 2 / (2 * a ^ 2) + π / 12 =
      hyperbolicGammaTail w / π := by
    rw [heq]
    dsimp [w]
    ring
  have hwre : w.re = Real.pi * z.re / a := by simp [w]
  have hwnorm : ‖w‖ = Real.pi * ‖z‖ / a := by
    simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hhalf : (1 : ℝ) / 2 ≤ w.re := by
    rw [hwre]
    have hconst : (Real.pi / a) * (a / (2 * Real.pi)) = 1 / 2 := by field_simp
    calc
      (1 : ℝ) / 2 = (Real.pi / a) * (a / (2 * Real.pi)) := hconst.symm
      _ ≤ (Real.pi / a) * z.re := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = Real.pi * z.re / a := by ring
  have htail := norm_hyperbolicGammaTail_le hhalf
  rw [hF, norm_div]
  have h := div_le_div_of_nonneg_right htail Real.pi_pos.le
  rw [show ‖(π : ℂ)‖ = Real.pi by simp] at *
  rw [hwre, hwnorm] at h
  convert h using 1
  ring_nf
private lemma equalPeriod_linear_coefficient_le_exp {a ε c : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hc0 : 0 ≤ c)
    {z : ℂ} (hz : 0 ≤ z.re) (hzim : |z.im| ≤ c) :
    1 + (2 * Real.pi / a) * ‖z‖ ≤
      (1 + (2 * Real.pi / a) * c + (2 * Real.pi / a) / ε) *
        Real.exp (ε * z.re) := by
  let K : ℝ := 2 * Real.pi / a
  have hnorm : ‖z‖ ≤ z.re + c := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz] at h
    linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have he : 1 ≤ Real.exp (ε * z.re) := Real.one_le_exp (mul_nonneg hε.le hz)
  have hlin : z.re ≤ Real.exp (ε * z.re) / ε := by
    apply (le_div_iff₀ hε).mpr
    nlinarith [Real.add_one_le_exp (ε * z.re)]
  have hcst : 0 ≤ 1 + K * c := by positivity
  calc
    1 + K * ‖z‖ ≤ (1 + K * c) + K * z.re := by
      nlinarith [mul_le_mul_of_nonneg_left hnorm hK]
    _ ≤ (1 + K * c) * Real.exp (ε * z.re) +
        (K / ε) * Real.exp (ε * z.re) := by
      apply add_le_add
      · exact le_mul_of_one_le_right hcst he
      · have h := mul_le_mul_of_nonneg_left hlin hK
        convert h using 1
        ring
    _ = (1 + (2 * Real.pi / a) * c + (2 * Real.pi / a) / ε) *
        Real.exp (ε * z.re) := by dsimp [K]; ring
private lemma norm_hyperbolicGammaLog_self_add_le_large {a ε c : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hc : c < a) (hc0 : 0 ≤ c)
    {z : ℂ} (hz : a / (2 * Real.pi) ≤ z.re) (hzim : |z.im| ≤ c) :
    ‖hyperbolicGammaLog a a z + π * z ^ 2 / (2 * a ^ 2) + π / 12‖ ≤
      ((1 + (2 * Real.pi / a) * c + (2 * Real.pi / a) / ε) / Real.pi) *
        Real.exp ((ε - 2 * Real.pi / a) * z.re) := by
  let K : ℝ := 2 * Real.pi / a
  have hzpos : 0 ≤ z.re := (by positivity : 0 ≤ a / (2 * Real.pi)).trans hz
  have hbase := norm_equalPeriodRemainder_le_tail ha hc hz hzim
  have hcoeff := equalPeriod_linear_coefficient_le_exp ha hε hc0 hzpos hzim
  calc
    ‖hyperbolicGammaLog a a z + π * z ^ 2 / (2 * a ^ 2) + π / 12‖ ≤
        ((1 + K * ‖z‖) / Real.pi) * Real.exp (-K * z.re) := hbase
    _ ≤ (((1 + K * c + K / ε) * Real.exp (ε * z.re)) / Real.pi) *
        Real.exp (-K * z.re) := by gcongr
    _ = ((1 + (2 * Real.pi / a) * c + (2 * Real.pi / a) / ε) / Real.pi) *
        Real.exp ((ε - 2 * Real.pi / a) * z.re) := by
      dsimp [K]
      rw [show (ε - 2 * Real.pi / a) * z.re =
        ε * z.re + -(2 * Real.pi / a * z.re) by ring, Real.exp_add]
      ring_nf
theorem norm_hyperbolicGammaLog_self_add_le {a : ℝ} (ha : 0 < a) {ε c : ℝ} (hε : 0 < ε)
    (hc : c < a) :
    ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ c →
      ‖hyperbolicGammaLog a a z + π * z ^ 2 / (2 * a ^ 2) + π / 12‖ ≤
        C * Real.exp ((ε - 2 * π / a) * z.re) := by
  by_cases hc0 : 0 ≤ c
  · obtain ⟨M, hM0, hM⟩ := norm_hyperbolicGammaLog_self_add_le_small ha hε hc
    let C : ℝ := max M ((1 + (2 * Real.pi / a) * c +
      (2 * Real.pi / a) / ε) / Real.pi)
    refine ⟨C, ?_⟩
    intro z hz hzim
    by_cases hzR : z.re ≤ a / (2 * Real.pi)
    · exact (hM z hz hzR hzim).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    · exact (norm_hyperbolicGammaLog_self_add_le_large ha hε hc hc0
        (le_of_lt (lt_of_not_ge hzR)) hzim).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  · refine ⟨0, ?_⟩
    intro z hz hzim
    exfalso
    linarith [abs_nonneg z.im]
end SIC
end
end
