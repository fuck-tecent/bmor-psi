import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.Characters.CharacterRightHalfPlane
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseNumericalContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteZeroPolynomialLogDerivative
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.PublishedComplexZeroDensity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticFrequencyAggregation
import Mathlib.Analysis.Complex.CauchyIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothMellinDerivatives.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open MeasureTheory
open scoped BigOperators Interval

theorem primeMeanTest_iteratedDeriv_continuous (n : ℕ) :
    Continuous (iteratedDeriv n primeMeanTest) :=
  (primeMeanTest_contDiff (n := (n : ℕ∞))).continuous_iteratedDeriv' n

theorem primeMeanTest_iteratedDeriv_zero_outside (n : ℕ) (t : ℝ)
    (ht : t ∉ Set.Icc (5 / 8 : ℝ) (7 / 8)) : iteratedDeriv n primeMeanTest t = 0 := by
  induction n generalizing t with
  | zero => simpa using primeMeanTest_zero_outside t ht
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hs : tsupport (iteratedDeriv n primeMeanTest) ⊆
        Set.Icc (5 / 8 : ℝ) (7 / 8) := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      by_contra hn
      exact hx (ih x hn)
    exact deriv_of_notMem_tsupport (fun h => ht (hs h))

theorem primeMeanTest_iteratedDeriv_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, |iteratedDeriv n primeMeanTest t| ≤ D := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (primeMeanTest_iteratedDeriv_continuous n).continuousOn
  refine ⟨|D| + 1, by positivity, ?_⟩
  intro t
  by_cases ht : t ∈ Set.Icc (5 / 8 : ℝ) (7 / 8)
  · have h := hD t ht
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self D]
  · rw [primeMeanTest_iteratedDeriv_zero_outside n t ht, abs_zero]
    positivity

theorem exp_log_shift (z : ℂ) {t : ℝ} (ht : 0 < t) :
    Complex.exp (z * (Real.log t : ℂ)) =
      (t : ℂ) * Complex.exp ((z - 1) * (Real.log t : ℂ)) := by
  have he : z * (Real.log t : ℂ) = (Real.log t : ℂ) +
      (z - 1) * (Real.log t : ℂ) := by ring
  rw [he, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht]

theorem hasDerivAt_exp_log (z : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => Complex.exp (z * (Real.log t : ℂ)))
      (z * Complex.exp ((z - 1) * (Real.log t : ℂ))) t := by
  have h := (((Real.hasDerivAt_log ht.ne').ofReal_comp).const_mul z).cexp
  convert h using 1
  rw [exp_log_shift z ht, Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']

noncomputable def shiftedPrimeMeanMellin (n : ℕ) (s : ℂ) : ℂ :=
  ∫ t in (1 / 2 : ℝ)..1,
    ((iteratedDeriv n primeMeanTest t : ℝ) : ℂ) *
      Complex.exp ((s + n - 1) * (Real.log t : ℂ))

theorem shiftedPrimeMeanMellin_zero (s : ℂ) :
    shiftedPrimeMeanMellin 0 s = primeMeanMellin s := by
  simp only [shiftedPrimeMeanMellin, iteratedDeriv_zero, Nat.cast_zero, add_zero,
    primeMeanMellin]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply intervalIntegral.integral_eq_integral_of_support_subset
    intro t ht
    have hmem : t ∈ Set.Icc (5 / 8 : ℝ) (7 / 8) := by
      by_contra hn
      exact ht (by simp only [primeMeanTest_zero_outside t hn, Complex.ofReal_zero, zero_mul])
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · intro t ht
    rw [primeMeanTest_zero_outside t (by
      intro hm
      exact ht (by linarith [hm.1] : 0 < t)), Complex.ofReal_zero, zero_mul]

theorem shiftedPrimeMeanMellin_succ (n : ℕ) (s : ℂ) :
    shiftedPrimeMeanMellin (n + 1) s = -(s + n) * shiftedPrimeMeanMellin n s := by
  have hu (t : ℝ) : HasDerivAt (fun x : ℝ => ((iteratedDeriv n primeMeanTest x : ℝ) : ℂ))
      ((iteratedDeriv (n + 1) primeMeanTest t : ℝ) : ℂ) t := by
    have hd := (primeMeanTest_contDiff (n := ((n + 1 : ℕ) : ℕ∞))).differentiable_iteratedDeriv' n
    have h := (hd t).hasDerivAt.ofReal_comp
    simpa only [iteratedDeriv_succ] using h
  have hv (t : ℝ) (ht : t ∈ Set.uIcc (1 / 2 : ℝ) 1) :
      HasDerivAt (fun x : ℝ => Complex.exp ((s + n) * (Real.log x : ℂ)))
        ((s + n) * Complex.exp ((s + n - 1) * (Real.log t : ℂ))) t :=
    hasDerivAt_exp_log _ (by rw [Set.uIcc_of_le (by norm_num)] at ht; linarith [ht.1])
  have hui : IntervalIntegrable (fun t : ℝ =>
      ((iteratedDeriv (n + 1) primeMeanTest t : ℝ) : ℂ)) volume (1 / 2) 1 :=
    (Complex.continuous_ofReal.comp (primeMeanTest_iteratedDeriv_continuous _)).intervalIntegrable _ _
  have hvi : IntervalIntegrable (fun t : ℝ =>
      (s + n) * Complex.exp ((s + n - 1) * (Real.log t : ℂ))) volume (1 / 2) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    fun_prop (disch := grind)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => hu t) hv hui hvi
  have hleft : (∫ t in (1 / 2 : ℝ)..1,
      ((iteratedDeriv n primeMeanTest t : ℝ) : ℂ) *
        ((s + n) * Complex.exp ((s + n - 1) * (Real.log t : ℂ)))) =
      (s + n) * shiftedPrimeMeanMellin n s := by
    rw [shiftedPrimeMeanMellin, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  rw [hleft, primeMeanTest_iteratedDeriv_zero_outside n 1 (by norm_num),
    primeMeanTest_iteratedDeriv_zero_outside n (1 / 2) (by norm_num),
    Complex.ofReal_zero] at hi
  simp only [zero_mul, sub_self, zero_sub] at hi
  have hr : (∫ t in (1 / 2 : ℝ)..1,
      ((iteratedDeriv (n + 1) primeMeanTest t : ℝ) : ℂ) *
        Complex.exp ((s + n) * (Real.log t : ℂ))) = shiftedPrimeMeanMellin (n + 1) s := by
    simp only [shiftedPrimeMeanMellin, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
  rw [hr] at hi
  linear_combination hi

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothMellinBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Finset
open scoped BigOperators Interval

theorem shiftedPrimeMeanMellin_product (n : ℕ) (s : ℂ) :
    shiftedPrimeMeanMellin n s =
      (-1 : ℂ) ^ n * (∏ j ∈ range n, (s + j)) * primeMeanMellin s := by
  induction n with
  | zero => simp [shiftedPrimeMeanMellin_zero]
  | succ n ih =>
    rw [shiftedPrimeMeanMellin_succ, ih, pow_succ, prod_range_succ]
    ring


theorem shiftedPrimeMeanMellin_norm_bound (n : ℕ) (s : ℂ) (D : ℝ)
    (hD : 0 ≤ D) (hd : ∀ t : ℝ, |iteratedDeriv n primeMeanTest t| ≤ D)
    (hs : -(1 / 2 : ℝ) ≤ s.re) :
    ‖shiftedPrimeMeanMellin n s‖ ≤ 4 * D := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1 / 2 : ℝ)) (b := 1) (C := 4 * D)
    (f := fun t : ℝ => ((iteratedDeriv n primeMeanTest t : ℝ) : ℂ) *
      Complex.exp ((s + n - 1) * (Real.log t : ℂ))) (fun t ht => ?_)
  · change ‖shiftedPrimeMeanMellin n s‖ ≤ _ at hi
    norm_num at hi
    nlinarith
  rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hloglo : -Real.log 2 ≤ Real.log t := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) ht.1.le
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_one, zero_sub] at h
    exact h
  have hloghi : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2
  have hcoef : -2 ≤ s.re + (n : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcost : (s.re + (n : ℝ) - 1) * Real.log t ≤ 2 * Real.log 2 := by
    have h := mul_le_mul_of_nonpos_right hcoef hloghi
    linarith
  have he : ‖Complex.exp ((s + n - 1) * (Real.log t : ℂ))‖ ≤ 4 := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.natCast_re,
      Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc
      _ ≤ Real.exp (2 * Real.log 2) := Real.exp_le_exp.mpr hcost
      _ = 4 := by rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ D * 4 := mul_le_mul (hd t) he (norm_nonneg _) hD
    _ = _ := by ring


theorem primeMeanMellin_height_bound (s : ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ t : ℝ, |iteratedDeriv 8 primeMeanTest t| ≤ D)
    (hs : -(1 / 2 : ℝ) ≤ s.re) :
    |s.im| ^ 8 * ‖primeMeanMellin s‖ ≤ 4 * D := by
  have hp : |s.im| ^ 8 ≤ ∏ j ∈ range 8, ‖s + (j : ℕ)‖ := by
    have h := prod_le_prod₀ (f := fun _ : ℕ => |s.im|)
      (g := fun j : ℕ => ‖s + (j : ℂ)‖) (s := range 8)
      (fun j _ => abs_nonneg s.im) (fun j _ => ?_)
    · simpa using h
    simpa only [Complex.add_im, Complex.natCast_im, add_zero] using
      Complex.abs_im_le_norm (s + (j : ℂ))
  calc
    _ ≤ (∏ j ∈ range 8, ‖s + (j : ℕ)‖) * ‖primeMeanMellin s‖ :=
      mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = ‖shiftedPrimeMeanMellin 8 s‖ := by
      rw [shiftedPrimeMeanMellin_product, norm_mul, norm_mul, norm_pow, norm_neg, norm_one]
      simp only [one_pow, one_mul, norm_prod]
    _ ≤ _ := shiftedPrimeMeanMellin_norm_bound 8 s D hD hd hs


theorem primeMeanMellin_decay : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖primeMeanMellin s‖ ≤ C * Real.exp (-8 * Real.log (1 + |s.im|)) := by
  obtain ⟨D, hD, hd⟩ := primeMeanTest_iteratedDeriv_bound 8
  refine ⟨1024 * (D + 1), by positivity, ?_⟩
  intro s hs hs2
  have hb : ‖primeMeanMellin s‖ ≤ 4 := by
    have h := shiftedPrimeMeanMellin_norm_bound 0 s 1 (by norm_num) (fun t => ?_) hs
    · simpa only [shiftedPrimeMeanMellin_zero, mul_one] using h
    simp only [iteratedDeriv_zero]
    rw [abs_of_nonneg (primeMeanTest_nonneg t)]
    exact primeMeanTest_le_one t
  have hh := primeMeanMellin_height_bound s D hD.le hd hs
  have hm : ‖primeMeanMellin s‖ * (1 + |s.im|) ^ 8 ≤ 1024 * (D + 1) := by
    by_cases hsmall : |s.im| ≤ 1
    · have hpow : (1 + |s.im|) ^ 8 ≤ 256 := by
        calc
          _ ≤ (2 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
          _ = _ := by norm_num
      have h := mul_le_mul hb hpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4)
      nlinarith
    · have hlarge : 1 ≤ |s.im| := le_of_lt (lt_of_not_ge hsmall)
      have hpow : (1 + |s.im|) ^ 8 ≤ 256 * |s.im| ^ 8 := by
        calc
          _ ≤ (2 * |s.im|) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
          _ = _ := by ring
      have h := mul_le_mul_of_nonneg_left hpow (norm_nonneg (primeMeanMellin s))
      nlinarith
  have hx : 0 < 1 + |s.im| := by positivity
  have he : Real.exp (-8 * Real.log (1 + |s.im|)) = ((1 + |s.im|) ^ 8)⁻¹ := by
    rw [show -(8 : ℝ) * Real.log (1 + |s.im|) =
      -((8 : ℕ) * Real.log (1 + |s.im|)) by norm_num, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log hx]
  rw [he, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hx 8)).mpr hm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothMellinInversion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set Filter
open scoped Topology

noncomputable def complexPrimeMeanTest (t : ℝ) : ℂ := primeMeanTest t

theorem complexPrimeMeanTest_continuous : Continuous complexPrimeMeanTest :=
  Complex.continuous_ofReal.comp (primeMeanTest_contDiff (n := 0)).continuous

theorem primeMeanMellin_eq_mellin : primeMeanMellin = mellin complexPrimeMeanTest := by
  funext s
  unfold primeMeanMellin mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change (primeMeanTest t : ℂ) * Complex.exp ((s - 1) * (Real.log t : ℂ)) =
    (t : ℂ) ^ (s - 1) * complexPrimeMeanTest t
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ne_of_gt ht),
    ← Complex.ofReal_log (le_of_lt ht)]
  simp only [complexPrimeMeanTest, mul_comm]

theorem complexPrimeMeanTest_bigO_atTop (a : ℝ) :
    complexPrimeMeanTest =O[atTop] (fun t : ℝ => t ^ (-a)) := by
  apply Asymptotics.IsBigO.of_bound 0
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hz := primeMeanTest_zero_outside t (by intro h; linarith [h.2])
  simp [complexPrimeMeanTest, hz]

theorem complexPrimeMeanTest_bigO_zero (b : ℝ) :
    complexPrimeMeanTest =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
  apply Asymptotics.IsBigO.of_bound 0
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht
  have hz := primeMeanTest_zero_outside t (by intro h; linarith [h.1])
  simp [complexPrimeMeanTest, hz]

theorem primeMeanMellin_differentiable : Differentiable ℂ primeMeanMellin := by
  rw [primeMeanMellin_eq_mellin]
  intro s
  exact mellin_differentiableAt_of_isBigO_rpow
    (complexPrimeMeanTest_continuous.locallyIntegrable.locallyIntegrableOn (Ioi 0))
    (complexPrimeMeanTest_bigO_atTop (s.re + 1)) (by linarith)
    (complexPrimeMeanTest_bigO_zero (s.re - 1)) (by linarith)

theorem complexPrimeMeanTest_mellinConvergent (s : ℂ) :
    MellinConvergent complexPrimeMeanTest s :=
  mellinConvergent_of_isBigO_rpow
    (complexPrimeMeanTest_continuous.locallyIntegrable.locallyIntegrableOn (Ioi 0))
    (complexPrimeMeanTest_bigO_atTop (s.re + 1)) (by linarith)
    (complexPrimeMeanTest_bigO_zero (s.re - 1)) (by linarith)

theorem primeMeanMellin_verticalIntegrable : Complex.VerticalIntegrable primeMeanMellin 2 := by
  obtain ⟨C, hC, hbound⟩ := primeMeanMellin_decay
  have hmajor : Integrable (fun y : ℝ => C * (1 + ‖y‖) ^ (-(8 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 8)).const_mul C
  have hline : Continuous (fun y : ℝ => (2 : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  apply hmajor.mono'
    (primeMeanMellin_differentiable.continuous.comp hline).aestronglyMeasurable
  filter_upwards with y
  have hh := hbound ((2 : ℂ) + (y : ℂ) * Complex.I) (by norm_num) (by norm_num)
  simpa [Real.norm_eq_abs, Real.rpow_def_of_pos (show 0 < 1 + |y| by positivity),
    mul_comm] using hh

theorem primeMeanTest_mellin_inversion (x : ℝ) (hx : 0 < x) :
    mellinInv 2 primeMeanMellin x = (primeMeanTest x : ℂ) := by
  rw [primeMeanMellin_eq_mellin]
  exact mellinInv_mellin_eq 2 complexPrimeMeanTest hx
    (complexPrimeMeanTest_mellinConvergent 2)
    (by rw [← primeMeanMellin_eq_mellin]; exact primeMeanMellin_verticalIntegrable)
    complexPrimeMeanTest_continuous.continuousAt

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothVerticalKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped BigOperators

noncomputable def primeMellinLine (t : ℝ) : ℂ := 2 + (t : ℂ) * Complex.I

@[simp] theorem primeMellinLine_re (t : ℝ) : (primeMellinLine t).re = 2 := by
  simp [primeMellinLine]

 theorem primeMellinLine_continuous : Continuous primeMellinLine := by
  unfold primeMellinLine
  fun_prop

noncomputable def primeVerticalWeight (X t : ℝ) : ℂ :=
  (X : ℂ) ^ primeMellinLine t * primeMeanMellin (primeMellinLine t)

theorem primeVerticalWeight_continuous (X : ℝ) (hX : 0 < X) :
    Continuous (primeVerticalWeight X) := by
  apply Continuous.mul
  · exact primeMellinLine_continuous.const_cpow
      (.inl (by exact_mod_cast hX.ne'))
  · exact primeMeanMellin_differentiable.continuous.comp primeMellinLine_continuous

theorem primeVerticalWeight_norm (X t : ℝ) (hX : 0 < X) :
    ‖primeVerticalWeight X t‖ = X ^ 2 * ‖primeMeanMellin (primeMellinLine t)‖ := by
  rw [primeVerticalWeight, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]
  simp only [primeMellinLine_re, Real.rpow_two]

theorem primeVerticalWeight_integrable (X : ℝ) (hX : 0 < X) :
    Integrable (primeVerticalWeight X) := by
  have hm : Integrable (fun t => primeMeanMellin (primeMellinLine t)) :=
    primeMeanMellin_verticalIntegrable
  apply (hm.norm.const_mul (X ^ 2)).mono'
    (primeVerticalWeight_continuous X hX).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => (primeVerticalWeight_norm X t hX).le)

noncomputable def characterMangoldtCoefficient (χ : PrimitiveComplexCharacter) (n : ℕ) : ℂ :=
  χ.character (n : ZMod χ.modulus) * (ArithmeticFunction.vonMangoldt n : ℂ)

theorem characterMangoldtCoefficient_summable (χ : PrimitiveComplexCharacter) :
    LSeriesSummable (characterMangoldtCoefficient χ) 2 :=
  DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character (by norm_num)

theorem characterMangoldt_term_norm (χ : PrimitiveComplexCharacter) (n : ℕ) (t : ℝ) :
    ‖LSeries.term (characterMangoldtCoefficient χ) (primeMellinLine t) n‖ =
      ‖LSeries.term (characterMangoldtCoefficient χ) 2 n‖ := by
  simp [LSeries.norm_term_eq, primeMellinLine_re]

theorem characterMangoldt_term_continuous (χ : PrimitiveComplexCharacter) (n : ℕ) :
    Continuous (fun t => LSeries.term (characterMangoldtCoefficient χ) (primeMellinLine t) n) := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div (primeMellinLine_continuous.const_cpow
      (.inl (by exact_mod_cast hn))) (fun _ => Complex.cpow_ne_zero_iff.mpr
        (.inl (by exact_mod_cast hn)))

theorem characterMangoldt_term_inversion (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (n : ℕ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, LSeries.term (characterMangoldtCoefficient χ) (primeMellinLine t) n *
        primeVerticalWeight X t) =
      characterMangoldtCoefficient χ n * (primeMeanTest (n / X) : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp [characterMangoldtCoefficient]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hkernel (t : ℝ) :
      LSeries.term (characterMangoldtCoefficient χ) (primeMellinLine t) n *
        primeVerticalWeight X t = characterMangoldtCoefficient χ n *
          (((n : ℝ) / X : ℝ) : ℂ) ^ (-primeMellinLine t) * primeMeanMellin (primeMellinLine t) := by
    rw [LSeries.term_of_ne_zero hn, primeVerticalWeight, Complex.cpow_neg,
      Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hnR.le hX.le, inv_div]
    push_cast
    ring
  simp_rw [hkernel, mul_assoc]
  rw [integral_const_mul]
  have hinv := primeMeanTest_mellin_inversion ((n : ℝ) / X) (div_pos hnR hX)
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ,
    (((n : ℝ) / X : ℝ) : ℂ) ^ (-primeMellinLine t) * primeMeanMellin (primeMellinLine t)) = _ at hinv
  rw [← hinv]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothDirichletIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped BigOperators

noncomputable def characterVerticalTerm (χ : PrimitiveComplexCharacter) (X : ℝ)
    (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (characterMangoldtCoefficient χ) (primeMellinLine t) n * primeVerticalWeight X t

theorem characterVerticalTerm_norm (χ : PrimitiveComplexCharacter) (X : ℝ) (n : ℕ) (t : ℝ) :
    ‖characterVerticalTerm χ X n t‖ =
      ‖LSeries.term (characterMangoldtCoefficient χ) 2 n‖ * ‖primeVerticalWeight X t‖ := by
  rw [characterVerticalTerm, norm_mul, characterMangoldt_term_norm]

theorem characterVerticalTerm_integrable (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (n : ℕ) : Integrable (characterVerticalTerm χ X n) := by
  apply ((primeVerticalWeight_integrable X hX).norm.const_mul
    ‖LSeries.term (characterMangoldtCoefficient χ) 2 n‖).mono'
  · exact ((characterMangoldt_term_continuous χ n).mul
      (primeVerticalWeight_continuous X hX)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => (characterVerticalTerm_norm χ X n t).le)

theorem characterVerticalTerm_summable_norm (χ : PrimitiveComplexCharacter)
    (X : ℝ) :
    Summable (fun n => ∫ t : ℝ, ‖characterVerticalTerm χ X n t‖) := by
  have hs := (characterMangoldtCoefficient_summable χ).norm.mul_right
    (∫ t : ℝ, ‖primeVerticalWeight X t‖)
  apply hs.congr
  intro n
  simp only [characterVerticalTerm_norm, integral_const_mul]

theorem smoothMangoldtMean_eq_vertical_LSeries (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) :
    smoothMangoldtMean χ.modulus χ.character X =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        LSeries (characterMangoldtCoefficient χ) (primeMellinLine t) * primeVerticalWeight X t := by
  calc
    _ = ∑' n : ℕ, characterMangoldtCoefficient χ n * (primeMeanTest (n / X) : ℂ) := by
      apply tsum_congr
      intro n
      simp only [characterMangoldtCoefficient]
      ring
    _ = ∑' n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, characterVerticalTerm χ X n t :=
      tsum_congr (fun n => (characterMangoldt_term_inversion χ X hX n).symm)
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∑' n : ℕ, ∫ t : ℝ, characterVerticalTerm χ X n t := tsum_mul_left
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, ∑' n : ℕ, characterVerticalTerm χ X n t := by
      rw [integral_tsum_of_summable_integral_norm
        (characterVerticalTerm_integrable χ X hX) (characterVerticalTerm_summable_norm χ X)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      exact tsum_mul_right

theorem PrimitiveComplexCharacter.mangoldt_LSeries_eq (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 1 < s.re) :
    LSeries (characterMangoldtCoefficient χ) s = -deriv χ.L s / χ.L s := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  change LSeries (characterMangoldtCoefficient χ) s =
    -deriv (DirichletCharacter.LFunction χ.character) s / DirichletCharacter.LFunction χ.character s
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ.character hs,
    DirichletCharacter.LFunction_eq_LSeries χ.character hs]
  exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ.character hs

theorem smoothMangoldtMean_eq_vertical_logDerivative (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) :
    smoothMangoldtMean χ.modulus χ.character X =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        (-deriv χ.L (primeMellinLine t) / χ.L (primeMellinLine t)) *
          primeVerticalWeight X t := by
  rw [smoothMangoldtMean_eq_vertical_LSeries χ X hX]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [χ.mangoldt_LSeries_eq (primeMellinLine t) (by simp)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothContourResidue.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology

noncomputable def smoothContourWeight (X : ℝ) (s : ℂ) : ℂ :=
  (X : ℂ) ^ s * primeMeanMellin s

theorem smoothContourWeight_differentiable (X : ℝ) (hX : 0 < X) :
    Differentiable ℂ (smoothContourWeight X) :=
  (differentiable_id.const_cpow (.inl (by exact_mod_cast hX.ne'))).mul
    primeMeanMellin_differentiable

theorem smoothContourWeight_vertical (X t : ℝ) :
    smoothContourWeight X (primeMellinLine t) = primeVerticalWeight X t := rfl


theorem smoothContour_zero_residue (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (z : ℂ) :
    Tendsto (fun s => (s - z) *
      ((-deriv χ.L s / χ.L s) * smoothContourWeight X s)) (𝓝[≠] z)
      (𝓝 (-(analyticOrderNatAt χ.L z : ℂ) * smoothContourWeight X z)) := by
  have hW : Tendsto (smoothContourWeight X) (𝓝 z) (𝓝 (smoothContourWeight X z)) :=
    (smoothContourWeight_differentiable X hX).continuous.continuousAt.tendsto
  have h := (χ.logDeriv_residue_limit z).neg.mul (hW.mono_left nhdsWithin_le_nhds)
  convert h using 1
  funext s
  simp only [logDeriv_apply]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothContourRegularPart.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology

theorem smoothContour_regular_part (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (z : ℂ) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R z ∧
      (fun s => (-deriv χ.L s / χ.L s) * smoothContourWeight X s +
        (analyticOrderNatAt χ.L z : ℂ) * smoothContourWeight X z / (s - z)) =ᶠ[𝓝[≠] z] R := by
  obtain ⟨g, hg, hgne, hsplit⟩ := χ.logDeriv_local_split z
  let W := smoothContourWeight X
  have hW : AnalyticAt ℂ W z := (smoothContourWeight_differentiable X hX).analyticAt z
  have hds : AnalyticAt ℂ (dslope W z) z := by
    obtain ⟨p, hp⟩ := hW
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have hlog : AnalyticAt ℂ (logDeriv g) z := hg.deriv.div hg hgne
  let R : ℂ → ℂ := fun s => -(analyticOrderNatAt χ.L z : ℂ) * dslope W z s - logDeriv g s * W s
  refine ⟨R, (analyticAt_const.mul hds).sub (hlog.mul hW), ?_⟩
  filter_upwards [hsplit, self_mem_nhdsWithin] with s hs hsz
  have hneg : -deriv χ.L s / χ.L s = -logDeriv χ.L s := by
    rw [logDeriv_apply, neg_div]
  rw [hneg, hs]
  dsimp only [R]
  rw [dslope_of_ne W hsz]
  simp only [slope, smul_eq_mul]
  change -((analyticOrderNatAt χ.L z : ℂ) / (s - z) + logDeriv g s) * W s +
    (analyticOrderNatAt χ.L z : ℂ) * W z / (s - z) =
    -(analyticOrderNatAt χ.L z : ℂ) * ((s - z)⁻¹ * (W s - W z)) - logDeriv g s * W s
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothFiniteRegularization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Set
open scoped Topology BigOperators Classical


set_option maxHeartbeats 2000000 in
theorem smoothContour_finite_regularization (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (K : Set ℂ) (S : Finset ℂ)
    (hzeros : ∀ z ∈ K, χ.L z = 0 → z ∈ S) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F K ∧
      ∀ z ∉ S, F z = (-deriv χ.L z / χ.L z) * smoothContourWeight X z +
        ∑ w ∈ S, (analyticOrderNatAt χ.L w : ℂ) * smoothContourWeight X w / (z - w) := by
  choose R hR heR using fun z => smoothContour_regular_part χ X hX z
  let f : ℂ → ℂ := fun z => (-deriv χ.L z / χ.L z) * smoothContourWeight X z
  let C : ℂ → ℂ := fun w => (analyticOrderNatAt χ.L w : ℂ) * smoothContourWeight X w
  let F : ℂ → ℂ := fun z => if z ∈ S then
    R z z + ∑ w ∈ S.erase z, C w / (z - w)
    else f z + ∑ w ∈ S, C w / (z - w)
  refine ⟨F, ?_, fun z hz => by simp [F, hz, f, C]⟩
  intro z hzK
  by_cases hz : z ∈ S
  · have hsum : AnalyticAt ℂ (fun s => ∑ w ∈ S.erase z, C w / (s - w)) z := by
      apply (S.erase z).analyticAt_fun_sum
      intro w hw
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm)
    apply ((hR z).add hsum).congr
    have hav : ∀ᶠ s in 𝓝 z, s ∉ S.erase z :=
      (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have he : ∀ᶠ s in 𝓝 z, s ≠ z → f s + C z / (s - z) = R z s := by
      simpa only [mem_compl_iff, mem_singleton_iff, f, C] using
        (eventually_nhdsWithin_iff.mp (heR z))
    filter_upwards [hav, he] with s hs hreg
    by_cases hsz : s = z
    · subst s
      simp [F, hz]
    · have hsS : s ∉ S := fun hsS => hs (Finset.mem_erase.mpr ⟨hsz, hsS⟩)
      simp only [F, if_neg hsS]
      rw [← Finset.sum_erase_add _ _ hz]
      simp only [Pi.add_apply]
      rw [← hreg hsz]
      ring
  · have hnz : χ.L z ≠ 0 := fun he => hz (hzeros z hzK he)
    have hf : AnalyticAt ℂ f z :=
      (((χ.L_analytic z).deriv.neg.div (χ.L_analytic z) hnz).mul
        ((smoothContourWeight_differentiable X hX).analyticAt z))
    have hsum : AnalyticAt ℂ (fun s => ∑ w ∈ S, C w / (s - w)) z := by
      apply S.analyticAt_fun_sum
      intro w hw
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr (fun he => hz (he ▸ hw)))
    apply (hf.add hsum).congr
    have hav : ∀ᶠ s in 𝓝 z, s ∉ S := S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
    filter_upwards [hav] with s hs
    simp [F, hs]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothRectangleResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set
open scoped Interval BigOperators Classical


theorem smoothContour_rectangle_residues (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (a b c d : ℝ) (S : Finset ℂ)
    (hinside : ∀ z ∈ S, a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d)
    (hzeros : ∀ z ∈ uIcc a b ×ℂ uIcc c d, χ.L z = 0 → z ∈ S) :
    rectangleBoundaryIntegral
      (fun z => (-deriv χ.L z / χ.L z) * smoothContourWeight X z) a b c d =
      -(2 * (Real.pi : ℂ) * I) *
        ∑ z ∈ S, (analyticOrderNatAt χ.L z : ℂ) * smoothContourWeight X z := by
  let f : ℂ → ℂ := fun z => (-deriv χ.L z / χ.L z) * smoothContourWeight X z
  let C : ℂ → ℂ := fun z => (analyticOrderNatAt χ.L z : ℂ) * smoothContourWeight X z
  let g : ℂ → ℂ := fun s => ∑ z ∈ S, C z * (s - z)⁻¹
  obtain ⟨F, hF, heF⟩ := smoothContour_finite_regularization χ X hX
    (uIcc a b ×ℂ uIcc c d) S hzeros
  have hnot (w : ℂ) (hw : w ∈ contourRectangleBoundary a b c d) : w ∉ S := by
    intro hmem
    exact contourBoundary_ne_interior (hinside w hmem) hw rfl
  have hnonzero (w : ℂ) (hw : w ∈ contourRectangleBoundary a b c d) : χ.L w ≠ 0 := by
    intro hzero
    exact hnot w hw (hzeros w ⟨hw.1, hw.2.1⟩ hzero)
  have hf : RectangleIntegrable f a b c d := by
    apply rectangleIntegrable_of_continuousOn
    intro w hw
    exact (((χ.L_analytic w).deriv.neg.div (χ.L_analytic w) (hnonzero w hw)).mul
      ((smoothContourWeight_differentiable X hX).analyticAt w)).continuousAt.continuousWithinAt
  have hterm (z : ℂ) (hz : z ∈ S) :
      RectangleIntegrable (fun s => C z * (s - z)⁻¹) a b c d :=
    (rectangleIntegrable_sub_inv (hinside z hz)).const_mul (C z)
  have hg : RectangleIntegrable g a b c d := RectangleIntegrable.sum S hterm
  have hfg : rectangleBoundaryIntegral F a b c d =
      rectangleBoundaryIntegral (fun z => f z + g z) a b c d := by
    apply rectangleBoundaryIntegral_congr
    intro z hz
    simpa only [f, g, C, div_eq_mul_inv] using heF z (hnot z hz)
  have hgvalue : rectangleBoundaryIntegral g a b c d =
      (2 * (Real.pi : ℂ) * I) * ∑ z ∈ S, C z := by
    rw [show g = (fun s => ∑ z ∈ S, C z * (s - z)⁻¹) from rfl,
      rectangleBoundaryIntegral_sum S hterm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [rectangleBoundaryIntegral_const_mul,
      rectangleBoundaryIntegral_sub_inv z a b c d (hinside z hz).1
        (hinside z hz).2.1 (hinside z hz).2.2.1 (hinside z hz).2.2.2]
    ring
  have hzero := rectangleBoundaryIntegral_eq_zero hF
  rw [hfg, rectangleBoundaryIntegral_add hf hg, hgvalue] at hzero
  change rectangleBoundaryIntegral f a b c d = -(2 * (Real.pi : ℂ) * I) * ∑ z ∈ S, C z
  linear_combination hzero

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PublishedSmoothExplicitFormula.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def smoothZeroTerm (Z : ∀ χ, ComplexZeroEnumeration χ)
    (χ : PrimitiveComplexCharacter) (X : ℝ) (i : ℕ) : ℂ :=
  Complex.exp (((Z χ).zeros i) * (Real.log X : ℂ)) * primeMeanMellin ((Z χ).zeros i)

noncomputable def smoothTrivialZeroTerm (χ : PrimitiveComplexCharacter) : ℂ :=
  if χ.character (-1) = 1 then primeMeanMellin 0 else 0

structure PublishedSmoothExplicitFormula (Z : ∀ χ, ComplexZeroEnumeration χ) where
  errorConstant : ℝ
  errorConstant_pos : 0 < errorConstant
  mellinConstant : ℝ
  mellinConstant_pos : 0 < mellinConstant
  zeroCountConstant : ℝ
  zeroCountConstant_pos : 0 < zeroCountConstant
  mellin_decay : ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 2 →
    ‖primeMeanMellin s‖ ≤ mellinConstant * Real.exp (-8 * Real.log (1 + |s.im|))
  zero_count : ∀ Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 0 ≤ T →
    ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ((Z χ).count 0 T : ℝ)) ≤
        zeroCountConstant * (Q : ℝ) ^ 2 * (T + 1) * Real.log ((Q : ℝ) * (T + 2))
  absolute_summability : ∀ χ : PrimitiveComplexCharacter, ∀ X : ℝ, 2 ≤ X →
    Summable (fun i => ‖smoothZeroTerm Z χ X i‖)
  explicit_formula : ∀ χ : PrimitiveComplexCharacter, ∀ X : ℝ, 2 ≤ X →
    ‖smoothMangoldtMean χ.modulus χ.character X +
      (∑' i, smoothZeroTerm Z χ X i) + smoothTrivialZeroTerm χ‖ ≤
        errorConstant / Real.sqrt X * Real.log (2 * (χ.modulus : ℝ))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothExplicitFormulaCore.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Finset
open scoped Classical BigOperators

structure SmoothExplicitFormulaCore (Z : ∀ χ, ComplexZeroEnumeration χ) where
  errorConstant : ℝ
  errorConstant_pos : 0 < errorConstant
  zeroCountConstant : ℝ
  zeroCountConstant_pos : 0 < zeroCountConstant
  zero_count : ∀ Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 0 ≤ T →
    ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ((Z χ).count 0 T : ℝ)) ≤
        zeroCountConstant * (Q : ℝ) ^ 2 * (T + 1) * Real.log ((Q : ℝ) * (T + 2))
  explicit_formula : ∀ χ : PrimitiveComplexCharacter, ∀ X : ℝ, 2 ≤ X →
    ‖smoothMangoldtMean χ.modulus χ.character X +
      (∑' i, smoothZeroTerm Z χ X i) + smoothTrivialZeroTerm χ‖ ≤
        errorConstant / Real.sqrt X * Real.log (2 * (χ.modulus : ℝ))

theorem SmoothExplicitFormulaCore.finite_height_count {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : SmoothExplicitFormulaCore Z) (χ : PrimitiveComplexCharacter) (S : Finset ℕ)
    (T : ℝ) (hT : 0 ≤ T) :
    (((S.filter fun i => |((Z χ).zeros i).im| ≤ T).card : ℝ)) ≤
      (P.zeroCountConstant * (χ.modulus : ℝ) ^ 2) * (T + 1) *
        Real.log ((χ.modulus : ℝ) * (T + 2)) := by
  have hsub : (S.filter fun i => |((Z χ).zeros i).im| ≤ T) ⊆ (Z χ).heightIndices T := by
    intro i hi
    exact ((Z χ).mem_heightIndices T i).mpr (mem_filter.mp hi).2
  have hcard : ((Z χ).heightIndices T).card = (Z χ).count 0 T := by
    unfold ComplexZeroEnumeration.count
    rw [filter_eq_self.mpr (fun i _ => ((Z χ).in_strip i).1.le)]
  have h := P.zero_count χ.modulus (Nat.succ_le_iff.mpr χ.positive) T hT {χ} (by simp)
  simp only [sum_singleton] at h
  calc
    _ ≤ (((Z χ).heightIndices T).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = ((Z χ).count 0 T : ℝ) := by rw [hcard]
    _ ≤ _ := h

theorem smoothZeroTerm_bound_of_mellin {Z : ∀ χ, ComplexZeroEnumeration χ}
    (C : ℝ)
    (hM : ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖primeMeanMellin s‖ ≤ C * Real.exp (-8 * Real.log (1 + |s.im|)))
    (χ : PrimitiveComplexCharacter) (X : ℝ) (hX : 1 ≤ X) (i : ℕ) :
    ‖smoothZeroTerm Z χ X i‖ ≤
      (X * C) * Real.exp (-8 * Real.log (1 + |((Z χ).zeros i).im|)) := by
  have hs := (Z χ).in_strip i
  have hm := hM ((Z χ).zeros i) (by linarith) (by linarith)
  have hX0 : 0 < X := by linarith
  have he : Real.exp (((Z χ).zeros i).re * Real.log X) ≤ X := by
    calc
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2.le (Real.log_nonneg hX))
      _ = X := Real.exp_log hX0
  rw [smoothZeroTerm, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ X * (C * Real.exp (-8 * Real.log (1 + |((Z χ).zeros i).im|))) :=
      mul_le_mul he hm (norm_nonneg _) hX0.le
    _ = _ := by ring

theorem SmoothExplicitFormulaCore.absolute_summability {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : SmoothExplicitFormulaCore Z) (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 2 ≤ X) : Summable (fun i => ‖smoothZeroTerm Z χ X i‖) := by
  obtain ⟨C, hC, hM⟩ := primeMeanMellin_decay
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  apply summable_of_sum_le (fun i => norm_nonneg _)
    (c := (X * C) * (2 * (2 * (P.zeroCountConstant * (χ.modulus : ℝ) ^ 2) *
      (Real.log χ.modulus + 3)) ^ 2))
  intro S
  have hh := finite_high_zero_tail_bound S (fun i => |((Z χ).zeros i).im|)
    (χ.modulus : ℝ) (P.zeroCountConstant * (χ.modulus : ℝ) ^ 2) 0 hq
    (mul_nonneg P.zeroCountConstant_pos.le (sq_nonneg _)) le_rfl
    (fun _ _ => abs_nonneg _) (P.finite_height_count χ S)
  simp only [add_zero, Real.log_one, mul_zero, Real.exp_zero, mul_one] at hh
  calc
    _ ≤ ∑ i ∈ S, (X * C) * Real.exp (-8 * Real.log (1 + |((Z χ).zeros i).im|)) :=
      sum_le_sum (fun i _ => smoothZeroTerm_bound_of_mellin C hM χ X (by linarith) i)
    _ = (X * C) * ∑ i ∈ S, Real.exp (-8 * Real.log (1 + |((Z χ).zeros i).im|)) :=
      (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

noncomputable def SmoothExplicitFormulaCore.toPublished {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : SmoothExplicitFormulaCore Z) : PublishedSmoothExplicitFormula Z where
  errorConstant := P.errorConstant
  errorConstant_pos := P.errorConstant_pos
  mellinConstant := Classical.choose primeMeanMellin_decay
  mellinConstant_pos := (Classical.choose_spec primeMeanMellin_decay).1
  mellin_decay := (Classical.choose_spec primeMeanMellin_decay).2
  zeroCountConstant := P.zeroCountConstant
  zeroCountConstant_pos := P.zeroCountConstant_pos
  zero_count := P.zero_count
  absolute_summability := P.absolute_summability
  explicit_formula := P.explicit_formula

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothZeroCountFamily.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Finset
open scoped Classical BigOperators

theorem family_zero_count_of_individual {Z : ∀ χ, ComplexZeroEnumeration χ}
    (C : ℝ) (hC : 0 ≤ C)
    (hcount : ∀ χ : PrimitiveComplexCharacter, ∀ T : ℝ, 0 ≤ T →
      ((Z χ).count 0 T : ℝ) ≤ C * (T + 1) * Real.log ((χ.modulus : ℝ) * (T + 2)))
    (Q : ℕ) (hQ : 1 ≤ Q) (T : ℝ) (hT : 0 ≤ T)
    (F : Finset PrimitiveComplexCharacter) (hF : ∀ χ ∈ F, χ.modulus ≤ Q) :
    (∑ χ ∈ F, ((Z χ).count 0 T : ℝ)) ≤
      C * (Q : ℝ) ^ 2 * (T + 1) * Real.log ((Q : ℝ) * (T + 2)) := by
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hlog : 0 ≤ Real.log ((Q : ℝ) * (T + 2)) :=
    Real.log_nonneg (by nlinarith)
  have hB : 0 ≤ C * (T + 1) * Real.log ((Q : ℝ) * (T + 2)) := by positivity
  calc
    _ ≤ ∑ χ ∈ F, C * (T + 1) * Real.log ((Q : ℝ) * (T + 2)) := by
      apply sum_le_sum
      intro χ hχ
      apply (hcount χ T hT).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.log_le_log (mul_pos (by exact_mod_cast χ.positive) (by linarith))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF χ hχ) (by linarith)
    _ = (F.card : ℝ) * (C * (T + 1) * Real.log ((Q : ℝ) * (T + 2))) := by simp
    _ ≤ (Q : ℝ) ^ 2 * (C * (T + 1) * Real.log ((Q : ℝ) * (T + 2))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast primitive_character_family_card F Q hF) hB
    _ = _ := by ring


noncomputable def smoothExplicitFormula_of_individual {Z : ∀ χ, ComplexZeroEnumeration χ}
    (E C : ℝ) (hE : 0 < E) (hC : 0 < C)
    (hcount : ∀ χ : PrimitiveComplexCharacter, ∀ T : ℝ, 0 ≤ T →
      ((Z χ).count 0 T : ℝ) ≤ C * (T + 1) * Real.log ((χ.modulus : ℝ) * (T + 2)))
    (hformula : ∀ χ : PrimitiveComplexCharacter, ∀ X : ℝ, 2 ≤ X →
      ‖smoothMangoldtMean χ.modulus χ.character X +
        (∑' i, smoothZeroTerm Z χ X i) + smoothTrivialZeroTerm χ‖ ≤
          E / Real.sqrt X * Real.log (2 * (χ.modulus : ℝ))) :
    PublishedSmoothExplicitFormula Z :=
  SmoothExplicitFormulaCore.toPublished {
    errorConstant := E
    errorConstant_pos := hE
    zeroCountConstant := C
    zeroCountConstant_pos := hC
    zero_count := family_zero_count_of_individual C hC.le hcount
    explicit_formula := hformula
  }

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PositiveResidueProgression.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem exists_positive_residue_representative {q : ℕ} [NeZero q] (r : ZMod q) :
    ∃ a : ℕ, 0 < a ∧ a ≤ q ∧ (a : ZMod q) = r := by
  by_cases hr : r.val = 0
  · refine ⟨q, NeZero.pos q, le_rfl, ?_⟩
    have hz : r = 0 := by simpa only [hr, Nat.cast_zero] using r.natCast_zmod_val.symm
    simp [hz]
  · exact ⟨r.val, Nat.pos_of_ne_zero hr, r.val_lt.le, r.natCast_zmod_val⟩

theorem positive_residue_progression (q a W : ℕ) (hq : 0 < q)
    (ha : 0 < a) (haq : a ≤ q) :
    ((Finset.Ioc 0 W).filter (fun w => w ≡ a [MOD q])) =
      (Finset.range ((W + q - a) / q)).image (fun j => a + q * j) := by
  classical
  have haqW : a ≤ W + q := by omega
  have hsub : W + q - a + a = W + q := Nat.sub_add_cancel haqW
  ext w
  constructor
  · intro hw
    obtain ⟨hw, hmod⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw0, hwW⟩ := Finset.mem_Ioc.mp hw
    have haw : a ≤ w := by
      rcases lt_or_eq_of_le haq with haq' | heq
      · have hm : w % q = a := (show w % q = a % q from hmod).trans (Nat.mod_eq_of_lt haq')
        rw [← hm]
        exact Nat.mod_le w q
      · have hqw : q ∣ w := by
          apply Nat.dvd_of_mod_eq_zero
          simpa only [heq, Nat.mod_self] using (show w % q = a % q from hmod)
        exact heq ▸ Nat.le_of_dvd hw0 hqw
    obtain ⟨j, hj⟩ := hmod.symm.dvd'
    have hval : a + q * j = w := by omega
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, hval⟩
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hq).mpr
    nlinarith
  · intro hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    have hh := (Nat.le_div_iff_mul_le hq).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, ?_⟩
    · nlinarith
    · simp [Nat.ModEq]

theorem sum_positive_residue_progression (q a W : ℕ) (hq : 0 < q)
    (ha : 0 < a) (haq : a ≤ q) (f : ℕ → ℂ) :
    (∑ w ∈ (Finset.Ioc 0 W).filter (fun w => w ≡ a [MOD q]), f w) =
      ∑ j ∈ Finset.range ((W + q - a) / q), f (a + q * j) := by
  classical
  rw [positive_residue_progression q a W hq ha haq, Finset.sum_image]
  intro j _ k _ he
  exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)

theorem sum_positive_zmod_progression {q : ℕ} [NeZero q] (a W : ℕ)
    (ha : 0 < a) (haq : a ≤ q) (f : ℕ → ℂ) :
    (∑ w ∈ (Finset.Ioc 0 W).filter (fun w : ℕ => (w : ZMod q) = a), f w) =
      ∑ j ∈ Finset.range ((W + q - a) / q), f (a + q * j) := by
  simp_rw [ZMod.natCast_eq_natCast_iff]
  exact sum_positive_residue_progression q a W (NeZero.pos q) ha haq f


theorem positive_progression_length_bounds (q a : ℕ) (B Y : ℝ)
    (hq : 0 < q) (ha : 0 < a) (haq : a ≤ q) (hB : 3 ≤ B) (hY : 1 ≤ Y) :
    let W := ⌊B * q * Y⌋₊
    let N := (W + q - a) / q
    Y ≤ (N : ℝ) ∧ (N : ℝ) ≤ (B + 1) * Y := by
  dsimp only
  let W := ⌊B * q * Y⌋₊
  let N := (W + q - a) / q
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have haqR : (a : ℝ) ≤ q := by exact_mod_cast haq
  have hfloor : (W : ℝ) ≤ B * q * Y := Nat.floor_le (by positivity)
  have hfloor' : B * q * Y < (W : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsub : W + q - a + a = W + q := Nat.sub_add_cancel (by omega)
  have hdiv : N * q ≤ W + q - a := Nat.div_mul_le_self _ _
  have hdiv' : W + q - a < (N + 1) * q := by
    exact (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self N)
  have hsubR : ((W + q - a : ℕ) : ℝ) + a = (W : ℝ) + q := by exact_mod_cast hsub
  have hdivR : (N : ℝ) * q ≤ ((W + q - a : ℕ) : ℝ) := by exact_mod_cast hdiv
  have hdivR' : ((W + q - a : ℕ) : ℝ) < ((N : ℝ) + 1) * q := by exact_mod_cast hdiv'
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · have hBY : 3 * Y ≤ B * Y := mul_le_mul_of_nonneg_right hB (by linarith)
    have hYq : 1 ≤ Y * q := by nlinarith
    have hBYq : 3 * Y * q ≤ B * q * Y := by nlinarith [mul_le_mul_of_nonneg_right hBY hqpos.le]
    nlinarith
  · have hYq : (q : ℝ) ≤ Y * q := le_mul_of_one_le_left hqpos.le hY
    nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothLocalContour.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Metric Set MeasureTheory
open scoped Topology

theorem PrimitiveComplexCharacter.exists_zero_free_punctured_ball
    (χ : PrimitiveComplexCharacter) (z : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ closedBall z r, w ≠ z → χ.L w ≠ 0 := by
  obtain ⟨g, hg, hgne, he⟩ := (χ.L_analytic z).analyticOrderAt_ne_top.mp (χ.L_order_ne_top z)
  have hgood : ∀ᶠ w in 𝓝 z, w ≠ z → χ.L w ≠ 0 := by
    filter_upwards [he, hg.continuousAt.eventually_ne hgne] with w hw hgw hwz
    rw [hw, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hwz)) hgw
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨r / 2, by positivity, ?_⟩
  intro w hw hwz
  apply hball (lt_of_le_of_lt (mem_closedBall.mp hw) (by linarith)) hwz

theorem smoothContour_small_circle (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (z : ℂ) :
    ∃ r : ℝ, 0 < r ∧
      (∮ s in C(z, r), (-deriv χ.L s / χ.L s) * smoothContourWeight X s) =
        (2 * (Real.pi : ℂ) * Complex.I) *
          (-(analyticOrderNatAt χ.L z : ℂ) * smoothContourWeight X z) := by
  obtain ⟨r, hr, hno⟩ := χ.exists_zero_free_punctured_ball z
  let F : ℂ → ℂ := fun s => (s - z) * ((-deriv χ.L s / χ.L s) * smoothContourWeight X s)
  have hF (w : ℂ) (hw : w ∈ closedBall z r) (hwz : w ≠ z) : AnalyticAt ℂ F w := by
    have hL := χ.L_analytic w
    have hW := (smoothContourWeight_differentiable X hX).analyticAt w
    exact (analyticAt_id.sub analyticAt_const).mul ((hL.deriv.neg.div hL (hno w hw hwz)).mul hW)
  have hc : ContinuousOn F (closedBall z r \ {z}) := fun w hw =>
    (hF w hw.1 hw.2).continuousAt.continuousWithinAt
  have hd : ∀ w ∈ (ball z r \ {z}) \ (∅ : Set ℂ), DifferentiableAt ℂ F w := by
    intro w hw
    exact (hF w (ball_subset_closedBall hw.1.1) hw.1.2).differentiableAt
  have hi := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable_of_tendsto
    hr Set.countable_empty hc hd (smoothContour_zero_residue χ X hX z)
  refine ⟨r, hr, ?_⟩
  calc
    _ = ∮ s in C(z, r), (s - z)⁻¹ • F s := by
      apply circleIntegral.integral_congr hr.le
      intro s hs
      have hsz : s - z ≠ 0 := sub_ne_zero.mpr (by
        intro he
        subst s
        have hh : (0 : ℝ) = r := by simpa using hs
        linarith)
      simp [F, smul_eq_mul, ← mul_assoc, hsz]
    _ = _ := by simpa only [smul_eq_mul] using hi

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothOriginResidue.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology Classical

theorem smoothContour_origin_residue_value (χ : PrimitiveComplexCharacter)
    (X : ℝ) :
    -(analyticOrderNatAt χ.L 0 : ℂ) * smoothContourWeight X 0 = -smoothTrivialZeroTerm χ := by
  rw [χ.L_multiplicity_at_zero]
  by_cases hχ : χ.character (-1) = 1
  · simp [hχ, smoothContourWeight, smoothTrivialZeroTerm]
  · simp [hχ, smoothTrivialZeroTerm]

theorem smoothContour_origin_residue (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) :
    Tendsto (fun s => s * ((-deriv χ.L s / χ.L s) * smoothContourWeight X s)) (𝓝[≠] 0)
      (𝓝 (-smoothTrivialZeroTerm χ)) := by
  simpa only [sub_zero, smoothContour_origin_residue_value] using
    smoothContour_zero_residue χ X hX 0

theorem smoothContour_origin_circle (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) :
    ∃ r : ℝ, 0 < r ∧
      (∮ s in C(0, r), (-deriv χ.L s / χ.L s) * smoothContourWeight X s) =
        -(2 * (Real.pi : ℂ) * Complex.I) * smoothTrivialZeroTerm χ := by
  obtain ⟨r, hr, hc⟩ := smoothContour_small_circle χ X hX 0
  refine ⟨r, hr, ?_⟩
  rw [smoothContour_origin_residue_value] at hc
  simpa only [mul_neg, neg_mul] using hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothTruncatedContour.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set
open scoped BigOperators Classical Interval

noncomputable def criticalZerosUpTo (χ : PrimitiveComplexCharacter) (T : ℝ) : Finset ℂ :=
  (χ.strip_zeros_finite T).toFinset

@[simp] theorem mem_criticalZerosUpTo {χ : PrimitiveComplexCharacter} {T : ℝ} {z : ℂ} :
    z ∈ criticalZerosUpTo χ T ↔ z ∈ complexCharacterZeros χ ∧ |z.im| ≤ T := by
  exact Set.Finite.mem_toFinset _

theorem smoothContour_truncated (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (T : ℝ) (hT : 0 < T)
    (hheight : ∀ z ∈ complexCharacterZeros χ, |z.im| ≠ T) :
    rectangleBoundaryIntegral
      (fun z => (-deriv χ.L z / χ.L z) * smoothContourWeight X z)
      (-(1 / 2)) 2 (-T) T =
      -(2 * (Real.pi : ℂ) * I) *
        ((∑ z ∈ criticalZerosUpTo χ T,
          (analyticOrderNatAt χ.L z : ℂ) * smoothContourWeight X z) + smoothTrivialZeroTerm χ) := by
  let S := insert (0 : ℂ) (criticalZerosUpTo χ T)
  have hinside : ∀ z ∈ S, -(1 / 2 : ℝ) < z.re ∧ z.re < 2 ∧ -T < z.im ∧ z.im < T := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · change -(1 / 2 : ℝ) < 0 ∧ (0 : ℝ) < 2 ∧ -T < 0 ∧ 0 < T
      exact ⟨by norm_num, by norm_num, by linarith, hT⟩
    · obtain ⟨hz, hi⟩ := mem_criticalZerosUpTo.mp hz
      have hi' := lt_of_le_of_ne hi (hheight z hz)
      have hab := abs_lt.mp hi'
      exact ⟨by linarith [hz.1], by linarith [hz.2.1], hab.1, hab.2⟩
  have hzeros : ∀ z ∈ uIcc (-(1 / 2 : ℝ)) 2 ×ℂ uIcc (-T) T, χ.L z = 0 → z ∈ S := by
    intro z hz hzero
    have hr : -(1 / 2 : ℝ) ≤ z.re := (show z.re ∈ Icc (-(1 / 2 : ℝ)) 2 by
      simpa only [uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2), mem_preimage] using hz.1).1
    rcases χ.contour_zero_location z hr hzero with rfl | hcrit
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply mem_criticalZerosUpTo.mpr
      refine ⟨hcrit, abs_le.mpr ?_⟩
      simpa only [uIcc_of_le (by linarith : -T ≤ T), mem_preimage, mem_Icc] using hz.2
  have hzero : (0 : ℂ) ∉ criticalZerosUpTo χ T := by
    simp [complexCharacterZeros]
  have hmain := smoothContour_rectangle_residues χ X hX (-(1 / 2)) 2 (-T) T S hinside hzeros
  have horigin : (analyticOrderNatAt χ.L 0 : ℂ) * smoothContourWeight X 0 = smoothTrivialZeroTerm χ := by
    have hh := smoothContour_origin_residue_value χ X
    linear_combination -hh
  simpa only [S, Finset.sum_insert hzero, horigin, add_comm] using hmain

end Ostmann

end OAI

end
