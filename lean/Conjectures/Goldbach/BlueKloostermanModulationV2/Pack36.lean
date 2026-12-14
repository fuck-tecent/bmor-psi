import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Topology.Piecewise
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack28

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 36 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/HolomorphicPoincare/Pairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate MatrixGroups

lemma seed_eq_qParam_pow (n : ℕ) (z : UpperHalfPlane) :
    seed n z = Function.Periodic.qParam 1 (z : ℂ) ^ n := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  simp only [seed, Complex.ofReal_one, div_one, mul_assoc]

lemma conj_seed_eq_exp_div (n : ℕ) (z : UpperHalfPlane) :
    conj (seed n z) = (Real.exp (-(4 * Real.pi * n * z.im)) : ℂ) / seed n z := by
  have hsq : Real.exp (-2 * Real.pi * n * z.im) ^ 2 =
      Real.exp (-(4 * Real.pi * n * z.im)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have he : conj (seed n z) * seed n z = (Real.exp (-(4 * Real.pi * n * z.im)) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_seed, hsq]
  exact (eq_div_iff (Complex.exp_ne_zero _)).mpr he

lemma horizontal_seed_pairing {N k : ℕ} [NeZero N] (n : ℕ) (f : Forms N k) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, conj (seed n (ofComplex (⟨x, y⟩ : ℂ))) *
      f (ofComplex (⟨x, y⟩ : ℂ))) =
      (Real.exp (-(4 * Real.pi * n * y)) : ℂ) * qCoefficient f n := by
  have hpoint (x : ℝ) :
      (⟨(x : ℂ) + y * UpperHalfPlane.I, by simpa using hy⟩ : UpperHalfPlane) =
        ofComplex (⟨x, y⟩ : ℂ) := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp
  have him (x : ℝ) : (ofComplex (⟨x, y⟩ : ℂ)).im = y := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  have hc := qExpansion_coeff_eq_intervalIntegral zero_lt_one
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods N))
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) n hy
  have hcomplex (x : ℝ) : (x : ℂ) + y * UpperHalfPlane.I = (⟨x, y⟩ : ℂ) := by
    apply Complex.ext <;> simp
  simp only [Complex.ofReal_one, div_one, one_div_one, one_mul, hpoint, hcomplex] at hc
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Ico_eq_integral_Ioc] at hc
  have he (x : ℝ) :
      conj (seed n (ofComplex (⟨x, y⟩ : ℂ))) * f (ofComplex (⟨x, y⟩ : ℂ)) =
        (Real.exp (-(4 * Real.pi * n * y)) : ℂ) *
          (1 / Function.Periodic.qParam 1 (⟨x, y⟩ : ℂ) ^ n *
            f (ofComplex (⟨x, y⟩ : ℂ))) := by
    rw [conj_seed_eq_exp_div, him, seed_eq_qParam_pow,
      ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    simp only [UpperHalfPlane.coe_mk, div_eq_mul_inv, one_mul, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => he x), integral_const_mul]
  apply congrArg (fun z => (Real.exp (-(4 * Real.pi * n * y)) : ℂ) * z)
  have hpoint₂ (x : ℝ) : ofComplex (⟨x, y⟩ : ℂ) = (⟨⟨x, y⟩, hy⟩ : UpperHalfPlane) :=
    ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy
  simpa only [qCoefficient, hpoint₂] using hc.symm

lemma horizontal_petersson_seed_pairing {N w : ℕ} [NeZero N] (hw : 1 ≤ w) (n : ℕ)
    (f : Forms N (2 * w)) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, (1 / y ^ 2 : ℝ) •
      petersson (2 * w : ℕ) (seed n) f (ofComplex (⟨x, y⟩ : ℂ))) =
      ((y ^ (2 * w - 2) * Real.exp (-(4 * Real.pi * n * y)) : ℝ) : ℂ) *
        qCoefficient f n := by
  have him (x : ℝ) : (ofComplex (⟨x, y⟩ : ℂ)).im = y := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  have hpow : y ^ (2 * w) = y ^ (2 * w - 2) * y ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ 2 * w)]
  have he (x : ℝ) : (1 / y ^ 2 : ℝ) •
      petersson (2 * w : ℕ) (seed n) f (ofComplex (⟨x, y⟩ : ℂ)) =
        (y ^ (2 * w - 2) : ℂ) *
          (conj (seed n (ofComplex (⟨x, y⟩ : ℂ))) * f (ofComplex (⟨x, y⟩ : ℂ))) := by
    simp only [petersson, him, zpow_natCast, Complex.real_smul]
    push_cast
    have hec := congrArg Complex.ofReal hpow
    push_cast at hec
    rw [hec]
    field_simp [show (y : ℂ) ≠ 0 by exact_mod_cast hy.ne']
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => he x), integral_const_mul,
    horizontal_seed_pairing n f hy]
  push_cast
  ring

lemma scaled_powerExp_integral_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), y ^ m * Real.exp (-(a * y))) =
      (m.factorial : ℝ) / a ^ (m + 1) := by
  have he (y : ℝ) : y ^ m * Real.exp (-(a * y)) =
      (a ^ m)⁻¹ * powerExp m (a * y) := by
    simp only [powerExp, mul_pow]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ => he y), integral_const_mul,
    integral_comp_mul_left_Ioi (powerExp m) 0 ha, mul_zero, smul_eq_mul,
    powerExp_integral, pow_succ]
  ring

theorem peterssonVector_inner_eq_qCoefficient {N w n : ℕ} [NeZero N]
    (hw : 2 ≤ w) (hn : 0 < n) (f : Forms N (2 * w)) :
    inner ℂ (peterssonVector (cuspForm (N := N) hw hn)) (peterssonVector f) =
      (((2 * w - 2).factorial : ℝ) / (4 * Real.pi * n) ^ (2 * w - 1) : ℝ) *
        qCoefficient f n := by
  rw [peterssonVector_inner_unfold, integral_standardStrip_eq_iterated
    (integrableOn_petersson_seed_standardStrip hw hn f)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy =>
    horizontal_petersson_seed_pairing (by omega) n f hy), integral_mul_const,
    integral_complex_ofReal, scaled_powerExp_integral_Ioi (2 * w - 2) (by positivity : (0 : ℝ) < 4 * Real.pi * n)]
  have he : 2 * w - 2 + 1 = 2 * w - 1 := by omega
  rw [he]

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/FourierExpansion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare EisensteinSeries
open scoped MatrixGroups ModularForm ComplexConjugate

lemma norm_phase (m : ℤ) (x : ℝ) : ‖phase m x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma conj_phase (m : ℤ) (x : ℝ) : conj (phase m x) = phase (-m) x := by
  simp only [phase, ← Complex.exp_conj, map_mul, map_intCast,
    Complex.conj_ofReal, map_ofNat, Complex.conj_I, Int.cast_neg]
  congr 1
  ring

lemma conj_seed_horocycle (n : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    conj (seed n (horocyclePoint x y hy)) =
      (Real.exp (-2 * Real.pi * n * y) : ℂ) * phase (-(n : ℤ)) x := by
  rw [seed_eq_maass]
  change conj ((Real.exp (-2 * Real.pi * n * y) : ℂ) * phase (n : ℤ) x) = _
  rw [map_mul, Complex.conj_ofReal, conj_phase]

lemma summable_integral_norm_fourierTerm {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun q : CuspCoset N => ∫ x in Ioc (0 : ℝ) 1,
      ‖term w n q (horocyclePoint x y hy) * phase (-m) x‖) := by
  let bound : CuspCoset N → ℝ := fun q =>
    r ⟨⟨1, y⟩, hy⟩ ^ (-(2 * w : ℕ) : ℝ) * ‖rowVector q‖ ^ (-(2 * w : ℕ) : ℝ)
  have hk : (2 : ℝ) < (2 * w : ℕ) := by exact_mod_cast (by omega : 2 < 2 * w)
  have hs : Summable bound :=
    ((summable_one_div_norm_rpow hk).comp_injective (rowVector_injective (N := N))).mul_left _
  apply hs.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro q
  have hc : Continuous (fun x => term w n q (horocyclePoint x y hy) * phase (-m) x) :=
    ((term_mdifferentiable w n q).continuous.comp (horocyclePoint_continuous hy)).mul
      (phase_continuous _)
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) 1, bound q := by
      apply setIntegral_mono_on (hc.norm.integrableOn_Ioc) (integrable_const _) measurableSet_Ioc
      intro x hx
      rw [norm_mul, norm_phase, mul_one]
      apply norm_term_le_verticalStrip
      simpa only [mem_verticalStrip_iff, horocyclePoint_re, horocyclePoint_im] using
        (show |x| ≤ 1 ∧ y ≤ y from ⟨abs_le.mpr ⟨by linarith [hx.1], hx.2⟩, le_refl y⟩)
    _ = _ := by simp

lemma fourierCoefficient_series {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N w n) m hy =
      ∑' q : CuspCoset N, fourierCoefficient (term w n q) m hy := by
  have hint (q : CuspCoset N) :
      IntegrableOn (fun x => term w n q (horocyclePoint x y hy) * phase (-m) x)
        (Ioc (0 : ℝ) 1) :=
    (((term_mdifferentiable w n q).continuous.comp (horocyclePoint_continuous hy)).mul
      (phase_continuous _)).integrableOn_Ioc
  simp only [fourierCoefficient,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1,
        ∑' q : CuspCoset N, term w n q (horocyclePoint x y hy) * phase (-m) x := by
      congr 1
      funext x
      exact (tsum_mul_right : (∑' q : CuspCoset N,
        term w n q (horocyclePoint x y hy) * phase (-m) x) =
          (∑' q : CuspCoset N, term w n q (horocyclePoint x y hy)) * phase (-m) x).symm
    _ = _ := (integral_tsum_of_summable_integral_norm hint
      (summable_integral_norm_fourierTerm hw n m hy)).symm

lemma summable_fourierCoefficient_term {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun q : CuspCoset N => fourierCoefficient (term w n q) m hy) := by
  apply Summable.of_norm
  apply (summable_integral_norm_fourierTerm hw n m hy).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro q
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact norm_integral_le_integral_norm _

lemma fourierCoefficient_nAtive {N k : ℕ} [NeZero N] (f : HolomorphicSieve.Forms N k)
    (m : ℕ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient f m hy =
      (Real.exp (-2 * Real.pi * m * y) : ℂ) * HolomorphicSieve.qCoefficient f m := by
  have hp (x : ℝ) : ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy :=
    ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy
  have hh := horizontal_seed_pairing m f hy
  simp_rw [hp, conj_seed_horocycle] at hh
  rw [show (fun x => (Real.exp (-2 * Real.pi * m * y) : ℂ) * phase (-(m : ℤ)) x *
      f (horocyclePoint x y hy)) = fun x => (Real.exp (-2 * Real.pi * m * y) : ℂ) *
        (f (horocyclePoint x y hy) * phase (-(m : ℤ)) x) by funext x; ring,
    integral_const_mul] at hh
  apply mul_left_cancel₀ (show (Real.exp (-2 * Real.pi * m * y) : ℂ) ≠ 0 by
    exact_mod_cast (Real.exp_ne_zero _))
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Ico_eq_integral_Ioc, hh]
  have he : Real.exp (-(4 * Real.pi * m * y)) =
      Real.exp (-2 * Real.pi * m * y) * Real.exp (-2 * Real.pi * m * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, Complex.ofReal_mul, mul_assoc]

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/ReciprocalPower.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare
open scoped MatrixGroups ModularForm

lemma integrable_inv_add_sq {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => (x ^ 2 + y ^ 2)⁻¹) := by
  have hh := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hy.ne')).const_mul
    (y ^ 2)⁻¹
  convert hh using 1
  funext x
  field_simp
  ring

lemma norm_horocycle_sq (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖(horocyclePoint x y hy : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, horocyclePoint, pow_two]

theorem reciprocalPower_integrable {w : ℕ} (hw : 1 ≤ w) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => (horocyclePoint x y hy : ℂ) ^ (-((2 * w : ℕ) : ℤ))) := by
  have hbase := (integrable_inv_add_sq hy).const_mul ((y ^ 2) ^ (w - 1))⁻¹
  apply hbase.mono'
  · have hz (t : ℝ) : (horocyclePoint t y hy : ℂ) ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      change y = 0 at hh
      exact hy.ne' hh
    exact ((continuous_coe.comp (horocyclePoint_continuous hy)).zpow₀
      (-((2 * w : ℕ) : ℤ)) (fun t => Or.inl (hz t))).aestronglyMeasurable
  · filter_upwards [] with x
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, pow_mul, norm_horocycle_sq]
    have hQ : 0 < x ^ 2 + y ^ 2 := by positivity
    have hpow : (x ^ 2 + y ^ 2) ^ w =
        (x ^ 2 + y ^ 2) ^ (w - 1) * (x ^ 2 + y ^ 2) := by
      rw [← pow_succ, Nat.sub_add_cancel hw]
    have hlow : (y ^ 2) ^ (w - 1) * (x ^ 2 + y ^ 2) ≤ (x ^ 2 + y ^ 2) ^ w := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sq_nonneg y) (by nlinarith [sq_nonneg x]) _) hQ.le
    have hh := one_div_le_one_div_of_le (by positivity :
      0 < (y ^ 2) ^ (w - 1) * (x ^ 2 + y ^ 2)) hlow
    simpa only [one_div, mul_inv_rev, mul_comm] using hh

def geometricKernel (w n : ℕ) (m : ℤ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) : ℂ :=
  seed n (scaledInversion c hc • horocyclePoint t y hy) *
    ((c : ℂ) * (horocyclePoint t y hy : ℂ)) ^ (-((2 * w : ℕ) : ℤ)) * phase (-m) t

theorem geometricKernel_integrable {w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    Integrable (geometricKernel w n m c hc hy) := by
  have hh := (reciprocalPower_integrable hw hy).norm.const_mul
    ‖(c : ℂ) ^ (-((2 * w : ℕ) : ℤ))‖
  have hz (t : ℝ) : (horocyclePoint t y hy : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    change y = 0 at hh
    exact hy.ne' hh
  apply hh.mono'
  · unfold geometricKernel
    exact (((seed_mdifferentiable n).continuous.comp
      ((continuous_const_smul _).comp (horocyclePoint_continuous hy))).mul
        (((continuous_const : Continuous (fun _ : ℝ => (c : ℂ))).mul (continuous_coe.comp (horocyclePoint_continuous hy))).zpow₀ (-((2 * w : ℕ) : ℤ))
          (fun t => Or.inl (mul_ne_zero (by change (c : ℂ) ≠ 0; exact_mod_cast hc) (hz t))))).mul
            (phase_continuous _)|>.aestronglyMeasurable
  · filter_upwards [] with t
    simp only [geometricKernel, norm_mul, norm_phase, mul_one, mul_zpow, norm_mul]
    have hn := norm_seed_le_one n (scaledInversion c hc • horocyclePoint t y hy)
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hn

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GammaProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter UpperHalfPlane MaassPoincare
open scoped FourierTransform Topology

def gammaProfile (j : ℕ) (y : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (laplaceIntegrand j (2 * Real.pi * y : ℝ))

lemma gammaProfile_integrable (j : ℕ) {y : ℝ} (hy : 0 < y) :
    Integrable (gammaProfile j y) := by
  rw [gammaProfile, integrable_indicator_iff measurableSet_Ioi]
  exact laplaceIntegrand_integrable j (by simp only [Complex.ofReal_re]; positivity)

lemma gammaProfile_continuousAt (j : ℕ) (y : ℝ) {m : ℝ} (hm : 0 < m) :
    ContinuousAt (gammaProfile j y) m := by
  have hc : Continuous (laplaceIntegrand j (2 * Real.pi * y : ℝ)) := by
    unfold laplaceIntegrand
    fun_prop
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hm] with t ht
  exact Set.indicator_of_mem ht _

theorem gammaProfile_fourierInv (j : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    𝓕⁻ (gammaProfile j y) x =
      ((j.factorial : ℂ) / (-2 * Real.pi * Complex.I) ^ (j + 1)) *
        (horocyclePoint x y hy : ℂ) ^ (-((j + 1 : ℕ) : ℤ)) := by
  let s : ℂ := (2 * Real.pi : ℂ) * ((y : ℂ) - Complex.I * x)
  have hs : 0 < s.re := by
    dsimp only [s]
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [Real.pi_pos]
  rw [Real.fourierInv_eq']
  have he (t : ℝ) : Complex.exp ((2 * Real.pi * inner ℝ t x : ℝ) * Complex.I) •
      gammaProfile j y t = (Ioi (0 : ℝ)).indicator (laplaceIntegrand j s) t := by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [gammaProfile, Set.indicator_of_mem ht, smul_eq_mul, laplaceIntegrand]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      dsimp only [s]
      simp only [real_inner_comm, inner_self_eq_norm_sq_to_K]
      change (2 * Real.pi * (t * x) : ℝ) * Complex.I + -((2 * Real.pi * y : ℝ) : ℂ) * t = _
      push_cast
      ring
    · simp only [gammaProfile, Set.indicator_of_notMem ht, smul_zero]
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_indicator measurableSet_Ioi,
    integral_laplaceIntegrand j hs]
  have hS : s = (-2 * Real.pi * Complex.I) * (horocyclePoint x y hy : ℂ) := by
    dsimp only [s]
    apply Complex.ext <;> simp [horocyclePoint, Complex.mul_re, Complex.mul_im] <;> ring
  rw [hS, mul_pow, zpow_neg, zpow_natCast]
  ring

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/ReciprocalFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Filter UpperHalfPlane MaassPoincare
open scoped FourierTransform Topology

lemma reciprocalPower_nat_integrable {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ))) := by
  have hbase := (reciprocalPower_integrable (w := 1) (by decide) hy).norm.const_mul
    (y ^ (k - 2))⁻¹
  apply hbase.mono'
  · have hz (x : ℝ) : (horocyclePoint x y hy : ℂ) ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      change y = 0 at hh
      exact hy.ne' hh
    exact ((continuous_coe.comp (horocyclePoint_continuous hy)).zpow₀
      (-(k : ℤ)) (fun x => Or.inl (hz x))).aestronglyMeasurable
  · filter_upwards [] with x
    simp only [zpow_neg, zpow_natCast, norm_inv, norm_pow]
    have hn := Complex.im_le_norm (horocyclePoint x y hy : ℂ)
    change y ≤ ‖(horocyclePoint x y hy : ℂ)‖ at hn
    have hpos : 0 < ‖(horocyclePoint x y hy : ℂ)‖ := hy.trans_le hn
    have hpow : ‖(horocyclePoint x y hy : ℂ)‖ ^ k =
        ‖(horocyclePoint x y hy : ℂ)‖ ^ (k - 2) * ‖(horocyclePoint x y hy : ℂ)‖ ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hlow : y ^ (k - 2) * ‖(horocyclePoint x y hy : ℂ)‖ ^ 2 ≤
        ‖(horocyclePoint x y hy : ℂ)‖ ^ k := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hn _) (sq_nonneg _)
    have hh := one_div_le_one_div_of_le (by positivity :
      0 < y ^ (k - 2) * ‖(horocyclePoint x y hy : ℂ)‖ ^ 2) hlow
    simpa only [one_div, mul_inv_rev, mul_comm, Nat.one_mul] using hh

lemma gammaProfile_fourier_integrable {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : 0 < y) :
    Integrable (𝓕 (gammaProfile j y)) := by
  have hi : Integrable (𝓕⁻ (gammaProfile j y)) := by
    change Integrable (fun x : ℝ => 𝓕⁻ (gammaProfile j y) x)
    simp_rw [gammaProfile_fourierInv j hy]
    exact (reciprocalPower_nat_integrable (by omega : 2 ≤ j + 1) hy).const_mul _
  have hh := hi.comp_neg
  simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hh

theorem integral_reciprocalPower_fourier {k : ℕ} (hk : 2 ≤ k) {y m : ℝ}
    (hy : 0 < y) (hm : 0 < m) :
    (∫ x : ℝ, Complex.exp ((-2 * Real.pi * x * m : ℝ) * Complex.I) *
      (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ))) =
      ((-2 * Real.pi * Complex.I) ^ k / ((k - 1).factorial : ℂ)) *
        (m : ℂ) ^ (k - 1) * Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * m) := by
  let b : ℂ := -2 * Real.pi * Complex.I
  let C : ℂ := ((k - 1).factorial : ℂ) / b ^ k
  have hk₁ : k - 1 + 1 = k := by omega
  have hInv : 𝓕⁻ (gammaProfile (k - 1) y) = fun x : ℝ =>
      C * (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ)) := by
    funext x
    simpa only [hk₁, b, C] using gammaProfile_fourierInv (k - 1) hy x
  have hh := (gammaProfile_integrable (k - 1) hy).fourier_fourierInv_eq
    (gammaProfile_fourier_integrable (by omega : 1 ≤ k - 1) hy)
    (gammaProfile_continuousAt (k - 1) y hm)
  rw [hInv, Real.fourier_real_eq_integral_exp_smul] at hh
  simp only [smul_eq_mul] at hh
  have he : (fun x : ℝ => Complex.exp ((-2 * Real.pi * x * m : ℝ) * Complex.I) *
      (C * (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ)))) = fun x : ℝ =>
        C * (Complex.exp ((-2 * Real.pi * x * m : ℝ) * Complex.I) *
          (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ))) := by funext x; ring
  rw [he, integral_const_mul, gammaProfile, Set.indicator_of_mem (show m ∈ Set.Ioi (0 : ℝ) from hm), laplaceIntegrand] at hh
  have hb : b ≠ 0 := by
    dsimp only [b]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hf : ((k - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - 1)
  have hcancel : (b ^ k / ((k - 1).factorial : ℂ)) * C = 1 := by
    dsimp only [C]
    field_simp
  calc
    _ = (b ^ k / ((k - 1).factorial : ℂ)) * (C *
        (∫ x : ℝ, Complex.exp ((-2 * Real.pi * x * m : ℝ) * Complex.I) *
          (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ)))) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ = _ := by rw [hh]; simp only [b, mul_assoc]

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/ExponentialKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter UpperHalfPlane MaassPoincare
open scoped Topology

def reciprocalExponentialTerm (k : ℕ) (a : ℂ) {y : ℝ} (hy : 0 < y) (m : ℝ)
    (j : ℕ) (t : ℝ) : ℂ :=
  (a ^ j / (j.factorial : ℂ)) * (horocyclePoint t y hy : ℂ) ^ (-((k + j : ℕ) : ℤ)) *
    Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)

lemma reciprocalExponentialTerm_continuous (k : ℕ) (a : ℂ) {y : ℝ} (hy : 0 < y)
    (m : ℝ) (j : ℕ) : Continuous (reciprocalExponentialTerm k a hy m j) := by
  have hz (t : ℝ) : (horocyclePoint t y hy : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    change y = 0 at hh
    exact hy.ne' hh
  apply Continuous.mul
  · exact continuous_const.mul
      ((continuous_coe.comp (horocyclePoint_continuous hy)).zpow₀ _ (fun t => Or.inl (hz t)))
  · fun_prop

lemma norm_reciprocalExponentialTerm_le (k : ℕ) (a : ℂ) {y : ℝ} (hy : 0 < y)
    (m : ℝ) (j : ℕ) (t : ℝ) :
    ‖reciprocalExponentialTerm k a hy m j t‖ ≤
      ((‖a‖ / y) ^ j / (j.factorial : ℝ)) *
        ‖(horocyclePoint t y hy : ℂ) ^ (-(k : ℤ))‖ := by
  have hn := Complex.im_le_norm (horocyclePoint t y hy : ℂ)
  change y ≤ ‖(horocyclePoint t y hy : ℂ)‖ at hn
  have hz : 0 < ‖(horocyclePoint t y hy : ℂ)‖ := hy.trans_le hn
  have hphi : ‖Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  simp only [reciprocalExponentialTerm, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
    hphi, mul_one, zpow_neg, zpow_natCast, norm_inv, norm_pow, pow_add, mul_inv_rev, div_pow]
  have hi : (‖(horocyclePoint t y hy : ℂ)‖ ^ j)⁻¹ ≤ (y ^ j)⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (pow_pos hy j) (pow_le_pow_left₀ hy.le hn j)
  have hh := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ (‖a‖ ^ j / (j.factorial : ℝ)) *
      (‖(horocyclePoint t y hy : ℂ)‖ ^ k)⁻¹ by positivity)
  convert hh using 1 <;> ring

lemma reciprocalExponentialTerm_integrable {k : ℕ} (hk : 2 ≤ k) (a : ℂ)
    {y : ℝ} (hy : 0 < y) (m : ℝ) (j : ℕ) :
    Integrable (reciprocalExponentialTerm k a hy m j) := by
  apply ((reciprocalPower_nat_integrable hk hy).norm.const_mul
    ((‖a‖ / y) ^ j / (j.factorial : ℝ))).mono'
  · exact (reciprocalExponentialTerm_continuous k a hy m j).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (norm_reciprocalExponentialTerm_le k a hy m j)

lemma summable_integral_norm_reciprocalExponentialTerm {k : ℕ} (hk : 2 ≤ k) (a : ℂ)
    {y : ℝ} (hy : 0 < y) (m : ℝ) :
    Summable (fun j : ℕ => ∫ t : ℝ, ‖reciprocalExponentialTerm k a hy m j t‖) := by
  have hs := (NormedSpace.expSeries_div_summable (‖a‖ / y)).mul_right
    (∫ t : ℝ, ‖(horocyclePoint t y hy : ℂ) ^ (-(k : ℤ))‖)
  apply hs.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro j
  calc
    _ ≤ ∫ t : ℝ, ((‖a‖ / y) ^ j / (j.factorial : ℝ)) *
        ‖(horocyclePoint t y hy : ℂ) ^ (-(k : ℤ))‖ := by
      exact integral_mono (reciprocalExponentialTerm_integrable hk a hy m j).norm
        ((reciprocalPower_nat_integrable hk hy).norm.const_mul _)
        (norm_reciprocalExponentialTerm_le k a hy m j)
    _ = _ := integral_const_mul _ _

lemma tsum_reciprocalExponentialTerm (k : ℕ) (a : ℂ) {y : ℝ} (hy : 0 < y)
    (m t : ℝ) :
    (∑' j : ℕ, reciprocalExponentialTerm k a hy m j t) =
      Complex.exp (a / (horocyclePoint t y hy : ℂ)) *
        (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
          Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp (a / (horocyclePoint t y hy : ℂ))).mul_right
    ((horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
      Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I))
  rw [← Complex.exp_eq_exp_ℂ] at hs
  have he (j : ℕ) :
      (a / (horocyclePoint t y hy : ℂ)) ^ j / (j.factorial : ℂ) *
        ((horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
          Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)) =
        reciprocalExponentialTerm k a hy m j t := by
    simp only [reciprocalExponentialTerm, div_pow, zpow_neg, zpow_natCast, pow_add,
      div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [he] at hs
  exact hs.tsum_eq.trans (by ring)

theorem integral_exponential_reciprocal_kernel {k : ℕ} (hk : 2 ≤ k) (a : ℂ)
    {y m : ℝ} (hy : 0 < y) (hm : 0 < m) :
    (∫ t : ℝ, Complex.exp (a / (horocyclePoint t y hy : ℂ)) *
      (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
        Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)) =
      ∑' j : ℕ, (a ^ j / (j.factorial : ℂ)) *
        (((-2 * Real.pi * Complex.I) ^ (k + j) / ((k + j - 1).factorial : ℂ)) *
          (m : ℂ) ^ (k + j - 1) * Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * m)) := by
  simp_rw [← tsum_reciprocalExponentialTerm k a hy m]
  rw [← integral_tsum_of_summable_integral_norm
    (fun j => reciprocalExponentialTerm_integrable hk a hy m j)
    (summable_integral_norm_reciprocalExponentialTerm hk a hy m)]
  apply tsum_congr
  intro j
  have he : reciprocalExponentialTerm k a hy m j = fun t : ℝ => (a ^ j / (j.factorial : ℂ)) *
      (Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) *
        (horocyclePoint t y hy : ℂ) ^ (-((k + j : ℕ) : ℤ))) := by
    funext t
    unfold reciprocalExponentialTerm
    ring
  rw [he, integral_const_mul, integral_reciprocalPower_fourier (by omega : 2 ≤ k + j) hy hm]

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/BesselIntegral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

theorem integral_exponential_reciprocal_eq_besselSeries {k : ℕ} (hk : 2 ≤ k) (a : ℂ)
    {y m : ℝ} (hy : 0 < y) (hm : 0 < m) :
    (∫ t : ℝ, Complex.exp (a / (horocyclePoint t y hy : ℂ)) *
      (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
        Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)) =
      ((-2 * Real.pi * Complex.I) ^ k * (m : ℂ) ^ (k - 1) *
        Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * m)) *
          besselSeries (k - 1) (a * (-2 * Real.pi * Complex.I) * m) := by
  rw [integral_exponential_reciprocal_kernel hk a hy hm, besselSeries, ← tsum_mul_left]
  apply tsum_congr
  intro j
  have hindex : k + j - 1 = k - 1 + j := by omega
  rw [hindex]
  simp only [pow_add, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

theorem integral_exponential_reciprocal_besselJ (r : ℕ) {n m c y : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hy : 0 < y) :
    (∫ t : ℝ,
      Complex.exp (((-2 * Real.pi * Complex.I * n) / (c : ℂ) ^ 2) /
        (horocyclePoint t y hy : ℂ)) *
        (horocyclePoint t y hy : ℂ) ^ (-((r + 2 : ℕ) : ℤ)) *
          Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)) =
      (((-2 * Real.pi * Complex.I) ^ (r + 2) * (m : ℂ) ^ (r + 1)) /
        ((2 * Real.pi * Real.sqrt (n * m) / c : ℝ) : ℂ) ^ (r + 1)) *
          Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * m) *
            Complex.besselJ (r + 1 : ℕ) (2 * ((2 * Real.pi * Real.sqrt (n * m) / c : ℝ) : ℂ)) := by
  let z : ℝ := 2 * Real.pi * Real.sqrt (n * m) / c
  have hz : 0 < z := by dsimp only [z]; positivity
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hroot : (Real.sqrt (n * m) : ℂ) ^ 2 = (n : ℂ) * m := by
    exact_mod_cast Real.sq_sqrt (mul_pos hn hm).le
  have ha : ((-2 * Real.pi * Complex.I * n) / (c : ℂ) ^ 2) *
      (-2 * Real.pi * Complex.I) * m = -(z : ℂ) ^ 2 := by
    dsimp only [z]
    push_cast
    field_simp
    simp only [mul_pow, Complex.I_sq]
    rw [hroot]
    ring
  have hB : besselSeries (r + 1) (-(z : ℂ) ^ 2) =
      Complex.besselJ (r + 1 : ℕ) (2 * (z : ℂ)) / (z : ℂ) ^ (r + 1) := by
    apply (eq_div_iff (pow_ne_zero _ hzC)).mpr
    simpa only [mul_comm] using (besselJ_nat_eq_series (r + 1) (z : ℂ)).symm
  rw [integral_exponential_reciprocal_eq_besselSeries (by omega : 2 ≤ r + 2) _ hy hm]
  rw [show r + 2 - 1 = r + 1 by omega, ha, hB]
  change _ = (((-2 * Real.pi * Complex.I) ^ (r + 2) * (m : ℂ) ^ (r + 1)) /
    (z : ℂ) ^ (r + 1)) * Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * m) *
      Complex.besselJ (r + 1 : ℕ) (2 * (z : ℂ))
  ring

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GeometricRow.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspMultiplicity
open scoped MatrixGroups ModularForm

lemma seed_realTranslate (n : ℕ) (s : ℝ) (z : UpperHalfPlane) :
    seed n (s +ᵥ z) = phase n s * seed n z := by
  simp_rw [seed_eq_maass]
  exact MaassPoincare.seed_realTranslate n _ s z

def rowFourierKernel {N : ℕ} (w n : ℕ) (m : ℤ) (r : PrimitiveRow N)
    {y : ℝ} (hy : 0 < y) (x : ℝ) : ℂ :=
  (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow r).val) (horocyclePoint x y hy) * phase (-m) x

lemma rowFourierKernel_eq_geometric {N : ℕ} (w n : ℕ) (m : ℤ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    rowFourierKernel w n m r hy x =
      (phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        phase m ((r.val.2 : ℝ) / (r.val.1 : ℝ))) *
        geometricKernel w n m (r.val.1 : ℝ) (by exact_mod_cast hc.ne') hy
          (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) := by
  let g := (matrixOfRow r).val
  have hrow := matrixOfRow_bottomRow r
  have hgc : g 1 0 = r.val.1 := congrArg Prod.fst hrow
  have hgd : g 1 1 = r.val.2 := congrArg Prod.snd hrow
  have hc' : g 1 0 ≠ 0 := by rw [hgc]; exact hc.ne'
  have hseed : seed n (g • horocyclePoint x y hy) =
      phase n ((g 0 0 : ℝ) / (r.val.1 : ℝ)) *
        seed n (scaledInversion (r.val.1 : ℝ) (by exact_mod_cast hc.ne') •
          horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy) := by
    rw [← CuspNormalizer.realEmbedding_smul, realEmbedding_factorization g hc', mul_smul,
      mul_smul, realTranslation_smul, realTranslation_smul, seed_realTranslate]
    simp only [hgc, hgd]
    rw [← horocyclePoint_add]
  have hden : denom g (horocyclePoint x y hy) =
      (r.val.1 : ℂ) * (horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy : ℂ) := by
    rw [ModularGroup.denom_apply, hgc, hgd]
    apply Complex.ext <;> simp [horocyclePoint, Complex.mul_re, Complex.mul_im]
    field_simp
  unfold rowFourierKernel geometricKernel
  rw [ModularForm.SL_slash_apply, hseed, hden, phase_add]
  have hh := phase_neg_mul m ((r.val.2 : ℝ) / (r.val.1 : ℝ))
  linear_combination -(phase n ((g 0 0 : ℝ) / (r.val.1 : ℝ)) *
    seed n (scaledInversion (r.val.1 : ℝ) (by exact_mod_cast hc.ne') •
      horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy) *
        ((r.val.1 : ℂ) * (horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy : ℂ)) ^
          (-((2 * w : ℕ) : ℤ)) * phase (-m) x) * hh

lemma integral_rowFourierKernel_eq_geometric {N : ℕ} (w n : ℕ) (m : ℤ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, rowFourierKernel w n m r hy x) =
      (phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        phase m ((r.val.2 : ℝ) / (r.val.1 : ℝ))) *
        ∫ t : ℝ, geometricKernel w n m (r.val.1 : ℝ) (by exact_mod_cast hc.ne') hy t := by
  simp_rw [rowFourierKernel_eq_geometric w n m r hc hy]
  rw [integral_const_mul, integral_add_right_eq_self]

lemma rowFourierKernel_integrable {N w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    Integrable (rowFourierKernel w n m r hy) := by
  have hh := ((geometricKernel_integrable hw n m (r.val.1 : ℝ)
    (by exact_mod_cast hc.ne') hy).comp_add_right ((r.val.2 : ℝ) / (r.val.1 : ℝ))).const_mul
      (phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        phase m ((r.val.2 : ℝ) / (r.val.1 : ℝ)))
  exact hh.congr (Filter.Eventually.of_forall (fun x =>
    (rowFourierKernel_eq_geometric w n m r hc hy x).symm))

lemma sum_rowOfUnit_integral {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (w n : ℕ)
    (m : ℤ) {y : ℝ} (hy : 0 < y) :
    (∑ u : (ZMod q)ˣ, ∫ x : ℝ, rowFourierKernel w n m (rowOfUnit q hN u) hy x) =
      kloostermanSum q m n * ∫ t : ℝ, geometricKernel w n m (q : ℝ)
        (by exact_mod_cast NeZero.ne q) hy t := by
  calc
    _ = ∑ u : (ZMod q)ˣ,
        (phase n (((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ℝ) / q) *
          phase m (((u : ZMod q).val : ℝ) / q)) *
          ∫ t : ℝ, geometricKernel w n m (q : ℝ) (by exact_mod_cast NeZero.ne q) hy t := by
      apply Finset.sum_congr rfl
      intro u hu
      have hc : 0 < (rowOfUnit q hN u).val.1 := by
        rw [rowOfUnit_first]
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      simpa only [rowOfUnit_first, rowOfUnit_second, Int.cast_natCast] using
        integral_rowFourierKernel_eq_geometric w n m (rowOfUnit q hN u) hc hy
    _ = _ := by rw [← Finset.sum_mul, sum_rowOfUnit_phase]

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GeometricExpansion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspMultiplicity
open scoped MatrixGroups ModularForm

lemma rowFourierKernel_shift {N : ℕ} (w n : ℕ) (m : ℤ) (r : PrimitiveRow N)
    (k : ℤ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    rowFourierKernel w n m (shiftRow r k) hy x = rowFourierKernel w n m r hy (x + k) := by
  have hb : modularBottomRow ((matrixOfRow r).val * ModularGroup.T ^ k) = (shiftRow r k).val := by
    rw [modularBottomRow_mul_translation]
    have hh := matrixOfRow_bottomRow r
    have hc := congrArg Prod.fst hh
    have hd := congrArg Prod.snd hh
    change (matrixOfRow r).val 1 0 = r.val.1 at hc
    change (matrixOfRow r).val 1 1 = r.val.2 at hd
    simp only [hc, hd, shiftRow]
  have he : cosetRow (matrixOfRow (shiftRow r k)).val =
      cosetRow ((matrixOfRow r).val * ModularGroup.T ^ k) := by
    simp only [cosetRow, matrixOfRow_bottomRow, hb]
  have hden : denom (ModularGroup.T ^ k : SL(2, ℤ)) (horocyclePoint x y hy) = 1 := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.coe_T_zpow]
  unfold rowFourierKernel
  rw [slash_seed_eq_of_cosetRow_eq w n he, SlashAction.slash_mul,
    ModularForm.SL_slash_apply, hden, one_zpow, mul_one,
    modular_T_zpow_smul, ← horocyclePoint_add_int, phase_add_int]

lemma hasSum_shifted_fourierCoefficient {N w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    HasSum
      (fun k : ℤ => fourierCoefficient
        (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow (shiftRow r k)).val) m hy)
      (∫ x : ℝ, rowFourierKernel w n m r hy x) := by
  have hh := (rowFourierKernel_integrable hw n m r hc hy).hasSum_intervalIntegral_comp_add_int
  have he : (fun k : ℤ => ∫ x in (0 : ℝ)..1, rowFourierKernel w n m r hy (x + k)) =
      fun k : ℤ => fourierCoefficient
        (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow (shiftRow r k)).val) m hy := by
    funext k
    unfold fourierCoefficient
    congr 1
    funext x
    exact (rowFourierKernel_shift w n m r k hy x).symm
  rwa [he] at hh

lemma fourierCoefficient_series_bottomRows {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N w n) m hy =
      ∑' r : PrimitiveRow N,
        fourierCoefficient (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow r).val) m hy := by
  rw [fourierCoefficient_series hw n m hy]
  exact ((primitiveRowEquiv N).symm.tsum_eq
    (fun q => fourierCoefficient (term w n q) m hy)).symm

theorem fourierCoefficient_series_geometric {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N w n) m hy =
      (if m = (n : ℤ) then (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0) +
        ∑' q : Modulus N, kloostermanSum q.val m n *
          ∫ t : ℝ, geometricKernel w n m (q.val : ℝ)
            (by exact_mod_cast NeZero.ne q.val) hy t := by
  classical
  let F : PrimitiveRow N → ℂ := fun r =>
    fourierCoefficient (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow r).val) m hy
  have hF : Summable F := by
    exact ((primitiveRowEquiv N).symm.summable_iff).mpr
      (summable_fourierCoefficient_term hw n m hy)
  have hparam : Summable (fun v : RowParameters N => F (parameterRow v)) :=
    hF.comp_injective parameterRow_injective
  have hsplit : (∑' r : PrimitiveRow N, F r) = F (identityRow N) +
      ∑' v : RowParameters N, F (parameterRow v) := by
    have hh := hF.sum_add_tsum_subtype_compl ({identityRow N} : Finset (PrimitiveRow N))
    simp only [Finset.sum_singleton] at hh
    rw [← hh]
    congr 1
    calc
      (∑' r : {r : PrimitiveRow N // r ∉ ({identityRow N} : Finset (PrimitiveRow N))}, F r.val) =
          ∑' r : PositivePrimitiveRow N, F r.val :=
        ((positiveComplementEquiv N).symm.tsum_eq (fun r => F r.val)).symm
      _ = ∑' v : RowParameters N, F (parameterRow v) :=
        ((rowDecompositionEquiv N).tsum_eq (fun r => F r.val)).symm
  have hdiag : F (identityRow N) =
      if m = (n : ℤ) then (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0 := by
    have he : (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow (identityRow N)).val) = seed n := by
      have hcos : mkCoset (matrixOfRow (identityRow N)) = identityCoset N :=
        (primitiveRowEquiv N).symm_apply_apply (identityCoset N)
      have hh := congrArg (term w n) hcos
      simpa only [term_mk, identityCoset, Subgroup.coe_one, SlashAction.slash_one] using hh
    change fourierCoefficient _ m hy = _
    rw [he]
    have hseed : seed n = MaassPoincare.seed n
        (fun t => (Real.exp (-2 * Real.pi * n * t) : ℂ)) := funext (seed_eq_maass n)
    rw [hseed]
    exact integral_seed_phase n m _ hy
  have hblock (q : Modulus N) :
      (∑' p : (ZMod q.val)ˣ × ℤ, F (parameterRow ⟨q, p⟩)) =
      kloostermanSum q.val m n * ∫ t : ℝ, geometricKernel w n m (q.val : ℝ)
        (by exact_mod_cast NeZero.ne q.val) hy t := by
    have hq := hparam.sigma_factor q
    calc
      _ = ∑ u : (ZMod q.val)ˣ, ∫ x : ℝ, rowFourierKernel w n m
          (rowOfUnit q.val q.property.2 u) hy x := by
        rw [hq.tsum_prod, tsum_fintype]
        apply Finset.sum_congr rfl
        intro u hu
        have hc : 0 < (rowOfUnit q.val q.property.2 u).val.1 := by
          rw [rowOfUnit_first]
          exact_mod_cast q.property.1
        exact (hasSum_shifted_fourierCoefficient (by omega) n m _ hc hy).tsum_eq
      _ = _ := sum_rowOfUnit_integral q.val q.property.2 w n m hy
  rw [fourierCoefficient_series_bottomRows hw n m hy]
  change (∑' r : PrimitiveRow N, F r) = _
  rw [hsplit, hdiag, hparam.tsum_sigma]
  congr 1
  exact tsum_congr hblock

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/KernelEvaluation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare
open scoped MatrixGroups

lemma scaledInversion_coe (c : ℝ) (hc : c ≠ 0) (z : UpperHalfPlane) :
    ((scaledInversion c hc • z : UpperHalfPlane) : ℂ) = -1 / ((c : ℂ) ^ 2 * z) := by
  rw [coe_specialLinearGroup_apply]
  simp [scaledInversion]
  field_simp

lemma geometricKernel_eq_exponential (w n : ℕ) (m : ℤ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    geometricKernel w n m c hc hy t = (c : ℂ) ^ (-((2 * w : ℕ) : ℤ)) *
      (Complex.exp (((-2 * Real.pi * Complex.I * n) / (c : ℂ) ^ 2) /
        (horocyclePoint t y hy : ℂ)) *
        (horocyclePoint t y hy : ℂ) ^ (-((2 * w : ℕ) : ℤ)) *
          Complex.exp ((-2 * Real.pi * t * (m : ℝ) : ℝ) * Complex.I)) := by
  have hs : seed n (scaledInversion c hc • horocyclePoint t y hy) =
      Complex.exp (((-2 * Real.pi * Complex.I * n) / (c : ℂ) ^ 2) /
        (horocyclePoint t y hy : ℂ)) := by
    unfold seed
    rw [scaledInversion_coe]
    congr 1
    ring
  have hp : phase (-m) t = Complex.exp ((-2 * Real.pi * t * (m : ℝ) : ℝ) * Complex.I) := by
    unfold phase
    congr 1
    push_cast
    ring
  simp only [geometricKernel, hs, hp, mul_zpow]
  ring

lemma holomorphic_bessel_prefactor {k : ℕ} (hk : 1 ≤ k) {c R m : ℝ}
    (hc : c ≠ 0) (hR : R ≠ 0) :
    (c : ℂ) ^ (-(k : ℤ)) *
      (((-2 * Real.pi * Complex.I) ^ k * (m : ℂ) ^ (k - 1)) /
        ((2 * Real.pi * R / c : ℝ) : ℂ) ^ (k - 1)) =
      ((2 * Real.pi / c : ℝ) : ℂ) * (-Complex.I) ^ k *
        ((m / R : ℝ) : ℂ) ^ (k - 1) := by
  have hbase : -2 * Real.pi * Complex.I = (-Complex.I) * (2 * Real.pi : ℂ) := by ring
  have hp : (2 * Real.pi : ℂ) ^ k =
      (2 * Real.pi : ℂ) ^ (k - 1) * (2 * Real.pi : ℂ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hcp : (c : ℂ) ^ k = (c : ℂ) ^ (k - 1) * c := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [zpow_neg, zpow_natCast, hbase, mul_pow]
  push_cast
  rw [mul_pow] at hp
  rw [div_pow, mul_pow, hp, hcp]
  field_simp
  rw [← mul_pow, ← mul_pow]
  congr 1
  field_simp

theorem integral_geometricKernel_besselJ {w n : ℕ} (hw : 1 ≤ w) (hn : 0 < n)
    {m : ℤ} (hm : 0 < m) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (∫ t : ℝ, geometricKernel w n m c hc.ne' hy t) =
      (((2 * Real.pi / c : ℝ) : ℂ) * (-Complex.I) ^ (2 * w) *
        (((m : ℝ) / Real.sqrt ((n : ℝ) * m) : ℝ) : ℂ) ^ (2 * w - 1)) *
          (Real.exp (-2 * Real.pi * m * y) : ℂ) *
            Complex.besselJ (2 * w - 1 : ℕ)
              ((4 * Real.pi * Real.sqrt ((n : ℝ) * m) / c : ℝ) : ℂ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hroot : Real.sqrt ((n : ℝ) * m) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hnR hmR)).ne'
  have hweight : 2 * w - 2 + 2 = 2 * w := by omega
  have horder : 2 * w - 2 + 1 = 2 * w - 1 := by omega
  simp_rw [geometricKernel_eq_exponential]
  rw [integral_const_mul]
  have hh := integral_exponential_reciprocal_besselJ (2 * w - 2) hnR hmR hc hy
  rw [hweight, horder] at hh
  simp only [Complex.ofReal_natCast] at hh
  rw [hh]
  have he : Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * (m : ℝ)) =
      (Real.exp (-2 * Real.pi * m * y) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have harg : 2 * ((2 * Real.pi * Real.sqrt ((n : ℝ) * m) / c : ℝ) : ℂ) =
      ((4 * Real.pi * Real.sqrt ((n : ℝ) * m) / c : ℝ) : ℂ) := by push_cast; ring
  rw [he, harg]
  rw [← mul_assoc, ← mul_assoc,
    holomorphic_bessel_prefactor (by omega : 1 ≤ 2 * w) hc.ne' hroot]

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/BesselTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve

def traceKernel (k : ℕ) (n m c : ℝ) : ℂ :=
  ((2 * Real.pi / c : ℝ) : ℂ) * (-Complex.I) ^ k *
    ((m / Real.sqrt (n * m) : ℝ) : ℂ) ^ (k - 1) *
      Complex.besselJ (k - 1 : ℕ) ((4 * Real.pi * Real.sqrt (n * m) / c : ℝ) : ℂ)

lemma integral_geometricKernel_eq_traceKernel {w n : ℕ} (hw : 1 ≤ w) (hn : 0 < n)
    {m : ℤ} (hm : 0 < m) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (∫ t : ℝ, geometricKernel w n m c hc.ne' hy t) =
      traceKernel (2 * w) n m c * (Real.exp (-2 * Real.pi * m * y) : ℂ) := by
  rw [integral_geometricKernel_besselJ hw hn hm hc hy]
  unfold traceKernel
  ring

theorem qCoefficient_cuspForm_bessel_trace {N w n m : ℕ} [NeZero N]
    (hw : 2 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    qCoefficient (cuspForm (N := N) hw hn) m =
      (if m = n then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val m n * traceKernel (2 * w) n m q.val := by
  classical
  let E : ℂ := Real.exp (-2 * Real.pi * m)
  have hE : E ≠ 0 := by dsimp only [E]; exact_mod_cast Real.exp_ne_zero _
  have hmI : (0 : ℤ) < m := by exact_mod_cast hm
  have hnativ := fourierCoefficient_nAtive (cuspForm (N := N) hw hn) m
    (by norm_num : (0 : ℝ) < 1)
  change fourierCoefficient (series N w n) m (by norm_num : (0 : ℝ) < 1) = _ at hnativ
  simp only [mul_one] at hnativ
  have hgeo := fourierCoefficient_series_geometric (N := N) hw n (m : ℤ)
    (by norm_num : (0 : ℝ) < 1)
  have hdiag : (if (m : ℤ) = n then (Real.exp (-2 * Real.pi * n * 1) : ℂ) else 0) =
      E * (if m = n then 1 else 0) := by
    by_cases hmn : m = n
    · subst m
      simp [E]
    · have hmnI : (m : ℤ) ≠ n := by exact_mod_cast hmn
      simp [hmn, hmnI]
  have hkernel (q : Modulus N) :
      (∫ t : ℝ, geometricKernel w n m (q.val : ℝ)
        (by exact_mod_cast NeZero.ne q.val) (by norm_num : (0 : ℝ) < 1) t) =
        traceKernel (2 * w) n m q.val * E := by
    have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
    simpa only [Int.cast_natCast, mul_one, E] using
      integral_geometricKernel_eq_traceKernel (by omega : 1 ≤ w) hn hmI hq
        (by norm_num : (0 : ℝ) < 1)
  apply mul_left_cancel₀ hE
  rw [← hnativ, hgeo, hdiag, mul_add]
  congr 1
  simp_rw [hkernel]
  calc
    _ = ∑' q : Modulus N, E *
        (kloostermanSum q.val m n * traceKernel (2 * w) n m q.val) := by
      apply tsum_congr
      intro q
      ring
    _ = _ := tsum_mul_left

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/BesselNormalization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

lemma sqrt_ratio_identity {n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    n / Real.sqrt (m * n) = Real.sqrt (n / m) := by
  rw [Real.sqrt_mul hm.le, Real.sqrt_div hn.le]
  have hnS := Real.sq_sqrt hn.le
  have hns : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hms : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  field_simp
  nlinarith

lemma ratio_kernel_prefactor_cancel (p : ℕ) {n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    (m / n) ^ ((p : ℝ) / 2) * (n / Real.sqrt (m * n)) ^ p = 1 := by
  rw [sqrt_ratio_identity hn hm, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ n / m)]
  have he : (1 / 2 : ℝ) * p = (p : ℝ) / 2 := by ring
  rw [he, ← Real.mul_rpow (by positivity : 0 ≤ m / n) (by positivity : 0 ≤ n / m)]
  have hc : m / n * (n / m) = 1 := by field_simp
  rw [hc, Real.one_rpow]

def normalizedBesselKernel (k : ℕ) (n m c : ℝ) : ℂ :=
  ((2 * Real.pi / c : ℝ) : ℂ) * (-Complex.I) ^ k *
    Complex.besselJ (k - 1 : ℕ) ((4 * Real.pi * Real.sqrt (n * m) / c : ℝ) : ℂ)

theorem traceKernel_normalization (k : ℕ) {n m : ℝ} (hn : 0 < n) (hm : 0 < m) (c : ℝ) :
    (((m / n) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * traceKernel k m n c =
      normalizedBesselKernel k n m c := by
  unfold traceKernel normalizedBesselKernel
  have he := congrArg Complex.ofReal (ratio_kernel_prefactor_cancel (k - 1) hn hm)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one] at he
  have hroot : Real.sqrt (m * n) = Real.sqrt (n * m) := by rw [mul_comm]
  rw [← hroot]
  linear_combination ((2 * Real.pi / c : ℝ) : ℂ) * (-Complex.I) ^ k *
    Complex.besselJ (k - 1 : ℕ) ((4 * Real.pi * Real.sqrt (m * n) / c : ℝ) : ℂ) * he

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/WeightTwoBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

lemma integral_inv_add_sq {y : ℝ} (hy : 0 < y) :
    (∫ t : ℝ, (t ^ 2 + y ^ 2)⁻¹) = Real.pi / y := by
  have he (t : ℝ) : (t ^ 2 + y ^ 2)⁻¹ =
      (y ^ 2)⁻¹ * (1 + (y⁻¹ * t) ^ 2)⁻¹ := by field_simp; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_const_mul,
    integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hy)]
  field_simp

lemma norm_geometricKernel_two_le (n : ℕ) (m : ℤ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖geometricKernel 1 n m c hc hy t‖ ≤ (c ^ 2)⁻¹ * (t ^ 2 + y ^ 2)⁻¹ := by
  have hh := norm_seed_le_one n (scaledInversion c hc • horocyclePoint t y hy)
  have hpow : ‖(horocyclePoint t y hy : ℂ)‖ ^ 2 = t ^ 2 + y ^ 2 := norm_horocycle_sq t hy
  simp only [geometricKernel, norm_mul, norm_phase, mul_one, zpow_neg, zpow_natCast,
    norm_inv, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [mul_pow, sq_abs, hpow, mul_inv_rev]
  simpa only [mul_comm] using mul_le_of_le_one_left
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg c))
      (inv_nonneg.mpr (add_nonneg (sq_nonneg t) (sq_nonneg y)))) hh

lemma norm_integral_geometricKernel_two_le (n : ℕ) (m : ℤ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) :
    ‖∫ t : ℝ, geometricKernel 1 n m c hc hy t‖ ≤ Real.pi / (c ^ 2 * y) := by
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ t : ℝ, (c ^ 2)⁻¹ * (t ^ 2 + y ^ 2)⁻¹ :=
      integral_mono (geometricKernel_integrable (by decide : 1 ≤ 1) n m c hc hy).norm
        ((integrable_inv_add_sq hy).const_mul _)
        (norm_geometricKernel_two_le n m c hc hy)
    _ = _ := by rw [integral_const_mul, integral_inv_add_sq hy]; ring

theorem norm_traceKernel_two_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) :
    ‖traceKernel 2 n m c‖ ≤ Real.pi * Real.exp (2 * Real.pi) * m / c ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hmR
  have hmI : (0 : ℤ) < m := by exact_mod_cast hm
  have hi := integral_geometricKernel_eq_traceKernel (w := 1) (by decide) hn hmI hc hy
  simp only [Nat.reduceMul, Int.cast_natCast] at hi
  have hb := norm_integral_geometricKernel_two_le n m c hc.ne' hy
  rw [hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb
  have he : Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi * m * (m : ℝ)⁻¹) = 1 := by
    rw [← Real.exp_add]
    have hz : 2 * Real.pi + -2 * Real.pi * m * (m : ℝ)⁻¹ = 0 := by field_simp; ring
    rw [hz, Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_left hb (Real.exp_pos (2 * Real.pi)).le
  have hl : Real.exp (2 * Real.pi) *
      (‖traceKernel 2 n m c‖ * Real.exp (-2 * Real.pi * m * (m : ℝ)⁻¹)) =
        ‖traceKernel 2 n m c‖ := by rw [mul_left_comm, he, mul_one]
  rw [hl] at hh
  convert hh using 1
  field_simp

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GaussianKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

def linePoint (y t : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * Complex.I

lemma linePoint_eq_horocycle {y : ℝ} (hy : 0 < y) (t : ℝ) :
    linePoint y t = (horocyclePoint t y hy : ℂ) := by
  apply Complex.ext <;> simp [linePoint, horocyclePoint]

lemma linePoint_ne_zero {y : ℝ} (hy : 0 < y) (t : ℝ) : linePoint y t ≠ 0 := by
  intro he
  have hh := congrArg Complex.im he
  simp only [linePoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
    Complex.zero_im] at hh
  exact hy.ne' hh

def lineParameter (n : ℕ) (c : ℝ) : ℂ := -2 * Real.pi * Complex.I * n / (c : ℂ) ^ 2

def holomorphicLineKernel (n : ℕ) (c y t : ℝ) : ℂ :=
  Complex.exp (lineParameter n c / linePoint y t) * linePoint y t ^ (-(2 : ℤ))

def gaussianLineKernel (n : ℕ) (c ε y t : ℝ) : ℂ :=
  holomorphicLineKernel n c y t * (Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2)) : ℂ)

def gaussianLineDerivative (n : ℕ) (c ε y t : ℝ) : ℂ :=
  Complex.exp (lineParameter n c / linePoint y t) *
    (Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2)) : ℂ) *
      (-lineParameter n c * linePoint y t ^ (-(4 : ℤ)) -
        2 * linePoint y t ^ (-(3 : ℤ)) -
          ((2 * (ε * c ^ 2 / y) * t : ℝ) : ℂ) * linePoint y t ^ (-(2 : ℤ)))

lemma lineExp_eq_seed (n : ℕ) {c y : ℝ} (hc : c ≠ 0) (hy : 0 < y) (t : ℝ) :
    Complex.exp (lineParameter n c / linePoint y t) =
      seed n (scaledInversion c hc • horocyclePoint t y hy) := by
  unfold seed
  rw [scaledInversion_coe, ← linePoint_eq_horocycle hy]
  congr 1
  unfold lineParameter
  ring

lemma norm_lineExp_le_one (n : ℕ) {c y : ℝ} (hc : c ≠ 0) (hy : 0 < y) (t : ℝ) :
    ‖Complex.exp (lineParameter n c / linePoint y t)‖ ≤ 1 := by
  rw [lineExp_eq_seed n hc hy]
  exact norm_seed_le_one n _

lemma hasDerivAt_holomorphicLineKernel (n : ℕ) (c : ℝ) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (holomorphicLineKernel n c y)
      (Complex.exp (lineParameter n c / linePoint y t) *
        (-lineParameter n c * linePoint y t ^ (-(4 : ℤ)) - 2 * linePoint y t ^ (-(3 : ℤ)))) t := by
  have hz := linePoint_ne_zero hy t
  have hZ := (hasDerivAt_id (t : ℂ)).add_const ((y : ℂ) * Complex.I)
  have hE := ((hasDerivAt_const (t : ℂ) (lineParameter n c)).div hZ hz).cexp
  have hP := (hasDerivAt_zpow (-2) (linePoint y t) (Or.inl hz)).comp (t : ℂ) hZ
  have hh := (hE.mul hP).comp_ofReal
  convert hh using 1
  · rfl
  · dsimp only [linePoint, Pi.div_apply, Pi.mul_apply, Function.comp_apply, id_eq]
    norm_num only
    simp only [zpow_neg, zpow_ofNat]
    have hz' : (t : ℂ) + (y : ℂ) * Complex.I ≠ 0 := hz
    field_simp
    ring

theorem hasDerivAt_gaussianLineKernel (n : ℕ) (c ε : ℝ) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (gaussianLineKernel n c ε y) (gaussianLineDerivative n c ε y t) t := by
  have hG : HasDerivAt (fun u : ℝ => Real.exp (-(ε * c ^ 2 / y) * (u ^ 2 + y ^ 2)))
      ((-2 * (ε * c ^ 2 / y) * t) * Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2))) t := by
    have hh := (((hasDerivAt_id t).pow 2).add_const (y ^ 2)).const_mul (-(ε * c ^ 2 / y)) |>.exp
    convert hh using 1 <;> simp <;> ring
  have hh := (hasDerivAt_holomorphicLineKernel n c hy t).mul hG.ofReal_comp
  convert hh using 1
  · rfl
  · simp only [gaussianLineDerivative, holomorphicLineKernel, Complex.ofReal_mul, Complex.ofReal_neg]
    ring

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GaussianBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Filter UpperHalfPlane MaassPoincare

lemma norm_line_reciprocal_le {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖linePoint y t ^ (-(k : ℤ))‖ ≤ (y ^ (k - 2))⁻¹ * (t ^ 2 + y ^ 2)⁻¹ := by
  have hn := Complex.im_le_norm (linePoint y t)
  have hz : 0 < ‖linePoint y t‖ := by
    apply hy.trans_le
    simpa only [linePoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] using hn
  have hn' : y ≤ ‖linePoint y t‖ := by
    simpa only [linePoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] using hn
  have hsq : ‖linePoint y t‖ ^ 2 = t ^ 2 + y ^ 2 := by
    rw [linePoint_eq_horocycle hy]
    exact norm_horocycle_sq t hy
  have hp : ‖linePoint y t‖ ^ k = ‖linePoint y t‖ ^ (k - 2) * ‖linePoint y t‖ ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hh := one_div_le_one_div_of_le (by positivity : 0 < y ^ (k - 2) * ‖linePoint y t‖ ^ 2)
    (show y ^ (k - 2) * ‖linePoint y t‖ ^ 2 ≤ ‖linePoint y t‖ ^ k by
      rw [hp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hn' _) (sq_nonneg _))
  simpa only [zpow_neg, zpow_natCast, norm_inv, norm_pow, one_div, mul_inv_rev, hsq, mul_comm] using hh

lemma norm_line_reciprocal_two {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖linePoint y t ^ (-(2 : ℤ))‖ = (t ^ 2 + y ^ 2)⁻¹ := by
  rw [zpow_neg, zpow_ofNat, norm_inv, norm_pow, linePoint_eq_horocycle hy,
    norm_horocycle_sq]

lemma mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have hx : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hh := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
  exact hh

lemma gaussian_slope_bound {α y : ℝ} (hα : 0 ≤ α) (hy : 0 < y) (t : ℝ) :
    2 * α * |t| * Real.exp (-α * (t ^ 2 + y ^ 2)) ≤ 1 / y := by
  have ht : 2 * y * |t| ≤ t ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (|t| - y), sq_abs t]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hα)
    (Real.exp_pos (-α * (t ^ 2 + y ^ 2))).le
  have he := mul_exp_neg_le_one (α * (t ^ 2 + y ^ 2))
  rw [← neg_mul] at he
  apply (le_div_iff₀ hy).mpr
  nlinarith

lemma norm_gaussianLineKernel_le (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) (t : ℝ) :
    ‖gaussianLineKernel n c ε y t‖ ≤ (t ^ 2 + y ^ 2)⁻¹ := by
  have hα : 0 ≤ ε * c ^ 2 / y := by positivity
  have hG : Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity))
  simp only [gaussianLineKernel, holomorphicLineKernel, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ ‖linePoint y t ^ (-(2 : ℤ))‖ *
        Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (norm_lineExp_le_one n hc hy t)) (by positivity)
    _ ≤ ‖linePoint y t ^ (-(2 : ℤ))‖ := mul_le_of_le_one_right (norm_nonneg _) hG
    _ = _ := norm_line_reciprocal_two hy t

theorem norm_gaussianLineDerivative_le (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) (t : ℝ) :
    ‖gaussianLineDerivative n c ε y t‖ ≤
      (‖lineParameter n c‖ / y ^ 2 + 3 / y) * (t ^ 2 + y ^ 2)⁻¹ := by
  let α : ℝ := ε * c ^ 2 / y
  let G : ℝ := Real.exp (-α * (t ^ 2 + y ^ 2))
  let Z : ℂ := linePoint y t
  let a : ℂ := lineParameter n c
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hG0 : 0 ≤ G := (Real.exp_pos _).le
  have hG1 : G ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity))
  have hE := norm_lineExp_le_one n hc hy t
  have htri : ‖-a * Z ^ (-(4 : ℤ)) - 2 * Z ^ (-(3 : ℤ)) -
      ((2 * α * t : ℝ) : ℂ) * Z ^ (-(2 : ℤ))‖ ≤
        ‖a‖ * ‖Z ^ (-(4 : ℤ))‖ + 2 * ‖Z ^ (-(3 : ℤ))‖ +
          (2 * α * |t|) * ‖Z ^ (-(2 : ℤ))‖ := by
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans_eq
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hα]
    norm_num
  have hnorm : ‖gaussianLineDerivative n c ε y t‖ ≤
      G * (‖a‖ * ‖Z ^ (-(4 : ℤ))‖ + 2 * ‖Z ^ (-(3 : ℤ))‖ +
        (2 * α * |t|) * ‖Z ^ (-(2 : ℤ))‖) := by
    change ‖Complex.exp (a / Z) * (G : ℂ) * _‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hG0]
    apply (mul_le_mul_of_nonneg_left htri (mul_nonneg (norm_nonneg _) hG0)).trans
    have hS : 0 ≤ ‖a‖ * ‖Z ^ (-(4 : ℤ))‖ + 2 * ‖Z ^ (-(3 : ℤ))‖ +
        (2 * α * |t|) * ‖Z ^ (-(2 : ℤ))‖ := by positivity
    simpa only [mul_assoc] using mul_le_of_le_one_left (mul_nonneg hG0 hS) hE
  have h4 : G * ‖Z ^ (-(4 : ℤ))‖ ≤ (y ^ 2)⁻¹ * (t ^ 2 + y ^ 2)⁻¹ :=
    (mul_le_of_le_one_left (norm_nonneg _) hG1).trans (norm_line_reciprocal_le (by decide : 2 ≤ 4) hy t)
  have h3 : G * ‖Z ^ (-(3 : ℤ))‖ ≤ y⁻¹ * (t ^ 2 + y ^ 2)⁻¹ := by
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Z] using
      (mul_le_of_le_one_left (norm_nonneg _) hG1).trans (norm_line_reciprocal_le (by decide : 2 ≤ 3) hy t)
  have h2 : (2 * α * |t| * G) * ‖Z ^ (-(2 : ℤ))‖ ≤
      (1 / y) * (t ^ 2 + y ^ 2)⁻¹ := by
    have hh := mul_le_mul_of_nonneg_right (gaussian_slope_bound hα hy t) (norm_nonneg (Z ^ (-(2 : ℤ))))
    rw [norm_line_reciprocal_two hy t] at hh
    simpa only [G, Z, norm_line_reciprocal_two hy t] using hh
  apply hnorm.trans
  calc
    _ = ‖a‖ * (G * ‖Z ^ (-(4 : ℤ))‖) + 2 * (G * ‖Z ^ (-(3 : ℤ))‖) +
        (2 * α * |t| * G) * ‖Z ^ (-(2 : ℤ))‖ := by ring
    _ ≤ ‖a‖ * ((y ^ 2)⁻¹ * (t ^ 2 + y ^ 2)⁻¹) +
        2 * (y⁻¹ * (t ^ 2 + y ^ 2)⁻¹) + (1 / y) * (t ^ 2 + y ^ 2)⁻¹ :=
      (add_le_add) (add_le_add (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left h3 (by norm_num))) h2
    _ = _ := by dsimp [a]; ring

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/ShiftedLine.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Set Filter
open scoped Manifold Topology

def shiftedLineKernel (n : ℕ) (c s : ℝ) (k : ℤ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp (lineParameter n c / ((z : ℂ) + (s : ℂ) + k)) *
    ((z : ℂ) + (s : ℂ) + k) ^ (-(2 : ℤ))

lemma shiftedLineKernel_eq (n : ℕ) (c s : ℝ) (k : ℤ) (z : UpperHalfPlane) :
    shiftedLineKernel n c s k z = holomorphicLineKernel n c z.im ((z.re + k) + s) := by
  have he : linePoint z.im ((z.re + (k : ℝ)) + s) = (z : ℂ) + (s : ℂ) + k := by
    apply Complex.ext <;> simp [linePoint] <;> ring
  simp only [shiftedLineKernel, holomorphicLineKernel, he]

lemma shiftedLineKernel_mdifferentiable (n : ℕ) (c s : ℝ) (k : ℤ) :
    MDiff (shiftedLineKernel n c s k) := by
  have hD : MDiff (fun z : UpperHalfPlane => (z : ℂ) + (s : ℂ) + k) :=
    (mdifferentiable_coe.add mdifferentiable_const).add mdifferentiable_const
  have hn (z : UpperHalfPlane) : (z : ℂ) + (s : ℂ) + k ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.ofReal_im,
      Complex.intCast_im, add_zero, Complex.zero_im] at hh
    exact z.im_ne_zero hh
  have hA : MDiff (fun z : UpperHalfPlane => lineParameter n c / ((z : ℂ) + (s : ℂ) + k)) :=
    mdifferentiable_const.div hD hn
  have hExp := Complex.differentiable_exp.mdifferentiable.comp hA
  have hh := hExp.div (hD.pow 2) (fun z => pow_ne_zero _ (hn z))
  convert hh using 1
  funext z
  simp only [shiftedLineKernel, Function.comp_apply, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply,
    zpow_neg, zpow_ofNat, div_eq_mul_inv]

lemma norm_shiftedLineKernel_le (n : ℕ) {c : ℝ} (hc : c ≠ 0) (s : ℝ)
    (k : ℤ) (z : UpperHalfPlane) :
    ‖shiftedLineKernel n c s k z‖ ≤ 1 / (((z.re + k) + s) ^ 2 + z.im ^ 2) := by
  rw [shiftedLineKernel_eq]
  have hh := norm_lineExp_le_one n hc z.im_pos ((z.re + k) + s)
  rw [holomorphicLineKernel, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans_eq
    (by rw [norm_line_reciprocal_two z.im_pos, one_div])

lemma summable_int_cauchy : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹) := by
  have hs := (EisensteinSeries.linear_right_summable Complex.I 1
    (by norm_num : (2 : ℤ) ≤ 2)).norm
  have he (k : ℤ) : ‖Complex.I + (k : ℂ)‖ ^ 2 = 1 + (k : ℝ) ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, pow_two]
    ring
  simpa only [zpow_ofNat, norm_inv, norm_pow, Int.cast_one, one_mul, he] using hs

lemma shifted_cauchy_majorant {A b x y s : ℝ} (hb : 0 < b)
    (hx : |x| ≤ A) (hy : b ≤ y) (k : ℤ) :
    1 / (((x + k) + s) ^ 2 + y ^ 2) ≤
      (2 + (1 + 2 * (max A 0 + |s|) ^ 2) / b ^ 2) * (1 + (k : ℝ) ^ 2)⁻¹ := by
  let L : ℝ := max A 0 + |s|
  let t : ℝ := (x + k) + s
  let Q : ℝ := t ^ 2 + y ^ 2
  have hL : |x + s| ≤ L := (show |x + s| ≤ |x| + |s| by
    simpa only [Real.norm_eq_abs] using norm_add_le x s).trans
    (add_le_add ((hx.trans (le_max_left A 0))) le_rfl)
  have hX : (x + s) ^ 2 ≤ L ^ 2 := by
    nlinarith [sq_abs (x + s), abs_nonneg (x + s)]
  have hk : (k : ℝ) ^ 2 ≤ 2 * t ^ 2 + 2 * L ^ 2 := by
    dsimp only [t]
    nlinarith [sq_nonneg (((x + (k : ℝ)) + s) + (x + s))]
  have hQ : 0 < Q := by dsimp only [Q]; have := hb.trans_le hy; positivity
  have hQb : b ^ 2 ≤ Q := by dsimp only [Q]; nlinarith [sq_nonneg t, sq_nonneg (y - b)]
  have hC : 1 + 2 * L ^ 2 ≤ ((1 + 2 * L ^ 2) / b ^ 2) * Q := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
    exact mul_le_mul_of_nonneg_left hQb (by positivity)
  have hmajor : 1 + (k : ℝ) ^ 2 ≤ (2 + (1 + 2 * L ^ 2) / b ^ 2) * Q := by
    dsimp only [Q]
    nlinarith [sq_nonneg y]
  rw [← div_eq_mul_inv]
  exact (div_le_div_iff₀ hQ (by positivity : 0 < 1 + (k : ℝ) ^ 2)).mpr
    (by simpa only [one_mul, L, Q, t] using hmajor)

theorem shiftedLineKernel_summable (n : ℕ) {c : ℝ} (hc : c ≠ 0) (s : ℝ)
    (z : UpperHalfPlane) : Summable (fun k : ℤ => shiftedLineKernel n c s k z) := by
  apply (summable_int_cauchy.mul_left
    (2 + (1 + 2 * (max |z.re| 0 + |s|) ^ 2) / z.im ^ 2)).of_norm_bounded
  intro k
  exact (norm_shiftedLineKernel_le n hc s k z).trans
    (shifted_cauchy_majorant z.im_pos (le_refl |z.re|) (le_refl z.im) k)

def shiftedLineSeries (n : ℕ) (c s : ℝ) (z : UpperHalfPlane) : ℂ :=
  ∑' k : ℤ, shiftedLineKernel n c s k z

theorem shiftedLine_tendstoLocallyUniformly (n : ℕ) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    TendstoLocallyUniformly
      (fun J : Finset ℤ => fun z => ∑ k ∈ J, shiftedLineKernel n c s k z)
      (shiftedLineSeries n c s) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, b, hb, hKb⟩ := subset_verticalStrip_of_isCompact hK
  apply tendstoUniformlyOn_tsum (hu := summable_int_cauchy.mul_left
    (2 + (1 + 2 * (max A 0 + |s|) ^ 2) / b ^ 2))
  intro k z hz
  exact (norm_shiftedLineKernel_le n hc s k z).trans
    (shifted_cauchy_majorant hb (hKb hz).1 (hKb hz).2 k)

theorem shiftedLineSeries_mdifferentiable (n : ℕ) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    MDiff (shiftedLineSeries n c s) := by
  have hh : TendstoLocallyUniformlyOn
      (fun J : Finset ℤ => ↑ₕ(fun z => ∑ k ∈ J, shiftedLineKernel n c s k z))
      (↑ₕ(shiftedLineSeries n c s)) atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _
      (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact shiftedLine_tendstoLocallyUniformly n hc s
    · exact fun _ _ => Set.mem_univ _
  rw [mdifferentiable_iff]
  apply hh.differentiableOn _ isOpen_upperHalfPlaneSet
  apply Eventually.of_forall
  intro J
  apply DifferentiableOn.fun_sum
  intro k hk
  exact mdifferentiable_iff.mp (shiftedLineKernel_mdifferentiable n c s k)

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/InverseHeightIntegral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter

def inverseHeightProfile (η t : ℝ) : ℝ :=
  (1 + t ^ 2)⁻¹ * Real.exp (-η / (1 + t ^ 2))

lemma inverseHeightProfile_nonneg (η t : ℝ) : 0 ≤ inverseHeightProfile η t := by
  unfold inverseHeightProfile
  positivity

lemma inverseHeightProfile_le_cauchy {η : ℝ} (hη : 0 ≤ η) (t : ℝ) :
    inverseHeightProfile η t ≤ (1 + t ^ 2)⁻¹ := by
  unfold inverseHeightProfile
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (by positivity)

lemma inverseHeightProfile_integrable {η : ℝ} (hη : 0 ≤ η) :
    Integrable (inverseHeightProfile η) := by
  apply integrable_inv_one_add_sq.mono'
  · have hh : Continuous (inverseHeightProfile η) := by
      have hQ : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
      unfold inverseHeightProfile
      fun_prop (disch := assumption)
    exact hh.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (inverseHeightProfile_nonneg η t)]
      exact inverseHeightProfile_le_cauchy hη t)

lemma inverseHeightProfile_le_inv {η : ℝ} (hη : 0 < η) (t : ℝ) :
    inverseHeightProfile η t ≤ η⁻¹ := by
  have hQ : 0 < 1 + t ^ 2 := by positivity
  have hh := mul_le_mul_of_nonneg_left (exp_neg_div_le hη hQ)
    (inv_nonneg.mpr hQ.le)
  unfold inverseHeightProfile
  convert hh using 1
  field_simp

theorem integral_inverseHeightProfile_le {η : ℝ} (hη : 0 < η) :
    (∫ t : ℝ, inverseHeightProfile η t) ≤ 4 / Real.sqrt η := by
  let r : ℝ := Real.sqrt η
  have hr : 0 < r := Real.sqrt_pos.mpr hη
  have hr2 : r ^ 2 = η := Real.sq_sqrt hη.le
  have hf := inverseHeightProfile_integrable hη.le
  have hinner : (∫ t in (0 : ℝ)..r, inverseHeightProfile η t) ≤ r / η := by
    have hh := intervalIntegral.integral_mono hr.le hf.intervalIntegrable
      intervalIntegrable_const (fun t => inverseHeightProfile_le_inv hη t)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv] using hh
  have htaili : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi r) := by
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).congr_fun _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Real.rpow_neg (hr.trans ht).le, Real.rpow_two]
  have htailval : (∫ t in Ioi r, (t ^ 2)⁻¹) = 1 / r := by
    have he : (∫ t in Ioi r, (t ^ 2)⁻¹) = ∫ t in Ioi r, t ^ (-2 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [Real.rpow_neg (hr.trans ht).le, Real.rpow_two]
    rw [he, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr]
    norm_num
    rw [Real.rpow_neg_one]
  have htail : (∫ t in Ioi r, inverseHeightProfile η t) ≤ 1 / r := by
    apply (setIntegral_mono_on hf.integrableOn htaili measurableSet_Ioi _).trans_eq htailval
    intro t ht
    apply (inverseHeightProfile_le_cauchy hη.le t).trans
    have hh : 1 / (1 + t ^ 2) ≤ 1 / t ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos (hr.trans ht)) (by linarith)
    simpa only [one_div] using hh
  have heven : (∫ t : ℝ, inverseHeightProfile η t) =
      2 * ∫ t in Ioi (0 : ℝ), inverseHeightProfile η t := by
    calc
      _ = ∫ t : ℝ, inverseHeightProfile η |t| := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => by simp [inverseHeightProfile, sq_abs])
      _ = _ := integral_comp_abs
  have hsplit := intervalIntegral.integral_interval_add_Ioi (a := (0 : ℝ)) (b := r)
    hf.integrableOn hf.integrableOn
  have hratio : r / η = 1 / r := by rw [← hr2]; field_simp
  rw [heven, ← hsplit]
  have hh := add_le_add hinner htail
  rw [hratio] at hh
  convert mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> dsimp [r] <;> ring

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/KernelDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

lemma norm_geometricKernel_two_exact (n : ℕ) (m : ℤ) {c y : ℝ}
    (hc : 0 < c) (hy : 0 < y) (t : ℝ) :
    ‖geometricKernel 1 n m c hc.ne' hy t‖ =
      (c ^ 2 * (t ^ 2 + y ^ 2))⁻¹ *
        Real.exp (-(2 * Real.pi * n * y) / (c ^ 2 * (t ^ 2 + y ^ 2))) := by
  simp only [geometricKernel, norm_mul, norm_phase, mul_one, norm_seed,
    zpow_neg, zpow_natCast, norm_inv, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hc]
  rw [mul_pow, norm_horocycle_sq, scaledInversion_horocycle_im]
  rw [mul_comm]
  congr 1
  ring

theorem norm_integral_geometricKernel_two_le_sqrt {n : ℕ} (hn : 0 < n) (m : ℤ)
    {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    ‖∫ t : ℝ, geometricKernel 1 n m c hc.ne' hy t‖ ≤
      4 / (c * Real.sqrt (2 * Real.pi * n) * Real.sqrt y) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let η : ℝ := 2 * Real.pi * n / (c ^ 2 * y)
  have hη : 0 < η := by dsimp [η]; positivity
  have he (t : ℝ) : ‖geometricKernel 1 n m c hc.ne' hy t‖ =
      (1 / (c ^ 2 * y ^ 2)) * inverseHeightProfile η (y⁻¹ * t) := by
    rw [norm_geometricKernel_two_exact n m hc hy]
    have hQ : 1 + (y⁻¹ * t) ^ 2 = (t ^ 2 + y ^ 2) / y ^ 2 := by field_simp; ring
    unfold inverseHeightProfile
    rw [hQ]
    have hE : -η / ((t ^ 2 + y ^ 2) / y ^ 2) =
        -(2 * Real.pi * n * y) / (c ^ 2 * (t ^ 2 + y ^ 2)) := by
      dsimp only [η]
      field_simp
    rw [hE]
    field_simp
  have hmass : (∫ t : ℝ, ‖geometricKernel 1 n m c hc.ne' hy t‖) =
      (1 / (c ^ 2 * y)) * ∫ t : ℝ, inverseHeightProfile η t := by
    rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_const_mul,
      Measure.integral_comp_mul_left]
    simp only [inv_inv, smul_eq_mul, abs_of_pos hy]
    field_simp
  have hsqrt : Real.sqrt η = Real.sqrt (2 * Real.pi * n) / (c * Real.sqrt y) := by
    dsimp only [η]
    rw [Real.sqrt_div, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    positivity
  apply (norm_integral_le_integral_norm _).trans
  rw [hmass]
  have hh := mul_le_mul_of_nonneg_left (integral_inverseHeightProfile_le hη)
    (by positivity : 0 ≤ 1 / (c ^ 2 * y))
  convert hh using 1
  rw [hsqrt]
  field_simp
  rw [Real.sq_sqrt hy.le]

theorem norm_traceKernel_two_le_sqrt {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) :
    ‖traceKernel 2 n m c‖ ≤ 4 * Real.exp (2 * Real.pi) * Real.sqrt m / c := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hmR
  have hmI : (0 : ℤ) < m := by exact_mod_cast hm
  have hi := integral_geometricKernel_eq_traceKernel (w := 1) (by decide) hn hmI hc hy
  simp only [Nat.reduceMul, Int.cast_natCast] at hi
  have hb := norm_integral_geometricKernel_two_le_sqrt hn (m : ℤ) hc hy
  rw [hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ : 1 ≤ 2 * Real.pi * n := by nlinarith [Real.pi_gt_three]
  have hs : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * n) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hπ
  have hb' : ‖traceKernel 2 n m c‖ * Real.exp (-2 * Real.pi * m * (m : ℝ)⁻¹) ≤
      4 * Real.sqrt m / c := by
    apply hb.trans
    have hh : 4 / (c * Real.sqrt (2 * Real.pi * n) * Real.sqrt ((m : ℝ)⁻¹)) ≤
        4 / (c * Real.sqrt ((m : ℝ)⁻¹)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc.le)
          (Real.sqrt_nonneg ((m : ℝ)⁻¹))
    apply hh.trans_eq
    rw [Real.sqrt_inv]
    field_simp
  have hcancel : Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi * m * (m : ℝ)⁻¹) = 1 := by
    rw [← Real.exp_add]
    have he : 2 * Real.pi + -2 * Real.pi * m * (m : ℝ)⁻¹ = 0 := by field_simp; ring
    rw [he, Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_left hb' (Real.exp_pos (2 * Real.pi)).le
  have he : Real.exp (2 * Real.pi) *
      (‖traceKernel 2 n m c‖ * Real.exp (-2 * Real.pi * m * (m : ℝ)⁻¹)) =
        ‖traceKernel 2 n m c‖ := by rw [mul_left_comm, hcancel, mul_one]
  rw [he] at hh
  convert hh using 1 <;> ring

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/NonpositiveModes.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter UpperHalfPlane MaassPoincare
open scoped FourierTransform Topology

lemma gammaProfile_continuous {j : ℕ} (hj : 1 ≤ j) (y : ℝ) :
    Continuous (gammaProfile j y) := by
  classical
  have hc : Continuous (laplaceIntegrand j (2 * Real.pi * y : ℝ)) := by
    unfold laplaceIntegrand
    fun_prop
  change Continuous ((Ioi (0 : ℝ)).piecewise
    (laplaceIntegrand j (2 * Real.pi * y : ℝ)) (fun _ => 0))
  apply Continuous.piecewise _ hc continuous_const
  intro t ht
  have ht0 : t = 0 := by simpa only [frontier_Ioi, mem_singleton_iff] using ht
  subst t
  simp [laplaceIntegrand, zero_pow (by omega : j ≠ 0)]

theorem integral_reciprocalPower_nonpositive {k : ℕ} (hk : 2 ≤ k) {y m : ℝ}
    (hy : 0 < y) (hm : m ≤ 0) :
    (∫ t : ℝ, Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) *
      (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ))) = 0 := by
  let C : ℂ := ((k - 1).factorial : ℂ) / (-2 * Real.pi * Complex.I) ^ k
  have hk₁ : k - 1 + 1 = k := by omega
  have hInv : 𝓕⁻ (gammaProfile (k - 1) y) = fun t : ℝ =>
      C * (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) := by
    funext t
    simpa only [hk₁, C] using gammaProfile_fourierInv (k - 1) hy t
  have hh : 𝓕 (𝓕⁻ (gammaProfile (k - 1) y)) m = gammaProfile (k - 1) y m :=
    (gammaProfile_integrable (k - 1) hy).fourier_fourierInv_eq
    (gammaProfile_fourier_integrable (by omega : 1 ≤ k - 1) hy)
    (gammaProfile_continuous (by omega : 1 ≤ k - 1) y).continuousAt
  rw [hInv, Real.fourier_real_eq_integral_exp_smul] at hh
  simp only [smul_eq_mul] at hh
  have he : (fun t : ℝ => Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) *
      (C * (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)))) = fun t : ℝ =>
        C * (Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) *
          (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ))) := by funext t; ring
  rw [he, integral_const_mul, gammaProfile,
    Set.indicator_of_notMem (show m ∉ Ioi (0 : ℝ) from not_lt.mpr hm)] at hh
  have hb : (-2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hC : C ≠ 0 := div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (k - 1))
    (pow_ne_zero _ hb)
  exact (mul_eq_zero.mp hh).resolve_left hC

theorem integral_exponential_reciprocal_nonpositive {k : ℕ} (hk : 2 ≤ k) (a : ℂ)
    {y m : ℝ} (hy : 0 < y) (hm : m ≤ 0) :
    (∫ t : ℝ, Complex.exp (a / (horocyclePoint t y hy : ℂ)) *
      (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
        Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)) = 0 := by
  simp_rw [← tsum_reciprocalExponentialTerm k a hy m]
  rw [← integral_tsum_of_summable_integral_norm
    (fun j => reciprocalExponentialTerm_integrable hk a hy m j)
    (summable_integral_norm_reciprocalExponentialTerm hk a hy m)]
  have hzero (j : ℕ) : (∫ t : ℝ, reciprocalExponentialTerm k a hy m j t) = 0 := by
    have he : reciprocalExponentialTerm k a hy m j = fun t : ℝ => (a ^ j / (j.factorial : ℂ)) *
        (Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) *
          (horocyclePoint t y hy : ℂ) ^ (-((k + j : ℕ) : ℤ))) := by
      funext t
      unfold reciprocalExponentialTerm
      ring
    rw [he, integral_const_mul, integral_reciprocalPower_nonpositive (by omega : 2 ≤ k + j) hy hm,
      mul_zero]
  simp only [hzero, tsum_zero]

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GaussianSeed.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate MatrixGroups ModularForm

def gaussianSeed (n : ℕ) (ε : ℝ) (z : UpperHalfPlane) : ℂ :=
  seed n z * (Real.exp (-ε / z.im) : ℂ)

lemma gaussianSeed_continuous (n : ℕ) (ε : ℝ) : Continuous (gaussianSeed n ε) := by
  unfold gaussianSeed
  apply (seed_mdifferentiable n).continuous.mul
  exact Complex.continuous_ofReal.comp
    ((continuous_const.div continuous_im (fun z => z.im_ne_zero)).rexp)

lemma petersson_gaussianSeed (n : ℕ) (ε : ℝ) (f : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) :
    petersson 2 (gaussianSeed n ε) f z =
      (Real.exp (-ε / z.im) : ℂ) * petersson 2 (seed n) f z := by
  simp only [petersson, gaussianSeed, map_mul, Complex.conj_ofReal]
  ring

lemma gaussianTerm_eq_slash {N : ℕ} (n : ℕ) (ε : ℝ) (q : CuspCoset N) :
    gaussianTerm n ε q = gaussianSeed n ε ∣[(2 : ℤ)] (representative q).val := by
  funext z
  have he : mkCoset (representative q) = q := Quotient.out_eq q
  conv_lhs => rw [← he]
  simp only [gaussianTerm, term_mk, height_mk, gaussianSeed, ModularForm.SL_slash_apply]
  ring

lemma petersson_gaussianTerm_eq_comp {N : ℕ} (n : ℕ) (ε : ℝ) (f : Forms N 2)
    (q : CuspCoset N) (z : UpperHalfPlane) :
    petersson 2 (gaussianTerm n ε q) f z =
      petersson 2 (gaussianSeed n ε) f (cuspRepresentative q • z) := by
  rw [gaussianTerm_eq_slash, cuspRepresentative_smul]
  have hf : (f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (representative q).val = f :=
    SlashInvariantForm.slash_action_eqn f _ ⟨(representative q).val, (representative q).property, rfl⟩
  conv_lhs => arg 3; rw [← hf]
  exact petersson_slash_SL _ _ _ _ _

lemma gaussianSeed_translate (n : ℕ) (ε : ℝ) (m : ℤ) (z : UpperHalfPlane) :
    gaussianSeed n ε ((m : ℝ) +ᵥ z) = gaussianSeed n ε z := by
  simp only [gaussianSeed, seed_translate, vadd_im]

lemma petersson_gaussianSeed_invariant_infinity {N : ℕ} (n : ℕ) (ε : ℝ)
    (f : Forms N 2) (h : effectiveInfinity N) (z : UpperHalfPlane) :
    petersson 2 (gaussianSeed n ε) f (h • z) = petersson 2 (gaussianSeed n ε) f z := by
  obtain ⟨m, hm⟩ := effectiveInfinity_exists_translation h
  rw [hm]
  have hf : f ((m : ℝ) +ᵥ z) = f z := by
    apply SlashInvariantForm.vAdd_apply_of_mem_strictPeriods
    simp only [CongruenceSubgroup.strictPeriods_Gamma0, AddSubgroup.mem_zmultiples_iff]
    exact ⟨m, by simp⟩
  simp only [petersson, gaussianSeed_translate, hf, vadd_im]

theorem integrableOn_petersson_gaussianSeed_standardStrip {N n : ℕ} [NeZero N]
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (f : Forms N 2) :
    IntegrableOn (petersson 2 (gaussianSeed n ε) f) standardStrip := by
  obtain ⟨C, hC, hf⟩ := norm_petersson_seed_bound (w := 1) n f
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hradial := (scaled_powerExp_integrable_Ioi 0
    (by positivity : (0 : ℝ) < 2 * Real.pi * n)).const_mul (C / ε)
  simp only [pow_zero, one_mul] at hradial
  have hmajorant : Integrable
      (fun p : ℝ × ℝ => (C / ε) * Real.exp (-(2 * Real.pi * n * p.2)))
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ))
        (volume.restrict (Ico (0 : ℝ) 1))).mul_prod hradial
  apply integrableOn_standardStrip_of_coordinates
  apply hmajorant.mono'
  · have hcont := petersson_continuous 2 (gaussianSeed_continuous n ε)
      (ModularFormClass.continuous f)
    unfold coordinateAreaIntegrand complexAreaIntegrand
    exact ((measurable_const.div (measurable_snd.pow_const 2)).smul
      (hcont.measurable.comp (measurable_ofComplex_chart.comp
        Complex.measurableEquivRealProd.symm.measurable))).aestronglyMeasurable
  · have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ico (0 : ℝ) 1)).prod
        (volume.restrict (Ioi (0 : ℝ)))), p ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)
    filter_upwards [hae] with p hp
    have hy : 0 < p.2 := hp.2
    have him : (ofComplex (⟨p.1, p.2⟩ : ℂ)).im = p.2 := by
      rw [ofComplex_apply_of_im_pos (z := (⟨p.1, p.2⟩ : ℂ)) hy]
      rfl
    change ‖(1 / p.2 ^ 2 : ℝ) • petersson 2 (gaussianSeed n ε) f
      (ofComplex (⟨p.1, p.2⟩ : ℂ))‖ ≤ _
    rw [petersson_gaussianSeed, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / p.2 ^ 2), norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), him]
    have hbase := hf (ofComplex (⟨p.1, p.2⟩ : ℂ))
    simp only [him, pow_one] at hbase
    have hh := mul_le_mul (exp_neg_div_le hε hy) hbase (norm_nonneg _) (by positivity)
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 / p.2 ^ 2)).trans_eq
    field_simp

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GaussianRadial.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve Filter
open scoped ComplexConjugate MatrixGroups Topology

lemma horizontal_petersson_gaussianSeed_pairing {N : ℕ} [NeZero N] (n : ℕ)
    (ε : ℝ) (f : Forms N 2) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, (1 / y ^ 2 : ℝ) •
      petersson 2 (gaussianSeed n ε) f (ofComplex (⟨x, y⟩ : ℂ))) =
      ((Real.exp (-ε / y) * Real.exp (-(4 * Real.pi * n * y)) : ℝ) : ℂ) *
        qCoefficient f n := by
  have him (x : ℝ) : (ofComplex (⟨x, y⟩ : ℂ)).im = y := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  simp_rw [petersson_gaussianSeed, him, ← mul_smul_comm]
  rw [integral_const_mul]
  have hh := horizontal_petersson_seed_pairing (w := 1) (by decide) n f hy
  simp only [Nat.reduceMul, Nat.sub_self, pow_zero, one_mul, Nat.cast_ofNat] at hh
  rw [hh, Complex.ofReal_mul, mul_assoc]
  ring

def gaussianRadial (n : ℕ) (ε : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), Real.exp (-ε / y) * Real.exp (-(4 * Real.pi * n * y))

theorem integral_petersson_gaussianSeed {N n : ℕ} [NeZero N] (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (f : Forms N 2) :
    (∫ z in standardStrip, petersson 2 (gaussianSeed n ε) f z) =
      (gaussianRadial n ε : ℂ) * qCoefficient f n := by
  rw [integral_standardStrip_eq_iterated
    (integrableOn_petersson_gaussianSeed_standardStrip hn hε f)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy =>
    horizontal_petersson_gaussianSeed_pairing n ε f hy), integral_mul_const,
    integral_complex_ofReal]
  rfl

theorem gaussianRadial_tendsto {n : ℕ} (hn : 0 < n) :
    Tendsto (gaussianRadial n) (𝓝[>] (0 : ℝ)) (𝓝 ((4 * Real.pi * n)⁻¹)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < 4 * Real.pi * n := by positivity
  have hi := scaled_powerExp_integrable_Ioi 0 ha
  simp only [pow_zero, one_mul] at hi
  have ht : Tendsto (fun ε : ℝ => ∫ y in Ioi (0 : ℝ),
      Real.exp (-ε / y) * Real.exp (-(4 * Real.pi * n * y))) (𝓝[>] 0)
      (𝓝 (∫ y in Ioi (0 : ℝ), Real.exp (-(4 * Real.pi * n * y)))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun y : ℝ => Real.exp (-(4 * Real.pi * n * y)))
    · apply Filter.Eventually.of_forall
      intro ε
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      fun_prop (disch := aesop)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply mul_le_of_le_one_left (Real.exp_pos _).le
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hε.le) hy.le)
    · exact hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hc : Continuous (fun ε : ℝ => Real.exp (-ε / y) *
          Real.exp (-(4 * Real.pi * n * y))) := by fun_prop
      have hh : Tendsto (fun ε : ℝ => Real.exp (-ε / y) * Real.exp (-(4 * Real.pi * n * y)))
          (𝓝[>] 0) (𝓝 (Real.exp (-(0 : ℝ) / y) * Real.exp (-(4 * Real.pi * n * y)))) :=
        (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using hh
  have he : (∫ y in Ioi (0 : ℝ), Real.exp (-(4 * Real.pi * n * y))) =
      (4 * Real.pi * n)⁻¹ := by
    have hh := scaled_powerExp_integral_Ioi 0 ha
    simpa using hh
  unfold gaussianRadial
  rwa [he] at ht

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GaussianUnfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate MatrixGroups ModularForm Pointwise

lemma petersson_gaussianSeries_eq_tsum {N : ℕ} (n : ℕ) (ε : ℝ) (f : Forms N 2)
    (z : UpperHalfPlane) :
    petersson 2 (gaussianSeries N n ε) f z =
      ∑' q : CuspCoset N, petersson 2 (gaussianTerm n ε q) f z := by
  simp only [petersson, gaussianSeries, Complex.conj_tsum, ← tsum_mul_right]

theorem petersson_gaussianSeries_unfold {N n : ℕ} [NeZero N] (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (f : Forms N 2) :
    (∫ z in congruenceDomain N, petersson 2 (gaussianSeries N n ε) f z) =
      ∫ z in standardStrip, petersson 2 (gaussianSeed n ε) f z := by
  let H : UpperHalfPlane → ℂ := petersson 2 (gaussianSeed n ε) f
  have hperiodic := petersson_gaussianSeed_invariant_infinity n ε f
  have hstrip : IntegrableOn H standardStrip :=
    integrableOn_petersson_gaussianSeed_standardStrip hn hε f
  have hwhole : IntegrableOn H (unfoldedDomain N) :=
    ((isFundamentalDomain_unfoldedDomain N).integrableOn_iff
      (isFundamentalDomain_standardStrip N) hperiodic).mpr hstrip
  have hpieces (q : CuspCoset N) : MeasurableSet (cuspRepresentative q • congruenceDomain N) :=
    ((isOpen_congruenceDomain N).smul _).measurableSet
  have hterm (q : CuspCoset N) :
      IntegrableOn (petersson 2 (gaussianTerm n ε q) f) (congruenceDomain N) := by
    have hp : IntegrableOn H (cuspRepresentative q • congruenceDomain N) :=
      hwhole.mono_set (subset_iUnion (fun r => cuspRepresentative r • congruenceDomain N) q)
    have hmp := (measurePreserving_smul (cuspRepresentative q) volume).restrict_image_emb
      (measurableEmbedding_const_smul _) (congruenceDomain N)
    rw [image_smul] at hmp
    have hh := (hmp.integrable_comp_emb (measurableEmbedding_const_smul _)).mpr hp
    have he : petersson 2 (gaussianTerm n ε q) f = H ∘ (cuspRepresentative q • ·) :=
      funext (petersson_gaussianTerm_eq_comp n ε f q)
    rwa [← he] at hh
  have hnorm (q : CuspCoset N) :
      (∫ z in congruenceDomain N, ‖petersson 2 (gaussianTerm n ε q) f z‖) =
        ∫ z in cuspRepresentative q • congruenceDomain N, ‖H z‖ := by
    simp_rw [petersson_gaussianTerm_eq_comp]
    have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) (fun z => ‖H z‖) (congruenceDomain N)
    rw [image_smul] at hh
    exact hh.symm
  have hsum : Summable (fun q : CuspCoset N =>
      ∫ z in congruenceDomain N, ‖petersson 2 (gaussianTerm n ε q) f z‖) := by
    simp_rw [hnorm]
    exact (hasSum_integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole.norm).summable
  calc
    _ = ∑' q : CuspCoset N,
        ∫ z in congruenceDomain N, petersson 2 (gaussianTerm n ε q) f z := by
      simp_rw [petersson_gaussianSeries_eq_tsum]
      exact (integral_tsum_of_summable_integral_norm hterm hsum).symm
    _ = ∑' q : CuspCoset N, ∫ z in cuspRepresentative q • congruenceDomain N, H z := by
      apply tsum_congr
      intro q
      simp_rw [petersson_gaussianTerm_eq_comp]
      have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
        (measurableEmbedding_const_smul _) H (congruenceDomain N)
      rw [image_smul] at hh
      exact hh.symm
    _ = ∫ z in unfoldedDomain N, H z :=
      (integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole).symm
    _ = _ := (isFundamentalDomain_unfoldedDomain N).setIntegral_eq
      (isFundamentalDomain_standardStrip N) hperiodic

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/MixedGeometricRow.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer
open scoped MatrixGroups ModularForm

def realHolomorphicTerm (w n : ℕ) (g : SL(2, ℝ)) (z : UpperHalfPlane) : ℂ :=
  seed n (g • z) * ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) ^ (-((2 * w : ℕ) : ℤ))

theorem realHolomorphicTerm_eq_slash (w n : ℕ) (g : SL(2, ℝ)) :
    realHolomorphicTerm w n g = seed n ∣[((2 * w : ℕ) : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ g) := by
  funext z
  have he : Matrix.SpecialLinearGroup.mapGL ℝ g = (g : GL (Fin 2) ℝ) := by
    ext i j
    rfl
  have ha : (g : GL (Fin 2) ℝ) • z = g • z := by
    change (g : GL (Fin 2) ℝ) • z = Matrix.SpecialLinearGroup.mapGL ℝ g • z
    rw [he]
  simp only [ModularForm.slash_apply]
  simpa [realHolomorphicTerm, UpperHalfPlane.σ, UpperHalfPlane.denom, he, ha,
    -Matrix.SpecialLinearGroup.map_apply_coe]

def realRowFourierKernel (w n : ℕ) (m : ℤ) (g : SL(2, ℝ))
    {y : ℝ} (hy : 0 < y) (x : ℝ) : ℂ :=
  realHolomorphicTerm w n g (horocyclePoint x y hy) * phase (-m) x

theorem realRowFourierKernel_eq_geometric (w n : ℕ) (m : ℤ) (g : SL(2, ℝ))
    (hc : g 1 0 ≠ 0) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    realRowFourierKernel w n m g hy x =
      (phase n (g 0 0 / g 1 0) * phase m (g 1 1 / g 1 0)) *
        geometricKernel w n m (g 1 0) hc hy (x + g 1 1 / g 1 0) := by
  have hseed : seed n (g • horocyclePoint x y hy) =
      phase n (g 0 0 / g 1 0) * seed n (scaledInversion (g 1 0) hc •
        horocyclePoint (x + g 1 1 / g 1 0) y hy) := by
    conv_lhs => rw [real_specialLinear_factorization g hc]
    rw [mul_smul, mul_smul,
      realTranslation_smul, realTranslation_smul, seed_realTranslate, ← horocyclePoint_add]
  have hden : (g 1 0 : ℂ) * (horocyclePoint x y hy : ℂ) + (g 1 1 : ℂ) =
      (g 1 0 : ℂ) * (horocyclePoint (x + g 1 1 / g 1 0) y hy : ℂ) := by
    apply Complex.ext <;> simp [horocyclePoint, Complex.mul_re, Complex.mul_im]
    field_simp
  unfold realRowFourierKernel realHolomorphicTerm geometricKernel
  rw [hseed, hden, phase_add]
  have hh := phase_neg_mul m (g 1 1 / g 1 0)
  linear_combination -(phase n (g 0 0 / g 1 0) *
    seed n (scaledInversion (g 1 0) hc • horocyclePoint (x + g 1 1 / g 1 0) y hy) *
      ((g 1 0 : ℂ) * (horocyclePoint (x + g 1 1 / g 1 0) y hy : ℂ)) ^
        (-((2 * w : ℕ) : ℤ)) * phase (-m) x) * hh

theorem realRowFourierKernel_integrable {w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    (g : SL(2, ℝ)) (hc : g 1 0 ≠ 0) {y : ℝ} (hy : 0 < y) :
    Integrable (realRowFourierKernel w n m g hy) := by
  change Integrable (fun x => realRowFourierKernel w n m g hy x)
  simp_rw [realRowFourierKernel_eq_geometric w n m g hc hy]
  exact ((geometricKernel_integrable hw n m (g 1 0) hc hy).comp_add_right _).const_mul _

theorem mixed_holomorphic_row_geometry {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) (w n : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    realRowFourierKernel w n m (r.element hu) hy x =
      (phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) * phase m ((r.d : ℝ) / ((v : ℝ) * r.c))) *
        geometricKernel w n m (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) hy
          (x + (r.d : ℝ) / ((v : ℝ) * r.c)) := by
  have hc : r.element hu 1 0 ≠ 0 := by
    rw [mixed_element_bottomLeft]
    exact mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq
  have he := realRowFourierKernel_eq_geometric w n m (r.element hu) hc hy x
  rw [(mixed_element_ratios r hu hq).1, (mixed_element_ratios r hu hq).2] at he
  simpa only [mixed_element_bottomLeft] using he

end
end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/MixedSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm

theorem real_slash_apply (f : UpperHalfPlane → ℂ) (k : ℤ) (g : SL(2, ℝ)) (z : UpperHalfPlane) :
    (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ g) z =
      f (g • z) * ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) ^ (-k) := by
  have he : Matrix.SpecialLinearGroup.mapGL ℝ g = (g : GL (Fin 2) ℝ) := by ext i j; rfl
  have ha : (g : GL (Fin 2) ℝ) • z = g • z := by
    change (g : GL (Fin 2) ℝ) • z = Matrix.SpecialLinearGroup.mapGL ℝ g • z
    rw [he]
  simp [ModularForm.slash_apply, UpperHalfPlane.σ, UpperHalfPlane.denom, he, ha,
    -Matrix.SpecialLinearGroup.map_apply_coe]

theorem term_slash_mixed_coset {u v : ℕ} (w : Data u v) (hu : 0 < u) (k n : ℕ)
    (r : MixedPositiveRow u v) :
    term k n (MixedPositiveRow.coset w r) ∣[((2 * k : ℕ) : ℤ)] normalizerGL w hu =
      realHolomorphicTerm k n (r.datum.element hu) := by
  rw [realHolomorphicTerm_eq_slash]
  change (seed n ∣[((2 * k : ℕ) : ℤ)] (Data.relativeElement w r.datum)) ∣[((2 * k : ℕ) : ℤ)]
    normalizerGL w hu = _
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul]
  congr 1
  change Matrix.SpecialLinearGroup.mapGL ℝ (Data.relativeElement w r.datum) * normalizerGL w hu = _
  have he := congrArg (Matrix.SpecialLinearGroup.mapGL ℝ) (Data.realEmbedding_relativeElement_mul w r.datum hu)
  simpa only [map_mul, mapGL_realEmbedding, normalizerGL] using he

end
end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/NormalizedFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare EisensteinSeries
open scoped MatrixGroups ModularForm


def realSlashFactor (k : ℤ) (A : SL(2, ℝ)) (z : UpperHalfPlane) : ℂ :=
  ((A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ)) ^ (-k)

lemma realSlashFactor_continuous (k : ℤ) (A : SL(2, ℝ)) : Continuous (realSlashFactor k A) := by
  have hd : Continuous (fun z : UpperHalfPlane => (A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ)) := by fun_prop
  apply hd.zpow₀
  intro z
  left
  exact denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) z

lemma continuous_slash_term {N : ℕ} (k n : ℕ) (q : CuspCoset N) (A : SL(2, ℝ)) :
    Continuous (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) := by
  change Continuous (fun z => (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) z)
  simp only [real_slash_apply]
  exact (((term_mdifferentiable k n q).continuous).comp (continuous_const_smul A)).mul
    (realSlashFactor_continuous _ A)

lemma summable_integral_norm_slashFourierTerm {N k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ)
    (A : SL(2, ℝ)) {y : ℝ} (hy : 0 < y) :
    Summable (fun q : CuspCoset N => ∫ x in Ioc (0 : ℝ) 1,
      ‖(term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A)
        (horocyclePoint x y hy) * phase (-m) x‖) := by
  let p := fun x => A • horocyclePoint x y hy
  have hp : Continuous p := (continuous_const_smul A).comp (horocyclePoint_continuous hy)
  have hK : IsCompact (p '' Icc (0 : ℝ) 1) := isCompact_Icc.image hp
  obtain ⟨a, b, hb, hKb⟩ := subset_verticalStrip_of_isCompact hK
  let H := fun x => realSlashFactor ((2 * k : ℕ) : ℤ) A (horocyclePoint x y hy)
  have hH : Continuous H := (realSlashFactor_continuous _ A).comp (horocyclePoint_continuous hy)
  obtain ⟨T, hT⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hH.continuousOn
  have hT0 : 0 ≤ T := (norm_nonneg (H 0)).trans (hT 0 (by norm_num))
  let bound : CuspCoset N → ℝ := fun q =>
    T * (r ⟨⟨a, b⟩, hb⟩ ^ (-(2 * k : ℕ) : ℝ) * ‖rowVector q‖ ^ (-(2 * k : ℕ) : ℝ))
  have hkR : (2 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 2 < 2 * k)
  have hs : Summable bound :=
    (((summable_one_div_norm_rpow hkR).comp_injective (rowVector_injective (N := N))).mul_left _).mul_left T
  apply hs.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro q
  have hc : Continuous (fun x =>
      (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A)
        (horocyclePoint x y hy) * phase (-m) x) :=
    ((continuous_slash_term k n q A).comp (horocyclePoint_continuous hy)).mul (phase_continuous _)
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) 1, bound q := by
      apply setIntegral_mono_on hc.norm.integrableOn_Ioc (integrable_const _) measurableSet_Ioc
      intro x hx
      rw [real_slash_apply, norm_mul, norm_mul, norm_phase, mul_one]
      have ht := norm_term_le_verticalStrip (N := N) k n q hb
        (hKb ⟨x, Ioc_subset_Icc_self hx, rfl⟩)
      have hh := hT x (Ioc_subset_Icc_self hx)
      exact (mul_le_mul ht hh (norm_nonneg _) ((norm_nonneg _).trans ht)).trans_eq (mul_comm _ _)
    _ = _ := by simp

theorem fourierCoefficient_series_slash {N k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ)
    (A : SL(2, ℝ)) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N k n ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) m hy =
      ∑' q : CuspCoset N, fourierCoefficient
        (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) m hy := by
  have hint (q : CuspCoset N) : IntegrableOn (fun x =>
      (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A)
        (horocyclePoint x y hy) * phase (-m) x) (Ioc (0 : ℝ) 1) :=
    (((continuous_slash_term k n q A).comp (horocyclePoint_continuous hy)).mul
      (phase_continuous _)).integrableOn_Ioc
  simp only [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, ∑' q : CuspCoset N,
        (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A)
          (horocyclePoint x y hy) * phase (-m) x := by
      congr 1
      funext x
      simp only [real_slash_apply, series, ← tsum_mul_right]
    _ = _ := (integral_tsum_of_summable_integral_norm hint
      (summable_integral_norm_slashFourierTerm hk n m A hy)).symm

theorem summable_fourierCoefficient_slash_term {N k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ)
    (A : SL(2, ℝ)) {y : ℝ} (hy : 0 < y) :
    Summable (fun q : CuspCoset N => fourierCoefficient
      (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) m hy) := by
  apply Summable.of_norm
  apply (summable_integral_norm_slashFourierTerm hk n m A hy).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro q
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact norm_integral_le_integral_norm _

end
end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/MixedFourierParameters.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm


theorem slash_relativeElement_eq_realHolomorphicTerm {u v : ℕ} (w r : Data u v) (hu : 0 < u)
    (k n : ℕ) :
    (seed n ∣[((2 * k : ℕ) : ℤ)] (Data.relativeElement w r)) ∣[((2 * k : ℕ) : ℤ)] normalizerGL w hu =
      realHolomorphicTerm k n (r.element hu) := by
  rw [realHolomorphicTerm_eq_slash, ModularForm.SL_slash, ← SlashAction.slash_mul]
  congr 1
  change Matrix.SpecialLinearGroup.mapGL ℝ (Data.relativeElement w r) * normalizerGL w hu = _
  have he := congrArg (Matrix.SpecialLinearGroup.mapGL ℝ) (Data.realEmbedding_relativeElement_mul w r hu)
  simpa only [map_mul, mapGL_realEmbedding, normalizerGL] using he

theorem realHolomorphicTerm_eq_of_mixedRows {u v : ℕ} (w r s : Data u v) (hu : 0 < u) (hv : 0 < v)
    (he : positiveRepresentative (r.c, r.d) = positiveRepresentative (s.c, s.d)) (k n : ℕ) :
    realHolomorphicTerm k n (r.element hu) = realHolomorphicTerm k n (s.element hu) := by
  have hcoset := (relativeElement_cosetRow_iff w r s hu hv).mpr he
  have hh := congrArg (fun f : UpperHalfPlane → ℂ => f ∣[((2 * k : ℕ) : ℤ)] normalizerGL w hu)
    (slash_seed_eq_of_cosetRow_eq k n hcoset)
  simpa only [slash_relativeElement_eq_realHolomorphicTerm] using hh

theorem term_slash_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (k n : ℕ) (p : MixedRowParameters u v) :
    term k n (mixedParametersCosetEquiv w hu hv p) ∣[((2 * k : ℕ) : ℤ)] normalizerGL w (by omega) =
      realHolomorphicTerm k n ((mixedParameterData p).element (by omega)) := by
  change term k n (MixedPositiveRow.coset w (mixedParameterRow p)) ∣[((2 * k : ℕ) : ℤ)] normalizerGL w (by omega) = _
  rw [term_slash_mixed_coset]
  apply realHolomorphicTerm_eq_of_mixedRows w _ _ (by omega) hv
  exact congrArg positiveRepresentative (MixedPositiveRow.datum_row (mixedParameterRow p))

theorem fourierCoefficient_series_slash_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series (u * v) k n ∣[((2 * k : ℕ) : ℤ)] normalizerGL w (by omega)) m hy =
      ∑' p : MixedRowParameters u v,
        fourierCoefficient (realHolomorphicTerm k n ((mixedParameterData p).element (by omega))) m hy := by
  rw [normalizerGL, fourierCoefficient_series_slash hk n m (w.element (by omega)) hy]
  rw [← (mixedParametersCosetEquiv w hu hv).tsum_eq]
  apply tsum_congr
  intro p
  rw [← term_slash_mixedParameters w hu hv k n p]
  rfl

theorem summable_fourierCoefficient_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    Summable (fun p : MixedRowParameters u v =>
      fourierCoefficient (realHolomorphicTerm k n ((mixedParameterData p).element (by omega))) m hy) := by
  have hi := (summable_fourierCoefficient_slash_term (N := u * v) hk n m (w.element (by omega)) hy).comp_injective
    (mixedParametersCosetEquiv w hu hv).injective
  apply hi.congr
  intro p
  rw [← term_slash_mixedParameters w hu hv k n p]
  rfl

end
end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/MixedRowUnfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer
open scoped MatrixGroups ModularForm

theorem realHolomorphicTerm_rightTranslation (w n : ℕ) (g : SL(2, ℝ)) (k : ℝ) (z : UpperHalfPlane) :
    realHolomorphicTerm w n (g * realTranslation k) z = realHolomorphicTerm w n g (k +ᵥ z) := by
  have hden : (((g * realTranslation k) 1 0 : ℝ) : ℂ) * (z : ℂ) +
      (((g * realTranslation k) 1 1 : ℝ) : ℂ) = (g 1 0 : ℂ) * ((k +ᵥ z : UpperHalfPlane) : ℂ) + (g 1 1 : ℂ) := by
    change (((g.val * !![1, k; 0, 1]) 1 0 : ℝ) : ℂ) * (z : ℂ) +
      (((g.val * !![1, k; 0, 1]) 1 1 : ℝ) : ℂ) = _
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, UpperHalfPlane.coe_vadd]
    push_cast
    ring
  simp only [realHolomorphicTerm, mul_smul, realTranslation_smul, hden]

theorem realHolomorphicTerm_mixed_rightShift {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (w n : ℕ) (k : ℤ) (z : UpperHalfPlane) :
    realHolomorphicTerm w n ((r.rightShift k).element hu) z =
      realHolomorphicTerm w n (r.element hu) ((k : ℝ) +ᵥ z) := by
  rw [mixed_rightShift_element, realHolomorphicTerm_rightTranslation]

theorem hasSum_mixed_holomorphic_shifted_fourier {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) {w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℤ => fourierCoefficient (realHolomorphicTerm w n ((r.rightShift k).element hu)) m hy)
      ((phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) * phase m ((r.d : ℝ) / ((v : ℝ) * r.c))) *
        ∫ t : ℝ, geometricKernel w n m (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) hy t) := by
  have hc : r.element hu 1 0 ≠ 0 := by
    rw [mixed_element_bottomLeft]
    exact mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq
  have hh := (realRowFourierKernel_integrable hw n m (r.element hu) hc hy).hasSum_intervalIntegral_comp_add_int
  have he : (fun k : ℤ => ∫ x in (0 : ℝ)..1, realRowFourierKernel w n m (r.element hu) hy (x + k)) =
      fun k : ℤ => fourierCoefficient (realHolomorphicTerm w n ((r.rightShift k).element hu)) m hy := by
    funext k
    unfold fourierCoefficient
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    dsimp only [realRowFourierKernel]
    rw [realHolomorphicTerm_mixed_rightShift, ← horocyclePoint_add_int, phase_add_int]
  rw [he] at hh
  convert hh using 1
  simp_rw [mixed_holomorphic_row_geometry r hu hq w n m hy]
  rw [integral_const_mul, integral_add_right_eq_self]

end
end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/MixedModulusBlock.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer
open scoped MatrixGroups


theorem hasSum_mixed_holomorphic_modulusBlock {u v : ℕ} (hu : 0 < u) (q : MixedModulus u v)
    {w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℤ => ∑ d : (ZMod (v * q.val))ˣ,
      fourierCoefficient (realHolomorphicTerm w n
        ((((mixedRowOfUnit u v q.val q.property.2 d).datum).rightShift k).element hu)) m hy)
      (mixedKloostermanSum q n m * ∫ t : ℝ,
        geometricKernel w n m (mixedRealModulus q) (mixedRealModulus_ne_zero hu q) hy t) := by
  have hq : (v : ℝ) * q.val ≠ 0 := by
    rw [← Nat.cast_mul]
    exact_mod_cast q.property.1.ne'
  let F := ∫ t : ℝ, geometricKernel w n m (mixedRealModulus q) (mixedRealModulus_ne_zero hu q) hy t
  have hh : HasSum (fun k : ℤ => ∑ d : (ZMod (v * q.val))ˣ,
      fourierCoefficient (realHolomorphicTerm w n
        ((((mixedRowOfUnit u v q.val q.property.2 d).datum).rightShift k).element hu)) m hy)
      (∑ d : (ZMod (v * q.val))ˣ,
        (phase n (((mixedRowOfUnit u v q.val q.property.2 d).datum.a : ℝ) / (v * q.val : ℕ)) *
          phase m (((d : ZMod (v * q.val)).val : ℝ) / (v * q.val : ℕ))) * F) := by
    apply hasSum_sum
    intro d hd
    have hc : (mixedRowOfUnit u v q.val q.property.2 d).datum.c = (q.val : ℤ) := rfl
    have hdc : (mixedRowOfUnit u v q.val q.property.2 d).datum.d =
        (((d : ZMod (v * q.val)).val : ℕ) : ℤ) := rfl
    have hqr : (v : ℝ) * (mixedRowOfUnit u v q.val q.property.2 d).datum.c ≠ 0 := by
      simpa only [hc, Int.cast_natCast] using hq
    simpa only [hc, hdc, Int.cast_natCast, Nat.cast_mul, F, mixedRealModulus] using
      hasSum_mixed_holomorphic_shifted_fourier (mixedRowOfUnit u v q.val q.property.2 d).datum
        hu hqr hw n m hy
  rw [← Finset.sum_mul, sum_mixedRowOfUnit_phase] at hh
  exact hh

end
end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/MixedGeometricExpansion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm


theorem fourierCoefficient_series_mixed_holomorphic_geometric {u v : ℕ} (w : Data u v)
    (hu : 1 < u) (hv : 0 < v) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series (u * v) k n ∣[((2 * k : ℕ) : ℤ)] normalizerGL w (by omega)) m hy =
      ∑' q : MixedModulus u v, mixedKloostermanSum q n m *
        ∫ t : ℝ, geometricKernel k n m (mixedRealModulus q) (mixedRealModulus_ne_zero (by omega) q) hy t := by
  classical
  let F : MixedRowParameters u v → ℂ := fun p =>
    fourierCoefficient (realHolomorphicTerm k n ((mixedParameterData p).element (by omega))) m hy
  have hF : Summable F := summable_fourierCoefficient_mixedParameters w hu hv hk n m hy
  rw [fourierCoefficient_series_slash_mixedParameters w hu hv hk n m hy]
  change (∑' p, F p) = _
  rw [hF.tsum_sigma]
  apply tsum_congr
  intro q
  have hq := hF.sigma_factor q
  rw [hq.tsum_prod, tsum_fintype]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun d hd => hq.prod_factor d)]
  exact (hasSum_mixed_holomorphic_modulusBlock (by omega : 0 < u) q (by omega : 1 ≤ k) n m hy).tsum_eq

end
end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/MixedBesselTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm


theorem qCoefficient_cuspTranslate_bessel_trace {u v : ℕ} [NeZero (u * v)] (w : Data u v)
    (hu : 1 < u) (hv : 0 < v) {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m) :
    qCoefficient (cuspTranslate w (by omega) (cuspForm (N := u * v) hk hn)) m =
      ∑' q : MixedModulus u v, mixedKloostermanSum q n m *
        traceKernel (2 * k) n m (mixedRealModulus q) := by
  let E : ℂ := Real.exp (-2 * Real.pi * m)
  have hE : E ≠ 0 := by dsimp only [E]; exact_mod_cast Real.exp_ne_zero _
  have hmI : (0 : ℤ) < m := by exact_mod_cast hm
  have hnativ := fourierCoefficient_nAtive
    (cuspTranslate w (by omega) (cuspForm (N := u * v) hk hn)) m (by norm_num : (0 : ℝ) < 1)
  change fourierCoefficient (series (u * v) k n ∣[((2 * k : ℕ) : ℤ)] normalizerGL w (by omega)) m
    (by norm_num : (0 : ℝ) < 1) = _ at hnativ
  simp only [mul_one] at hnativ
  have hgeo := fourierCoefficient_series_mixed_holomorphic_geometric w hu hv hk n (m : ℤ)
    (by norm_num : (0 : ℝ) < 1)
  have hkernel (q : MixedModulus u v) :
      (∫ t : ℝ, geometricKernel k n m (mixedRealModulus q) (mixedRealModulus_ne_zero (by omega) q)
        (by norm_num : (0 : ℝ) < 1) t) = traceKernel (2 * k) n m (mixedRealModulus q) * E := by
    have hq : 0 < mixedRealModulus q := lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le (by omega : 0 < u) q)
    simpa only [Int.cast_natCast, mul_one, E] using integral_geometricKernel_eq_traceKernel
      (by omega : 1 ≤ k) hn hmI hq (by norm_num : (0 : ℝ) < 1)
  apply mul_left_cancel₀ hE
  rw [← hnativ, hgeo]
  simp_rw [hkernel]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro q
  ac_rfl

end
end Erdos287.HolomorphicPoincare
end
end

